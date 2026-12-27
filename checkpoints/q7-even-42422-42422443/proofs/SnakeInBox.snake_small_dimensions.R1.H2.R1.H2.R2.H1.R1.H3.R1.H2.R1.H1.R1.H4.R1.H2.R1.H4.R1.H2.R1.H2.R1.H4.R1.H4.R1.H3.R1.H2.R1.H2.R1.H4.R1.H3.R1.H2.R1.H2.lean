import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s19687 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 837764098891923500) (lf 90117) (lf 90117)) (node (lf 66524816023607) (lf 116561118232640) (lf 66524816023607) (lf 66524816023607)) (node (lf 16712016041) (lf 950332) (lf 16712016041) (lf 16712016041)) (lf 3277149)) (node (node (lf 94568470126730) (lf 6715371533333206204444) (lf 94568470126730) (lf 94568470126730)) (node (lf 1630345) (lf 1004418177033715754) (lf 1630345) (lf 1630345)) (node (lf 1675407238955417700) (lf 111058459639868) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 136352529055760)) (node (node (lf 12550627475) (lf 783718699374067752) (lf 12550627475) (lf 12550627475)) (node (lf 990910679573217476) (lf 1004413780866187334) (lf 990910679573217476) (lf 990910679573217476)) (lf 140754468831452) (lf 1135001672419401772)) (node (node (lf 819750800968704134) (lf 116559776186412) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 778319) (lf 7969876222341210996748) (lf 778319) (lf 778319)) (lf 3522847) (lf 864783491727163408))) (node (node (node (lf 1543577607) (lf 95667713081390) (lf 1543577607) (lf 1543577607)) (node (lf 68723570860077) (lf 1117010363385823310) (lf 68723570860077) (lf 68723570860077)) (node (lf 68727060930667) (lf 118761349382226) (lf 68727060930667) (lf 68727060930667)) (lf 3309929)) (node (node (lf 5570224147) (lf 9150359765465805717532) (lf 5570224147) (lf 5570224147)) (node (lf 12175328519691862294538) (lf 13557555274) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577781943) (lf 990899677946413124) (lf 16577781943) (lf 16577781943)) (lf 117660831645782)) (node (node (lf 14832378013) (lf 954868685393625128) (lf 14832378013) (lf 14832378013)) (node (lf 9076798002144061571222) (lf 1062972121699680338) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2023663) (lf 107215269527616)) (node (node (lf 58827026571307) (lf 9298023799943902789678) (lf 58827026571307) (lf 58827026571307)) (node (lf 1925349) (lf 118758665027626) (lf 1925349) (lf 1925349)) (lf 3227955) (lf 95663954444304))) (node (node (node (lf 1188959098322862084) (lf 105563317452864) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11806492703664705568800) (lf 1135043459767304312) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584211047) (lf 107756703416370) (lf 7584211047) (lf 7584211047)) (lf 3228021)) (node (node (lf 1745053) (lf 954868684588318748) (lf 1745053) (lf 1745053)) (node (lf 15906611341) (lf 14965735474) (lf 15906611341) (lf 15906611341)) (node (lf 1153058410315186392) (lf 1062968267100749912) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 107212853608476)) (node (node (lf 1826971) (lf 981877084186689576) (lf 1826971) (lf 1826971)) (node (lf 51133398278219) (lf 8707610875103090622472) (lf 51133398278219) (lf 51133398278219)) (lf 17249050817) (lf 1135026965952036954)) (node (node (lf 1417261) (lf 1135002771931267118) (lf 1417261) (lf 1417261)) (node (lf 15906709733) (lf 882798993238163498) (lf 15906709733) (lf 15906709733)) (lf 3178821) (lf 136353669906448))) (node (node (node (lf 13624369291) (lf 14228324464) (lf 13624369291) (lf 13624369291)) (node (lf 178125514752004) (lf 12818939916) (lf 178125514752004) (lf 178125514752004)) (node (lf 1657395039200706664) (lf 1062957271447273528) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 13087473699)) (node (node (lf 10268893321) (lf 9150566931048665137180) (lf 10268893321) (lf 10268893321)) (node (lf 118211795902611) (lf 14966227004) (lf 118211795902611) (lf 118211795902611)) (lf 16846119099) (lf 1116985074618228776)) (node (node (lf 319523) (lf 837764093925867564) (lf 319523) (lf 319523)) (node (lf 68725987057693) (lf 93467883945996) (lf 68725987057693) (lf 68725987057693)) (lf 3326217) (lf 117657945423888)) (node (node (lf 131403384971431) (lf 9150449853951027707962) (lf 131403384971431) (lf 131403384971431)) (node (lf 16577781927) (lf 13153894456) (lf 16577781927) (lf 16577781927)) (lf 3342667) (lf 1134992878205894684)))) (node (node (node (node (lf 155659) (lf 963864888458526764) (lf 155659) (lf 155659)) (node (lf 33539064487979) (lf 981890278326222912) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315742795) (lf 118760409858116) (lf 7315742795) (lf 7315742795)) (lf 3440993)) (node (node (lf 3154239499) (lf 954855490448588828) (lf 3154239499) (lf 3154239499)) (node (lf 15638143173) (lf 122606955954218) (lf 15638143173) (lf 15638143173)) (node (lf 8121147479) (lf 1044953867785797692) (lf 8121147479) (lf 8121147479)) (lf 92369177829416)) (node (node (lf 14698373275) (lf 9297942731852075089960) (lf 14698373275) (lf 14698373275)) (node (lf 65426781003847) (lf 1044943972181205062) (lf 65426781003847) (lf 65426781003847)) (lf 974959) (lf 107214061436974)) (node (node (lf 1035927981531652230) (lf 94565516967980) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 106390194929471084095537184) (lf 11140562982) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3309863) (lf 1134999473395925008))) (node (node (node (lf 9597689991) (lf 864791194214334518) (lf 9597689991) (lf 9597689991)) (node (lf 68723839311901) (lf 981902380738756694) (lf 68723839311901) (lf 68723839311901)) (node (lf 13429788193594314407980) (lf 127557845188696) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3244397)) (node (node (lf 1237139) (lf 783712104586002460) (lf 1237139) (lf 1237139)) (node (lf 1663173) (lf 14497079384) (lf 1663173) (lf 1663173)) (node (lf 66528440295481) (lf 7969903275824812474438) (lf 66528440295481) (lf 66528440295481)) (lf 10201464899)) (node (node (lf 221199) (lf 9150449844055423057960) (lf 221199) (lf 221199)) (node (lf 66526963769431) (lf 1062968266563772504) (lf 66526963769431) (lf 66526963769431)) (lf 2105473) (lf 13087146062)) (node (node (lf 102816082665643) (lf 1116988373153202222) (lf 102816082665643) (lf 102816082665643)) (node (lf 1990887) (lf 945849385739501610) (lf 1990887) (lf 1990887)) (lf 3359031) (lf 864793387331960848))) (node (node (node (lf 11342651529) (lf 105563317731392) (lf 11342651529) (lf 11342651529)) (node (lf 140750441922720) (lf 9298276025712291807322) (lf 140750441922720) (lf 140750441922720)) (node (lf 7449960495) (lf 990899676335603762) (lf 7449960495) (lf 7449960495)) (lf 3424633)) (node (node (lf 5838659603) (lf 9150449837458353291292) (lf 5838659603) (lf 5838659603)) (node (lf 12322920488879339946054) (lf 129757338239026) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 8389615675) (lf 878296496611885096)) (node (node (lf 8191210140627507527822) (lf 1116985074618466344) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 104576584825608357357895706) (lf 111059801817096) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3187075) (lf 136352529055856)) (node (node (lf 59927477723149) (lf 954868686333149238) (lf 59927477723149) (lf 59927477723149)) (node (lf 1876165) (lf 990885384295252010) (lf 1876165) (lf 1876165)) (lf 3293509) (lf 756690509506084892))) (node (node (node (lf 24740957888523) (lf 1135024764043100246) (lf 24740957888523) (lf 24740957888523)) (node (lf 1630279) (lf 909804096918732812) (lf 1630279) (lf 1630279)) (node (lf 7986896979) (lf 127551134302264) (lf 7986896979) (lf 7986896979)) (lf 107214061027344)) (node (node (lf 14563877001) (lf 1116978477548830748) (lf 14563877001) (lf 14563877001)) (node (lf 120410953375891) (lf 1004413780731969604) (lf 120410953375891) (lf 120410953375891)) (lf 70926889492573) (lf 878301994438541356)) (node (node (lf 1876137) (lf 9297996777246626889772) (lf 1876137) (lf 1876137)) (node (lf 16980353243) (lf 107761535320076) (lf 16980353243) (lf 16980353243)) (lf 3326221) (lf 136349643374608)) (node (node (lf 1071961176664227982) (lf 1117009268303659066) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 66528037642343) (lf 14496235576) (lf 66528037642343) (lf 66528037642343)) (lf 3539279) (lf 837761899868667944)))) (node (node (node (node (lf 1597575) (lf 1116987275789402156) (lf 1597575) (lf 1597575)) (node (lf 104466155389082) (lf 1135012667535917120) (lf 104466155389082) (lf 104466155389082)) (node (lf 16040960235) (lf 111063962566726) (lf 16040960235) (lf 16040960235)) (lf 3539297)) (node (node (lf 5301985295) (lf 756690506821730332) (lf 5301985295) (lf 5301985295)) (node (lf 1908873) (lf 1826872) (lf 1908873) (lf 1908873)) (node (lf 7986798647) (lf 1062977062656868412) (lf 7986798647) (lf 7986798647)) (lf 107213927677996)) (node (node (lf 51131384569869) (lf 819747497601056808) (lf 51131384569869) (lf 51131384569869)) (node (lf 103367511432038939215052822) (lf 972888576562495562) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2105591) (lf 107214598438966)) (node (node (lf 57727112241161) (lf 9298276000423524368428) (lf 57727112241161) (lf 57727112241161)) (node (lf 876645) (lf 127554489745446) (lf 876645) (lf 876645)) (lf 3326251) (lf 116559775629328))) (node (node (node (lf 11208351879) (lf 100065759592502) (lf 11208351879) (lf 11208351879)) (node (lf 516151) (lf 119860995424346) (lf 516151) (lf 516151)) (node (lf 139104127639725) (lf 129757136912476) (lf 139104127639725) (lf 139104127639725)) (lf 3285391)) (node (node (lf 14161240211) (lf 819740900531290140) (lf 14161240211) (lf 14161240211)) (node (lf 14832722117) (lf 14967079004) (lf 14832722117) (lf 14832722117)) (node (lf 66527500640313) (lf 8560262138778398425162) (lf 66527500640313) (lf 66527500640313)) (lf 756690501989851164)) (node (node (lf 86441664369572614215221262) (lf 1116985074618318888) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 16711885015) (lf 1062972122370768988) (lf 16711885015) (lf 16711885015)) (lf 8658067521) (lf 119860996104282)) (node (node (lf 129205167038635) (lf 116559910273070) (lf 129205167038635) (lf 129205167038635)) (node (lf 1990851) (lf 93466273480746) (lf 1990851) (lf 1990851)) (lf 3506491) (lf 981890277923356688))) (node (node (node (lf 5033271307) (lf 117657945423950) (lf 5033271307) (lf 5033271307)) (node (lf 614467) (lf 1135043453861691504) (lf 614467) (lf 614467)) (node (lf 16040911023) (lf 1062964968028782642) (lf 16040911023) (lf 16040911023)) (lf 3375485)) (node (node (lf 12282175639) (lf 1116978477548552220) (lf 12282175639) (lf 12282175639)) (node (lf 1728595) (lf 122610042732600) (lf 1728595) (lf 1728595)) (lf 16980599027) (lf 116559507161123)) (node (node (lf 6509830173) (lf 9298275998224501112872) (lf 6509830173) (lf 6509830173)) (node (lf 8191345281055680184474) (lf 129751499767816) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3285391) (lf 85772107743248)) (node (node (lf 15906218125) (lf 116560447275062) (lf 15906218125) (lf 15906218125)) (node (lf 7449927751) (lf 13153894450) (lf 7449927751) (lf 7449927751)) (lf 3227975) (lf 837755302798901276))) (node (node (node (lf 9887580933094851559428) (lf 1135026963066355802) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12027736546106338197510) (lf 12819152934) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7718199347) (lf 945863679390810172) (lf 7718199347) (lf 7718199347)) (lf 105557613084688)) (node (node (lf 6107144219) (lf 7084324435803647606824) (lf 6107144219) (lf 6107144219)) (node (lf 8929206032956583854226) (lf 990899676537126980) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 68726792364093) (lf 107213927071788)) (node (node (lf 30239724216359) (lf 864785693971841068) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832803997) (lf 120955675049996) (lf 14832803997) (lf 14832803997)) (lf 3522833) (lf 837755296490422288)) (node (node (lf 31339772796967) (lf 1135009369001033786) (lf 31339772796967) (lf 31339772796967)) (node (lf 66528037642281) (lf 950328) (lf 66528037642281) (lf 66528037642281)) (lf 3424599) (lf 963862689435271208)))) (node (node (node (node (lf 872488965) (lf 95667712802862) (lf 872488965) (lf 872488965)) (node (lf 35738222026797) (lf 14227865678) (lf 35738222026797) (lf 35738222026797)) (node (lf 16846250155) (lf 13288505414) (lf 16846250155) (lf 16846250155)) (lf 3309923)) (node (node (lf 18143082815497) (lf 774704903049543708) (lf 18143082815497) (lf 18143082815497)) (node (lf 50033081278475) (lf 13154902084) (lf 50033081278475) (lf 50033081278475)) (node (lf 16712130743) (lf 7969903274725300846660) (lf 16712130743) (lf 16712130743)) (lf 105563317338147)) (node (node (lf 85837127663781805736280076) (lf 837761897184313384) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118211661586583) (lf 1062972121162809418) (lf 118211661586583) (lf 118211661586583)) (lf 2056439) (lf 107214866874426)) (node (node (lf 15637749897) (lf 9297996778346138517550) (lf 15637749897) (lf 15637749897)) (node (lf 876579) (lf 8560262118987189125158) (lf 876579) (lf 876579)) (lf 3506479) (lf 1116987273641295888))) (node (node (node (lf 7305658333200028598407) (lf 102264782716986) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1564855) (lf 136353669906528) (lf 1564855) (lf 1564855)) (node (lf 15906676909) (lf 15838642284) (lf 15906676909) (lf 15906676909)) (lf 3482023)) (node (node (lf 1745043) (lf 837755300114546716) (lf 1745043) (lf 1745043)) (node (lf 1613965) (lf 15839518828) (lf 1613965) (lf 1613965)) (node (lf 1153058410315186392) (lf 8560262143176444936274) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 116561320050716)) (node (node (lf 1564833) (lf 1117009267095699496) (lf 1564833) (lf 1564833)) (node (lf 14564368537) (lf 129757338304620) (lf 14564368537) (lf 14564368537)) (lf 8657969249) (lf 138552693776508)) (node (node (lf 1053944579064430763) (lf 963865985285799982) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 7047258181) (lf 7969876238833885413418) (lf 7047258181) (lf 7047258181)) (lf 3473729) (lf 14227718160))) (node (node (node (lf 11476770955) (lf 138548666662990) (lf 11476770955) (lf 11476770955)) (node (lf 1663171) (lf 1004413776705437704) (lf 1663171) (lf 1663171)) (node (lf 13577380161132323242088) (lf 118753161871416) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3383707)) (node (node (lf 12282159239) (lf 116558702444572) (lf 12282159239) (lf 12282159239)) (node (lf 12470512451469747699730) (lf 122609103093820) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 16846315739) (lf 92365419733032)) (node (node (lf 10805813401) (lf 6863008545114027376684) (lf 10805813401) (lf 10805813401)) (node (lf 1810525) (lf 1062924286098341896) (lf 1810525) (lf 1810525)) (lf 3178761) (lf 100065759117328)) (node (node (lf 11142328850567594852390) (lf 1116992771199860790) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15638257863) (lf 15570108466) (lf 15638257863) (lf 15638257863)) (lf 3195211) (lf 981870490875019292))) (node (node (node (lf 9887652997286160605188) (lf 136349643374704) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1035945575395639430) (lf 122606687518758) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727597867123) (lf 107759924707388) (lf 68727597867123) (lf 68727597867123)) (lf 117660831105040)) (node (node (lf 10537361555) (lf 774711501327269928) (lf 10537361555) (lf 10537361555)) (node (lf 14295916741) (lf 1062957271447494724) (lf 14295916741) (lf 14295916741)) (lf 140754468946156) (lf 107213927219244)) (node (node (lf 96218610196615) (lf 94564443078700) (lf 96218610196615) (lf 96218610196615)) (node (lf 1826911) (lf 76969572450316) (lf 1826911) (lf 1826911)) (lf 3490077) (lf 1116978477548142608)) (node (node (lf 135252682399894) (lf 105560633098304) (lf 135252682399894) (lf 135252682399894)) (node (lf 13282196226605860028456) (lf 14496235580) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3359067) (lf 1116985076766146600))))) (node (node (node (node (node (lf 155653) (lf 864785696656195628) (lf 155653) (lf 155653)) (node (lf 66524279136297) (lf 116561118363712) (lf 66524279136297) (lf 66524279136297)) (node (lf 1117020816129425576) (lf 108864805060676) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3318163)) (node (node (lf 1140973575) (lf 6862945485923151052828) (lf 1140973575) (lf 1140973575)) (node (lf 1777861) (lf 1004421475568648234) (lf 1777861) (lf 1777861)) (node (lf 1675407239156768868) (lf 972892974139195452) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 138551552344080)) (node (node (lf 14698111123) (lf 954858789788827688) (lf 14698111123) (lf 14698111123)) (node (lf 1761367) (lf 1004421477447696454) (lf 1761367) (lf 1761367)) (lf 1056879) (lf 1135014320024813612)) (node (node (lf 1035927981531660455) (lf 1117009267364134956) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1827035) (lf 7969885229540465754124) (lf 1827035) (lf 1827035)) (lf 3162407) (lf 116559507161104))) (node (node (node (lf 2617319431) (lf 1116988375301029934) (lf 2617319431) (lf 2617319431)) (node (lf 68723570860061) (lf 119853210615886) (lf 68723570860061) (lf 68723570860061)) (node (lf 68727060930661) (lf 127557442535506) (lf 68727060930661) (lf 68727060930661)) (lf 3506539)) (node (node (lf 3422773267) (lf 783712102304301084) (lf 3422773267) (lf 3422773267)) (node (lf 15772377291) (lf 14966931530) (lf 15772377291) (lf 15772377291)) (node (lf 16577650871) (lf 8707908145663846449220) (lf 16577650871) (lf 16577650871)) (lf 119859854901338)) (node (node (lf 14832345229) (lf 7896071247040891846696) (lf 14832345229) (lf 14832345229)) (node (lf 9076798002144061472918) (lf 122609640308818) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2023647) (lf 14228676686)) (node (node (lf 32438747488267) (lf 116559910125614) (lf 32438747488267) (lf 32438747488267)) (node (lf 1990885) (lf 120957688315946) (lf 1990885) (lf 1990885)) (lf 3277107) (lf 95665028186128))) (node (node (node (lf 9740061023700435124228) (lf 116561118691392) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12953567392) (lf 9150566962934502342742) (lf 12953567392) (lf 12953567392)) (node (lf 7584211023) (lf 115454224334898) (lf 7584211023) (lf 7584211023)) (lf 3277173)) (node (node (lf 116558702772370) (lf 8043645193033766928412) (lf 116558702772370) (lf 116558702772370)) (node (lf 1062970471896088716) (lf 122608700391474) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 140754200363224) (lf 8707908158857985982556) (lf 140754200363224) (lf 140754200363224)) (lf 1135014318951071772)) (node (node (lf 1237135) (lf 9150566937645734903848) (lf 1237135) (lf 1237135)) (node (lf 67626072694859) (lf 9127264264) (lf 67626072694859) (lf 67626072694859)) (lf 17249018049) (lf 13087146080)) (node (node (lf 33538124898317) (lf 1116988373153480750) (lf 33538124898317) (lf 33538124898317)) (node (lf 15638241477) (lf 7969885246033140170794) (lf 15638241477) (lf 15638241477)) (lf 3195205) (lf 138552693194768))) (node (node (node (lf 13624500363) (lf 136353670168696) (lf 13624500363) (lf 13624500363)) (node (lf 1459221259480481796) (lf 9396019212) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1990771) (lf 990900775847247928) (lf 1990771) (lf 1990771)) (lf 13087473680)) (node (node (lf 14563877015) (lf 85769423945756) (lf 14563877015) (lf 14563877015)) (node (lf 133605361361107) (lf 891820484734795844) (lf 133605361361107) (lf 133605361361107)) (lf 2072701) (lf 1134999473395925027)) (node (node (lf 352291) (lf 7896044227642150830124) (lf 352291) (lf 352291)) (node (lf 1567320846489067610) (lf 9395650572) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3178765) (lf 119856968712208)) (node (node (lf 855780147877691534) (lf 9298023806540972556346) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15503777959) (lf 13288128568) (lf 15503777959) (lf 15503777959)) (lf 3359055) (lf 774711505085366312)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981879286968041516) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 67623924883483) (lf 9298140903429819285568) (lf 67623924883483) (lf 67623924883483)) (node (lf 7315742763) (lf 127556503011396) (lf 7315742763) (lf 7315742763)) (lf 3473761)) (node (node (lf 5301723147) (lf 7895963154052764991516) (lf 5301723147) (lf 5301723147)) (node (lf 15637979273) (lf 1564722) (lf 15637979273) (lf 15637979273)) (node (lf 8121147447) (lf 118755041148988) (lf 8121147447) (lf 8121147447)) (lf 107213659242536)) (node (node (lf 8043618171440365453450) (lf 6863008542915004121128) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 47834326425623) (lf 1062958370959122502) (lf 47834326425623) (lf 47834326425623)) (lf 909407) (lf 107214598160438)) (node (node (lf 1384489) (lf 1116987273641721900) (lf 1384489) (lf 1384489)) (node (lf 12987084341976450695200) (lf 108862791794726) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3162411) (lf 837764092583575568))) (node (node (node (lf 10134560903) (lf 100065759313974) (lf 10134560903) (lf 10134560903)) (node (lf 68723570745373) (lf 117661972168790) (lf 68723570745373) (lf 68723570745373)) (node (lf 13429788191944845590572) (lf 129756868477016) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3260781)) (node (node (lf 1269907) (lf 9150368772665060474908) (lf 1269907) (lf 1269907)) (node (lf 1810635) (lf 14496292952) (lf 1810635) (lf 1810635)) (node (lf 66528306077785) (lf 8117540278809540624454) (lf 66528306077785) (lf 66528306077785)) (lf 13087473776)) (node (node (lf 188431) (lf 9298023796645367906344) (lf 188431) (lf 188431)) (node (lf 1549304248956297302) (lf 1062972122102333528) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 8658067577) (lf 136352529055822)) (node (node (lf 96218878664843) (lf 1135002771931119662) (lf 96218878664843) (lf 96218878664843)) (node (lf 1892547) (lf 909820588183748650) (lf 1892547) (lf 1892547)) (lf 3424567) (lf 1135009369000722448))) (node (node (node (lf 92369178402950) (lf 1116998270905679936) (lf 92369178402950) (lf 92369178402950)) (node (lf 1597507) (lf 136347495825504) (lf 1597507) (lf 1597507)) (node (lf 7449927727) (lf 1044942872669356082) (lf 7449927727) (lf 7449927727)) (lf 3449251)) (node (node (lf 5838921751) (lf 9298023790048298139676) (lf 5838921751) (lf 5838921751)) (node (lf 12322848423038629232654) (lf 14966226994) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 8255332411) (lf 864783491727163427)) (node (node (lf 1318945) (lf 1134999473396383784) (lf 1318945) (lf 1318945)) (node (lf 121510733439131) (lf 118756383326216) (lf 121510733439131) (lf 121510733439131)) (lf 3195139) (lf 138551552344176)) (node (node (lf 1351139265865949226) (lf 864791190456238134) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1892455) (lf 1044928579823796266) (lf 1892455) (lf 1892455)) (lf 3342661) (lf 774704908015599644))) (node (node (node (lf 15944059559941) (lf 119856968761434) (lf 15944059559941) (lf 15944059559941)) (node (lf 47834057990151) (lf 990868890211549196) (lf 47834057990151) (lf 47834057990151)) (node (lf 7986896947) (lf 129750157590584) (lf 7986896947) (lf 7986896947)) (lf 107214597963792)) (node (node (lf 972865490711134344) (lf 1134992876326748188) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8929206034056162730178) (lf 1004418178778546244) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 68727329366109) (lf 837764092583575587)) (node (node (lf 1876141) (lf 864785691690139692) (lf 1876141) (lf 1876141)) (node (lf 14832853149) (lf 108861046964236) (lf 14832853149) (lf 14832853149)) (lf 3375377) (lf 138548666662928)) (node (node (lf 63225878437907) (lf 1135023666813173818) (lf 63225878437907) (lf 63225878437907)) (node (lf 62129454243881) (lf 14764703800) (lf 62129454243881) (lf 62129454243881)) (lf 3162451) (lf 864783497632940072)))) (node (node (node (node (lf 1204363) (lf 1135001674298916908) (lf 1204363) (lf 1204363)) (node (lf 137451705688234) (lf 1135012667536048192) (lf 137451705688234) (lf 137451705688234)) (node (lf 16846266603) (lf 118760544075846) (lf 16846266603) (lf 16846266603)) (lf 3162467)) (node (node (lf 11745222795) (lf 9150341751067296202780) (lf 11745222795) (lf 11745222795)) (node (lf 1044953874094915720) (lf 1564732) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16712130803) (lf 127551134302268) (lf 16712130803) (lf 16712130803)) (lf 107214061895726)) (node (node (lf 10478020867438799962124) (lf 9150404808059149271080) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 135804250415315) (lf 1004421477716131914) (lf 135804250415315) (lf 135804250415315)) (lf 2105583) (lf 107214866595898)) (node (node (lf 57728185999369) (lf 954863188238057518) (lf 57728185999369) (lf 57728185999369)) (node (lf 876647) (lf 11141021734) (lf 876647) (lf 876647)) (lf 3391789) (lf 963864884028997648))) (node (node (node (lf 11208417415) (lf 1116992773347541046) (lf 11208417415) (lf 11208417415)) (node (lf 516143) (lf 1117012568583372890) (lf 516143) (lf 516143)) (node (lf 15906726061) (lf 14764900444) (lf 15906726061) (lf 15906726061)) (lf 3375473)) (node (node (lf 10537345171) (lf 7084387479601361141788) (lf 10537345171) (lf 10537345171)) (node (lf 14832722061) (lf 15570821224) (lf 14832722061) (lf 14832722061)) (node (lf 113643749955258445950943320) (lf 990902976481296458) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 756690503801831452)) (node (node (lf 1319067) (lf 1134999473396236328) (lf 1319067) (lf 1319067)) (node (lf 14564384921) (lf 122610311397468) (lf 14564384921) (lf 14564384921)) (lf 8658034801) (lf 14228676704)) (node (node (lf 129205167055019) (lf 116559910404142) (lf 129205167055019) (lf 129205167055019)) (node (lf 1089999768121016514) (lf 7305793452179133595690) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3350935) (lf 105559559241744))) (node (node (node (lf 5033517067) (lf 10201333838) (lf 5033517067) (lf 5033517067)) (node (lf 680003) (lf 122609103093823) (lf 680003) (lf 680003)) (node (lf 131407344877742) (lf 1044956066809086002) (lf 131407344877742) (lf 131407344877742)) (lf 3391869)) (node (node (lf 14429659287) (lf 963886878959517724) (lf 14429659287) (lf 14429659287)) (node (lf 50033618214931) (lf 129749620613176) (lf 50033618214931) (lf 50033618214931)) (lf 16980599019) (lf 116559507382312)) (node (node (lf 4362346513) (lf 7084333445201925619756) (lf 4362346513) (lf 4362346513)) (node (lf 9224371956933029675162) (lf 9127755784) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293443) (lf 92369177608208)) (node (node (lf 129753983303820) (lf 1117009268035223606) (lf 129753983303820) (lf 129753983303820)) (node (lf 6912794663) (lf 14093533234) (lf 6912794663) (lf 6912794663)) (lf 3260743) (lf 864776900563173404))) (node (node (node (lf 9887652990688889487364) (lf 10201464928) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12027736550504384708614) (lf 1004410480183771174) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577880275) (lf 990899676335603772) (lf 16577880275) (lf 16577880275)) (lf 107215269134352)) (node (node (lf 3959644179) (lf 774711500119310376) (lf 3959644179) (lf 3959644179)) (node (lf 8929206034056095482002) (lf 1004423676336767044) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 114852675792889672658288700) (lf 116561320181804)) (node (node (lf 88859811120685952419553314) (lf 9150449846254446313516) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 139103053717661) (lf 127552744914956) (lf 139103053717661) (lf 139103053717661)) (lf 3375389) (lf 864776894657298448)) (node (node (lf 93696104730989123407757334) (lf 1135009369001164858) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 13282160193960349040680) (lf 13153894460) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3178841) (lf 981877087944785960)))) (node (node (node (node (lf 4630585349) (lf 116559910731822) (lf 4630585349) (lf 4630585349)) (node (lf 35738222026781) (lf 14227996750) (lf 35738222026781) (lf 35738222026781)) (node (lf 15772246187) (lf 118760812511306) (lf 15772246187) (lf 15772246187)) (lf 3342691)) (node (node (lf 1224996691971784716) (lf 954857689471877148) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12175328519692063694914) (lf 13154115652) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577880279) (lf 8560262135479863541828) (lf 16577880279) (lf 16577880279)) (lf 107215269855296)) (node (node (lf 10537361549) (lf 9150422822457658785832) (lf 10537361549) (lf 10537361549)) (node (lf 135804116066455) (lf 122609103437898) (lf 135804116066455) (lf 135804116066455)) (lf 2056431) (lf 107215269249088)) (node (node (lf 127554691580040) (lf 864786791201767470) (lf 127554691580040) (lf 127554691580040)) (node (lf 942115) (lf 8707908129171172032550) (lf 942115) (lf 942115)) (lf 3522863) (lf 1135001672419213328))) (node (node (node (lf 1122313) (lf 102264782848058) (lf 1122313) (lf 1122313)) (node (lf 1564847) (lf 138552693194848) (lf 1564847) (lf 1564847)) (node (lf 16980484269) (lf 4026990642) (lf 16980484269) (lf 16980484269)) (lf 3506545)) (node (node (lf 1286297) (lf 9150422815860589019164) (lf 1286297) (lf 1286297)) (node (lf 1941725) (lf 1564788) (lf 1941725) (lf 1941725)) (node (lf 140754200477928) (lf 1044950570056351826) (lf 140754200477928) (lf 140754200477928)) (lf 963877533110681628)) (node (node (lf 1826977) (lf 1135023665605214248) (lf 1826977) (lf 1826977)) (node (lf 16711884953) (lf 76974940848136) (lf 16711884953) (lf 16711884953)) (lf 8657969217) (lf 117660831187030)) (node (node (lf 1053937981860438154) (lf 981880383795314734) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7852630117) (lf 8117450191423830261802) (lf 7852630117) (lf 7852630117)) (lf 3506497) (lf 6443089936))) (node (node (node (lf 13624254603) (lf 117661972496470) (lf 13624254603) (lf 13624254603)) (node (lf 1728707) (lf 1044909887320743944) (lf 1728707) (lf 1728707)) (node (lf 1657386792662171752) (lf 120952453562424) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3473791)) (node (node (lf 14429642887) (lf 1117009266290393116) (lf 14429642887) (lf 14429642887)) (node (lf 12470512453668770955282) (lf 122609640030268) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 16846315707) (lf 107213658783784)) (node (node (lf 12953329821) (lf 7084369473998944649260) (lf 12953329821) (lf 12953329821)) (node (lf 68725987057755) (lf 1044909887320457224) (lf 68725987057755) (lf 68725987057755)) (lf 3211529) (lf 102264782405648)) (node (node (lf 11142328850567594852366) (lf 864793388271534138) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15638257831) (lf 15838576690) (lf 15638257831) (lf 15638257831)) (lf 3244363) (lf 85772108300316))) (node (node (node (lf 10537246859) (lf 138548666663024) (lf 10537246859) (lf 10537246859)) (node (lf 1630405) (lf 12819185706) (lf 1630405) (lf 1630405)) (node (lf 13724936103172250681444) (lf 972886377069330492) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 119859854393360)) (node (node (lf 10537361547) (lf 9150359772062875484200) (lf 10537361547) (lf 10537361547)) (node (lf 14832836821) (lf 1062972120760156228) (lf 14832836821) (lf 14832836821)) (lf 140754468946140) (lf 107213927350316)) (node (node (lf 127005338443943) (lf 963886880033259564) (lf 127005338443943) (lf 127005338443943)) (node (lf 794719) (lf 882782497342423052) (lf 794719) (lf 794719)) (lf 3522845) (lf 1134992876326060048)) (node (node (lf 1107989974220062870) (lf 1135012667535769664) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16712016103) (lf 14764703804) (lf 16712016103) (lf 16712016103)) (lf 3391835) (lf 1134999475275661352))))) (node (node (node (node (node (lf 90119) (lf 94568201175084) (lf 90119) (lf 90119)) (node (lf 66524816023593) (lf 1117009268706312256) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925227) (lf 111063828348996) (lf 1925227) (lf 1925227)) (lf 3375457)) (node (node (lf 3154255887) (lf 7084306414808068325404) (lf 3154255887) (lf 3154255887)) (node (lf 1908933) (lf 1004423674591936554) (lf 1908933) (lf 1908933)) (node (lf 2023543) (lf 1044950569250865212) (lf 2023543) (lf 2023543)) (lf 107212853936156)) (node (node (lf 12550627467) (lf 783718700582027304) (lf 12550627467) (lf 12550627467)) (node (lf 48934106587207) (lf 990900776048754758) (lf 48934106587207) (lf 48934106587207)) (lf 1056863) (lf 107214061289518)) (node (node (lf 1035923583082487942) (lf 1135023665873649708) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1827031) (lf 945832895347048460) (lf 1827031) (lf 1827031)) (lf 3211559) (lf 92365419511824))) (node (node (node (lf 4764803079) (lf 1135002773810544686) (lf 4764803079) (lf 4764803079)) (node (lf 35738221912093) (lf 7516979278) (lf 35738221912093) (lf 35738221912093)) (node (lf 68727060930605) (lf 14093811794) (lf 68727060930605) (lf 68727060930605)) (lf 3178861)) (node (node (lf 5570256915) (lf 954858788983521308) (lf 5570256915) (lf 5570256915)) (node (lf 14698504331) (lf 14966997074) (lf 14698504331) (lf 14698504331)) (node (lf 2039929) (lf 1044942873474957380) (lf 2039929) (lf 2039929)) (lf 13087473760)) (node (node (lf 990879889489084556) (lf 8043645199630836695080) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 9076798001593970114710) (lf 990910671653404760) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023615) (lf 119859854393422)) (node (node (lf 90068884478223274941366282) (lf 981880382318821422) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1876163) (lf 129753781469226) (lf 1876163) (lf 1876163)) (lf 3309875) (lf 1116988373152940048))) (node (node (node (lf 1188972292462395396) (lf 981890282084319296) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 17181450430) (lf 1117012562409160794) (lf 17181450430) (lf 17181450430)) (node (lf 7584210991) (lf 120952453562418) (lf 7584210991) (lf 7584210991)) (lf 3309941)) (node (node (lf 1237015) (lf 864776896805077020) (lf 1237015) (lf 1237015)) (node (lf 61028197556295) (lf 122608834625586) (lf 61028197556295) (lf 61028197556295)) (node (lf 2056315) (lf 1044956067614490716) (lf 2056315) (lf 2056315)) (lf 774711497837576227)) (node (node (lf 1564823) (lf 9298140890235679752232) (lf 1564823) (lf 1564823)) (node (lf 50033349713947) (lf 9127297032) (lf 50033349713947) (lf 50033349713947)) (lf 141304157634752) (lf 136352529055840)) (node (node (lf 59927477723179) (lf 1135002771931398190) (lf 59927477723179) (lf 59927477723179)) (node (lf 1908965) (lf 909820591002435626) (lf 1908965) (lf 1908965)) (lf 3227973) (lf 7516979216))) (node (node (node (lf 7453250302387237781643) (lf 138552693424252) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1459221259480481796) (lf 14966423564) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7852679251) (lf 990907372917112888) (lf 7852679251) (lf 7852679251)) (lf 107212852920336)) (node (node (lf 10805780617) (lf 1116978477548699676) (lf 10805780617) (lf 10805780617)) (node (lf 133604958691475) (lf 1004411581708681284) (lf 133604958691475) (lf 133604958691475)) (lf 68727732019293) (lf 1134999473396146216)) (node (node (lf 417827) (lf 837764096207568940) (lf 417827) (lf 417827)) (node (lf 14832853205) (lf 9395699724) (lf 14832853205) (lf 14832853205)) (lf 3195149) (lf 10201333776)) (node (node (lf 1071961176664260774) (lf 116560715579450) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076870068535266164902) (lf 13556596792) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457359) (lf 783718704340123688)))) (node (node (node (node (lf 1138823) (lf 94568201322540) (lf 1138823) (lf 1138823)) (node (lf 94905178124558541550665754) (lf 105560633245760) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7181262891) (lf 129755526299716) (lf 7181262891) (lf 7181262891)) (lf 3490145)) (node (node (lf 3154239495) (lf 8043537106642709839900) (lf 3154239495) (lf 3154239495)) (node (lf 1908953) (lf 516152) (lf 1908953) (lf 1908953)) (node (lf 7986896983) (lf 1044956066809086012) (lf 7986896983) (lf 7986896983)) (lf 94568200896547)) (node (node (lf 1286173) (lf 7084369471799921393704) (lf 1286173) (lf 1286173)) (node (lf 103367511432038939215151174) (lf 122608835002438) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 115457138689183988937637950) (lf 116561320263734)) (node (node (lf 31338833174537) (lf 1135001672419639340) (lf 31338833174537) (lf 31338833174537)) (node (lf 12987084341976450662432) (lf 118758396592166) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3244331) (lf 864785690750451728))) (node (node (node (lf 11208302727) (lf 116560447602742) (lf 11208302727) (lf 11208302727)) (node (lf 532543) (lf 1117010369560117334) (lf 532543) (lf 532543)) (node (lf 13429788193594314358828) (lf 14496464984) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3309933)) (node (node (lf 1728659) (lf 9297942725255005323292) (lf 1728659) (lf 1728659)) (node (lf 1941707) (lf 14967046232) (lf 1941707) (lf 1941707)) (node (lf 66528306077753) (lf 8560262136579375169606) (lf 66528306077753) (lf 66528306077753)) (lf 136352529318008)) (node (node (lf 516111) (lf 116559507472424) (lf 516111) (lf 516111)) (node (lf 14564384981) (lf 122610042962008) (lf 14564384981) (lf 14564384981)) (lf 8658067569) (lf 138551552344142)) (node (node (lf 129204361732267) (lf 963886880167477294) (lf 129204361732267) (lf 129204361732267)) (node (lf 1990891) (lf 972870983906459690) (lf 1990891) (lf 1990891)) (lf 3359035) (lf 105558351282192))) (node (node (node (lf 1138699) (lf 1135012669415194688) (lf 1138699) (lf 1138699)) (node (lf 565315) (lf 138546787516512) (lf 565315) (lf 565315)) (node (lf 7449731119) (lf 945866977925742642) (lf 7449731119) (lf 7449731119)) (lf 3187075)) (node (node (lf 10268893331) (lf 116558702166044) (lf 10268893331) (lf 10268893331)) (node (lf 12322920488879339945998) (lf 122608700391480) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8255266907) (lf 864783491928686632)) (node (node (lf 2214830097) (lf 1116985074618597416) (lf 2214830097) (lf 2214830097)) (node (lf 120410684874907) (lf 120955406614536) (lf 120410684874907) (lf 120410684874907)) (lf 3219847) (lf 1135043453861691459)) (node (node (lf 11611234445) (lf 100062001217590) (lf 11611234445) (lf 11611234445)) (node (lf 7047274567) (lf 458802) (lf 7047274567) (lf 7047274567)) (lf 3162439) (lf 783712107270357020))) (node (node (node (lf 24740957921293) (lf 119856968892506) (lf 24740957921293) (lf 24740957921293)) (node (lf 12027736550504854511682) (lf 1062926485121916940) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8255332435) (lf 891820483057057852) (lf 8255332435) (lf 8255332435)) (lf 107214866432016)) (node (node (lf 1269787) (lf 9298275991627431346204) (lf 1269787) (lf 1269787)) (node (lf 8043744303020015894674) (lf 972885277557686335) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 68727329366077) (lf 837764093187670060)) (node (node (lf 15302230184) (lf 954868685662060588) (lf 15302230184) (lf 15302230184)) (node (lf 139103053766813) (lf 115458116829196) (lf 139103053766813) (lf 139103053766813)) (lf 3457297) (lf 756690501989793808)) (node (node (lf 11289920813158002606098) (lf 9298122885732774887482) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 66528037642341) (lf 15570108472) (lf 66528037642341) (lf 66528037642341)) (lf 3277139) (lf 92369177919528)))) (node (node (node (node (lf 1597579) (lf 819750799894036526) (lf 1597579) (lf 1597579)) (node (lf 137451705688218) (lf 9298276011418640646208) (lf 137451705688218) (lf 137451705688218)) (node (lf 15906726091) (lf 120959567364166) (lf 15906726091) (lf 15906726091)) (lf 3228003)) (node (node (lf 11745222791) (lf 9297915703657241051164) (lf 11745222791) (lf 11745222791)) (node (lf 1663051) (lf 1826876) (lf 1663051) (lf 1663051)) (node (lf 16712130791) (lf 7453376426261984362564) (lf 16712130791) (lf 16712130791)) (lf 107214598766646)) (node (node (lf 10478164982626875817996) (lf 9297978760649094119464) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 135804250415303) (lf 990902975072010314) (lf 135804250415303) (lf 135804250415303)) (lf 2105567) (lf 116561320296506)) (node (node (lf 11342766217) (lf 837765193437495342) (lf 11342766217) (lf 11342766217)) (node (lf 942183) (lf 972868784883204134) (lf 942183) (lf 942183)) (lf 3359023) (lf 981879282806915088))) (node (node (node (lf 13355901063) (lf 1135007171857055798) (lf 13355901063) (lf 13355901063)) (node (lf 1581247) (lf 1135026967092887642) (lf 1581247) (lf 1581247)) (node (lf 16980484325) (lf 129757942218856) (lf 16980484325) (lf 16980484325)) (lf 3441009)) (node (node (lf 1253523) (lf 837755297832845340) (lf 1253523) (lf 1253523)) (node (lf 1810629) (lf 15571083368) (lf 1810629) (lf 1810629)) (node (lf 113643749955258445950812216) (lf 1044946172009840714) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 878304192388087836)) (node (node (lf 1319063) (lf 116559507619880) (lf 1319063) (lf 1319063)) (node (lf 136903762043033) (lf 1062977062656868447) (lf 136903762043033) (lf 136903762043033)) (lf 8658034785) (lf 14228676720)) (node (node (lf 129205167022219) (lf 1117009267498352686) (lf 129205167022219) (lf 129205167022219)) (node (lf 7315726437) (lf 7453367404769078444074) (lf 7315726437) (lf 7315726437)) (lf 3375425) (lf 105560632983568))) (node (node (node (lf 9597722763) (lf 10201464910) (lf 9597722763) (lf 9597722763)) (node (lf 1614019) (lf 12818907144) (lf 1614019) (lf 1614019)) (node (lf 62129856946281) (lf 1062977062656868402) (lf 62129856946281) (lf 62129856946281)) (lf 3416479)) (node (node (lf 12282159251) (lf 981901277469032476) (lf 12282159251) (lf 12282159251)) (node (lf 63227757748243) (lf 129757338239032) (lf 63227757748243) (lf 63227757748243)) (lf 16980599003) (lf 116561320149032)) (node (node (lf 6509830161) (lf 954858790057263148) (lf 6509830161) (lf 6509830161)) (node (lf 9224371956933029609626) (lf 1044909887320375304) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3318163) (lf 94568200896528)) (node (node (lf 1433647) (lf 1135023666544738358) (lf 1433647) (lf 1433647)) (node (lf 16040927463) (lf 14496235570) (lf 16040927463) (lf 16040927463)) (lf 3293511) (lf 116558702772252))) (node (node (node (lf 9887652997286160605194) (lf 136349643374688) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 15503909063) (lf 1004413778718703654) (lf 15503909063) (lf 15503909063)) (node (lf 16846315731) (lf 1044942872669356092) (lf 16846315731) (lf 16846315731)) (lf 13086867472)) (node (node (lf 6107127827) (lf 954857690277183528) (lf 6107127827) (lf 6107127827)) (node (lf 14564368595) (lf 1044942878508122180) (lf 14564368595) (lf 14564368595)) (lf 114852675792889672121417788) (lf 963877534184423468)) (node (node (lf 88859811120682653817520134) (lf 9298023798844391161900) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16980353181) (lf 129751768203276) (lf 16980353181) (lf 16980353181)) (lf 3391773) (lf 116558701756432)) (node (node (lf 104465886920854) (lf 9298276008120105762874) (lf 104465886920854) (lf 104465886920854)) (node (lf 13282196222757368004648) (lf 13288128572) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3227993) (lf 92369178066984)))) (node (node (node (node (lf 4630618117) (lf 963865987970154542) (lf 4630618117) (lf 4630618117)) (node (lf 68723839311931) (lf 138552693194830) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224444023324234301610) (lf 127556905664586) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178857)) (node (node (lf 1224996691971784712) (lf 774704904257503260) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12175256455500754599946) (lf 14966882372) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577880247) (lf 8707836088069808390212) (lf 16577880247) (lf 16577880247)) (lf 13087473742)) (node (node (lf 14832345243) (lf 9297996775047603634216) (lf 14832345243) (lf 14832345243)) (node (lf 9076798002144061571270) (lf 1004421478253002834) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056415) (lf 116561320345664)) (node (node (lf 1400875) (lf 954868685796278318) (lf 1400875) (lf 1400875)) (node (lf 106994141370981130044981282) (lf 11408965674) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162419) (lf 864786790262095888))) (node (node (node (lf 22541129293831) (lf 1116994972370796602) (lf 22541129293831) (lf 22541129293831)) (node (lf 1581121) (lf 136353669906544) (lf 1581121) (lf 1581121)) (node (lf 1135037413930598572) (lf 107756703383602) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3539313)) (node (node (lf 14295474329) (lf 9297996768450533867548) (lf 14295474329) (lf 14295474329)) (node (lf 1810573) (lf 950367) (lf 1810573) (lf 1810573)) (node (lf 140754200477912) (lf 8707908156658962727000) (lf 140754200477912) (lf 140754200477912)) (lf 981891931620196380)) (node (node (lf 1269911) (lf 963862685677174824) (lf 1269911) (lf 1269911)) (node (lf 1117012018962530456) (lf 630578718380752904) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 8657838145) (lf 119859854442586)) (node (node (lf 1053944578930204810) (lf 95665028595758) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 7315693637) (lf 8560172049193664806954) (lf 7315693637) (lf 7315693637)) (lf 3522881) (lf 14227865616))) (node (node (node (lf 11476787339) (lf 119860995752026) (lf 11476787339) (lf 11476787339)) (node (lf 1613893) (lf 1062924286098661384) (lf 1613893) (lf 1613893)) (node (lf 1657395039200723052) (lf 127550328635448) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3506559)) (node (node (lf 14429905047) (lf 1135023664799907868) (lf 14429905047) (lf 14429905047)) (node (lf 120410953392339) (lf 122610311200828) (lf 120410953392339) (lf 120410953392339)) (lf 16846250203) (lf 107213658914856)) (node (node (lf 12953329817) (lf 954863188103839788) (lf 12953329817) (lf 12953329817)) (node (lf 53332555816989) (lf 8707908112678497615880) (lf 53332555816989) (lf 53332555816989)) (lf 3227913) (lf 105563317338128)) (node (node (lf 11142328850567594819598) (lf 954868686601584698) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040911015) (lf 950322) (lf 16040911015) (lf 16040911015)) (lf 3260747) (lf 85772108431388))) (node (node (node (lf 11610988683) (lf 1135043455740772472) (lf 11610988683) (lf 11610988683)) (node (lf 1777863) (lf 122606955462698) (lf 1777863) (lf 1777863)) (node (lf 13724936103172250681444) (lf 1044943972181000252) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 13087014928)) (node (node (lf 12550643867) (lf 9297933724652820332584) (lf 12550643867) (lf 12550643867)) (node (lf 14564368581) (lf 122608700784708) (lf 14564368581) (lf 14564368581)) (lf 1153060609606910172) (lf 1116999921515298860)) (node (node (lf 100617059360903) (lf 981901278542774316) (lf 100617059360903) (lf 100617059360903)) (node (lf 778331) (lf 1044912086343680012) (lf 778331) (lf 778331)) (lf 3359007) (lf 774711497837576208)) (node (node (lf 1107989974220062870) (lf 963886881375436864) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15638257833) (lf 15570108476) (lf 15638257833) (lf 15638257833)) (lf 3178845) (lf 783720903363379244))))) (node (node (node (node (node (lf 155655) (lf 116559776514092) (lf 155655) (lf 155655)) (node (lf 1531963) (lf 1135023667215827008) (lf 1531963) (lf 1531963)) (node (lf 8255283307) (lf 115461874925636) (lf 8255283307) (lf 8255283307)) (lf 3408225)) (node (node (lf 5301739535) (lf 756690504540028956) (lf 5301739535) (lf 5301739535)) (node (lf 1613961) (lf 1062972119015325738) (lf 1613961) (lf 1613961)) (node (lf 8121147507) (lf 115456506216508) (lf 8121147507) (lf 8121147507)) (lf 92369177608227)) (node (node (lf 14698111115) (lf 9150368779262130241576) (lf 14698111115) (lf 14698111115)) (node (lf 65426915254343) (lf 1004423676470984774) (lf 65426915254343) (lf 65426915254343)) (lf 1007727) (lf 116561320198190)) (node (node (lf 1035927981128999046) (lf 9298122878036193493036) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12987084341976450695256) (lf 11140530214) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3227943) (lf 1116985074618007568))) (node (node (node (lf 4765048839) (lf 837769596450062390) (lf 4765048839) (lf 4765048839)) (node (lf 68723839311917) (lf 136347495694414) (lf 68723839311917) (lf 68723839311917)) (node (lf 13429734148749317144620) (lf 120960775323736) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3195245)) (node (node (lf 5570453523) (lf 783712103512260636) (lf 5570453523) (lf 5570453523)) (node (lf 1053962173196812426) (lf 14496235583) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 66528440295513) (lf 1062957271984472132) (lf 66528440295513) (lf 66528440295513)) (lf 10201464867)) (node (node (lf 221207) (lf 864783493874843688) (lf 221207) (lf 221207)) (node (lf 1777753) (lf 1004423677678944344) (lf 1777753) (lf 1777753)) (lf 9445859000902036996286) (lf 13087014990)) (node (node (lf 90068884532266470469812234) (lf 95663954706478) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1925351) (lf 11409457194) (lf 1925351) (lf 1925351)) (lf 3326259) (lf 116560446799888))) (node (node (node (lf 10268778631) (lf 105563317600320) (lf 10268778631) (lf 10268778631)) (node (lf 140750441922720) (lf 1135026961187078234) (lf 140750441922720) (lf 140750441922720)) (node (lf 7449960527) (lf 127550328635442) (lf 7449960527) (lf 7449960527)) (lf 3252619)) (node (node (lf 3691175955) (lf 864776897878818844) (lf 3691175955) (lf 3691175955)) (node (lf 43435743043599) (lf 122609103093810) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389615707) (lf 1062977063193772136) (lf 8389615707) (lf 8389615707)) (lf 774711499381112872)) (node (node (lf 1826967) (lf 92366493712424) (lf 1826967) (lf 1826967)) (node (lf 104576584825608357357961242) (lf 107761266884616) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162371) (lf 138551552344160)) (node (node (lf 59926403964941) (lf 9298276001523035996206) (lf 59926403964941) (lf 59926403964941)) (node (lf 1941733) (lf 945849388021465130) (lf 1941733) (lf 1941733)) (lf 3260741) (lf 136347495694352))) (node (node (node (lf 1155085) (lf 117657945636950) (lf 1155085) (lf 1155085)) (node (lf 1745093) (lf 882782499154460684) (lf 1745093) (lf 1745093)) (node (lf 7852679219) (lf 1062977062656868408) (lf 7852679219) (lf 7852679219)) (lf 107213658325008)) (node (node (lf 14563942553) (lf 1134992876326617116) (lf 14563942553) (lf 14563942553)) (node (lf 133605361377491) (lf 909834883244310596) (lf 133605361377491) (lf 133605361377491)) (lf 68727732019261) (lf 1135014319756378152)) (node (node (lf 1417385) (lf 9150422824656682041388) (lf 1417385) (lf 1417385)) (node (lf 139103053766869) (lf 9395732492) (lf 139103053766869) (lf 139103053766869)) (lf 3244301) (lf 10201464848)) (node (node (lf 1071961176664260750) (lf 116560715710522) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1908841) (lf 14093533240) (lf 1908841) (lf 1908841)) (lf 3490127) (lf 819747501359153192)))) (node (node (node (node (lf 1204359) (lf 94568201453612) (lf 1204359) (lf 1204359)) (node (lf 94905178124558541550600218) (lf 1116998268757999680) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 109412288176133265261412394) (lf 13154287684) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3514795)) (node (node (lf 5301723143) (lf 756690505747988508) (lf 5301723143) (lf 5301723143)) (node (lf 1777801) (lf 1564728) (lf 1777801) (lf 1777801)) (node (lf 7986896951) (lf 120954064437308) (lf 7986896951) (lf 7986896951)) (lf 94568201084972)) (node (node (lf 51129505521677) (lf 954863187835404328) (lf 51129505521677) (lf 51129505521677)) (node (lf 103367511432038939215151126) (lf 1004418179181199434) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2105595) (lf 107214598307894)) (node (node (lf 57728185999399) (lf 1116987273641852972) (lf 57728185999399) (lf 57728185999399)) (node (lf 843877) (lf 120957419880486) (lf 843877) (lf 843877)) (lf 3309867) (lf 94563234840592))) (node (node (node (lf 13355786375) (lf 100065759461430) (lf 13355786375) (lf 13355786375)) (node (lf 516155) (lf 119860995293274) (lf 516155) (lf 516155)) (node (lf 16980484331) (lf 127558113624156) (lf 16980484331) (lf 16980484331)) (lf 3342701)) (node (node (lf 14161207443) (lf 954863187030097948) (lf 14161207443) (lf 14161207443)) (node (lf 1663117) (lf 14765514844) (lf 1663117) (lf 1663117)) (node (lf 66528305946681) (lf 8707836089169320017990) (lf 66528305946681) (lf 66528305946681)) (lf 138551552573564)) (node (node (lf 778255) (lf 92365419823144) (lf 778255) (lf 778255)) (node (lf 119311441764505) (lf 1044956066809110620) (lf 119311441764505) (lf 119311441764505)) (lf 8658067553) (lf 117661972848726)) (node (node (lf 102815948431499) (lf 981901278676992046) (lf 102815948431499) (lf 102815948431499)) (node (lf 1925315) (lf 1044928579018129450) (lf 1925315) (lf 1925315)) (lf 3473723) (lf 116561117970448))) (node (node (node (lf 2885787659) (lf 14228324430) (lf 2885787659) (lf 2885787659)) (node (lf 581699) (lf 1135043453861691488) (lf 581699) (lf 581699)) (node (lf 16040943791) (lf 1044950569250865202) (lf 16040943791) (lf 16040943791)) (lf 3219847)) (node (node (lf 10268893319) (lf 85768350056476) (lf 10268893319) (lf 10268893319)) (node (lf 12322920488879339913230) (lf 122609103093816) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 8255135803) (lf 107213658636328)) (node (node (lf 4362346525) (lf 1134999473396514856) (lf 4362346525) (lf 4362346525)) (node (lf 9224371956933029675210) (lf 127552476479496) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260675) (lf 1135043458626453624)) (node (node (lf 15906218155) (lf 116560447143990) (lf 15906218155) (lf 15906218155)) (node (lf 7047274535) (lf 491570) (lf 7047274535) (lf 7047274535)) (lf 3211591) (lf 819740904289386524))) (node (node (node (lf 24740957888517) (lf 1117012564556841050) (lf 24740957888517) (lf 24740957888517)) (node (lf 12027664488512300269574) (lf 122604942688268) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8255332403) (lf 909834881834975292) (lf 8255332403) (lf 8255332403)) (lf 105557411520528)) (node (node (lf 3959660571) (lf 6420241649148895789096) (lf 3959660571) (lf 3959660571)) (node (lf 8929188018558074372242) (lf 1004421477313478724) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 68727329235005) (lf 878304193461829676)) (node (node (lf 1368103) (lf 864785692898099244) (lf 1368103) (lf 1368103)) (node (lf 16980353237) (lf 118756651761676) (lf 16980353237) (lf 16980353237)) (lf 3490065) (lf 783712100156669968)) (node (node (lf 11289920815357025861650) (lf 9298140900131284402234) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 62129454227497) (lf 15838576696) (lf 62129454227497) (lf 62129454227497)) (lf 3293523) (lf 116559508078632)))) (node (node (node (node (lf 106662426919046) (lf 864786796167823406) (lf 106662426919046) (lf 106662426919046)) (node (lf 1126004372998013082) (lf 119860995244110) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15906726059) (lf 129755660517446) (lf 15906726059) (lf 15906726059)) (lf 3260771)) (node (node (lf 9346855575561) (lf 6420241642551826022428) (lf 9346855575561) (lf 9346855575561)) (node (lf 58829979639883) (lf 13153894463) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712130775) (lf 7969885260326791331908) (lf 16712130775) (lf 16712130775)) (lf 107214867202106)) (node (node (lf 10478164998020239958042) (lf 7084387486198430908456) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 135804116164807) (lf 1044946171204460618) (lf 135804116164807) (lf 135804116164807)) (lf 2105535) (lf 107214866743354)) (node (node (lf 15637749927) (lf 9150422825756193669166) (lf 15637749927) (lf 15637749927)) (node (lf 942187) (lf 990883183661121574) (lf 942187) (lf 942187)) (lf 3457327) (lf 94564442800144))) (node (node (node (lf 13356032135) (lf 864793393237590074) (lf 13356032135) (lf 13356032135)) (node (lf 1564859) (lf 14227996768) (lf 1564859) (lf 1564859)) (node (lf 139104127590573) (lf 15570206824) (lf 139104127590573) (lf 139104127590573)) (lf 3457393)) (node (node (lf 1286291) (lf 954865386053386268) (lf 1286291) (lf 1286291)) (node (lf 1941701) (lf 15839256684) (lf 1941701) (lf 1941701)) (node (lf 113643749955258445145505848) (lf 1062960570519355466) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 107212853329948)) (node (node (lf 1319055) (lf 116559507750952) (lf 1319055) (lf 1319055)) (node (lf 16711885013) (lf 127556167565416) (lf 16711885013) (lf 16711885013)) (lf 8658034753) (lf 136353670520952)) (node (node (lf 837765199746654346) (lf 1135023666007867438) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7852597349) (lf 7748515309948968140842) (lf 7852597349) (lf 7852597349)) (lf 3440961) (lf 1135012667535654928))) (node (node (node (lf 10403029131) (lf 136349643374670) (lf 10403029131) (lf 10403029131)) (node (lf 1630403) (lf 1004410478170505224) (lf 1630403) (lf 1630403)) (node (lf 70926084186217) (lf 107756703416376) (lf 70926084186217) (lf 70926084186217)) (lf 3359103)) (node (node (lf 14429642899) (lf 116558702313500) (lf 14429642899) (lf 14429642899)) (node (lf 12470512453668972421186) (lf 14966227000) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 16980598971) (lf 92365419511843)) (node (node (lf 6510092321) (lf 9150368781461153497132) (lf 6510092321) (lf 6510092321)) (node (lf 9224371956382669815962) (lf 74770817679368) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326211) (lf 95667712540688)) (node (node (lf 11142112669538808283150) (lf 9150566945342316298294) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16577798375) (lf 14764703794) (lf 16577798375) (lf 16577798375)) (lf 3162443) (lf 963856092365504540))) (node (node (node (lf 9887652997285959254020) (lf 138548666663008) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 14430036103) (lf 1004423674323501094) (lf 14430036103) (lf 14430036103)) (node (lf 137455464243410) (lf 1062957271447273532) (lf 137455464243410) (lf 137455464243410)) (lf 14228676624)) (node (node (lf 6107389979) (lf 8043555127638289121320) (lf 6107389979) (lf 6107389979)) (node (lf 14832804051) (lf 1044942872669577284) (lf 14832804051) (lf 14832804051)) (lf 1153060609606910172) (lf 981891932693938220)) (node (node (lf 100617059377319) (lf 116559775907884) (lf 100617059377319) (lf 100617059377319)) (node (lf 1135028616763703452) (lf 9396191244) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3473693) (lf 85768349646864)) (node (node (lf 135252682399910) (lf 116561118085184) (lf 135252682399910) (lf 135252682399910)) (node (lf 13282196226605860044840) (lf 14093533244) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3277145) (lf 92369178198056)))) (node (node (node (node (lf 1105927) (lf 95667712950318) (lf 1105927) (lf 1105927)) (node (lf 33539064438813) (lf 117654187327566) (lf 33539064438813) (lf 33539064438813)) (node (lf 1941613) (lf 13556940874) (lf 1941613) (lf 1941613)) (lf 3211625)) (node (node (lf 3422740499) (lf 774704905331245084) (lf 3422740499) (lf 3422740499)) (node (lf 12175328513094792527882) (lf 13289119814) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577781975) (lf 8707854102468317904964) (lf 16577781975) (lf 16577781975)) (lf 14228676760)) (node (node (lf 10805813389) (lf 864783492666884136) (lf 10805813389) (lf 10805813389)) (node (lf 8191327264458147414166) (lf 1004423677276291154) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2056383) (lf 107215269396544)) (node (node (lf 32438747504683) (lf 864786793483468846) (lf 32438747504683) (lf 32438747504683)) (node (lf 1892581) (lf 11408998442) (lf 1892581) (lf 1892581)) (lf 3195187) (lf 116559909863440))) (node (node (node (lf 22541129293829) (lf 1135009370880311354) (lf 22541129293829) (lf 22541129293829)) (node (lf 11806492703664705601568) (lf 138552693194864) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584211051) (lf 129749620293682) (lf 7584211051) (lf 7584211051)) (lf 3178869)) (node (node (lf 1745049) (lf 864776895597117468) (lf 1745049) (lf 1745049)) (node (lf 1941645) (lf 1826932) (lf 1941645) (lf 1941645)) (node (lf 136905708339416) (lf 1044953868591235160) (lf 136905708339416) (lf 136905708339416)) (lf 107212853477404)) (node (node (lf 1269903) (lf 9298122875837170237480) (lf 1269903) (lf 1269903)) (node (lf 1794139) (lf 91268592222216) (lf 1794139) (lf 1794139)) (lf 17249050873) (lf 119859854573658)) (node (node (lf 1053944579064422538) (lf 1116988373153349678) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 7852564549) (lf 8707746001783609655338) (lf 7852564549) (lf 7852564549)) (lf 3547567) (lf 14227996688))) (node (node (node (lf 11476885643) (lf 14228324448) (lf 11476885643) (lf 11476885643)) (node (lf 178127595151426) (lf 122604674252808) (lf 178127595151426) (lf 178127595151426)) (node (lf 1657395039200723048) (lf 7785119800) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3539327)) (node (node (lf 7896026202252887867526) (lf 981870487116922908) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 133605092925651) (lf 129757338239036) (lf 133605092925651) (lf 133605092925651)) (lf 16846250171) (lf 1116985074618007587)) (node (node (lf 105563922071704) (lf 7084387488397454164012) (lf 105563922071704) (lf 105563922071704)) (node (lf 68725718605853) (lf 91268860657676) (lf 68725718605853) (lf 68725718605853)) (lf 3293449) (lf 14228324368)) (node (node (lf 96218744414351) (lf 864793390553235514) (lf 96218744414351) (lf 96218744414351)) (node (lf 16577781959) (lf 491576) (lf 16577781959) (lf 16577781959)) (lf 3293515) (lf 1116978479696379932))) (node (node (node (lf 11611119757) (lf 6420223628153316507676) (lf 11611119757) (lf 11611119757)) (node (lf 1908935) (lf 1004410480452206634) (lf 1908935) (lf 1908935)) (node (lf 1675405039932162148) (lf 1044946171204288572) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 13087146000)) (node (node (lf 14698127515) (lf 7084333443002902364200) (lf 14698127515) (lf 14698127515)) (node (lf 14832804037) (lf 909835982755938374) (lf 14832804037) (lf 14832804037)) (lf 139105000063196) (lf 1135001672419213347)) (node (node (lf 127005875364007) (lf 116559776055340) (lf 127005875364007) (lf 127005875364007)) (node (lf 778327) (lf 76973599031308) (lf 778327) (lf 778327)) (lf 3490079) (lf 837761893560287248)) (node (node (lf 35737953558569) (lf 981901279884951616) (lf 35737953558569) (lf 35737953558569)) (node (lf 16712016101) (lf 15838576700) (lf 16712016101) (lf 16712016101)) (lf 3244381) (lf 819749700382408748))))))
set_option maxRecDepth 524288 in
private def p19687 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15862d985608b4f16cc2d345538c06154a2f7c6030bdd18de31c86368bcb18e42f245978c72165a2f8c64b0be118c632a86528bf719542fd45938caa164a30bc6590c2d155e32c85568bf319642fc45e38cb2178a2d6c6590b5916a632c85a88c4718c432146018c6218022fbc6310bed17fe32385fe8bb7191c2ed45678c8e159a309c64d0c25151e32685468bd719342f5450d8cb6143230dc65f0a19186632e850c8c2f195c286440f8c46103a1cec6170739185630a839c8c27184c1ce45818c360e722bfc619073904c62bf81308afb160409845578afa04c2005c5570015154e2a9800a8a9f153c005454b8a96002a2a3c54700150836117820c841f08bc107434786fa0d1a186c37f06190c3e1bf830e86230dfc18842cb87020b2a164c38105910b3e1c082ce853b094414e42a184a20a8214dc25105350b6e12982da87130dec1c4438786f60e1a6c4c1571b1136160ca8d849b43065c6994d7b846e35ea6b6c1951ad9356e11b8d5a9acf096c6b34d9f82aa34ea0f9c53d03e5172620685c88c9f093c3274d178706345a280c2370a010d3e1c1834e854f096415341f7847207da0fec23903f90bae12d82ea842708dc1094211846e0842179c25b05e50bb612d82ec864b0e141924323870a0c8a190c385064107d611c81f483f308e40fc427984ae09e2178c25b05e10c761c2831c863f0e1418f4245846a0912121c23504850d5e1c1835686a70e0c1a9435187060d421aac38306a9364612b8d909b0f0ccc6c34d6f878e35ba67dc38519f533fe11c8cfe9b3b18fc23f4d9b8ada061c1ed82929b330e7c1e284c3030916ae32585aa9b2f2fbc2768bf09b2b11fc13286458b1a19126c9c15b0491130e01684c29b2300dc1f182789b1f0254049801684cb09341324d8d874a05b2008c3ab002206126c5c239093203440fc4d8986f614f41c44d8781a609d26c2c3e11b070e7c0b64d81829e086c6bfc0ef022d35f60a88611022e15ee2df857a9af7135c109438d86f60e326bcc23901a207d2414c6090c93192c32447e790521fac10087e69053080c10288289aef0f6c2014d75879205b26b9c5110a3213da6aecd5d119222ec10c88a084eb0e1424f8275064520f6425883d043220426b8c25908360eca6aecd5d12e6086c4b34d6f83a205b210ac237042935b6016804a9ad7102c027839d034a186c2c8c5b30b2135a641987f903fe212a6b3c0ad05e13596008804a9ac7003c0254d61870a0cf21f0c02d030d0f761f083dd0a4d357e0d4821283db05940f64d5d843e08944f049e991b627a410d8a0485df096c05682ee9ab7135c10a4d5984b60bba6abc3cd004a35561fa8d53808a3546310855f8c06157a67ac3db0305091e11a815d048d165667a85949a9f02140ee4217846e085a6a6c0fd024907a611d81e89a9708d40ad824296c32d845b381c516e935261dc83f483cb07946a3c451089e0eca6a2c163009e069a6a1c279052535063ef876900da204266ac1f90311130628c850f0981098e00e82628b93058c02981a68b1b180c2e44587826604f4075456d87c63352076c54109f9031e0aa853906f611141198085040e181430586590c7215f42ca86570ada18dc69f81dd0136027422e845f033a0f3c011804f0032102c1da81a70b1e163430186470aa618542c3800b073a05d4063848f0262143407684c5042d34fe2228233010a076a69ec541049134ee1bd8539071534e61268263877a098a677c3bb19dd34de02981a48b3b19342ce4d358036098c020855b8ab6170a699c3c502d907ce11681f29a63006c1314d2f99b207e2696c3c51a5707340b64d298b6a349e32c85949a4b181c2bac6550ae9348e0ae8d2181a603aa68fc53906f6110c1678d1d88be134e67a85e289a3134c26883b29a37111422f4d19888a05c40ee4d1789b20b8c1a94d1586f6055c0f9838b1a2716ec306c60f0c19344611881ff03e7055c120412b846205c422281dd025607ca684c39d1a1210aa327c3d3004e09ca2adc64f0ab5343e14983a5073e00dc13c44c3806e0a4a25fc4c30a2212fa686c4eb0855342e2a485c09a13189432686129a0f10242134d058102046c08f81489a07098c2158d018b8a18a632386288aa31544321848099ff128c06e81f88baf175c32685c099fb0394070814899f7128c06e832099f3054409883890afa1964302442d8bae19342b141fb826e04d40f4852103f510a602c8080872310b41c8842899c71024215450189be084a054c0ab015205220f3c23b03cd13fe27f850f0a01175630185d48b17338c2c54cf78a1a117c32b8cf58cb218ca2e6c64d0bad15262a485cc99e71734326861c99e319342c545d98b9e1762677c4ed085533b606981488bdb15442f64ceb879a09c230fc3f50a9b153430f4ce987ea0e5423d45a38aa2168a2e7c54d0b9d339e2aa858e99cb10ac2eb8ce38c9a18922efc52d08bd1616327858483c708ec0f145558aaa177a2c1c64d0b0516862d08ce18c8e163266fc3cf07e933763058cdb8c7215b206bc0d701b6005a66cc0d901aa005a066c0cf019a005a124c2350491335e042809c99ab00dc0c3412d825a04a4264820f09ea16b432c8650847f08b411f4cd3826a04f40924cd181a203aa667c3b7095a11ea666c137027e0492665c03100660522130c24d04c133260e481c516c1) (ReplayFast.packedGroup 6 0x2bd476341bf95ea06fa2ecc5d9053d06fe75f8a711b0608ec11c823703060e9c0c0800d037e074c763c2b715313b163218a8e9d7f0ae454c4af594e23a3c52a8ebf15ea064c5474ec38c723b062e585611d653afe75e8ab295eb29c412e8ebd15ea3aa431c85cb0ac201140128a9e9d7b08e4538823b032e33d2021c01b04ca156c02145d58baa15fa75dc1930036172c2b080449d4b3a3c52a4d83847208ec6c18182966f08dc11c823b03723a940db4af59d762bd41df8b369d3b073c74e4ebb87722a62747c1951d1d3ae605385469d6f3a342ca864a93a707fc4e94eb59c6a3a6a759c02500893ac602780729d5f106c03181be9d5b103414f45cf8bda174a2a5c5cf0a953aae3ac82010eb93aa611c823b1d4f0f8c01b81889d4b0e9c00681889d470f341364ea180a610341504e9f80a201da74bc23704763a5a74ec237047637da74dc04f00ed3a662c682649d2f01640db4e95879a00941394d49879a3522749c471014e0b62748c46708fd3a3e11c823b005a0602746c44508b93a2e11784c90c2d3a2629d8ddd82a6377227ac4c909e938f600b8d8f1c79390e1f38e4305253a1e0488e169cab05540438e5507193a160ae82429d07008c00d80450ab60982740c10909c20d4a73fcdcb048139f6297835b071539ee0aa8e209bf308ac0cf8df89cf30d8408c4e7786c224ea692cd250711319e73b8c67095e331a73bc4ab096231aa6d8c3f11b6139d622186169ce703741924e7186b61f82737c4c71ba512d624484b4815f02c405781489cdb0ca43eb4e6b85ba0c72734c0fd042d399e07f82a306a938ce71982649b93055c6e44e6581fa356a731c1531a7e14ec69385b504813986043814d1cbf380472eccdd0135396e0d482169bf714e40aa8dfa82fb02540be81e89cb3131c27a4e579bfa031a720ce41022d395616685e58bca182a729c0dd0645394606983229c9f021c04289a8825b067c0964dd38a5e374a726cd8f03d1392e12d825906a13926152810706a9391e0368d0c9c8b15f42f44e43807602726b5c09d1ad6045a106c2490a22144c1064e418af216c271fc19308bd38f60d581e69c7708bc2ab80c503f138e60248d22841b05dc0f4814303f903ce079820c9c6f01cc71ac5690b9538ce1fa8e318a9a170a717c4df0362085a68acd15009538b669b83889c5708947114e2982ae3702713c3a1037538962f886088bf717ec3034e23847e04642bc85ba9c43021c04d4dfb8886021c6864ddb9bb606a41248133026e37ea107c0ef041d03ee2228d190b2a117207cc0f901f6005a107c223041d385622280850bd2178c2b8859b0c66385270fc445010a18143058d2719b618dc70acd3f1c2a026a70ec5690c5d386e0cf8b9e9c33126c2934e17889a0b326a6c44d03b5056e0ad8d4c9c2b071c22e4e138a2607a2708c5bb0c1a0e32707c01d00ed383626f82169c17067420f81d29c1302142228d0c8a6308a4298823e9c0f0534702ce011bc3088c6f04e03810a026a700c3610a5e0e2a6ffc541048d376e0d4850f0a26085c09f8dda9bfb182c31b8cdb0c0a349c04284451a36192c0c8809c9bf7376c28d82169bf303bc107c4c9041d37de20b81b899db0e1467640b38166005a6fac19f041d37ce2d986188acb01dc1fa854d0ac937c66d9845c9a9f14e46a78d9e9bdb01b46f6444f83c607a422781bc9bdf33741c64ded810a067c04d8d3f0ad7349c2b54deb835a10726f4ccd903f9379e1b08de29bcb13841ab4de382a201b46cf85030c1604a466d809a9bc303bc1b08d7c9bbf03440fc4dbf888636fa6eec23f1b96026a6ecc4451bb1376e0d481e69bb337446da845c9baf099c1804dd581a207f26e9cd4f0715371622182cc8ca303c41af8349898e0d22281c1511b8904b626484f5025a194469381da88c30424270835488b71184281845a9ba3053c6e7c53b047d3736043823f013a372e2b785ba9b9314f411f4dc7852a09a41644dc59b3e349669281189b8718342cc4dc18a7a08fc689838a9b7f021c1664dbd9b66117a6ddc63708bd36e6322825e9b6f13541aa4db58b7a18f26d9cdad071936c6221845e9b5f0e2c6d6c60d0c7536ae2f1856a9b5311340ee4da78bc60b3a6d2c09d1b47340c22f4d6b99b615da6b4c4c7068d357e0a180ea9a9f13d469bc6310c0d34d66cf8d3199ba0272697c58d0afd16462c885809a2b00a401581489a230f04201413182621862686c09b08ba340e2b8863c99f30204675c00d009533a61df8d9499af021c04e47e78a5e0d841c444f389e60eec27a40c7846e031a32fc1631ad5197611c8d2e8cb70dec67c4659849a340a32bc3b719d1079611d81e48cab093469a465387763432326c22d1a29192e1198d4e8c8f08ec6af46438fce35a231cc24d1a61183e2068d3683f704e40fd4603849e33aa2f3c53d1a210906116824083b708cc0ed41a782c6069a0d2c163034916fe0a98cd687170dec1c5426d849e09b2139c24f04e505d60b0817482e705840b941dd846607720ebc23303ad0a7e128829e83b308cc0ec41ef82ca07ba12fc24d04bd0b6612982d884df093c1374271849e09c216bc25305ad0d261be8348859b0e04166457d8b7e15f22dec5bf0b79166e2df859a8ae316fc2b841318c1e04c22bcc60f0af116ce30785e68adf183c2b7400b8b66002a2b4c5b30ad1)) (q (ReplayFast.packedGroup 6 0x3b6c0d28e9b1d62109c117835f06c2021422a8a231be6385a207c1c7003a3c141cc8b1f08ca0d121f0cef5156a2afc2558a8315de2c9c1ccc24d15ea340413143458816058c1da824d04ca17042e286130c520fa421342cd956a0b341db8b38859b01c477a8067059a00741a242cd956a01c477a8067059a09941a2cafb05622cc4543851d0a2a04ec0a08383167213dc10b8adf024a2b2410482ff89de27ba166c2cd1642171c3118b3915aa119474742cd9dfa3c1474c8afb1656118c1dc801d160e2ce2038c071059a0ad400e8a9c859b0b3455c82bb00e10b4e05381ee859b2afc03882d3068a2a8c55a83b5059a0ad455a83b504ca2a72166c40900a20e0c2e585c50ad20b32169c2ff05a60d160e48a9485ff102455142d3954601c417d82ff156a0ed4050835900a22a7413287d905a617042e585c508aa00ec2e685690c522a9476e82a11dc201dc6778345010e0264149811704d2369c2b942d380a20ed413285c10b9617142e685690c522a9476e82a11dc201dc6778345010e05346b542cd8c5201dc215810d04e7138c1bb410f91b601b43e040a5882e06f2050c2f71dcd01c6558807101420a0c28a85230972099c28e8515070628cc51c835b14820adc27b40a1956201c40508efd0506099c1c28383014a289c59640a5956a147428a838309562c741a082b709ee3bfc59540a1956a2c6c05280a1095a2b3a052c5150a460a0c25c40a181420a0c58940a19dfa2c3c1c2827b16020c141338a2c80e32ac455a83e11e0a2a7412683b9003a01c40508b0f1636119413285c1014a184c0b28ac6814b0e141e783cd14ea364458040a1956a0ee47828f088117175c132407187c201c47828aa480e30e5c55883e1153a007455a83b906f209942e085cb0a9217ac2b4886b14a6295c52c808b05b6002400380a1014a09cc2238071021e025c0218193159d043e72282cc80e30074087809900e109ce76f8ac0811700741dc82650b8215241c2808b1dbe2c046c88a7503223a0a045c4cd003a0ee413285c10bd615242e58399049a09cc1698a730116013c207427384e62b0613e8b0094e70e141698a4300162c040118d9114e9103e033840e94af0a3c1f0440f888e0b0c20f840e84e70e5c1c9827294870b4c135854690d72ac454e801d156a0ee413285c10bd63c2c4358aca93af021c0aa886f9bde0272435cab1153a0e5c00e8ab5077209942e085eb1b2a2ad42568f0b1581153e1c283cf079a29cc6c88ae48907094478580a70a9d0f865588ab50a2a148c25c848315d22bf457784ab14860f84539886b14e6051c2918383158607f44eb81f1159921ae1e7816109560edc128834115d63b9c74c886b08c621ba1f0cafd15de12ac1db8251070a364457283cd07c20d045758ee71d322b0c435846302ca21be3098d9c87c3051c291838314660c0474c886f075201240fc83e094872ad41c28a570032290c5398a799b220a4a521caef15fa12ac1db83cf0322008c6aa4a298abe0112241c5230a2a12e45588ab51452120c25684ab15a1120e510848294532ad451488df879e0f3446f4a29956a2cb429185150972120c2588ad6944f2c8c1a08a2f065228a2510c3b9072a0f3c1e688df003a365246fc38514f236445864483803a0ee412683850706120c58d8b2d04ca17042e68d831e1e3b9c56581650c2621ac521886f017a237c0888a9490d70e1414b8a2714420d7446880bd10d53c3e1c1830116460d045194e99870a0e0c74c4d83870a0e0c1cb8463153e3a645914483803a0ee41c182650b8e188c6c18301146628e41ad84829b070ee41c28383015a360c1794b078956365253bc385079e0f3453b8d91160d3c3620b843c881f0b342d9840e9e170d047674f09803a09942e085cd153e2a922a7c5ed0a9d3c1e41484b69e0b0bd47734f0388ce1202780c3bd04bd3bfe2758a348aa315442e348df8706237c19488e09dfb0be47734af5838e2bd277dc3ad05e53be61c188dd146a0d7451d4ef7877a196277ac38310e3018c20d82a686170c2c18482c7058a04c2047c00d0101022e045808f0a8d21ae429832910ad17be2f78ef510d60d844384ef586ba0d7c43b4d4d81223532779c1511de33ba41c54eef8a76110c0a98eed9b760902775c5391b3e3ba66d6845e9b7736ec2dc4e99815a0bca310ce990c413b9e1c283831dcb02b417648d586b62352754c4e10212085a738c229044620da3ecc409077a3aa22f7c7d91ce21f6a2d2c4b1031e0fd216cc5ef0b4909ce16c800704e53b8e26a834e9dc301440394edd80a23b7276fc3cd004a09c276ec409053d3b6e20581c71a893b6626b84f89daf0f341fa4ed58a32144427c4e73894639ca0d7c1af020a0842769c53d07153b4611184809c47053c7114ecf814e11c416d4ecd801207ba752c55f1d493b2e205842a93df27bc4f8835d1179169e0f785a70b013b2629b82409d8f08a44b44ebf82ea162674c85889d7b073474b4ea984ca34042134ea580460112747c4ad08fd360e231847e95eb102c3294a9f80a20d041504a7180a20a7a0dfca711d1e06fc54f8a550032298254fc1bf1d7e006c7528a70837f06fc57a8ebd1b062acc55b8a711d1e062c76386210abe2a7c7598a54953f29c47548a9e9d8f29c40c58ea915322a7c1e683b507ea2a3c258828315510fce1e683f29b07) (q (ReplayFast.packedGroup 6 0x8744754f138a7214bc5094f1192960d7c4474e79824639e2506c53314193c3e2a082449e1312740fc4b0f893a2c3a783c01b14ad128e24e8dde81bb128c06e403787c600da539c4dd14e50c2e1c0830a9487093c52140fb846603ea6a1ce171a85360e6c18ad0901320244084f059c7612bc2588c3686db359c1b68d7c9dff17fc2e24efd80c20d340854ac3803a2b0a778c3c702d93ab61028874921f080448749cb939607fc10289d88b2310342c8860e9b5f14e46d7845c9217242c10d88808fe31fe419487f09b7b3ab472944598a7211641c54b9b96862fb40c88b8696bb055c6de4b4197362d740c78b409737064c0c68b9a9b9f0f141ea4a0f9d5a373a4e5ca0f0406272a761c927122208044a44ead9b6a3912029c0531d593ade00e8ce89d6325944b84eab80362b0a74dc01b19d13a3e17a8d7c9cf30bdc6be4e6f8c46399e23284809c0714e47784dbb840220aa5c5c02500462e2a664c2250b5d071e5cf81c717fd2e960e18cc917490bb670182ec9b0714e47744d4f8a7636ec6e847ff8ffe20422d7cd830fbd165e2d785971a990bb66a78846815f02bc176496592ca227c10c88b8884f109c417448781e20d742434e538a760902728cb73095a2dda722c53b08b938ee5f48c29095a30b26f8c5391be138ce0ab8e2d8a7a0e346898dc89c5736d46e74965844a086c4b2485b90b6217a58ecd7b163a356a186c4890619385e12b82550525380e6a7814f0fb5380626380f106be0d1a414c829043a08a445d482991da086c4fa440f8a6a0ca4414840e9be71dc43db45b1841e16c43068a649bc337845324de7804e05d26ecce3b0c091dc63b8877304461ea23b8c21d04521dc2461c35b118537060ab838c81fb03f410a4437886e0eca6d6c43b09f9369e21d836f01d936761968cfa80eb14d4244832900e92cb659682149b333aac3b44d95815a0c02169c46705a5360e3e982010f9d2bae1b08aea9afb02b40614d6b90f221cc1948866941b14d429b8a0c9aab20c410088489a9f055c0a887d29a5f284c463822313bd282e465835d14152bf65838afc9a430ef40214d19887613e2684c05700aa0522567cdad159d34061998e50966702d400b4b318666348232dc3290196196a42dc32910b52cb609e81f89657096c12a830085c3096c1704b278026030a32dc35d01e2196a590c3651d0102560068095089d0b9e1738476963f05541c640d983f207dc06c8184963b04140dd4b19826609220d2c16503492c4e208843c87ab0f542014b0f82ee07da583c25b04ae0c72106c20d02ee07ea580c69107651be637c83b281ef133c07b834695fb035c1914afb82a21dca57ac36906a92bce02e81ba95df0a547434aeb9c5a13d2574c22911392b8607f836b06a92b7629a838c95af35f41c54ad586aa0d3c0818d5895a314e41c64acf8a720e1a06fc0a901bd0bc6084810105e1037606e81fc93a328f4501820113a10b86170801695930da427b4037806e0612049c09315912b361b282dd0601202640683291011157e2af858e9597006c77b47ff84021ffa564c05903c52b1e00e83cf158101e6009808080eb3c1c1c6400180f2000403a455b8ab618e2414c82907191166305863708b12b0e2338ce8834b094c0d2448382ca120a560c3b91c65197e0e3865e95730ec432e4ab5876e3a3a1a2c04f06892a961ad8e6e9547111475b4a9582a239e2544c53b1bb12a1e1e48d9890d7054443547d982aa1f62542c01d04c92a0e1de8ce29503054c7014a7f8456379a53ec1551b8129de1198d1894eb08946e84a7386d6399a298c14f0a6129960a88e0084c70934131460f82c6183a095c203091604aa52cc3b90c71295e1df826494a7128c7294a3386c2353a516c1a91d510b3e1c585e5059d289e0cc8d329443136407f82e706d60d4a46fc37106d60bc2435c35d07111a8635083b2881f0ca420747c7937e02143e347d9810a39746cf474d82a214f4715464d8a7a193232cc4250a5a11722d3c08708860b3a2b9c059037912e629f84b88a9f150c12344e989ae085409e81f4899b0cdc25f44b588863baa243c151022d111e0aa8e7c884f080443a440f8a6a12d21f0c3b91d850de602c81ba80e301c415e837880e301c453243798a3a14541bc84fd06f20f842078b39166613c4570440f881e13ac2778ade881f2cc42768adc87c3145455a8523070612ec5588abf152212b45278a4906ba290406088ec87332c641a08b2086f301c415f8a64834b029c23885a680e301c415681a4868b070c166c11100ed0696166807105560aa455a8ef5034a0d1453f801d150a0ed413285c70c460de454484eb08f50de62318e991502119455f434585522ad41bc84631d320d1455f4379873206941548ab5076a147428a852309ee12e41f08a2106f10f8620581c702c60ed42a78af315fa13ac3a68d0887330aa454e8ab505523c141a28399076a0de4591847115950e6646f8ab486f30934205816306f10d162058163076a0d14126839914ee2c7c23283799a5e098a1a2c40b038e058c1da8aeb0a9e0d1457941a585522ad41da8ef507c23c140d28a7f15d6153c5798afd02c6071c205834584a613ac2328d08834b3bd414a81a5151212b453e41a5881e2ccc20581c7009e00741da8379070619641a2826509d2139424385c10b96171467885690c52) (ReplayFast.packedGroup 6 0xd641d883a5075e0eac37c86c90de2021c0a6825504ae29943058cdb0d221bec25a83f11c860cec37e4665891e01b40868015010205341ac83a5075e10f43328b75084a1cb4043809b19b6182c6cf87468ccb01b4394874b1cc21d0a318cf0f0ce5123e33e867f091e150c340448f8d6a19b4117853906b2352c33281510cea0e2c30386310aea183430284430702075412586b70cce0834335848f09161a0c30c8369099e19ea35ac53906b2352c33281510cea0e2c306844307021ad435b8667041a2e9433546b787e23bca35ac25b04b2137435b411982321ad235bc67b098e3c3c34146b58cee095412d83010672198a08cc6731a9604622bbc5770e8a14e43a445778a6614d43a144478d3a3cbc35541bd99ba39ea08cc673002a06f403380811bb60c1c725844702323c3c39c44478ce606f400a80811c960c1c0a68067088e15dc7c280870d6a026c66d860b04aa096c1808327163e3c743a346b58e860d7439f45778ce606f4033801501020c1c0b38e4b088e15dc15f84ff1e961b9c3a5874f07e230ba2bbc3371655111e6ed81199f02053422381190e2e39843894447829a15dc2ba8cdb0c0e29947108726860f3a1434241bd874a0ebc79181bd0e321b0c21e86b70702107c12b8ddb0d6a1b04221852d08ba18ec319860d0b663a2c2d384850d7e05542238df107161af419383071efe39ac35d4719837a3c8c20f83a5075e10f46ed814d1c961c6439287470e2e3e041118bfa8e4b1d04389872d0e4a088c55247198e961c6470387429c97096412d8e4b069e04cc7c3c50f04911d062218daf06c20d743a04f858e4e0d7439241bd9e4610ec2a08249026e13ec00a83af0a36135c0de81e69dc7096412d8ee29f07110c6f84f819f020d7c1b0873c9f031afc1ad86bc9eff1ae41b087328e43151c2ac80448e3f034c18f4497892e2c1a38ec1c91cf51c6e12b825b0d37034c199831e8ce73e0439086730e36095412b869b0e3e1c7414983e71efe12d238ec3390e393e0639086730e36021c01d871f02aa027466d860b163e367c1938f7f86b22cac38e44d984b2096c26a84d89efb3dd435c4f7b88861c8a7bcc157043a2a927bbc0870e453dd605d869e9ee7138433b4f7194fa19da7b7c3bf1a493db63868e730e5d374e1b081511ba5104e03082a68823104420985269a5f10e421983b291d7351c1d9841703cd22e669788eb117208a44f948eb843623aa7b5c1370a26079a7b4c51104891fc63f887f49db3150476c4e3784c6007471b40a5882e02927b3c167009531a61df83b918d12446493820112213d960e683789ec7075401b4ecd8faa210a0dcc2091d9a069a052c0a5037201740f44f618ada33fc6c84f49997a32fc2768c8889eb03c427a4e1982a20d741c54add82aa2b725d2c23109161862003c467000d2c865d28b608b4b0f3c2d2465f8046197a16ac02504a615242a382d51d292a567a48d908cbf06340224187830e33d401881e68bf7086c6e845b7838a10ac2c585c8823303bc111811889eb05441ae8d3b0bf60d1a166c051059913ce1c28e1889230b74590448f8b5a0d8426480ef041e088c74584f509e62a5424784910cbd0c6e18d82788a132e745e6820917bd12de29985b70b72192431b8509096d3d7e09e82149d13021c74447d58faa218c2a1c543048921760438d1e8fab1d7c430885d100e352c3ea885f14fe3c3c432465b8a6a196a6d6c18d032212da42ec8611ec221942a081670fde352c3ea875f07e2217c7af835906ba217426a8dac9ec3217c4308d4b0faa0d840b387ef0ebe0fc47afc4b5109d3d7626d82149eb7135c0764f599e3e34427abc37509fd3d5610281f29ea711147a8c5391dd22c7a70fc5391c3e2c7a6f6c14d1bd93ca60538f2881bf037c0a447ff8ffe200a663c3bd07720efc6634f4f87720efc65f4f4d874e0e842014f4b87560e942014f4999f615b27a3ca53006e03727a2c49903f13d0e28d82149e83054c3b24f3f82e22e1a0f6c25f0c8a2ad2003c3cf03e2063c1fa861d0b0616740ba800703d937960e78ef09a4b2a143228e669a27119416d44e1963e344c729431d892e0c72083c1511a49040e08381028213042427082148207040c00b45fd8a7e12f226ec1091bc913661b4834e853b136426e83b281170074045829c85370a6c2fe8f3a9e7b003c0614a1f87020dfc1bd8a1e853b0e041be829c9e770df41bd836389d60d8a14dc38106fa102414d4ea387020dfc751429d80a20a722fec5cd0bf93ce62a48e949e6f00941374f2988e207b275dc409054138960118eba866b0cd47944ad195a238941884f3586c208a453e459182c61642665cccb03113cce24f83229c8303bc720820e88e711d423985269e630f6c0c34e47829a08ac03681189b5305347234091812236a2708c229090d125629e81571c22090221bc49509260eca218c431086d3cbe221845c9cff054c73f809c9e5b0fec7964b1f8a722c7a796c3ff09a113de29f84f69e5714cc58f86090c16192431b84b30a13142422f4f29892e0c8a793cbeb17de13ac5f84f25802e363c01681e89e47096412a82c2998b054c11f4cbb996a33141a08cba9e4339fc04d4f1f873e0e9c21e4f1d887613fa78dc41308793c661b784fe9de714e47794883843a220a78bc8bf13b6088c4fd4f15910a24ac111891691d7)))) (q (q (ReplayFast.packedGroup 6 0x168c29f85a10e2a135c27d45a3853e02fc39c449783de096c12a83270602125c1ae85a302a20a7c1938739041a14bc36a87351ee2386433b80c51bfa1c1a2d1c48f053e07bc193825704b6168410686d50bfa37fc24c86730e1a07fc632830518c516860f783271655125e0f7832704aa096412d83010e621a0c1a7448f853e02fc397444d853e02f47ba430b8886283a14fc1ef064e2cac34f40a788e2029a0f7c3b1074a0ebc1d5858503de0a7c1858329017e1a82185c1ef0616103605f86ac861707bc2c28359064e030405f84bf07ce1a14355840d0d5e0c2c1148e2886170314339869306161134779440d86de07ba14fc327034207bc060829f0d0907be2c28327081a123c0f7872e891f0ca439b440d881a1a7a106c0490419103625283590176125c35c840d091d125e19384970e5d167e14884be8b0b1ccc05f86a4898b08a42a78672859b14ec22f429f84ae0c9c583825904b60c7c09e851906ae0b3411884850342125c14f86a50d5a1a8c34e80cb0d5e14d426384c488b3110c22c44c59c321aac73a8604891f123c1948732891f1cdc399869f0a9e3dc4339440d8e6e1a7c2a78673043608a411287150e721bcc26b853f1a310c2e2a7869c853f0dbc14f42cd864e095c12d81a11ce61a5214fc32703df068434f4117829e03c408b41a184ae096c38f417380da388a029c49903ed01060f881ef1e5100565f48bd5002a014c0b981a0802b2f545f484c5008200440e08a271e9e36340ca825704b632e46568b9907a60052123c0c50e0d07be2cf85850cc906860208011038236340ca8b8c82e713141dc83cf002b07c400a405384b6308200ac161002207046c6818b002a0ebc125825708e23ca42cf85a30b0a0e743328173034207540dd8bc28023095460485e7053e18ac00e82650022091c0208053144e073c14f862b00a2007412d85c10b9633c42b48c21185a2e842e4807704463492008c2470082014c51381cf03320a7c315824b04ae096c6458c8318f62eb42328163081a2a142e08cf10c26183c1e981d500222e52029c29f0c56096c54285c70c46014c6448c8b190631642328ab480a718ac028801d053e2a142e5856900e601dc0a685c70c461704166825704b6304c6148c21185a119402981ed1799029e053820903de16842e4429f8cda3d3a123c247077e0ef46604247985610243158051003a010401d82651dee17042e585c50a9217342b48629053e3aec03980771a0e131c078814d0a5a0c2c6b2852d029a021c04e8cdb0c1616e458f85310ce6153c36d848f048d0c2e020825704b606546098c21154e2e34185864e8c570104148862a8c73154412f462b8c722dbc6b7866704aa096412d8c9b196232e465e8f491e9e32fc5418e6f0c5519b6148804088ff36e423f466796de131431c866d17d22e340c786db0d9e1b7433381bd163d19b61d28d2b0772092c12b825904b600440ea8c131842306c5d083cd0b221194616463982ce010402483b1074a0ebc1d58b008bcf096460d426b814e09842e085cd0bd6151c14f826b1d25014e23284810bd617342ce8165014e3b3c0f78e9314863b440298e40898b0954604434383ee07d428c8f5e80873ce42e0404184aa095c12c804303160d0c5a58c091826306c012801b1b1a07045f4818d171a00440ea80410ab2158467885cb0c1e2e846f28c2b077a18e21a1c0430316095c12a829307ce096412d8aa7155630846098f4b0bce1d0c35287270e36153c221873b0ce60c2429d834319ee1cf4262858706ad179e12b825505260f9c2f386ab0cf61a722f3c25704aa0a4c021818b1e960f9c2a786730a7a370430586110c6e16f433f85e708be110c6c5870a8687096412d822d1842306c1a18cf68cd3342c1324043808607ee35580bf0e69010e12b825505261ad4200857707ce010c0fd80c50cd21c14336870883f7095c35a8c131696009412a8c09052610042bb83e70cf207ec33a867d1a42110c0ab8df08cf31cac3a2844316b907ee02182570d6a304c5a5802504aa302414983e70cf21c9c0fd82011ddd19e600d8f2b077e156e2ad804483f71c24387817703f63344352404384ae1ad46098b4b004a09546048293080215dc1f3844508be18d432486b70d02010c33c83bf09651ade1f3844508be18cc69382591836096c6108aab154e0ec41d283af07563d4c69f874502ce1be40cf871709ba1cf41a18cf7090a1224583873a8cf312142448b070cf11ad612b825505260f9c36d86670dba19ec36746838a32143c25e467f9e961b742f387111b161aaa33dc5390cdb2c7c2218ee88cd70d04750466587a6379a183c1551cba0e2a096c2210259031633980c51a960c1a318c533091f021c22183f11b4904660aa8dae818b19cc08c8631018908362008e16818b123c06280871d0a1a72062c0cb041a376c247814d06b2031474286950d2e03bc12286a50d5614446ec8d9e818b032c6ed80c501de3a1434b40cb86f60e0439340c5818a184474280ca848f29943a240cb8d5e299435240c5846205342be80c501960ec41d283af0756095c12d8e850d423da4192420d891e05341d883a5075e0eac12b825b0cca1bc43818381010e19ac10686e904621be453286050cda155c34880c50196091c37a8511064919b612c825b01e203bc37b84dd0ddd19ae24786650e06) (ReplayFast.packedGroup 6 0xd64180427987b209e22e7c3050c9e173c74943c382820d641d183c30d211a8677d82a68d3f0d6c446464f860a193a34ecebb0012344a34bc0b9002d1a5610289d289fb389452c414182820d6428e851509fa13ec77c44fd82820e0c27e88d511ad13f61c1836106be28ba1ccc673155905061ac813b02820e0c092807f09fa0e6434a898506b625f234ac14106b204ec092807f09fa0e6434a869706b602ec43246978a2a0e0c51a82271b2627fa34acee707062b6c15782bf15b22b7c1a08a3512fa1094518439982820d6409d812500fe0e0c1cc897f0d2e0abc34a8ad88d2f13f41cc8a3b0a3a089c110869d06821a5c4f28ef51cd11a7628a83831b2628221ccc4fd06b204ec0a08ee7024a2b6c34e82af057e0e642788a3a8d3b0e0c52384ef16451a5e56c84ef163513f61ac813b0282049428e8515057e13f234ac341145d1a4e28a813b04911a4674c83008d170dbc6b9448f9ce21f4410e87d281ab05dc587816901aa162432d420d841a2cb40fc850f091d1a162178435086d18fe42b832910a116761b786728373119c1dd84ed0816120431f8cf10b3a06e21d5ce9503260eaa340c3bf09d6154469c467f8956097c32bc5c70b86188c2a686568cfb076c2838df4894f16e431b852d088a3cd474684a708bd19ee0368e5e8bd3055404d45718a72117a2b2c155010a14e422285e90bc638542cd85710c6634fc0ee809d01363a3422f80230032102c1da8191085628a431644a7884610942228155010a14e41bd82330b7616d4306856f1a4e2c7c1c5809d013634fc0ee84e50032064402783cf0c2e129c2b246798aea391a2cbc19f0b2e37e233bc2950ceb099c161467390b6218a336c3ff07f60eca333c2e3060119960368ddc8cc70894714443188623b52330c1551a6917562ea827080730f6c1ec8039002d0fe626a84f8845b131c1ad86170c0a08b21fbc2f705dd0e3e1fc838f07ed004600888ea8cbb00446974431802210c232dc0111c990a76008829c82070044081462b80223c9207cc01101f1179e0088f2c886f004421b45c9802237a22d1c011166516860088e3c8b2b004432e40b3802202ca2c4c0111a8d079600881e489a30044268458580223362066c0110199035e00880d6802f004400b43b380220eca270c5951a3512de1f884b6898b054426240cb840a032a166c4450599098600e826087bf055c270431b87be0c6a2bdc4d515e915de1df8a848ad7055c7a044e982a6394a06ac0d503e9137629e8f1289b300446c744cf82a22b5a262c52f15d50db617b836c892f127455c42598a720962247c13504910cd60698334891b14e42218da31cf5111e77f825e8833110c6de440d86c238a21d7c20507e20052185c15306150de62218e4486cf08440998f870425032e1f880ca841b14642888b19042907ee1df801b03e2162433241ef80220cdc28c8f2d0971068610a821108320de2065c15708860052062c151029e05343d940158a763bb2008c585034207bc3398157018a00440658337002907be11e81a1018a0044065833706763b32062c1ef01960cdc33b81ef01960cdc10680c503f606842c284870e0d08360f780cb06760834352401583f600540d08f7284b30554704420d802a068424a4015802a032c12c833b041909660d086a50cc605543558539163e182c66d863702ce1a442438693018a1a74223871d1c59005612c81a101960cec00a425983421a2c35286630d562c7c0aa85390c1618dc34e8259088638fa12dc53f09750966043886e849716fc2b5864a848f146c27d422d8a5e0e22065c0cb021a0eba065c24709b2032c1b3824b03421cc435c84970e65032e12384d906ce092c30286111a4e16f40658259045a1cc433b86b90d3e1ccc7bb865b0e1a37fc3398f550daa13a46bd816f02ee06740eb870684b3092c12c825a8197032c125871484b7092c34f42598e361cba12bc01b0ab5091e125872304961ccc0d083670e72096c12c80cb0e2a1374398835b081a0df42958605098e095c116861708861cd2116c22d0466091a206c535070d0ec628c84fa8197032c1d7c24b1ef9032e12583af0e7204341258f7f0496032c0a887328197032c125872304ae0d9c1d8844304961cd21d8c52b099208bc30d857b08990ebe26c83ae84af0d9c125825704b610321d7c24b0e6a092c398824b0e6615dc1d783b0881b12242458f6c8763092c33b43af899e0df411783670496068458f8605076212241d743b183422c7c302837d06ce092c12b825b0e5e39cc386848b075f3dec30b43ab99e63b5a1d2c48d1d290d9e125873684ab14bc1138d891a6e3962125c40d017e092c06086a503420d9c3518685092e181c2ba815106ba03c4331811507620e941d7825507560964033806d16020dbc24744978a6a21aa1b3c3671dc5123e21d82c2890f055470f40438086296214fc1551a61092e0f783390d4a0684357829f06c214bc0a883890c0e15d424386a30496198a243c25904b6137434b844d844635fa125c1a106c214bc0a883890c0e15d40788e471c22121c06286930496088c34b424b8cc2092c72b86aa853f030434240f581ea35a20f7c0150343095412d832703de0a7c0d083010d3d0a7e14f80bf0e66123c14f8329089a02fc39b444d889a0a7c24b80bf0d71125e14f81ef092e13142a786730436)) (q (ReplayFast.packedGroup 6 0x2fbc0dc8bde8c5708e476240718236047c03845c98a7e13ea1fac1ff106906b62d8891682ff06b40bf434589321652140c28f050e0a4425f873305021724289824485030a041a28c2916de304c60486dd003a0f3413285c30a9a30a45f48d6d171a063c33283f48b930a043998345007633ac6b18d6d009618ac01586fb02d609140e982430a22052c09983e50732172417087190ce611fc6b5867506b20d940b0864f0c62080c31f89cc8c9f393c330887482c32fbc5f08bed17c62e1c5f2824d077a097c1f58161081217042c6857f0a92118c32782f317cd1bee0258ceb05021ccc1a286fb0e7a3da457e473d838e2022399c291097e012c6b6802b05221ccc0fa86428e671994399473983a61ce4757473b856a309a39cc10910e11cde5fc81c916dd04ee1d4813a8e6b11dc32e47238fde1c8c7664345851e0d122cfcb8f185e30cc0038bd6868b167c1a2466786ca199c32e473396ca2fc45f08ac317991cc645b88dd043a2302397c3a308790d161488ef11ece00bc6b18345048a144c6b6865b048604d40a585110a52107c01d83e5051e0adc1cc865d08c619943978731185a30a40f68c088e6335ac23f8e4f013a15bc31d8f2f1d1a26a2397cb650e4b2fc475b8be08ccb3c1471d8bed09562fc22d0c891129e251c262891882fb05f42d0434585220d120bfc17f07650d1615b8ceb1bca3bc41e38d6d08660aec332864316ca2f845f68bdf173a2fac1dc801d04ca38d41a24665893a1722307c60f19ce3a82014c00d0051077e11286648293077c0a446c38e4a2a3a26dc4db042510a60e684288d6b14cc36146a382a21f9a1cdc1cd0d690c6e0e786a2806b00d418d41ed877e07b216ac39b05a91cb62998db082e708940b9459184a21642387c70f12e51cae5fc8c2b17aa30b40dc8ba08d2b1a544e4820314091ca61ab83f70821109e21388468e4f24e4487892085c31fc43f78afd064209dc1704725837e063452a472383fe20b238ecb89031e2ff238dc71b1e2a08a410d891c8e37225444188848e333abc7ae8d708e2f035c190449f893e01ca262c22309891c2e385896e8a2b14541d9471586c22642389c14f04811c46111895e8e1f228411489908e1b086c763470b95d22632384c81304521f2a383cd2701211c164c1870512fd02a60b78183037e02a2382c32912f51c0e08183508dfb39dc4444585827a01942c2417182e2024237dc00d1c4e05b2379c0a1002d1bbe37786f31166088446546f9922a24ac10089508def2e745f781c517bd1bd65b28bef03922f7a0e3cb21038e2d82379c219044e22f2378c48f0fc11bbe112822b043e278a374cb73039230d2373cf3303111b761dc86db876a303236ac49d1bbd1b3e13f8a528d9333fc75344df89be136c33646c38a6a14ac52642d98a42144c25e42d385a60b6474943a78a320e9a360c36111850e0e1c1843c874f107424e41fd83fa35620a4cb37026e2bcc1d3814889e705440a68784893f13cc24f83b284ab0d6c12a46bf8f5e1f0410087a68d7b0edc1d5c4ad07551ade1db86b685cf0a7417346bb85060b0a35cca3914820d8446d449d894212741d94315862a364202fc05f01bd1ade23381ec8d6b3d941d0816c8d5f231c10f89de8d4b1a943578c93095e3222357c4ad0962322a004c0e301ce0022355c243048a04dc70946a598be31742558c58800f12b40034691842e137c34841b78d26146412d405980b206840db405780ae0202351c3c71e191a7619d84be8d2714fc27c41b383661a460b486908977146428784ba87c3006c1f0465792520ca449146158c2a089c11288dc8c2b281c11588c08bef056467645b79e0e12ac1c785c2880b12ac32b8f0686a713ac2788c00869f040c1a942db853a0d3a153cd5510f1000e0018397080a0b6c19f82a68a4f17dc19545238a4a145c25e451d984e13ac61645159a2e0a9a239c40b0b6d104614e8354873b0eec20482510682119430a839d0bb617b434e41a5881606921eec1050203040400b438f8a9a0e3a019c0b509b100c60198031001105061db8cde800f0edc0034029805600a40a043c380be00221ccc281051e0c8a1c2c08702aa336c31b8e430ae101c60388d14870701c420840df80e2037a057c071015d0dce0388d0883fb01c4239414980e2332a0a3c07119f905060388d04815301c41ee40a180e202a2039c0710a4d0026038814880070024001807280e301c414880a082770e8c20140a1952201c414685230a2a12f40508383028e04ec12481f90c850286038828d0d260e0c0b38523028e01c40cb81fd0a2a12f43ff80a1157e05045588aad095e212c43a8e29044a089c3ef837310f90e0e05081411562051c09d83c281431a8c0a383850276028407583988143050455880a10a46147423b8071078a14541c18d6101760ddc27c842f08760ecc1fe8d328d47148c28a84bb051a12f2348cf5d076511fe3b2876106521da21e1c2fb01d50506038828d04fe0f0c0a0826715ca2c0c5488ac5161a12bc1df846708fd0f0e55682910d4a1aac3488e9908c60ea42918515097a2a441e182bf0806062c3518a5f1672006c7608d388d4b1aac3488e9908c60ea42918515097a2a441e186a50522098400e84030b96062c2b08eb314be1ab62578ce88d5705041338a9c8d4b29bc351c4af077e11fa348c14104ce) (q (ReplayFast.packedGroup 6 0x18dc0e5845b107a12b41f68c1916a62f74127802502ca1752008cf1f075a0042475c0c1067a33fc092810d064e107c487841711d61d2448ac4271b320a9c0aa84871f062062487c12501820cf467f83c706060434193841f1e3e0eb421e831b105214046b388eb121e0b4e5f38bcd17e21424169490f884e36641538155090e3e0c4d2899b132a3de44d548eb8ffe220a2bbce951a1615da092cd4b02ce01fc0e080c1067a04340e78cff056e190c44140f981f2049220cc8eb12f225bc20c898891d7125440147798ef21a7e34f836106ba2922474c14d1f0507e62c281f88cff0edc33f4417882e2c746fb48e79006125440648dd940a125451c48d5888a1bdc6f84141895a0502468c4d90b12079a053cbe717be2e745f280a7179921be288886e91072e745b28bf117c2220c2bb48cb832630ba0fdc18d03f522be0aa8afa903b22bc46d820111811dee40e8d6b154611fa3b8cdf30ee21eac10d877a9193110c2228818918711942338bd28ef31de446488e9061623422e7cbf517122fdc2e78bce8eff2f746128ba7014e307a241cc2f18462f642418c1c86af13bc33f410382060d5a38bcb271afa1c5a1fac8610efe210a0c2c3f50309207640f881d10451dfe2b58dbc85cb0cdc14941e583ca0b940f1c4d903c51a7e34f8a4e898b1dfc3c484c50f0922f619387ef0fe20a4c180831905bd22ee4a8894906c2224a45cc53308b92076194881c911b0bbc77283a908210b7e13a82df0cb91f1e49d89350f06248479a88888c7f13640f3463597122d147418bf28073084409e80388b57111430c40fb9ad603ec22d86350c6616ac69387c681f7223431f8d6b08fe12d404384fd06c21f3c07d87cc911b1ad4297853914a1091e2898246876314441d846fd911a394a23ac6fd12690bc6109821108ea0bc245bc3f11a3503fe07f83508f8f207c3e3812b105d22ce0aa8dfc914302c477e488d9b6a116a441c01d1d6921be28c85210a4a127a3e3c9d9137e1f1c53b486b9bbe1464109485d92d602444a9472791ae01b43de4357853a0d5a2adc01b0046156a34ac6950e4d1c2e42e870a90cb1edc1b0877290bb2174508822b11892176113822511cd19ee0aa867a90b728044e78201147121462058409175520a65398a21076504fe24e8dd4807306bc108813f00710f0e4ae8983040225b202ec05d07851f9e07187e186e602023e8c9b7033e27aa3d3c83703fe209a3a7cc0117fe13ac5fd474b971206345a2474996ca2e740e18bde8e8f1e043b682290f111d0603685ae8b0b050c2c246fb8456089442646f782aa05443a845739a821f7c43e87690ae621d2378c21f13e90886115822111751a7e1af8a448b3b0d8434f45739cc2215a27ec86910ee0ca443e40cd819a00e2247c48f0de2213410d883e80e320a403843f5801e00320c0c84d07ea1fea0a2c06d16cd033e3a081811a66033c05f8665127104e609c814501d50f8e09b8d5e819f34cc25f8d33019e35d43a340cf9a66033c0c080bf1af21a545cd439f83261ba2067c18102ba03ac0678d231a6635d40b6839f1a85060669984bf1a6606043f18d750526203c3aa826910220fc4406885d10090f5e5f4839b969606345c641818e8235d40c0839b1de230ac5fc81c503922e845b78d2d0e8d0e6e1cd8181171a30245a58be909fa30a21cdc39b03022fa47ac8d111e1e0f5c0fb8642873706046158be917f207140e48ba116de0e6c0b686ab0742190c1a1857286db3e0c44341bd8ff21fd43a987c90fda2b7403681bc830f0f6c0c3424987c60a4a0c0c36d1a6612fc37b81810b3a0d0c06e867303ee07d477880c10a223b5409a82490dde1c722cec36d1a6635d467f8d0f02d90db669981810e921bdc25f87450c8605b4778836d0df62d021b6c3a3097e13fc69e8ed506da04d4190859c8e9315b46998d7505251d1e3a3856d05250036006810b00611d1e67f8a7887c70f8c6a146fb884a1bec101887c8e8b21e410188308e8712740fb473f981a2fcc0e48b688e7b036467a47338cca218a395c42510f91bde0c08d330e8235d4778872b0e7a1bdc5cd8d750e7e1cca37bcef10ded1cf65be8b7f167a2dec5bc84ab1d551cae39e81c90e551d0669984be8e7f0304214473d98ae317c5ab86a51d5630ea395cc6716b231843958c6a8e6719cc1498cff0ad91cc62e384ab0a4d1cbe0a687648e573a6c2338c3e8303060469986650ff1134e79784d30b4d060625f87f707fe1cac0c085fc8e571fd43a987fb14fe1a2e3e4818381821fba0c0c7ef086e10bc34540db9e8e060401b818301b63cca38cc4451be11bee418842510690e9e38d88b9074e0fc403846af91ae280410d89e48c9f394c1208a0d149518ae26f821280e301c44f082231429185626086928b3f15bc66b43ad875a1cba1ccc3990e62281c11189dc874f1c6c45c83f110510e663988229043627aa170c4450886228a140c615130a25b4114889a82c314e42968a3a80e320a4464404b89aa369a017c43b1e3100a6148828f097e0a1c014402d8a420e9a015c9650d5e3ac2014c281009618ac11a802900e20704016802b005e358c675828f057a0afc15784ff0486091409985110a1e0d541cc84290e560b846b581610bde167a318c4ef198518ae140804b005a00ac315802900e207042148d6f03ea190c5e68b9d17e2) (ReplayFast.packedGroup 6 0x5121fac7cb017e226a1f2c18907ab00a406743b18a7236cc396439d8bce1a4a1c2c40b034d0b6616c83d486db38ac16643578a7e1a1425e40df82be037a10bc357111e252c49e82dd042d0d5e1ab836106ba24fc16e894486af222c44a82dd0b390d4614a8dbe835b22140d6892a868b05941a1c3cd07390a7614e8343116a086445f4343843e08944ed432d89de0d4c61c4325986213b4619432190e2084218fc71112e90c6e1dd83b5186d0bce1e7817485db144c28d84f880cb019444942e180a23aea16fca0713aa080452042d398b631145cb8c8f000e323214ec96b1132086c4b0427589a21722135ccc70db632941dd8ca284431404110424d86ba1d32123c4171e1902c645082c280c302c4030834d0d4108b60168dde8443136c1d9421786be0d844a041f997f630cc6188bd702962e8a0fac2210de223b20d9c56b0366211a0f3c7b10f660d6c3db41cf8d82282a0decc75194a312c5de814b194506ce0aa875c830f307c619834118490616126824f1929050e6dd88408203050c78440f98b9e2fe2009c43b0025035e10881af020101ce3ed8e6d0fbd01be03983e50539004e009806f017e0adc06b40d98efe300206bc167002601bc18d82bf057610e42198e8503821b5434a80d6802710ec0098337038203641e0840107f610cc13386670cba10dc2a182d90a46073c07c80bf005103e61f38d6f04ce107c15d82ad1b2a18fc06080bf09b607e40af818501ae060407c848f0e9503e617687f50fda1fdc2ce845881b31334009c43b036612fc148828507f60b6415d81670a8607040e78d6f0c56004c0c380d70e4603e43e383990e95004e24c80d90b2a004c31f41b3839e0aec0b38d6f05060cec0e080d703662c9c1a2872283670cec6698f450e45040e081837681f3056466980f9008e03aa0c4c401097d05060c78140829707140dc4149849e09aa0a2c443070904de29c8e56824b0a7439440fb86fa08b2055c24f0ba902960d9869081431c745ef405f93963b0a008c05f002200a4067806f857e073c15b8011057601bc1228d4b0a22028438b86730249028602f84390866004401482ad00de352c05582430266091428782bb06aa14a409a801f0876070420f83011b2a0b7c179813b024a22f407d877b031e035a037c05f08720ab415d843303820522032c94306ba252202fc2b70576004402f816700ca01bc33983c71e1e090c12283ad087a3c6c09981350a22105419083551acd01be5fc8c2d184e13bc78782431e3e0c6c4c281330d22007c3e88ba080cb0f1c15d81670022017c6ca83011e1e091412183ad063610f478d8511026604d409b841506aa0bcc19182770d2e0afc032405f80220aec0a280a10296059c20f867301861c5c67f80790762017c03740a1878e0aec008814502ce02846ca814b03160ab415f81890522065c32d80a5037a2f840e5cb431d062e1a0dec7ff0b5e366402f806d085e2c745bb8b67095e20f20c4c2bf055a0f1c15d8011028a059c0508d950296062c332818917c22f7c5f58bf117da31a41ab4189883e062467f87ff0b5e109c6cc82a700da37ec42b4189883e20246b5847f02f235b4052865b0b5e109c411806d04b102960fa8343014a16120bcca790335052e5fc8c2d184e30245ea83bf09de119c31c41459a960adc15f82bb19a6004406083c7083e04943398861108633fc13a853b00de3664414884f09a609a4191831f0936359a092cc0916de2fe46168c2717aa09841df84ef08ce1542037c86107ea110c42740698d3e2394476835b11c1017e2d787ff1b321bec0a2401f848a3dac121401180be049415d8283051e09f414682ad057e052c008818b1de100461938011037a1f8a008c3c7064e107c78782450336090c18d8f1f0a2204cc09b8065002216540c48247003e1d242b982d31d1e39440378069090612b461981111801052e15f82ad0576070421d81cf048a090c288850f0a26052c0998137042e0d540f3817901ae17bc4658b4c82f3059c21d8327083e072c0bc816f1d1e0f9439a42db9f061e3a169c6b50fba0b8445c863b0c1a1f6c37b838c848f107c123889d113e235444b42478eaa201440788e91019072e447836d112105e63fc86b5098a16842798aa3120a3e0c480405f80be3bc415b81cf0866070402f8d6f078e0aec15681498156190c06bcbdf16ca2fac0888882815712740fc405f857e017a050c2471625017e02f812505760a3c13e828d055a059c19e830302be066c67f816f164e030c74781bf01ae02ac050832506a205241d882d30bde1ffc2d78d99084e0a9c37d8de280bf059c156828d051e0aec133832d024a057c193819b02de06fc17a80b9039610bc12383b105b605e406a84d903ce017c00b42db89c6107c58e8df703f210fc5b28be717e23dbc5f041cb878e0bb420f8f1f075a0c6c21e82db11a214040e58a0d0aee1d2420c45778aee1bbc5e78bf318021adc5fe457785da20341c686051a4e21743848e32839735743bc8bfa824b049406087d4824b072c0928ef083970afc15b81ca887f24543ff41cb81820cf415d8cff078e02dc666812506060c9c20f88eb002210bc1238e6503ce196c0ce8da11ada05e40bd80f9076609f40a58463100e072c5f08b6517e22fb45f185771685072e2138d99054e2c7c7c18df10c0e182c21f84410b26))))) (q (q (q (ReplayFast.packedGroup 6 0x8dc11c823512b2256c10d821d087101de11d82371d5e2a845498a9903820964530801d00a2052408680770ad218bc74e8ab7081233bc55d4149951e0524361816703d50526547814b0052062c0a4414b951e2a4c28f82370a2e08d40a4818b1bca02fc27c8398829306640f54147828e09640df823704722a4c5308a8b156e070c1048a8f03e2004c4ac4147833a107c12c81c715262aec0dc8a8a826f0cfc139412d87b61cf2095c53b0e25048e25681931dad047e0ce81d282373d4c3e640fb829e3b22071c3bb0902191413140df9a4e16a409540d9888a0772021cb4317c22f8c0218bec81af00cc0f4405584a60152066c01b0cbd030e200869c81370544397409584a20612049c157115d023e0aa8136810307cc327407b8a5e03ea03cc2310a56122c286406980ba06ea02dc52d0259016621a84d1093d013604e8d030ae100d60aa8def013500b62d28d510cbd00ae0c984b11aad003612c800d00b201e401581ab01860cdc016800d00b2020402d808f04b200ac0d58e8f00f2030c17d870305fa013402b84290422004478c828d04fa00d40348c75192231f45d78b5b18fe311c642885102c6006c0a4406980d2331c12f85c10b9a0254049807b188502565d88c87190219ac647406998f231b46388c77188231bc1a28c72806b00d404a806902ca033406b8bb3176e2eec5da8343177d035e104814b05fe327a066cbc11942329c10484f113dd0256663825f012a170403d85cd0bd603345e38bc91e162f12066c209019a32dc65981c5087d03360c38ea0806b06f4663825f006a17042e385cd0c4603345e58cb519763a82066c467073a13b43184035806a2f72034cbdd187a3124256806880f7097c2e3862308ce01ec240409584be17143148bdd012631445d48c4d038a13b4671409384be171c31184651cce01ee0f68f2680ab059475c4035989e2d546298c5508ca0b02016c28f0057003402c808100b6015c2148067005602fc03d802d144e065425f8093057a08440088f19006a09142878355019a199406b40358cca029c038899113ea386c4e3402d805600b400682bd0602016405f807b02d2020402a80570852023c12c8095003e057c3f080350526065c0f24035806a0c6406f8d9103ed02560068059005602fc03d81690102016c02b8429057a0afc04a83fd082213fc2f781f8812b00b40068059005602fc03d80950335035e03481f512ae262c4c787d90f310336352806905a502560cb82930d9205e203dccf9019d00b6133802b857200b4006805901022c9c015815d026a015402b8259028e033c0b48429011e01ec0cb8249097e023c03c8cff012a18fc22888d10a420b9c33283770d720a045fd40959d4e1b9a03dc00d00b20204593802b02ba015402b8259028e033c0c582810c6900ae015802d857e0af427f402b848600b400680590102015402b8259164e051c15f80cf0316015c214821100ce0a4c1f3819700fa00ac3858771091a0a72016c00d00b20204593805700aa09640a380cf011e00b202cc11b001a01ec0d0805902460afc27f80c11a96029c4f58a07130a086404a40a78e9e0cb419240958fa22e7a03dc00d023e096408d80b7012a01ec00b4095806202547a1865a801b059c006407d97122d140118b4517fe2fcc01cc3bd04ad00b60248b311b2209e40cd400d82d600340e681d1055e01f4016400f9aee3d343a1400d801a07340e88067001e352c2a18f0f06ce007c01c80a7019a036410187cf10621d6441780d710290366411876910f21f7c43a80d786c21f62066c7c90fea0d843f287f70fb21d4a053c7fb10fa080c41a403997be2fc45f7850909da20fa007c07f02d600340e681d10382003c27f82b31cf20364053803917bd029e0b581d1039a003403f800f036e190a007c00f03022f7c5f88039973a2fbc0a58bcc801f00a403380a701ae0884109800f007212ec3218d9709a5029e0e080cd056639e405386430e460bec25f82d90d06107421b84770cd903360fc8353091e2ffa006c4cb001a0f1405a80e3080601f4066828d07c5038e006827f0996003405f81cd078a0cec0e8858705b21a0c19a82af083a10dc3368477057a2232006c69d03a2073474280bf02d60034103822110d60bc41e58695179a2fc45ce8bef17ce0eec0d2400d84b2127405d84cb01ce038c1b985a302d602d405f806703a2073474284d3001a1a545f88509173a2fbc5f683bb09da11cc1d38be5056613fa006c22d1af21b54151800c89a72d145ef8bfd1802064c256894d12521e1c7448930893b132c0e682b90cca161c1088e85017602fc1498f611af227a424e44cb80fa131602385a2893b02845e78bdf171207c4489402d805a1652160c01b0d01096612c8ebd15762a2c5498a7b02960b0455b425980ce3af428b851f09f608dc11d8abb15162abc53d8a9309de08240a589f10f5627cc12c899883d706fc11b8239046a2a2c54981f112162432079c4cb03d603ca24bc4ed0cfd120e1da8d56873b0efc240412d888a109409641b7873a06da23fc39d0c290bbe17a82ee8357039c3f3417f82d606ac24b817e88b3013c67085670c523b6c03b82231d9510fe20f84f109fe25a221ec0311e6110e60288a831c3a383a219ccff0ce510666e18d3e882f059c014409b8366026a20ac1670c8505162d3826904ce) (ReplayFast.packedGroup 6 0x19426a8dfb083e03b2115c221112623ec10f894d1bc61e1a0a2ce331b920c9c2dd85b90b6625340a289308407080c2c341bf894206fa110c0c1127108664a889291126252479a8786835708ac0a88361084a06ac2838dd281ff0ee407f4213818e367a108cbef16862f845f28409159508263d387e883df07bc1b784f6833f14fc34283f882fb349c2d6819e806f15b40be803681cb0ad414940e18a6e14cc4b8405d882e011c07280e100ba168a066cf070b96158406640ff8b4a38c407f4203808e0f720ffc093018a23120fec22517bd05266c88317029101360aa804c83f308a420641b58bb23b7a082c0111db1028605081051eba0ecc0da8e0c83ef30e42568c34833f03bc0cf867c83eb0ca458f41f3944e033a0f6c1551f0507ae567857080e30394038414399ba2c7a045c08b028501e604580788263022c09841e98116155a0f2c08b0af9078e045861a83bb022c30c41cd8116185a0dec29500ce19d201ac035010e21020ddc0bb03763d5c0ac801083773d5c05d83c100220fec1ba8274837310b474f40ff87720992045c1b9011603fc0dd8a6d157a0ad41548a6b053629a20ddc2b9037306e404580ff157a06ec5338af915e20a6c1578ae68377003455e83bf0372022c07f8a6d14d6111c79d41b981160af4531412f865e1c7a045c0ff011606e457c801d025e2c2c0dd8b29051a073459a41bb81fe2af40de8a57166a1704148854903c506e607f8abd06fe09ec142828716162cd452e83b707562b4a045cabd07020dfc1bd808b04f60a141418287155606e4255832b0be617d42a485cd0bfe3a8c76e8f3b037506e61c0837f1612296c012826f0ba6174430085db1dba3cec0dc41bb95fe0ac458241b9856a0aa458a408b81160a340dd408b957a0eec0dc81c107020dfc0f28af7003a04bc69c808b161217042e28b170a9218a413683930ca607720f2c1cd153506e60dc81e505062a6a0f2c1b901fe2af40f28b2915f209ec1428b0b166a3a8c1db84ab0a92187476b818b1ae907960dc838106fe07940f48a9b050a0a1c5848a5b004a09bc2e885db1dba0aa458b41e984f609fc57b41e58372079413d8a9a83cb2af40dc8aab09560e041bf837b03ca2b8c19585f30b9a3b741548afe83cb2aac255837f06f63a8c29385d2837306e40e6c12f157a007407f81e5039a2c2a0f2c3bf0116007469c85c10b8e15243008ea315fe0aac79d8b04837304bc00e80ff03ca0a341478b09166a296c69c8d0b0371079612e81ba83c706e452e41bb87020df41bd8a230376287a097cabd077e022c00e80ff04fe09f452b812f0b8e2cd458b86011e7607761558b2e825f2af41df808b003a03fc52b81bd0b8e2ca458886011e760aac59240ff8026107c285838106fa04bc282837b055a0aec5118a25143e1eec4bc8da9119e03fc16e8a18837b0dfc1bd81bc83a30efc52b8ce90b860e5430f41cd94ae342c75141bd8e62295a0ddcacd143106e61c0837f1e6d0566342825a81d7054c79040a98152206a059c27f00d102a605481bb01d60cec25f879f01d6153c4ce81530152004c4d983e7052209fc14280b31dde00545a18bef17c62f84220803d007e09c41de8668816703ac0ff8d8b132502a64d880eb02b226dc29f8d8b067606e405985190186240c054806883730a4420080ce82b326cc0dc879e81d726d44d98533037a26740e6895503a20814100881b1206264c02480d1017626c445282251c66056419380ea83a3206c4d981bd133a07344aa89b1136a1e7c1ef8329135a14cc0f183f1120607440acc79f02b222940ef8087134507460248b30839b073405d881a839b26cc0de899d0f3e07344da881b03a2240c1f881dc83c71e7c4d981bd133a077677789a283a326cc0de81cd136a14cc024899d0f3e13a42dd85b30c1a22940e889b713620f7c6cf8e19064e0d644d785871b6e0d444d141d18f3e3cd44d841cd837a26744da8205037506fe25184311bbd06f6742881a8377059c48141b992aa29fc05d88a4835f0f9c0344017802e0ba41a741ab884a36ba095c0d91a5204aa0d2c8071a021c120d0c7ff03331d046cc41878b163b2a02cc3f5029e05343c64007800e016202ec00700b90616003843c80df001c0374179800e07f20b1c00707050026003800882bf001c2fb4031800e00c2057c007015d05760038cd4829703c412640e9804a095a059c33b0971028637783f50e1a0c7a038c00700ba1bca034c14b031600a40348047000e038407280b50b4601740f140698316052c01480711d0a02840b683a11de2003407480e101ca02ec25f866500d235740e38d7b0e1d01c6038818b029600a40d784c480e3004c0c5814b00523a140508047051e12fc33280b300e23c644f440b3800e056400680e1016601740e9414b82962e6c0c9818d1721052e59f8b4f031e2e6a0a4cea719f636420a3c1971aed01a60038068822f0d7c2dd8579022d050e11985aa8283218c41682011d9904e604285e880ef050c42b4007951e01dc0038ab30516050455d81bf04720a245548139151612bc0f888328283001c55980770a2e149414484bc800f2a2c0df8007157501de03b825914c101de55d8a99003a2a3c03b83b9037e18840a04077828e2a640df823704762acc5498a7b1d5e2a8403b8df71d2e2adc5308a8b029207c454741498392)) (q (ReplayFast.packedGroup 6 0xefc07440c78cca1f0446d8a391306031c0368b6916de2dcc33f8b768217004c05d83e5002102c6085834b016108de7ae8e2f0765087e006801303a5087601d8231047e38a471985bb0b720d64193856f0b6618dc10f844306f208742b8841f049a1e241f386590f061df4133807f0586371c149421f910e24b405e87ec843b38a41ac84431cf636fc1bc806700320a5420f821d0cea24ea10ec05106b619640dc8eba830308c40c0876d111e221c44284dd1b99060610e892b0f1224cc0c08dd0843b08743c0891f124e021c1b08660843b37440fc85bb125e167c3c241e5846602140f2420f82a61dda106c7151315053e0a789450b3a2502104cbfd03262d120fec3c5080504f633284bf046d04de0288e9f021a10242e085c50b9a18a41508137150504b609e812c83f730d461b84eb185d07c6234846d039903d607a8562805b0ed400c802c83bf101421285b683a3006c0e841c584ce218a0bbc1771af1067e2d38d4f00d6108c6ab41819b96335a0becb53172606345f841798a220c4c0bc415f9c56116a029c181043a0822007c053001d053e19f8f110b3a0d7444a40e18a7603844b940f588120f3412783b50c26009412785cd0a8e0b5407a8eba820735f479e8102823736fc2f28d9e80e70214330405b80223c62013ca270a86047c1e282451d0a3c3c1218d4b0d5614442878133026a0854013800d023e289c00881c7050a09fc146832310122f545f48b4b185a30245c681fb1825009e12383e7050a09fc1468323004e016c404402797d20e6c6098c2b171a2d2c5ea8c09004e0f4c1de801b03e23afa02dc0730236016c1b0814f10a5016e02d815f10e6207c3ed8ded1071046e0be887a80e701cc08d417d904a21dc3b5887d10d205ce194848682371f6c3a8811b0fb9057e37b815f0fba21ec6f0883a82bf2324701414f8fb620e443b881f0b2e20320a5c087088634746e2413d893233d202bc85f0176005c500800700ae1ef4357814f00ae005c50080070f7a1abc09e872712fe019c46b805713ca005c50080070bf616d42d6814b1476382c107414b802e2804003805713ca1ef446b85fb0b7615e4357814b12fe1c9c0a7ce891431052e78e83591b0104f61858a1880af217c05d88d70676001c00b8a010a761ef402b80a9040603ec72d897f03be021c50c40fb89be130202bc85f140214ec05d88d70f7a02140ef897f0676080c7178f5d0cda12fa00bc23d0a9e3b32003c8611d0a001c51f817311b2280c114814b0462057c51e820517bd001e0af88611bfe280c51e817311b2052c118820501f616ec2d98a37029e015c3268a31064e0ca41ac84d51456392409e800704ee005a0afc15f0a86280a0afca3702e623640af81f9147d057e430815f067607142fe414b841a28fc0b988d90f7e059c110806d146e07f4501814b146205f4200819f04b507f60fe820d946e05cc46c87bf02ce031c110417d82ce05f40b988d904421efc0638a3682fb28f40b988d90f7e059c110806d147e21846ff8a03044a14dc66285bb0ade05f451b41fd9e1e28fa0a7ca370c1a05cc0a788d880af08f424a8057028105ce05d886082bf06ec46c87bf1bfe280c51b853d06b20da451880f102e626040af833b0471057e3df81bb11b205346ff8a03146e14f41ac838b0c2216f41b48a3101e205cc4c08a3d1eaa094209ec7bf1436021c14a82cb1d0e09a4054871f05d20d3406983230a2213640af88d9055a0d841fc8a3e800f0da46c3857b027a0c8c2888521000e35ca0bece7b1435015e02b817d10c1015e02b886082fb37fc0a48a030462362c10f8a3d037608140fe88d880af37fc50187bf02a6059c6c5821f147a14dc0dd88d900ae08944f3823f0b6a0354054808502f9015e1068a031ab604340a487bf043e01b4112805716cd09460b38230849b1db43c283610f1109266cf860b19b6055466b8193096908ee0ce8ea88473004c23f41af82de06ba11bc06900c908d67428543002108c61188936818f0d8406341ef866e0d5c0f74231817e1fda0a7c14f06ba3b4a0a0c23102820f0a118c1670d2905064e881410d7e0704118811301762072089c53b02a601b453a822503be16ec0948579022508c650283c30d7e216c4fb8235046201b416f81bb118108d673d848d19b612c43058b1e84630f0c0a086bf14fe02ec460422d892611da115c4430a723952110c80f043f02fc4c04219880213320b1c3c702c5085e43c872b1021016e3b3876b0eaa1d6c02d875684271be44408229121907163428d72837f104c1904149837e377a0a3c533116d048e1db8122828b0c540a4411f878a051a003c42f000d04160e2845881db085c23a4081847a0202032c94900ca2532063c67b14ca04a433c860680cb01944a882211126031c0d588fa818f0884449806512a222ec063891b129a1e1c26480ef0446140c5198067083e047c2d840c78dbe1b8411080651176070406389070f0e084c4a640c780ca08846ed821880cb03b403288fb018e135c32340c781da019447d894d0f0e1b8436f8907018e367c21d835909fd0196076894d0442224c082835900ca118414a89310f0e01b46df8dab1cf5041607682211126198c4948dff020903b649c82211126246c01788fb043e03b449481450f0d03b648d8787126225341108893005e23ec036836f0456) (q (ReplayFast.packedGroup 6 0x1c402e8a27051e1992038c05d00ee0a3c03880bf07a901de147805d144e12fc01d8195004e08843cc807713163c3c6a583f5041a01cc355895680ef0a3c02e8a27097e009c038801113163c644b9879913223cd406083f480e30a3c02e8a27097e009c4c1405d80ba087a023c221004f009c008800d0de9009e0068027051e00440d58047063600ac006873f00ee034407f80e900e103fe00680fe808f003402340ff84fa009a068c03b073e0822038cb6b03922fd2023c28d004d006e131826500362cea01cc337000d009e01c8285004e00e601c817701fd00e607f80390382012409e816d1b0a2a1c0688033008e004403881c6804f009c07fc73702bd009e0e08a2703e6065c0c58027007202ec05f8d7901fe05040088143050201f207fc0110de903365b48b7716ca2cec0668b5e80730c9c0e08011007200a45138d6d050e062c33280ff16ca2f845f68ac7170d03fe39f818116ce2ff45c4801d01fd06060d581c90dd2125c5bb4039864e00440e0818103e6065c200818b050a06ac37a873f007201de59d81c9168900e603b81c10072085c01184af172506061938177838200ac067818b002206ac0bb8b3b169e2d1c5a98261095619fc2e18425071d05de008873f02ee00443748bfc82ef00440d5818b03be2ddc0e48c0082bf00440d54077802213fc1b7801103760af478781430dea01dc0af8b6717f210cc0cc415f802206ac0dd81c916de10cc664884280ef0ad40dd81c1057a0d6400881ab051e09f4146833d19fe057c15384271b3201dc0d086e908ae05da0afc30319fe010c15384270b5e378c6cc40f38b6a16b42dd856f0b7e2a040798a8882af057c06c41138a723864305863719b618142d68d270c2203c41ae8155088a02140f280d91a7e04e40398dfd1d1a3bac01083cf076a03ca07dc00d03a501ae0a180bb00d602fc23a406b80d624ac05d889502ae08c43c4811311fa1b8c372853900b20e2c714871b011e080c07d8e5b1211055e0a1894a80d702ec02c82310a5a138c008806b0d62223c359876d035610941fa81810e3613c410180fb02ae396c43f4181910a223c02c821d030101ae05d8059046212940cf81f90f02247c532860b0c6e336c1b0852d0886021c73084b5059e335c797806b0905067e05d805909c612941188785124e08a46e881b70b76110c744830b0b66067c0c041b7910e07e4497410f96d20ad45b8402b821e099c15b81ab06360ae415a828304f60aa425f866500563c9c0db402b850e0f240158b7716de2dac59d86bd06060c144318b6d0b0e2232015c1ab050e00ac0dbc4ff148100ae28e81b700562d4c2758b4c8057006401541b7983213ac60a410f85060a1c61b8665021e062c06781c1056e06ac5ec8bfd0636119c276847d0c8218a4154842b08123072087c00d056a30dc25f866516e60aa460e82b703560c6c0328c2903f630bc0db8c23038a02ec17c810f02ce260a0dbc46508120d0454f85dd0c4617b4300847b05ae0ca41b141ab83562d441438291186a1b745f7828f185612c40068b75181a007461c8a570b8e188c0db41ab835606fc0fb8bee835730e40d581bf186a303452c85c30a9a2fbc0c98d49182e00345ba801915820e54356827d185506ae5f781bf186a00345ba801918720edc1418c2b005606aa0dfc285181a0a346158bef18723c1c32283bf095e06de7488bda835709ec60b41899dca359c24d8d0082f30c9c4734083810602720bbc087060d058e02c80bb0365058627684fc82bf008c0794105888a021429c81550b4e0b3c1b0856481e7102c0278019008a1c842ac855d19e2184c08280f30709056629f8ac882af023c1c5414d821206fa0a1c011036d045e1998e38821714840bc40c78452045a049c00d0e7101e60a185e880b30314049820f03fd005e14f8b1e8023005c05f8059002101b605f884880b3016410c801680b3004c778401780b209f4003806d00b20c9c009841f00f2005c28c850f02c501e63c8897f03da25da00bc06d002e0ab402c828f051a0afc0038161056e0c9c20f8159018e28ec3938a1914722b8405d84431e5e28bc19e8637098e33fc03c89ce818f001c20f80c7021605540a88ecd01761dd2085c41f000e031c7c18a1d13ee06ac6a588cc818f055c7198f83044e287200bc01300da0aec1568059051a001c1d68327083e0cec198801700ae12ec0d98ad51f06285c50e897704aa27da036c14d02160adc0638059083e0afc146828f04fa056403687c50f76110c78780c50f660894507415996ca2da45b98b3b16d6064c1f0414d8216031c0dd8059083e1ddc4718f0f118a054c29d828d119e021c2218f2f061634346de86330386349c0ac8d3f11ca229c1d78201111e1f6c0bb88b0821706ec0858f0f01260164193841f000e3e0c466410b82a2031c02c8327083e001c7c1810b1bfe1ee408989f682170164193841f02a2001c7c1884e818f004c0638059064e08843cb81bb07ea107c0a882da818f06ec00983f504420164193841f029a031c009897e818f3e0c4bb405982160adc00982bf083e001c778818b0312031c1f3827f0522116c31d860d047a08d411f896d07ea01644bf815f022234ea11fc45b0c7a16f431d860d0e4e043c29c8093071a0ca411f88c111a61bf4529881c847f29d403687ae847b2da45bb8b6b1676) (ReplayFast.packedGroup 6 0x176c2e0806b00ae137400080590052073c1c4860b0c6e00d46138011056a0af4155825f1932327476e8f01170102ce138860307a207aa04dc0970002016402b84dd0052073c1c4807f010e18142f180110b4e02cc0628cab195e0ad415e84210556325c5c18ca901363c02062c337020102ce0438101066e015c000805900fe137401481cf071218142f185a7012e17e445f8e0105a22a54059806a812f015c0008029039e01fc4fd84b507ce021c2668100810f000402b8029039e040476683770676309a03fc7af00021dcc02b84dd00b200a40e783890c0a17e43d887b71c02194403581010c1618dc3da8035004e1e3430385751a4e1eb4133833708860a647c18ef307d603d40ea807f1c6e2bb40f885910b622ee40d487a880ff03c408a40018052015c26e801100d6009c0ca80870f6e1ec40f383870c0a182c69385e30bf218dc01a80970f5a110c14b857107d603d4062878d00fe17e43378671021a03fc3d4822f01ee07c42c085690002043a07ac06b02ea1e72062c087004e1e3403f801100ae13740ca87b700521ec40f383870c0a178c2fc8097052a097416183710f5d025e1a481291b8a1eb2043c08701762132043c02900ae021c1ad8096810f00a4043809781762112043c19500ae137402b806b004e025c0438198812f2c7c30285f90bc605540868017060e00fc05d8699108208ac7c184b50b4e0a6407a8e9e806b0fbc211845a805304040138029012e00d43c6877300fe06045b7403580ae00a426e803500ae025c01480bb118e01e404388be812f00a402b809714261edc03c808713f5025e062802900ae137403586a3012e398408389f91bfa266a083c0570052025c7308361004e043426e896b02be0c1c0948106812f04340bb40298052015c26e809702c603140d0805700d6025c0b681630d461814693802909ba067c6f0899f13f2277c11d8d4c833f01ac02b86a306c203146fe899b102e067c25a416d89ba284c3db89a111662c7a0b1c029012e015c26e816d02c606863da879d088a015c035838d1b0618140c887070f5905b6014809700320cfc02b806b004e05b44638195817621220b6c4dd02aa0e346fe816d1335025e02b84dd032a00a404b81a100320cfc01381a7118e05b445f41a780ae009c0d382211426378451689de834f065404b81a100b20cfc02b84dd00d6009c0d389fb088639547c18f5108120b841f78ce4834f015c26e8059071a181c2ba80290342009c1b0819f096a25ac516844d13b5067e080833b033e01aa0d0c101067600a402b806b0f6a1dcc43287ad08863bcc0cfc19317d1025e0ca805903aa00a419f805709ba009c1c686050bc605dc04b87d3109a212440188411b8a183c2d88a2d106d05de02b81010f6a1dcc43287ad088605dc779419580520cfc02b84dd00d6009c08680bb032a06cc338866f0f6a1e343db8a2d0f5208bc26480010f5a158c1c684431f0615242e686051b060734211842105c2178c1f58613074a0b220cac10d00320cfc26e8849108205b60aa84431caa3e0c0dc82e08053015c0b68029032a13744eb8199817621020cac4dd13ae22fa014c16d02021dcc05d80291696060619b87ae82db015c0b687b70d46182c31b87b502021eb4221857102ef0f9c26687ae82eb06bc048416d80ae13744eb89fb018a015c26e838d0c16336c04e808513ae009c4cd84dd13ae0d841c6860b19b60274094810d12d6133c0afca2d1e2d015e0808847017e015a080c15f1402057c502815f0f5e040403583f102da057c05d88c102ee281c1b0817482ef057c080806b07e200440bb8327065227f406989f7010e12d468f835904d235cc191417782aa0ec44fb4175896a27da0b6cecd02bf0404008806b017e057c1f88a0d108e0234420848d096a052c03383590ced057e05f884a81a3034425a85a719ae0f9c134803b01c9046e133833915990406036800681d70ffc33685891bd501ae493806b01822482035c0eb002203ec035819d035a03ac017892080d7067407581c100d6129436586cd0f0208c40d488ff01d2195c3f58921017612444428113124903ae01388f080d71fac032833b00d503a620c8b1e818f20343aa8b1f0c1a1d543ff822101c2035404487fc80431c84010802515a1026e2eb8a70811b023404d876b02021d7a04dc75d01d603a43b18751018e14c2046c75f004e1d5404d808d0ed61d943b380270eaa026c6ed8757088a08cc0748763098e03ac3b385390ea2386427a860505a2073408d85430ed1046e24584890eb236743b0409b81d61d4404d875b02021dac07587511c0a1d92080c027005e1d52074c0e90eca04043b580eb0ea21bdc70281090eb50406017875e81d703043af40e9804e1d52046c4d71b4d022e29c8445010a04e407580790ade12c431d8570800b055422283af0a72367c3ec80e914fa1934302860b0c1a00b410d82011a4e18dc0024089888a166431d864b08be05bc1f3808380ba066a016c4450c0a182c3088d2719b618dc2de864b0b7e0b3422e802d048100f601e8082800b14e422282cd0e320fb4254808b080e10ac3128cf10b0602340d3800501120bcc06c408d83b60764046817481ff06a407d40e987d2110477940d1810e14e408d81bd060d02be29d84450496192c0c984e080ef01745a1407199fe02bc08082ea80bb)))) (q (q (ReplayFast.packedGroup 6 0x14e29c83610446014607784ce8097009c05f897e80673a1401940438462367c0fa847501da24fc097893304d20412020c085088a367c77580730c0a0ed41f48d270b5a055c69f40338062059c3fa80330fde1a243438231011a070402587f3022606ec3e4403382ce08c43fa803500621fec04686890d0e07040c187c914ca381404787e880630104018803302ce009c3fe4031831600c474280311e1e00cc0188d4b0f9a207c01a85431042209412282430a1e04cc10a804307e20d847028ef308862652021c7a51156265c70389c6806b0554046403180a202a4018876f017a0232018c011035600d401980010152010c0f7803100a2014c02a80c11145015601d84f104921932029c8ad017a2092028c031008602a40f7800103f202fc412403b9b9229f474485bb06b2019c2d983510ce900c602180a903de099c00080350f4227040a98051114e14c42dd85b90ade16cc31b89a719ae169c018803b00fd014605e881e808700d4000803300861e844df83f1040a3bbc4d340438082208c01a80330002032c40c4041817e02a201ac001006626f401a89c31eaa16ec3068821015202f4454853d0f46054c1c68e19065226ec08d89b8806b00044de8821017622a40fc89c503de02a2019c905006a2424019802f015100d601a80010fca07e405d887e806b3a143f24033804e23ba012c445050a0f9c4178eeb02720d6403382c315de20aa005c3c500523d3408f805d050a07f41ec800d002204ec7428f0f0d56090c049813503560b0c01283f7001605f41eb81610b9d002e3f8800a80132f345f88467001100c622185de80530a4420083fb07fe0044142828d019e003407d854302861a0c01480c1017e02e413f803105860bdc116866d01d606c4096848f01f100c66b8841b00c60534155822d01621452014c0310286150c0068011094a0a1413f80290556010401a80328083100405b828d0d06033c008846311be03ac461812d17262f745f88c25183205f402040358022100414683ff001a033c2a18143006200a4155868301fa02ec00084a5050a00d411680eb025a003c0298b4317c23a6c5f84029850a0f9c05382c3052a00a201ac0bb00020a141b58121023a01c40c280530e4a0332018c401051a033c2a186830286004407d83ff001a0fec25282850062118c1168d7d0b0e08dc1cc803396ce300475b8bf280630fec1ff8011050a35c4161827f06ee040c19a8587024900964378322803b1d14118401b8442203440883b11009002e11887f5011a03a43f2400989da038a001c00b000600440534003851a00ac00182f5015a042c008827d001a002c14686bb0036039c199833b03120bbc03082a3054a168c1d483a3001213fc74280310066114c2a2806e80370044006800b0d760a54001803500ba09f40d586dd00360c9c74781bb0ed621dc11588588007003402e8035004e00440d5800300ee2d1c59d801d04c63bdc2e383970c46333c5a94003802206ac13e8035004e000c5f18c0314b22b2c2e383970c46333c60c4003802206ac01a805d001a09f436e801b08aa115c1468027004a2a345b28be117ce08440218a5915960a5418485c10b96101c20585490bd615a40ee8b9d1dbe16cc0318dbf0005009601a819307c200d40c98025001a2da400c8d53006a048c607401b804e0e4431686270b1a153400d8be1168e300c0c983f2806b0a3c008828d0506302c00681ab077a006c2e3862317b20a3400581ab077a029c7818c3680170bec15a800d00ba00440d5828d004e002c6058b73077a006c01a82ab1839002e15a827d0556004436e800d00ba06ac17d80950016014400d85c100ae15245a48edf182101466028b4716d2300c20480510369002e04a80110dba0bec006805d0356009c0358a97180a2d1c5b48c0317a2102400c8051079a009416282c702ca01542b186251dc23a7c683842b0132043422b84e306ee0cfc17085e10aaa002c2bf80a3013e11bc235813080ab059401283cd0a92184c02a8e9508c6301c18183f680d70bec006805d002206ac00d85c300ae15346088c1f00ba2d240918be480af00440d58409001a017401385c10a9200d459d8b6316d605941e68e950c260c0c231846708e20fdc5c240358b9615a400e81368053001c50387c3143a14ec0a5400180da000404388c08003015c01a8101000200a4036806b000e05545038e7d0c0a17e42f183271c020b4404d89fd063a09a404b409b80ae00d4000802900da01ac0038155140e39f430285f91c02178c18280978b4e27da035c06d000e01b4035808781763b32035c06d0052281c02b803500da00a426e800100d6009c043860b19b618142f181551bfa0c9c460836113fe05544fb8cd71b7e169c25a803b052a183c13483e70b62039423089dc810f2994460406d817e01b402b803502aa00a4000832700222134422884906b6367c302860b0bc6336c068884080ff09a41f382e480db02fc01a802900020c9c02b8101109a21041b28dd705c6004406084bf07ce19b4151867500ce398424688c6806b023405f87ae8053050c08040018202050c0148001108a02fc0434001810e01b40438101066e021c03f805709ba000402c8029039e0e243058cdb0c0a178c00880d10136025c02b84dd0002016401481cf0712182c66d806b00fe00f405985d10a92) (ReplayFast.packedGroup 6 0x240058001010605bc0138221000e03843aa87ff007611143258d270c6600344068001004e088422280330962117a006c001004e2042004c00d004e0022006c001064e009c11080c7000f009c0118006801700ac5f68bf117c2199402e81d1168500260008178800f201c000c16700020054009800301f6067400540018002059c00a8029023e05ac00682850026003c20a81ab17c22d940048bde800300540148013017e059c0b5811f00023d346e781fd027e0f6407d8031033a06ac0a0828500ee2f845c583bd0caa398c003401580ba059c017801900d2000c00a8f6300560a4a00ac015003e000c01584c30526366c7b18040802b005400184be802b0074016802102ce006400080151d590086016801d02ce0004010820500d205bc05f80070f8202bc010402d803a00b4017c003005d00b60168013082a010407d402f82ce00da016c08300590076017801d00061cca017c01300ba059c00180b9005e03ea00ec167017600dc19c83270002125400e403780ba004c07d80b5005f00ac09e82931ec600bc01b401783aa005a010c1d5004100160ea8004802b075400a403181ae00c2020c17f0061007e00f8030807f1aac018403d814a00c201dc0d5006100e62278030806b05ec018402f83c200c200ec001003a24d2012c221008225b200ec00700b2020425b88dc802b00040468031003a111401a8019010a009400a8e5300ee06442da8d2701b100960428445015e06340c7804c803b0074012803910f1009600e88790a86007443c8001008e00943ee80c110c100960fc823910f500760188035003214d4012801d064e0e3430286111a4e16f47aa8001005e2154048817102de0374418402f811a00d429a8327071a182c66d8085013a00fc2f4803d0d4e1aa43028d270c1219242f8801110ce12246d680910c96075c28384490896013c01d81930966010c232802f05060a34135404389120c3418782710192152a01dc4890d4e1aa401a8535071a18142fc86090be200442078075076e00bc23c846510f60c3c2a084ff07f2049c1ac834710d900be2bf80ab0aa60324188401d804a12940188019005e35ac7a380db003a3cfc418402f811a00640188085004a00d456e8be90c0a182c6938cdb013a06340488854804b009400c83f1006211140088035028e380c1d7863b0c660d64000856f1a4e02347ad8d3f02720674033815b1d5217ba012c0350062111400c83f1028e360c1d7863b0c660ca4000856f0b66349c06f80250fa900b60348018804b00c404684450c9605bc01a8e0306b200440168827004a030427f8bfd0f9e088c41a402d86b2004406e80c109fe1f5c1b08868804700a426640198fea008c0c187c9004e1f8c00c8ddb0fd200d47028f0f0ff5008e000808d0fea008c0a187fb1e6a1a2a011c7ef00021fd4046805b0ff63cd406087c8804302ec0178021003201940008031004600b43c481f90ed900b619480590462000429d808b005a367c1ac814f01da3a0438d8cc5094e010c44a4023803201640178021000a004c0d58065000208c401380310f0a252c36b86d9111e08a4011402f804200140098019035608c4000853b006211140328233005e1e14042803b01f606740ed8e630b3608041098ddf090a078c273894a807700640008005002606ac0108031005e1e14118853b088a33142da8d270c96252c211803b067224d201dc03b181201742ad8b4a8077099c23a873a805f000471982310e8e03ec0ce80e8804300640028027006200bc0dd878300b2004c0d58231000214ec03280210076022c01686d10da622246cf8111004500ee000823101f605240ce89111cc5008e042853b06da331425883b507d2398c0958e7f004603ca010c0fb033a08c400080e91cc6052402f40058032009c01880470042138c0dd801107ea011400086c50d8e1df447c811311ee1354479815900ca00140458111007623d2022c0c3009200840138045017e1c140698d87009609fc13b819b028a0572025c7050022069434d851107f20622022c0bf003200c4013804701c225fc0198790804302ec010403380662c7a020c3df12fd00ce30680888043006401383f5017e1e444c2896d1e6a25fa00cc03100660084118802711f21f8c3be8dff11fa006402a4021802e37fc00b80330062009c0468047101a1a3c3468541002206ec1fa811307f2202a00bc0330062005c0468047004e2034409801907ea0304403401986c200841118018804314e41b080510031005e2a78033008e00cc02580330042081c08b80310082009c00b80bb07ea0d8400c879906521e4a00cc445010a046403987d91b3e108400c86051a4e03640ed80231a8a157c0224017840e00c4222803300a602140aa8b1f00f203a400b87190c0a102c6a280191a4e163c75280d880a71e6408b8793091200c411980bb07ea054403d81090f29010608b8027040e261c4c8879b065202140aa8f5300f203a438c83b50816061c6a240218062111408b80330466012c29c804100a6009c4c386ff13221c043cd8489065202140aa81f500f203a400b8605034600640e68021041603240f4405393ea25a43d5817313d901060188033009614e422281170466014c01386eb12c61bb43c58967065207d4042815500f212243028719039a13940204053804e014c02ac0bb07e9)) (q (ReplayFast.packedGroup 3 0x150c0004005801616c40074003864e055400d80188003000c000805d0041000600282850012001c0c5801100ba05a40cb858701760f8c1fe8001007a00c400e82ed004a01f2002c0270012001c05f84bf0cca004a000c0010009006e000801a805300041ea402580020282011c00107e9008600080ce803b000401c401580021e42009c0011305003e0008800801b0004409400b80022032004c001000e062c002803b06760ce40008027064e1e440a08024800f001c142818b00122f8402e8197039500260058009000e000401387ff07ce203400686cf1011003600080270eaa08847a884431009002e01480078316) (q (ReplayFast.packedGroup 1 0x3a140138007000a00a4001800a800b009c0008f0f001a000412181330012007c01f819d006a00f400080271a96001401140098002062c7878016800f) (ReplayFast.packedGroup 0 0x4e000400180bf0029000e04680018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19687 : (runProg 6 (evenMask 217) (s19687,get4 s19687 0) p19687).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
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
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h24 h42 h74 h82 h88 h90 h100 h102 h104
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u90 (R u82 (R u74 Z1322 74) 82) 90)
  have u92 := (R u90 (R u82 (R u74 Z1328 74) 82) 90)
  have u94 := (R u90 (R u82 (R u74 Z1331 74) 82) 90)
  have u122 := (R u90 (R u82 (R u74 Z1334 74) 82) 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s19687 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4940 u12 12),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1401,(R (R Z5734 u42 42) u112 112),Z1401,Z1401⟩,⟨(R u100 Z2693 100),(R (R (R (R Z7521 u24 24) u88 88) u94 94) u122 122),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3746⟩,⟨⟨(R (R Z294 u66 66) u72 72),Z5060,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6328,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z7711 u94 94) u122 122),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,(R Z4044 u72 72)⟩,⟨⟨(R u79 Z656 79),(R Z5214 u103 103),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z2183 u122 122),Z6572,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R (R Z3229 u94 94) u122 122),Z4311⟩,⟨⟨(R Z964 u81 81),(R (R Z5400 u42 42) u120 120),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6996,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3467,(R Z4773 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4963 u12 12) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1509,(R Z5826 u103 103),Z1509,Z1509⟩,⟨Z2755,(R (R Z7552 u24 24) u88 88),Z2755,Z2755⟩,Z3799⟩,⟨⟨(R u1 Z421 1),Z5086,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1896 u38 38),(R (R Z6370 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3062 127),(R Z7765 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4100 u12 12)⟩,⟨⟨(R u74 Z710 74),(R Z5261 u42 42),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z2238,Z6668,Z2238,Z2238⟩,(R u127 Z3257 127),(R Z4544 u120 120)⟩,⟨⟨Z1027,Z5463,Z1027,Z1027⟩,⟨(R u113 Z2526 113),(R (R Z7406 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3557,(R (R Z4809 u72 72) u112 112)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z5004 u12 12) u103 103),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1631 u24 24),(R Z5852 u42 42),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 Z2811 63),(R (R Z7578 u89 89) u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3845⟩,⟨⟨(R u90 (R u74 Z504 74) 90),(R Z5141 u42 42),(R u90 (R u74 Z504 74) 90),(R u90 (R u74 Z504 74) 90)⟩,⟨(R u102 Z1970 102),(R (R Z6404 u89 89) u92 92),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z3122 u92 92),(R Z7848 u122 122),(R Z3122 u92 92),(R Z3122 u92 92)⟩,(R Z4180 u120 120)⟩,⟨⟨(R u79 Z750 79),(R Z5303 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2300,Z6777,Z2300,Z2300⟩,(R u127 Z3294 127),Z4708⟩,⟨⟨Z1076,(R Z5505 u112 112),Z1076,Z1076⟩,⟨(R u113 Z2568 113),(R Z7452 u122 122),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3632,(R (R Z4887 u42 42) u72 72)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R Z5039 u12 12) u42 42) u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z6046 u24 24) u88 88),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7650 u92 92),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,(R Z3898 u12 12)⟩,⟨⟨(R u74 Z593 74),Z5185,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z2113,(R (R Z6532 u94 94) u122 122),Z2113,Z2113⟩,(R u127 Z3166 127),Z4247⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5355 u103 103),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2364,(R (R Z6932 u24 24) u88 88),Z2364,Z2364⟩,Z3359,(R (R Z4745 u12 12) u72 72)⟩,⟨⟨Z1168,Z5661,Z1168,Z1168⟩,⟨(R u113 Z2635 113),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3670,(R Z4920 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4946 u12 12),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1452,(R Z5743 u112 112),Z1452,Z1452⟩,⟨(R u49 Z2706 49),(R (R Z7526 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3760⟩,⟨⟨(R u15 Z314 15),(R Z5066 u42 42),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u100 Z1858 100),(R Z6348 u122 122),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u63 Z3024 63),(R Z7724 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4055 u12 12)⟩,⟨⟨(R u79 Z660 79),Z5221,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2203,Z6591,Z2203,Z2203⟩,(R u63 Z3241 63),(R Z4356 u112 112)⟩,⟨⟨(R Z969 u81 81),(R (R Z5412 u112 112) u120 120),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2477,(R (R (R Z7309 u24 24) u88 88) u94 94),Z2477,Z2477⟩,Z3505,(R Z4783 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4980 u12 12),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1516,(R Z5838 u42 42),Z1516,Z1516⟩,⟨(R Z2777 u38 38),(R (R Z7558 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3813⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z5099 u120 120),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z6382 u24 24) u88 88),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z3080,Z7771,Z3080,Z3080⟩,(R (R Z4111 u12 12) u120 120)⟩,⟨⟨(R u15 Z732 15),Z5266,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2248,Z6683,Z2248,Z2248⟩,Z3264,(R (R Z4640 u103 103) u120 120)⟩,⟨⟨Z1051,(R Z5486 u103 103),Z1051,Z1051⟩,⟨(R u113 Z2531 113),(R Z7417 u89 89),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3572,(R Z4838 u72 72)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R Z5009 u12 12) u120 120),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5868,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u63 Z2821 63),(R Z7593 u89 89),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3860⟩,⟨⟨(R u15 Z525 15),Z5146,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1998 u40 40),(R Z6444 u89 89),(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u63 Z3128 63),Z4192⟩,⟨⟨(R u79 Z757 79),(R Z5308 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2319,(R (R Z6798 u24 24) u88 88),Z2319,Z2319⟩,Z3318,(R Z4724 u120 120)⟩,⟨⟨Z1096,(R Z5601 u42 42),Z1096,Z1096⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7485 u122 122),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3639,(R Z4904 u12 12)⟩⟩,⟨⟨⟨Z255,(R Z5046 u12 12),Z255,Z255⟩,⟨Z1765,Z6071,Z1765,Z1765⟩,⟨(R u49 Z2926 49),(R (R Z7686 u92 92) u122 122),(R u49 Z2926 49),(R u49 Z2926 49)⟩,(R Z3992 u72 72)⟩,⟨⟨(R u74 Z606 74),(R Z5190 u120 120),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z2122,Z6540,Z2122,Z2122⟩,Z3191,Z4264⟩,⟨⟨(R u90 (R u82 Z905 82) 90),Z5362,(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨(R u102 Z2382 102),(R (R Z6949 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3380,(R (R Z4749 u12 12) u72 72)⟩,⟨⟨(R Z1180 u88 88),(R Z5691 u42 42),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2652,(R (R (R Z7507 u24 24) u88 88) u92 92),Z2652,Z2652⟩,Z3688,(R Z4925 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4950 u12 12),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1494 u89 89) u94 94),(R Z5749 u112 112),(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩,⟨(R u113 Z2727 113),(R (R Z7531 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3764⟩,⟨⟨(R u15 Z320 15),(R Z5070 u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u63 Z3036 63),(R Z7730 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4060 u12 12)⟩,⟨⟨Z691,(R Z5243 u112 112),Z691,Z691⟩,⟨Z2214,Z6611,Z2214,Z2214⟩,(R u127 Z3249 127),(R Z4460 u120 120)⟩,⟨⟨Z980,Z5417,Z980,Z980⟩,⟨(R u49 Z2510 49),(R (R Z7317 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3525,(R (R Z4792 u42 42) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4988 u12 12) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5844 u42 42) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2788,(R (R Z7562 u24 24) u88 88),Z2788,Z2788⟩,Z3823⟩,⟨⟨(R u65 Z450 65),(R Z5123 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u102 Z1955 102),(R (R Z6388 u24 24) u88 88),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z3091,Z7809,Z3091,Z3091⟩,Z4121⟩,⟨⟨(R u15 Z741 15),(R Z5290 u103 103),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z2276 100),Z6696,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u63 Z3268 63),(R Z4656 u42 42)⟩,⟨⟨Z1058,(R (R Z5490 u42 42) u112 112),Z1058,Z1058⟩,⟨(R u113 Z2537 113),(R (R Z7443 u94 94) u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3595,(R Z4854 u72 72)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5030 u12 12) u103 103),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5872 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2850 127),(R Z7621 u89 89),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3873⟩,⟨⟨(R u79 Z544 79),(R Z5170 u103 103),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z2083,(R Z6476 u92 92),Z2083,Z2083⟩,(R u127 Z3151 127),(R Z4225 u42 42)⟩,⟨⟨(R u15 Z762 15),Z5312,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2343,(R (R Z6804 u24 24) u88 88),Z2343,Z2343⟩,Z3324,(R (R Z4733 u12 12) u72 72)⟩,⟨⟨(R u82 Z1121 82),(R (R Z5635 u42 42) u120 120),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u49 Z2606 49),(R (R (R Z7491 u24 24) u88 88) u89 89),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3645,(R Z4909 u12 12)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z5050 u12 12),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1788 u36 36),(R (R Z6238 u24 24) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2932 49),(R Z7691 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4007 u72 72)⟩,⟨⟨(R u15 Z622 15),Z5197,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2134,Z6555,Z2134,Z2134⟩,Z3197,(R Z4284 u103 103)⟩,⟨⟨Z922,(R Z5370 u120 120),Z922,Z922⟩,⟨(R u102 Z2392 102),(R (R Z6955 u24 24) u88 88),(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3399,(R Z4756 u72 72)⟩,⟨⟨Z1343,(R Z5704 u112 112),Z1343,Z1343⟩,⟨Z2665,(R (R (R (R Z7511 u24 24) u88 88) u92 92) u122 122),Z2665,Z2665⟩,Z3719,(R Z4931 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4958 u12 12) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1502,(R (R (R Z5819 u42 42) u103 103) u112 112),Z1502,Z1502⟩,⟨(R u113 Z2744 113),(R (R (R Z7538 u24 24) u88 88) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3773⟩,⟨⟨Z364,(R Z5080 u103 103),Z364,Z364⟩,⟨Z1886,(R (R Z6362 u24 24) u88 88),Z1886,Z1886⟩,⟨(R u127 Z3051 127),Z7743,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4077 u12 12)⟩,⟨⟨Z695,(R Z5255 u120 120),Z695,Z695⟩,⟨Z2230,Z6624,Z2230,Z2230⟩,(R u127 Z3253 127),(R Z4504 u120 120)⟩,⟨⟨(R u82 Z1012 82),Z5453,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u49 Z2520 49),Z7389,(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3542,(R Z4797 u72 72)⟩⟩,⟨⟨⟨Z139,(R (R Z4998 u12 12) u112 112),Z139,Z139⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5848 u42 42) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u102 Z2798 102),(R (R (R Z7566 u24 24) u88 88) u122 122),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3830⟩,⟨⟨(R u90 (R u74 Z495 74) 90),(R Z5135 u120 120),(R u90 (R u74 Z495 74) 90),(R u90 (R u74 Z495 74) 90)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z6396 u24 24) u88 88),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z3118 u122 122),Z7834,(R Z3118 u122 122),(R Z3118 u122 122)⟩,(R Z4164 u42 42)⟩,⟨⟨(R u79 Z745 79),(R Z5296 u42 42),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z2283 100),(R Z6712 u122 122),(R u100 Z2283 100),(R u100 Z2283 100)⟩,(R u63 Z3272 63),(R Z4672 u42 42)⟩,⟨⟨(R Z1071 u81 81),(R Z5496 u120 120),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u49 Z2544 49),Z7448,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3617,(R (R (R Z4876 u42 42) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5035 u12 12) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6000,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2880 u40 40),(R (R Z7638 u92 92) u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3881⟩,⟨⟨(R u79 Z555 79),(R (R Z5175 u42 42) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z2107 u42 42),(R Z6504 u94 94),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3162 127),(R Z4239 u112 112)⟩,⟨⟨(R u79 Z785 79),Z5340,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2348,(R Z6827 u92 92),Z2348,Z2348⟩,Z3351,(R (R Z4738 u12 12) u72 72)⟩,⟨⟨(R Z1151 u24 24),(R Z5648 u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u113 Z2623 113),(R (R (R Z7498 u24 24) u88 88) u89 89),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3663,(R Z4916 u12 12)⟩⟩,⟨⟨⟨(R Z273 u38 38),(R (R Z5054 u12 12) u120 120),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1817 u103 103),(R Z6292 u122 122),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2966,(R (R Z7696 u94 94) u122 122),Z2966,Z2966⟩,(R Z4028 u72 72)⟩,⟨⟨(R u79 Z645 79),(R Z5204 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u74 Z2171 74),Z6563,(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R (R Z3225 u94 94) u122 122),(R Z4300 u112 112)⟩,⟨⟨Z949,(R (R Z5393 u103 103) u112 112),Z949,Z949⟩,⟨Z2401,(R (R Z6959 u89 89) u92 92),Z2401,Z2401⟩,Z3456,(R Z4766 u72 72)⟩,⟨⟨(R (R Z1390 u89 89) u92 92),(R (R Z5729 u103 103) u120 120),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R Z2673 u36 36),(R (R (R Z7517 u24 24) u88 88) u94 94),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3733,(R Z4935 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4941 u12 12),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1403,(R (R Z5735 u42 42) u120 120),Z1403,Z1403⟩,⟨(R Z2695 u120 120),(R (R Z7522 u24 24) u88 88),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3756⟩,⟨⟨(R u15 Z305 15),Z5061,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6332,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z7718 u94 94),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,(R Z4048 u72 72)⟩,⟨⟨(R u79 Z657 79),(R Z5215 u42 42),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2189,Z6584,Z2189,Z2189⟩,(R u63 Z3234 63),Z4312⟩,⟨⟨(R Z965 u81 81),(R Z5401 u42 42),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7004,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3498,(R (R Z4777 u42 42) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4964 u12 12),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1510,(R (R Z5828 u103 103) u112 112),Z1510,Z1510⟩,⟨Z2764,(R (R Z7554 u24 24) u88 88),Z2764,Z2764⟩,Z3808⟩,⟨⟨(R u1 Z423 1),(R Z5094 u103 103),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u102 Z1905 102),(R (R Z6372 u24 24) u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z3063 127),Z7766,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4104 u12 12)⟩,⟨⟨(R u74 Z715 74),Z5262,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z2240,(R Z6672 u122 122),Z2240,Z2240⟩,(R u127 Z3258 127),(R (R Z4624 u42 42) u103 103)⟩,⟨⟨Z1037,(R (R Z5481 u42 42) u103 103),Z1037,Z1037⟩,⟨(R u113 Z2527 113),(R (R Z7407 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3559,(R (R Z4810 u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5005 u12 12) u42 42),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),Z5855,(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨(R u63 Z2814 63),(R (R Z7582 u89 89) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3847⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z5143,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u102 Z1975 102),(R Z6412 u89 89),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z3123 u92 92) u122 122),Z7849,(R (R Z3123 u92 92) u122 122),(R (R Z3123 u92 92) u122 122)⟩,Z4188⟩,⟨⟨(R u79 Z751 79),Z5305,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2312,(R (R (R Z6794 u24 24) u88 88) u92 92),Z2312,Z2312⟩,(R u127 Z3297 127),(R (R Z4712 u112 112) u120 120)⟩,⟨⟨Z1084,(R Z5506 u120 120),Z1084,Z1084⟩,⟨(R u113 Z2570 113),Z7456,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3633,(R (R Z4888 u42 42) u72 72)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5040 u12 12) u42 42),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6047 u24 24) u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2912,(R Z7656 u92 92),Z2912,Z2912⟩,(R (R Z3976 u12 12) u72 72)⟩,⟨⟨(R u74 Z595 74),(R (R Z5187 u112 112) u120 120),(R u74 Z595 74),(R u74 Z595 74)⟩,⟨Z2115,Z6535,Z2115,Z2115⟩,Z3177,Z4249⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5357,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R (R Z6946 u24 24) u88 88) u89 89),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3372,(R (R Z4746 u12 12) u72 72)⟩,⟨⟨(R Z1176 u88 88),Z5662,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u113 Z2636 113),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3680,(R Z4921 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4947 u12 12),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1467,Z5746,Z1467,Z1467⟩,⟨(R u49 Z2707 49),(R (R Z7528 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3761⟩,⟨⟨(R u15 Z315 15),Z5067,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u100 Z1860 100),(R (R (R Z6350 u24 24) u88 88) u89 89),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u63 Z3025 63),(R (R Z7726 u94 94) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4056 u12 12)⟩,⟨⟨Z669,Z5235,Z669,Z669⟩,⟨Z2204,Z6595,Z2204,Z2204⟩,(R u63 Z3244 63),(R Z4440 u103 103)⟩,⟨⟨Z970,(R Z5413 u112 112),Z970,Z970⟩,⟨(R Z2478 u40 40),(R (R Z7311 u24 24) u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3517,(R Z4787 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4983 u12 12) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1520,(R (R Z5840 u42 42) u120 120),Z1520,Z1520⟩,⟨(R Z2778 u38 38),(R (R Z7559 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3814⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5100,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z6383 u24 24) u88 88),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z3085,Z7787,Z3085,Z3085⟩,(R (R Z4112 u12 12) u120 120)⟩,⟨⟨(R u15 Z735 15),Z5267,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6684,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,(R u63 Z3265 63),(R Z4644 u103 103)⟩,⟨⟨Z1052,(R Z5487 u103 103),Z1052,Z1052⟩,⟨(R u113 Z2532 113),(R Z7436 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3575,(R Z4848 u72 72)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),(R Z5010 u12 12),(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨Z1659,(R (R Z5869 u112 112) u120 120),Z1659,Z1659⟩,⟨(R u63 Z2824 63),(R Z7594 u89 89),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3861⟩,⟨⟨(R u15 Z531 15),Z5147,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1999 u40 40),(R (R Z6448 u89 89) u122 122),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R u63 Z3137 63),Z4209⟩,⟨⟨Z758,(R Z5309 u112 112),Z758,Z758⟩,⟨Z2328,(R (R Z6801 u24 24) u88 88),Z2328,Z2328⟩,Z3319,(R Z4728 u120 120)⟩,⟨⟨(R (R Z1098 u18 18) u24 24),(R Z5604 u112 112),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2594,(R Z7487 u122 122),Z2594,Z2594⟩,Z3641,(R Z4905 u12 12)⟩⟩,⟨⟨⟨Z258,(R (R Z5047 u12 12) u112 112),Z258,Z258⟩,⟨Z1783,Z6087,Z1783,Z1783⟩,⟨(R u49 Z2927 49),(R (R Z7687 u92 92) u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R Z4000 u72 72)⟩,⟨⟨(R Z616 u92 92),(R Z5191 u120 120),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z2130,Z6548,Z2130,Z2130⟩,Z3194,Z4265⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z5365 u103 103),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u102 Z2383 102),(R (R Z6950 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3392,(R (R Z4750 u12 12) u72 72)⟩,⟨⟨Z1254,(R Z5692 u42 42),Z1254,Z1254⟩,⟨Z2654,(R (R (R Z7508 u24 24) u88 88) u92 92),Z2654,Z2654⟩,Z3697,(R Z4926 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4951 u12 12),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1495 u89 89) u94 94),(R Z5751 u120 120),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨(R u113 Z2731 113),(R (R Z7534 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3765⟩,⟨⟨(R u79 Z340 79),Z5071,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u100 Z1868 100),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u127 Z3045 127),(R (R Z7731 u94 94) u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4064 u12 12)⟩,⟨⟨(R Z692 u10 10),Z5245,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z2218,Z6612,Z2218,Z2218⟩,(R u127 Z3250 127),(R Z4484 u103 103)⟩,⟨⟨Z990,(R Z5436 u42 42),Z990,Z990⟩,⟨(R u49 Z2514 49),(R (R (R Z7319 u24 24) u88 88) u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3528,(R Z4793 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4989 u12 12),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5845 u42 42),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u102 Z2789 102),(R (R (R Z7563 u24 24) u88 88) u122 122),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3826⟩,⟨⟨(R u74 Z486 74),Z5127,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u102 Z1959 102),(R (R Z6390 u24 24) u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3092,(R Z7814 u122 122),Z3092,Z3092⟩,Z4123⟩,⟨⟨(R u79 Z742 79),(R Z5291 u103 103),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z2277 100),(R Z6700 u122 122),(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u63 Z3269 63),(R (R Z4660 u42 42) u112 112)⟩,⟨⟨Z1064,(R (R Z5491 u42 42) u120 120),Z1064,Z1064⟩,⟨(R u113 (R Z2540 u81 81) 113),Z7444,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3613,(R (R Z4855 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z5032 u12 12) u103 103) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5922,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z7627 u89 89),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3874⟩,⟨⟨(R u79 Z545 79),(R Z5172 u42 42),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z2096,(R Z6487 u92 92),Z2096,Z2096⟩,(R u127 Z3152 127),(R Z4227 u42 42)⟩,⟨⟨(R u15 Z766 15),Z5316,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2344,(R (R (R Z6805 u24 24) u88 88) u122 122),Z2344,Z2344⟩,Z3325,(R (R Z4734 u12 12) u72 72)⟩,⟨⟨(R (R Z1126 u88 88) u94 94),(R Z5636 u42 42),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u49 Z2610 49),(R (R (R Z7495 u24 24) u88 88) u89 89),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3647,(R Z4910 u12 12)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R (R Z5051 u12 12) u112 112) u120 120),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1789 u36 36),Z6256,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2952 113),(R Z7693 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4008 u72 72)⟩,⟨⟨(R u15 Z630 15),(R Z5200 u103 103),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z2135,Z6556,Z2135,Z2135⟩,Z3200,(R Z4288 u42 42)⟩,⟨⟨Z939,Z5371,Z939,Z939⟩,⟨Z2393,(R (R Z6956 u24 24) u88 88),Z2393,Z2393⟩,Z3451,(R Z4757 u72 72)⟩,⟨⟨Z1366,(R Z5706 u120 120),Z1366,Z1366⟩,⟨(R Z2670 u36 36),(R (R (R Z7512 u24 24) u88 88) u94 94),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3725,(R Z4932 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4959 u12 12) u42 42),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1503,(R (R (R Z5820 u42 42) u103 103) u120 120),Z1503,Z1503⟩,⟨(R u113 Z2745 113),(R (R Z7541 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3774⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5081 u42 42),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1892 u38 38),(R (R Z6363 u24 24) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z3056 127),Z7760,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4080 u12 12)⟩,⟨⟨(R u74 Z702 74),Z5256,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z2235,(R Z6628 u122 122),Z2235,Z2235⟩,(R u127 Z3254 127),(R Z4524 u103 103)⟩,⟨⟨(R (R Z1021 u88 88) u92 92),(R Z5456 u103 103),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u49 Z2522 49),Z7395,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3543,(R Z4798 u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z4999 u12 12) u120 120),Z141,Z141⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5849 u42 42) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u102 Z2799 102),(R (R (R Z7567 u89 89) u92 92) u94 94),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3831⟩,⟨⟨(R u90 (R u74 Z497 74) 90),Z5136,(R u90 (R u74 Z497 74) 90),(R u90 (R u74 Z497 74) 90)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R (R Z6398 u24 24) u88 88) u122 122),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R (R Z3119 u92 92) u122 122),(R Z7841 u122 122),(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩,Z4168⟩,⟨⟨(R u79 Z746 79),(R Z5297 u42 42),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z2288 100),(R (R Z6717 u24 24) u88 88),(R u100 Z2288 100),(R u100 Z2288 100)⟩,(R u63 Z3273 63),(R Z4680 u112 112)⟩,⟨⟨(R Z1072 u81 81),(R Z5500 u120 120),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u49 Z2546 49),Z7449,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3618,(R (R (R Z4879 u72 72) u103 103) u112 112)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5036 u12 12) u42 42),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6019,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7639 u92 92) u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3884⟩,⟨⟨(R u79 Z556 79),(R Z5176 u42 42),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z2108 u42 42),(R Z6512 u94 94),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3163 127),(R Z4240 u112 112)⟩,⟨⟨(R u79 Z787 79),Z5341,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2351,(R Z6836 u94 94),Z2351,Z2351⟩,Z3352,(R (R Z4739 u12 12) u72 72)⟩,⟨⟨(R Z1153 u24 24),(R Z5655 u103 103),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u113 Z2624 113),(R (R (R Z7499 u24 24) u88 88) u89 89),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3665,(R (R Z4917 u12 12) u112 112)⟩⟩,⟨⟨⟨(R u102 Z282 102),(R (R Z5055 u12 12) u120 120),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z6294 u24 24) u88 88),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R Z2986 u42 42),(R Z7700 u94 94),(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R Z4032 u72 72)⟩,⟨⟨(R u79 Z646 79),Z5206,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u74 Z2175 74),Z6564,(R u74 Z2175 74),(R u74 Z2175 74)⟩,(R (R Z3226 u94 94) u122 122),(R Z4304 u120 120)⟩,⟨⟨Z950,(R Z5397 u42 42),Z950,Z950⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6972 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3458,(R Z4767 u72 72)⟩,⟨⟨(R Z1392 u92 92),(R Z5731 u103 103),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u100 Z2681 100),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3735,(R Z4936 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4944 u12 12) u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1412,(R Z5736 u42 42),Z1412,Z1412⟩,⟨Z2700,(R (R Z7523 u24 24) u88 88),Z2700,Z2700⟩,Z3758⟩,⟨⟨(R u15 Z308 15),Z5062,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6336,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z3018,(R Z7720 u94 94),Z3018,Z3018⟩,(R Z4052 u12 12)⟩,⟨⟨(R u79 Z658 79),(R Z5218 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2191,Z6587,Z2191,Z2191⟩,(R u63 Z3235 63),(R Z4340 u103 103)⟩,⟨⟨(R Z966 u81 81),(R Z5402 u42 42),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7026 u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3500,(R (R Z4780 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4965 u12 12),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1514,(R (R (R Z5832 u103 103) u112 112) u120 120),Z1514,Z1514⟩,⟨Z2768,(R (R (R Z7556 u24 24) u88 88) u122 122),Z2768,Z2768⟩,Z3810⟩,⟨⟨(R u1 Z424 1),(R Z5095 u42 42),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u102 Z1906 102),(R (R Z6380 u24 24) u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z3071,(R Z7767 u122 122),Z3071,Z3071⟩,(R (R Z4108 u12 12) u112 112)⟩,⟨⟨(R Z721 u94 94),Z5263,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z2241,Z6675,Z2241,Z2241⟩,(R u127 Z3259 127),(R Z4632 u103 103)⟩,⟨⟨Z1046,(R Z5483 u103 103),Z1046,Z1046⟩,⟨(R u113 Z2528 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3560,(R Z4811 u72 72)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z5007 u12 12),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u94 94),(R Z5864 u112 112),(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94)⟩,⟨(R u63 Z2815 63),(R (R Z7584 u89 89) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3848⟩,⟨⟨Z512,(R Z5144 u112 112),Z512,Z512⟩,⟨Z1989,(R Z6416 u89 89),Z1989,Z1989⟩,⟨Z3124,(R Z7850 u122 122),Z3124,Z3124⟩,Z4189⟩,⟨⟨(R u79 Z752 79),Z5306,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2313,(R (R (R Z6795 u24 24) u88 88) u94 94),Z2313,Z2313⟩,(R (R Z3316 u112 112) u120 120),(R Z4716 u112 112)⟩,⟨⟨Z1085,(R Z5507 u120 120),Z1085,Z1085⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z7467 u122 122),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3635,(R (R (R Z4898 u72 72) u112 112) u120 120)⟩⟩,⟨⟨⟨Z244,(R (R Z5041 u12 12) u42 42),Z244,Z244⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z6048 u24 24) u88 88),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2920 49),(R Z7674 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z3980 u72 72)⟩,⟨⟨(R u74 Z602 74),(R Z5188 u112 112),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z2119,Z6536,Z2119,Z2119⟩,Z3185,Z4251⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5360 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z2379 102),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3373,(R (R (R Z4747 u12 12) u72 72) u112 112)⟩,⟨⟨(R Z1177 u88 88),(R (R Z5689 u42 42) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2645,(R (R (R Z7504 u24 24) u88 88) u92 92),Z2645,Z2645⟩,Z3684,(R Z4922 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4948 u12 12) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1470,(R (R Z5747 u112 112) u120 120),Z1470,Z1470⟩,⟨(R u49 Z2719 49),(R (R Z7529 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3762⟩,⟨⟨(R u15 Z317 15),Z5068,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R (R (R Z6353 u24 24) u88 88) u92 92),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u63 Z3030 63),(R Z7727 u94 94),(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R Z4057 u12 12)⟩,⟨⟨Z671,Z5236,Z671,Z671⟩,⟨Z2210,(R Z6600 u122 122),Z2210,Z2210⟩,(R u63 Z3247 63),(R Z4444 u42 42)⟩,⟨⟨Z978,(R Z5414 u112 112),Z978,Z978⟩,⟨(R Z2479 u40 40),(R (R Z7315 u24 24) u88 88),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3521,(R Z4788 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4984 u12 12) u42 42),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5841 u42 42),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2779 u38 38),(R (R (R Z7560 u24 24) u88 88) u122 122),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3816⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5101,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z6384 u24 24) u88 88),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z3086,Z7788,Z3086,Z3086⟩,(R Z4116 u12 12)⟩,⟨⟨(R u15 Z738 15),(R (R Z5285 u42 42) u103 103),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u100 Z2270 100),(R Z6688 u122 122),(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u63 Z3266 63),(R Z4648 u103 103)⟩,⟨⟨Z1053,(R Z5488 u42 42),Z1053,Z1053⟩,⟨(R u113 Z2534 113),(R Z7439 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3589,(R (R Z4851 u72 72) u103 103)⟩⟩,⟨⟨⟨Z194,(R Z5011 u12 12),Z194,Z194⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5870 u112 112) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2826 63),(R Z7606 u89 89),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3866⟩,⟨⟨(R u79 Z539 79),(R (R Z5165 u42 42) u103 103),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z2001 u40 40),(R Z6456 u92 92),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u63 Z3138 63),Z4211⟩,⟨⟨(R u15 Z760 15),(R Z5310 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2339,(R (R Z6802 u24 24) u88 88),Z2339,Z2339⟩,Z3320,Z4731⟩,⟨⟨(R u82 Z1108 82),(R (R Z5628 u103 103) u112 112),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u49 Z2597 49),(R (R (R (R Z7489 u24 24) u88 88) u89 89) u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3642,(R Z4906 u12 12)⟩⟩,⟨⟨⟨Z261,(R (R Z5048 u12 12) u120 120),Z261,Z261⟩,⟨(R Z1786 u36 36),Z6095,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2929 49),(R Z7688 u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩,(R Z4004 u72 72)⟩,⟨⟨Z618,Z5192,Z618,Z618⟩,⟨Z2131,Z6549,Z2131,Z2131⟩,Z3195,Z4267⟩,⟨⟨(R u82 (R (R Z913 u66 66) u81 81) 82),(R Z5366 u42 42),(R u82 (R (R Z913 u66 66) u81 81) 82),(R u82 (R (R Z913 u66 66) u81 81) 82)⟩,⟨Z2384,(R (R Z6953 u24 24) u88 88),Z2384,Z2384⟩,Z3395,(R Z4751 u72 72)⟩,⟨⟨(R Z1259 u26 26),Z5697,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2658,(R (R (R Z7509 u24 24) u88 88) u92 92),Z2658,Z2658⟩,Z3703,(R (R Z4929 u12 12) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4953 u12 12),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1496 u89 89) u94 94),Z5752,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨(R u113 Z2732 113),(R (R Z7535 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3769⟩,⟨⟨(R u79 Z343 79),Z5072,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1871,(R (R (R Z6360 u24 24) u88 88) u94 94),Z1871,Z1871⟩,⟨(R u127 Z3049 127),Z7733,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4072 u12 12)⟩,⟨⟨(R Z693 u10 10),Z5246,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z2223,Z6615,Z2223,Z2223⟩,(R u127 Z3251 127),(R Z4488 u42 42)⟩,⟨⟨(R u82 Z999 82),(R Z5446 u103 103),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u49 Z2515 49),(R Z7348 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3536,(R Z4794 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4990 u12 12),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5846 u42 42),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u102 Z2796 102),(R (R Z7564 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3828⟩,⟨⟨(R u90 (R u74 Z488 74) 90),(R Z5130 u103 103),(R u90 (R u74 Z488 74) 90),(R u90 (R u74 Z488 74) 90)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z6392 u24 24) u88 88),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z3094,(R Z7816 u122 122),Z3094,Z3094⟩,Z4144⟩,⟨⟨(R u79 Z743 79),(R (R Z5294 u42 42) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2278,Z6703,Z2278,Z2278⟩,(R u63 Z3270 63),(R (R Z4664 u42 42) u120 120)⟩,⟨⟨Z1069,(R Z5492 u42 42),Z1069,Z1069⟩,⟨(R u49 Z2542 49),Z7445,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3614,(R (R Z4856 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z5033 u12 12) u103 103) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5974 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2860,(R Z7630 u89 89),Z2860,Z2860⟩,Z3875⟩,⟨⟨(R u79 Z550 79),(R Z5173 u42 42),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z2099,(R Z6488 u92 92),Z2099,Z2099⟩,(R u127 Z3153 127),(R Z4228 u42 42)⟩,⟨⟨(R u15 Z767 15),(R Z5320 u42 42),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2345,(R Z6815 u89 89),Z2345,Z2345⟩,Z3326,(R (R Z4735 u12 12) u72 72)⟩,⟨⟨Z1129,(R Z5637 u42 42),Z1129,Z1129⟩,⟨(R u113 Z2621 113),(R (R (R Z7496 u24 24) u88 88) u89 89),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3649,(R (R Z4914 u12 12) u42 42)⟩⟩,⟨⟨⟨(R Z271 u38 38),(R (R Z5052 u12 12) u112 112),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u100 Z1799 100),Z6264,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2955 113),(R Z7694 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4020 u72 72) u103 103)⟩,⟨⟨(R u15 Z631 15),(R Z5201 u42 42),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u74 Z2166 74),Z6558,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3201,Z4292⟩,⟨⟨Z941,Z5372,Z941,Z941⟩,⟨(R u102 Z2394 102),(R (R Z6957 u24 24) u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3452,(R (R Z4761 u42 42) u72 72)⟩,⟨⟨(R (R Z1388 u89 89) u92 92),Z5707,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R Z2671 u36 36),(R (R (R Z7513 u24 24) u88 88) u94 94),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3727,(R (R Z4933 u12 12) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4960 u12 12),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1504,(R (R Z5822 u42 42) u103 103),Z1504,Z1504⟩,⟨Z2750,(R (R Z7543 u24 24) u88 88),Z2750,Z2750⟩,Z3793⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5084 u112 112),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1893 u38 38),(R (R Z6364 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3057 127),Z7761,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4092 u12 12) u103 103)⟩,⟨⟨(R u74 Z704 74),Z5257,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z2236,Z6656,Z2236,Z2236⟩,(R u127 Z3255 127),(R Z4528 u42 42)⟩,⟨⟨Z1023,(R Z5457 u42 42),Z1023,Z1023⟩,⟨(R u49 Z2524 49),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3553,(R Z4802 u72 72)⟩⟩,⟨⟨⟨Z147,(R Z5000 u12 12),Z147,Z147⟩,⟨Z1606,(R (R Z5850 u42 42) u120 120),Z1606,Z1606⟩,⟨(R Z2801 u120 120),(R (R Z7568 u89 89) u92 92),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3832⟩,⟨⟨(R u74 Z498 74),Z5137,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R (R Z6399 u24 24) u88 88) u122 122),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z3120 u92 92) u122 122),Z7846,(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩,Z4172⟩,⟨⟨(R u79 Z747 79),(R Z5299 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2291 u112 112),(R Z6719 u92 92),(R Z2291 u112 112),(R Z2291 u112 112)⟩,(R u63 Z3274 63),(R Z4696 u112 112)⟩,⟨⟨(R Z1074 u81 81),(R (R Z5503 u112 112) u120 120),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u49 Z2547 49),Z7450,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3619,(R (R (R Z4885 u42 42) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5037 u12 12) u42 42),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1712,Z6023,Z1712,Z1712⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7640 u92 92) u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3885⟩,⟨⟨(R u79 Z557 79),(R Z5177 u42 42),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z2110,(R Z6520 u94 94),Z2110,Z2110⟩,(R u127 Z3164 127),(R Z4244 u120 120)⟩,⟨⟨(R u79 Z790 79),(R Z5345 u42 42),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2352,Z6881,Z2352,Z2352⟩,Z3353,(R (R Z4740 u12 12) u72 72)⟩,⟨⟨(R Z1154 u24 24),(R Z5656 u42 42),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u113 Z2633 113),(R (R (R (R Z7500 u24 24) u88 88) u89 89) u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3666,(R (R Z4918 u12 12) u120 120)⟩⟩,⟨⟨⟨(R u102 Z283 102),(R Z5056 u12 12),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z6304 u92 92),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R Z2987 u26 26),(R Z7702 u94 94),(R Z2987 u26 26),(R Z2987 u26 26)⟩,(R (R Z4036 u72 72) u112 112)⟩,⟨⟨(R u79 Z647 79),Z5207,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u74 Z2177 74),(R Z6568 u122 122),(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R Z3227 u94 94),Z4308⟩,⟨⟨Z960,(R Z5398 u42 42),Z960,Z960⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6979 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3460,(R Z4768 u72 72)⟩,⟨⟨(R Z1393 u89 89),(R Z5732 u42 42),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u100 Z2683 100),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3742,(R Z4937 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4945 u12 12) u42 42),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1447,(R Z5737 u42 42),Z1447,Z1447⟩,⟨(R u49 Z2705 49),(R (R Z7525 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3759⟩,⟨⟨(R u15 Z309 15),(R Z5065 u103 103),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6344,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u63 Z3019 63),(R (R Z7722 u94 94) u122 122),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4053 u12 12)⟩,⟨⟨(R u79 Z659 79),Z5220,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2197,Z6588,Z2197,Z2197⟩,(R u63 Z3238 63),(R Z4344 u42 42)⟩,⟨⟨(R Z967 u81 81),Z5407,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z2475 u40 40),(R (R (R Z7308 u24 24) u88 88) u92 92),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3501,(R Z4782 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4979 u12 12),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1515,(R (R Z5833 u103 103) u112 112),Z1515,Z1515⟩,⟨(R Z2776 u38 38),(R (R Z7557 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3811⟩,⟨⟨(R u1 Z426 1),(R Z5098 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1923 u103 103),(R (R Z6381 u24 24) u88 88),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z3079,(R Z7768 u122 122),Z3079,Z3079⟩,(R (R Z4109 u12 12) u120 120)⟩,⟨⟨(R u15 Z731 15),(R Z5264 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2242,Z6676,Z2242,Z2242⟩,(R u127 Z3263 127),(R (R Z4636 u103 103) u112 112)⟩,⟨⟨Z1048,(R (R Z5484 u103 103) u112 112),Z1048,Z1048⟩,⟨(R u113 Z2530 113),(R (R (R Z7410 u24 24) u88 88) u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3561,(R (R Z4831 u42 42) u72 72)⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z5008 u12 12) u112 112),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R (R Z1655 u92 92) u94 94),(R Z5865 u112 112),(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R u63 Z2820 63),(R (R Z7585 u89 89) u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3854⟩,⟨⟨(R u15 Z524 15),(R Z5145 u120 120),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1990,(R Z6420 u89 89),Z1990,Z1990⟩,⟨(R u63 Z3127 63),(R Z7852 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4191⟩,⟨⟨(R u79 Z753 79),(R (R Z5307 u112 112) u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2318,(R (R Z6796 u24 24) u88 88),Z2318,Z2318⟩,Z3317,(R Z4720 u112 112)⟩,⟨⟨Z1086,Z5508,Z1086,Z1086⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z7478 u122 122),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3637,(R (R Z4899 u72 72) u112 112)⟩⟩,⟨⟨⟨Z247,(R (R Z5044 u12 12) u120 120),Z247,Z247⟩,⟨(R u102 (R u100 Z1749 100) 102),Z6063,(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨(R u49 Z2921 49),(R Z7685 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z3984 u72 72)⟩,⟨⟨(R u74 Z604 74),(R Z5189 u112 112),(R u74 Z604 74),(R u74 Z604 74)⟩,⟨Z2121,Z6539,Z2121,Z2121⟩,Z3186,Z4252⟩,⟨⟨(R u90 (R u82 Z901 82) 90),Z5361,(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,⟨Z2380,(R (R (R Z6948 u24 24) u88 88) u94 94),Z2380,Z2380⟩,Z3375,(R (R (R Z4748 u12 12) u72 72) u120 120)⟩,⟨⟨(R Z1179 u88 88),(R (R Z5690 u42 42) u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2647,(R (R (R Z7506 u24 24) u88 88) u92 92),Z2647,Z2647⟩,Z3686,(R Z4924 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4949 u12 12) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1471,(R Z5748 u112 112),Z1471,Z1471⟩,⟨Z2724,(R (R (R Z7530 u24 24) u88 88) u122 122),Z2724,Z2724⟩,Z3763⟩,⟨⟨(R u15 Z318 15),(R Z5069 u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u63 Z3031 63),(R (R Z7729 u94 94) u122 122),(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R Z4059 u12 12)⟩,⟨⟨Z686,(R Z5240 u42 42),Z686,Z686⟩,⟨Z2212,Z6608,Z2212,Z2212⟩,(R u127 Z3248 127),(R Z4456 u112 112)⟩,⟨⟨Z979,(R Z5415 u120 120),Z979,Z979⟩,⟨(R u49 Z2509 49),(R (R Z7316 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3524,(R (R Z4791 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4987 u12 12) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5843 u42 42) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u102 Z2787 102),(R (R Z7561 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3817⟩,⟨⟨(R u65 Z447 65),(R Z5120 u42 42),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z6386 u24 24) u88 88),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z3087,Z7789,Z3087,Z3087⟩,(R Z4120 u12 12)⟩,⟨⟨(R u15 Z739 15),(R (R Z5288 u103 103) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2272,Z6691,Z2272,Z2272⟩,(R u63 Z3267 63),(R Z4652 u42 42)⟩,⟨⟨Z1057,(R Z5489 u42 42),Z1057,Z1057⟩,⟨(R u113 Z2535 113),(R Z7441 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3594,(R (R Z4852 u42 42) u72 72)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5029 u12 12) u42 42) u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5871 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2847 127),(R Z7620 u89 89),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3868⟩,⟨⟨(R u79 Z543 79),(R (R Z5168 u103 103) u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z2002 u40 40),(R Z6464 u92 92),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u63 Z3140 63),(R Z4224 u103 103)⟩,⟨⟨(R u15 Z761 15),(R Z5311 u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2342,(R (R Z6803 u24 24) u88 88),Z2342,Z2342⟩,Z3323,Z4732⟩,⟨⟨(R u82 Z1109 82),(R (R Z5634 u42 42) u112 112),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u49 Z2598 49),(R (R (R (R Z7490 u24 24) u88 88) u89 89) u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3644,(R Z4908 u12 12)⟩⟩,⟨⟨⟨Z264,(R Z5049 u12 12),Z264,Z264⟩,⟨(R Z1787 u36 36),(R Z6100 u122 122),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2930 49),(R Z7689 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R Z4005 u72 72)⟩,⟨⟨(R u15 Z621 15),Z5193,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2133,Z6552,Z2133,Z2133⟩,Z3196,Z4268⟩,⟨⟨Z917,(R Z5369 u112 112),Z917,Z917⟩,⟨(R u102 Z2391 102),(R (R Z6954 u24 24) u88 88),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3397,(R Z4753 u72 72)⟩,⟨⟨(R Z1260 u26 26),Z5701,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2660,(R (R (R Z7510 u24 24) u88 88) u92 92),Z2660,Z2660⟩,Z3704,(R (R Z4930 u12 12) u42 42)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z4955 u12 12),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R Z1497 u94 94),(R (R Z5818 u42 42) u103 103),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2733 113),(R (R Z7537 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3771⟩,⟨⟨Z354,Z5073,Z354,Z354⟩,⟨Z1885,(R (R Z6361 u24 24) u88 88),Z1885,Z1885⟩,⟨(R u127 Z3050 127),Z7736,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4076 u12 12)⟩,⟨⟨(R Z694 u10 10),Z5247,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z2229,Z6619,Z2229,Z2229⟩,(R u127 Z3252 127),(R Z4500 u112 112)⟩,⟨⟨(R u82 Z1000 82),Z5452,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u49 Z2518 49),(R Z7349 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3540,(R (R Z4795 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4991 u12 12),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5847 u42 42) u112 112) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2797,(R (R (R Z7565 u24 24) u88 88) u122 122),Z2797,Z2797⟩,Z3829⟩,⟨⟨(R u90 (R u74 Z491 74) 90),(R Z5131 u42 42),(R u90 (R u74 Z491 74) 90),(R u90 (R u74 Z491 74) 90)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z6394 u24 24) u88 88),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z3096,(R Z7817 u122 122),Z3096,Z3096⟩,(R Z4160 u103 103)⟩,⟨⟨(R u79 Z744 79),(R (R Z5295 u42 42) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z2282 100),(R Z6706 u122 122),(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u63 Z3271 63),(R Z4668 u42 42)⟩,⟨⟨(R Z1070 u81 81),(R Z5493 u42 42),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u49 Z2543 49),Z7447,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3616,(R Z4858 u72 72)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5034 u12 12) u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5992,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2870,(R (R Z7633 u92 92) u94 94),Z2870,Z2870⟩,Z3880⟩,⟨⟨(R u79 Z551 79),(R (R Z5174 u42 42) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z2104 u42 42),(R (R Z6492 u92 92) u122 122),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3154 127),(R Z4237 u112 112)⟩,⟨⟨(R u15 Z768 15),Z5325,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2347,(R (R Z6818 u92 92) u94 94),Z2347,Z2347⟩,Z3327,(R (R Z4736 u12 12) u72 72)⟩,⟨⟨(R Z1150 u24 24),Z5645,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u113 Z2622 113),(R (R (R Z7497 u24 24) u88 88) u89 89),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3661,(R Z4915 u12 12)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z5053 u12 12) u112 112),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u100 Z1800 100),Z6280,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2961 u89 89) u122 122),(R Z7695 u94 94),(R (R Z2961 u89 89) u122 122),(R (R Z2961 u89 89) u122 122)⟩,(R (R Z4024 u42 42) u72 72)⟩,⟨⟨(R u15 Z634 15),Z5203,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u74 Z2169 74),Z6559,(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R Z3224 u122 122),Z4296⟩,⟨⟨Z948,(R (R Z5390 u42 42) u103 103),Z948,Z948⟩,⟨(R Z2397 u112 112),(R (R (R Z6958 u24 24) u88 88) u122 122),(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3455,(R (R Z4764 u72 72) u112 112)⟩,⟨⟨(R (R Z1389 u89 89) u92 92),(R (R Z5725 u42 42) u103 103),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R Z2672 u36 36),(R (R (R Z7516 u24 24) u88 88) u94 94),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3729,(R (R Z4934 u12 12) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z4962 u12 12) u112 112),Z88,Z88⟩,⟨Z1508,(R (R Z5824 u103 103) u112 112),Z1508,Z1508⟩,⟨Z2753,(R (R (R Z7545 u24 24) u88 88) u122 122),Z2753,Z2753⟩,Z3794⟩,⟨⟨(R u1 Z420 1),(R Z5085 u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1894 u38 38),(R (R Z6366 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3061 127),Z7764,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4096 u12 12) u42 42)⟩,⟨⟨(R u74 Z708 74),(R Z5260 u103 103),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z2237,Z6660,Z2237,Z2237⟩,(R u127 Z3256 127),(R Z4540 u112 112)⟩,⟨⟨Z1025,(R Z5461 u120 120),Z1025,Z1025⟩,⟨(R u113 Z2525 113),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3555,(R (R Z4806 u42 42) u72 72)⟩⟩,⟨⟨⟨Z153,(R Z5001 u12 12),Z153,Z153⟩,⟨(R Z1630 u24 24),(R (R Z5851 u42 42) u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 Z2808 63),(R (R Z7576 u89 89) u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3842⟩,⟨⟨(R u90 (R u74 Z501 74) 90),(R Z5140 u103 103),(R u90 (R u74 Z501 74) 90),(R u90 (R u74 Z501 74) 90)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R (R Z6400 u24 24) u88 88) u122 122),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R (R Z3121 u92 92) u122 122),(R Z7847 u122 122),(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩,(R Z4176 u112 112)⟩,⟨⟨(R u79 Z748 79),Z5302,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2295,(R (R Z6765 u24 24) u88 88),Z2295,Z2295⟩,(R u127 Z3291 127),(R Z4700 u120 120)⟩,⟨⟨(R Z1075 u81 81),(R Z5504 u112 112),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u49 Z2549 49),Z7451,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3620,(R (R (R Z4886 u42 42) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z5038 u12 12) u42 42) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z6028 u122 122),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z7642 u92 92) u94 94) u122 122),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3886⟩,⟨⟨Z562,(R Z5183 u112 112),Z562,Z562⟩,⟨Z2112,(R Z6528 u94 94),Z2112,Z2112⟩,(R u127 Z3165 127),Z4245⟩,⟨⟨(R (R Z810 u72 72) u112 112),Z5352,(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨Z2358,(R (R Z6918 u24 24) u88 88),Z2358,Z2358⟩,Z3357,(R (R (R Z4744 u12 12) u42 42) u72 72)⟩,⟨⟨Z1167,(R Z5660 u120 120),Z1167,Z1167⟩,⟨(R u113 Z2634 113),(R (R (R (R Z7501 u24 24) u88 88) u92 92) u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3668,(R Z4919 u12 12)⟩⟩,⟨⟨⟨(R u102 Z293 102),Z5058,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6312,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z7709 u94 94),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,(R (R Z4040 u72 72) u120 120)⟩,⟨⟨(R u79 Z648 79),Z5211,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u74 Z2180 74),Z6571,(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R (R Z3228 u94 94) u122 122),Z4309⟩,⟨⟨Z961,(R (R Z5399 u42 42) u112 112),Z961,Z961⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6981 u92 92) u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3465,(R Z4772 u72 72)⟩,⟨⟨Z1399,(R Z5733 u42 42),Z1399,Z1399⟩,⟨(R u100 Z2687 100),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3745,(R Z4939 u12 12)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19687 ok19687)
