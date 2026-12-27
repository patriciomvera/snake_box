import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s21869 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3506557) (lf 155659) (lf 155659)) (node (lf 11611218053) (lf 860264503768612872) (lf 11611218053) (lf 11611218053)) (node (lf 14027415749) (lf 108863999754296) (lf 14027415749) (lf 14027415749)) (lf 112434676557187077582389300)) (node (node (lf 13624369291) (lf 95667175669776) (lf 13624369291) (lf 13624369291)) (node (lf 130304812884109) (lf 14966882372) (lf 130304812884109) (lf 130304812884109)) (node (lf 48933972369477) (lf 8117450199120411656248) (lf 48933972369477) (lf 48933972369477)) (lf 114852675792889672658288700)) (node (node (lf 14161436819) (lf 9150404808059149271080) (lf 14161436819) (lf 14161436819)) (node (lf 12953526455) (lf 1004421478253002834) (lf 12953526455) (lf 12953526455)) (lf 16980353181) (lf 3187075)) (node (node (lf 33537050976269) (lf 16107044916) (lf 33537050976269) (lf 33537050976269)) (node (lf 516151) (lf 114358605185036) (lf 516151) (lf 516151)) (lf 139104396091627) (lf 3506497))) (node (node (node (lf 1409392645) (lf 11677319203) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531660455) (lf 9396019212) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 15906611397) (lf 134153036005436) (lf 15906611397) (lf 15906611397)) (lf 16712130743)) (node (node (lf 11611021453) (lf 117657408552976) (lf 11611021453) (lf 11611021453)) (node (lf 92487031301390908245950482) (lf 846774592856358962) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327672045589) (lf 7674737350748855124028) (lf 64327672045589) (lf 64327672045589)) (lf 139104664395965)) (node (node (lf 5838921751) (lf 11543150636) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393267) (lf 97865662087176) (lf 138001394393267) (lf 138001394393267)) (lf 1990891) (lf 3277077)) (node (node (lf 103914654638221) (lf 8043645209526441345082) (lf 103914654638221) (lf 103914654638221)) (node (lf 1153027620231119008) (lf 120956211920916) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 7449927759) (lf 3162451))) (node (node (node (lf 10134560903) (lf 1135014320695902262) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 14966489108) (lf 1400875) (lf 1400875)) (node (lf 114912858267791) (lf 134153975529546) (lf 114912858267791) (lf 114912858267791)) (lf 16712130777)) (node (node (lf 11745222791) (lf 837755296490618908) (lf 11745222791) (lf 11745222791)) (node (lf 64325524332597) (lf 909830485197799484) (lf 64325524332597) (lf 64325524332597)) (node (lf 1777753) (lf 8707854102468317904964) (lf 1777753) (lf 1777753)) (lf 909407)) (node (node (lf 10805747849) (lf 138550008840236) (lf 10805747849) (lf 10805747849)) (node (lf 33539064504349) (lf 7674674271766769500168) (lf 33539064504349) (lf 33539064504349)) (lf 16712081639) (lf 3162411)) (node (node (lf 778267) (lf 131954281152576) (lf 778267) (lf 778267)) (node (lf 98531217821735768159698950) (lf 9002947938064399990804) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1657386792662171728) (lf 3309923))) (node (node (node (lf 92918464454791) (lf 1597524) (lf 92918464454791) (lf 92918464454791)) (node (lf 1053944579064422538) (lf 990883183862710310) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16174948559) (lf 6936804531906789441586) (lf 16174948559) (lf 16174948559)) (lf 16980599027)) (node (node (lf 936828446616682632) (lf 113260167282716) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653869361651925142) (lf 1004413780866187334) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 138003407855771) (lf 9445859000902036996286)) (node (node (lf 1269787) (lf 100061195714612) (lf 1269787) (lf 1269787)) (node (lf 139101174472891) (lf 7748524298456525225992) (lf 139101174472891) (lf 139101174472891)) (lf 15906726059) (lf 3424565)) (node (node (lf 1826967) (lf 131955757547606) (lf 1826967) (lf 1826967)) (node (lf 5973254153) (lf 108863060230186) (lf 5973254153) (lf 5973254153)) (lf 16443662515) (lf 3277173)))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (node (lf 1376388) (lf 846751503112175624) (lf 1376388) (lf 1376388)) (node (lf 14832722117) (lf 118759604551736) (lf 14832722117) (lf 14832722117)) (lf 138555110105330)) (node (node (lf 15944059559947) (lf 9664102416) (lf 15944059559947) (lf 15944059559947)) (node (lf 11142328850567594819598) (lf 13959422032) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995624981) (lf 7969885253729721565240) (lf 51132995624981) (lf 51132995624981)) (lf 139105067245757)) (node (node (lf 46731190509587) (lf 9150449844055423057960) (lf 46731190509587) (lf 46731190509587)) (node (lf 136902151184553) (lf 1062968266563772504) (lf 136902151184553) (lf 136902151184553)) (lf 778327) (lf 3318163)) (node (node (lf 85835946946058649289785356) (lf 105565330604086) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564855) (lf 7231952416195958210572) (lf 1564855) (lf 1564855)) (lf 15906726061) (lf 3227973))) (node (node (node (lf 10000343173) (lf 107214866432052) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174537) (lf 882782499154460684) (lf 31338833174537) (lf 31338833174537)) (node (lf 1062970472298791108) (lf 118760409858116) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 16577781943)) (node (node (lf 6346382602072256233604) (lf 138548129792016) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 133603213598867) (lf 860290895269298232) (lf 133603213598867) (lf 133603213598867)) (node (lf 103367511432038939215052822) (lf 9002956967253887303740) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 9445872513900345000124)) (node (node (lf 1761431) (lf 9150404810258172526636) (lf 1761431) (lf 1761431)) (node (lf 138001260109995) (lf 108860778528776) (lf 138001260109995) (lf 138001260109995)) (lf 7852630117) (lf 3391773)) (node (node (lf 121508719730829) (lf 12482936890) (lf 121508719730829) (lf 121508719730829)) (node (lf 614467) (lf 6936804515414115024916) (lf 614467) (lf 614467)) (lf 16175194319) (lf 3424599))) (node (node (node (lf 13355835527) (lf 981891933633462330) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 1004410478975811604) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405532717199) (lf 129756331606096) (lf 131405532717199) (lf 131405532717199)) (lf 16712114393)) (node (node (lf 1187857) (lf 1134992876326256668) (lf 1187857) (lf 1187857)) (node (lf 11363716797751741530132) (lf 1062952873400983612) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8120901717) (lf 8117513257211776352326) (lf 8120901717) (lf 8120901717)) (lf 2105583)) (node (node (lf 14563844233) (lf 100067235512366) (lf 14563844233) (lf 14563844233)) (node (lf 68723570860061) (lf 8707691939896383438856) (lf 68723570860061) (lf 68723570860061)) (lf 16644964582) (lf 3326251)) (node (node (lf 86441664369572614215221262) (lf 13825114190) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 963883583311200390) (lf 8117540251321749930004) (lf 963883583311200390) (lf 963883583311200390)) (lf 16175194349) (lf 3260781))) (node (node (node (lf 11342520453) (lf 1135024766928781398) (lf 11342520453) (lf 11342520453)) (node (lf 59926403964941) (lf 11409285162) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728595) (lf 9002947954557074407474) (lf 1728595) (lf 1728595)) (lf 16846315739)) (node (node (lf 1204243) (lf 119857237147676) (lf 1204243) (lf 1204243)) (node (lf 35737953558581) (lf 1062958370959122502) (lf 35737953558581) (lf 35737953558581)) (lf 9224371956933029609626) (lf 8658067521)) (node (node (lf 10537361555) (lf 102260219002932) (lf 10537361555) (lf 10537361555)) (node (lf 106115557073053) (lf 7969939270536971042824) (lf 106115557073053) (lf 106115557073053)) (lf 16846250155) (lf 3522871)) (node (node (lf 2214830097) (lf 136354072559706) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519692063694914) (lf 134151828045866) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16846315699) (lf 3408249)))) (node (node (node (node (lf 1597575) (lf 878301993364799516) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 945830694914506760) (lf 56628540203047) (lf 56628540203047)) (node (lf 14832722061) (lf 107764756545596) (lf 14832722061) (lf 14832722061)) (lf 16913465589)) (node (node (lf 9887652997285959254020) (lf 9150404794865009737744) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 855780147877691534) (lf 14496292952) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51133264076869) (lf 9002947957855609290808) (lf 51133264076869) (lf 51133264076869)) (lf 141304224719085)) (node (node (lf 10182981059645083369476) (lf 1134999473396285480) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1531963) (lf 5460866824533992112136) (lf 1531963) (lf 1531963)) (lf 1827023) (lf 3326221)) (node (node (lf 85837127663781805736230924) (lf 12214501430) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11806492703664705601592) (lf 97866467393556) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16980484269) (lf 3162439))) (node (node (node (lf 1155205) (lf 548916) (lf 1155205) (lf 1155205)) (node (lf 11342766217) (lf 1004417075508805644) (lf 11342766217) (lf 11342766217)) (node (lf 1062970472298741900) (lf 114362497499206) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 13872528070710259515480)) (node (node (lf 5301739535) (lf 92369446043676) (lf 5301739535) (lf 5301739535)) (node (lf 133053390676114) (lf 1004418177973239864) (lf 133053390676114) (lf 133053390676114)) (node (lf 135804250415303) (lf 9002920942854914785348) (lf 135804250415303) (lf 135804250415303)) (lf 1056891)) (node (node (lf 14429642887) (lf 9150449846254446313516) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150619963546) (lf 120955406614536) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1958119) (lf 3522845)) (node (node (lf 8117414157133615939724) (lf 131953878499386) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663171) (lf 9002857866071852417044) (lf 1663171) (lf 1663171)) (lf 16040911055) (lf 3490139))) (node (node (node (lf 7305658333200028598407) (lf 13087801408) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102815948431499) (lf 945837291984273428) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092566125297806) (lf 129756465823826) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 17249018041)) (node (node (lf 10035389073414974177288) (lf 7084387479601361141788) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 65424767508503) (lf 945863680263340100) (lf 65424767508503) (lf 65424767508503)) (node (lf 51133398278219) (lf 8117513262709334491216) (lf 51133398278219) (lf 51133398278219)) (lf 2056431)) (node (node (lf 14564139169) (lf 11677630510) (lf 14564139169) (lf 14564139169)) (node (lf 35738221912093) (lf 7674692286165279014920) (lf 35738221912093) (lf 35738221912093)) (lf 16644964520) (lf 3359023)) (node (node (lf 1564833) (lf 136353267253326) (lf 1564833) (lf 1564833)) (node (lf 5436399685) (lf 107763280150566) (lf 5436399685) (lf 5436399685)) (lf 1153054011731837136) (lf 3375473))) (node (node (node (lf 5033271307) (lf 16644595832) (lf 5033271307) (lf 5033271307)) (node (lf 12684992683) (lf 945860936517435434) (lf 12684992683) (lf 12684992683)) (node (lf 133605361377491) (lf 7969840217733447778360) (lf 133605361377491) (lf 133605361377491)) (lf 16846119099)) (node (node (lf 10134659219) (lf 6715389554328785485864) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 972888576562495562) (lf 66524816023607) (lf 66524816023607)) (lf 51133398294557) (lf 17249050873)) (node (node (lf 12550627475) (lf 12885426228) (lf 12550627475) (lf 12550627475)) (node (lf 864795044787617948) (lf 9003001974662858768392) (lf 864795044787617948) (lf 864795044787617948)) (lf 68727060930667) (lf 3440955)) (node (node (lf 10805813393) (lf 138555109113976) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233317385788735498) (lf 107764085456946) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 66528306159669) (lf 3539321)))) (node (node (node (node (lf 873778601320824964) (lf 878304193193394216) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 96218610196615) (lf 666609717040283660) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027366541) (lf 115461338054716) (lf 14027366541) (lf 14027366541)) (lf 7986667575)) (node (node (lf 10537246859) (lf 113259361976336) (lf 10537246859) (lf 10537246859)) (node (lf 8781505959233624260750) (lf 15839256684) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 7674728343549600366652) (lf 48933972254741) (lf 48933972254741)) (lf 141304224653501)) (node (node (lf 85771907383428) (lf 9298275998224501112872) (lf 85771907383428) (lf 85771907383428)) (node (lf 94905178124558541550665754) (lf 9002641686692668473352) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 106994141370981130044981282) (lf 3457297)) (node (node (lf 103914386186381) (lf 131953610063926) (lf 103914386186381) (lf 103914386186381)) (node (lf 869299194305118368) (lf 108861583835156) (lf 869299194305118368) (lf 869299194305118368)) (lf 7584211047) (lf 3244363))) (node (node (node (lf 1613957) (lf 878304194132918326) (lf 1613957) (lf 1613957)) (node (lf 12416524425) (lf 1062926485121916940) (lf 12416524425) (lf 12416524425)) (node (lf 114912858300615) (lf 129755660517446) (lf 114912858300615) (lf 114912858300615)) (lf 13872528070710259286072)) (node (node (lf 11745239183) (lf 94568469331996) (lf 11745239183) (lf 11745239183)) (node (lf 64325255864371) (lf 1062954527768805432) (lf 64325255864371) (lf 64325255864371)) (node (lf 8191327264458147414166) (lf 7969939303522319876164) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1007727)) (node (node (lf 14563860629) (lf 1135001672419541036) (lf 14563860629) (lf 14563860629)) (node (lf 35738222026797) (lf 8707664918298619166728) (lf 35738222026797) (lf 35738222026797)) (lf 16040911047) (lf 3522847)) (node (node (lf 270351) (lf 1116998268757901376) (lf 270351) (lf 270351)) (node (lf 11953940565910645915652) (lf 9002893894868871446548) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1974385) (lf 3277149))) (node (node (node (lf 1140924421) (lf 1135020368882270286) (lf 1140924421) (lf 1140924421)) (node (lf 837765199746654346) (lf 1062930883168428052) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7583965263) (lf 134154915053656) (lf 7583965263) (lf 7583965263)) (lf 8389615707)) (node (node (lf 114908697059469) (lf 864776895999770652) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802102669479) (lf 1062957277017636932) (lf 135802102669479) (lf 135802102669479)) (lf 138003542139091) (lf 2023647)) (node (node (lf 972878685320429716) (lf 136351119769646) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 68723570810909) (lf 7748515291257270468616) (lf 68723570810909) (lf 68723570810909)) (lf 7181262891) (lf 3162419)) (node (node (lf 1564827) (lf 16107044948) (lf 1564827) (lf 1564827)) (node (lf 5436399625) (lf 97867943788586) (lf 5436399625) (lf 5436399625)) (lf 7718199347) (lf 3482023))) (node (node (node (lf 11476770955) (lf 8855139796094808195088) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884139) (lf 14966784056) (lf 130304812884139) (lf 130304812884139)) (node (lf 981902380672499858) (lf 7305793459875714990136) (lf 981902380672499858) (lf 981902380672499858)) (lf 68727329366077)) (node (node (lf 12013723795) (lf 11274715176) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119913) (lf 972891875097378896) (lf 66524279119913) (lf 66524279119913)) (lf 1567303803656110108) (lf 17249018049)) (node (node (lf 14698373275) (lf 131948912214068) (lf 14698373275) (lf 14698373275)) (node (lf 1135011022429847708) (lf 101164465455116) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 13429734148749317144620) (lf 3375425)) (node (node (lf 12953329809) (lf 105015977697340) (lf 12953329809) (lf 12953329809)) (node (lf 15772377291) (lf 129754318340146) (lf 15772377291) (lf 15772377291)) (lf 66528306044981) (lf 3391869))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11544100996) (lf 630578720997998600) (lf 11544100996) (lf 11544100996)) (node (lf 14832771275) (lf 111063023042616) (lf 14832771275) (lf 14832771275)) (lf 112434528969722038816768052)) (node (node (lf 13624500363) (lf 819734300642934800) (lf 13624500363) (lf 13624500363)) (node (lf 1062952877763674252) (lf 13557555274) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327403610195) (lf 8707746009480191049784) (lf 64327403610195) (lf 64327403610195)) (lf 114852675792889672121417788)) (node (node (lf 7748434236364146507923) (lf 837761895305265192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639145) (lf 990907373118521426) (lf 12416639145) (lf 12416639145)) (lf 138553297944732) (lf 3195139)) (node (node (lf 51129237020685) (lf 16643981364) (lf 51129237020685) (lf 51129237020685)) (node (lf 516143) (lf 120955675049996) (lf 516143) (lf 516143)) (lf 132507057873069) (lf 3522881))) (node (node (node (lf 4630618117) (lf 11677491246) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583082487942) (lf 860288693293219852) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14832672909) (lf 108864805060676) (lf 14832672909) (lf 14832672909)) (lf 16577880279)) (node (node (lf 95118293049477) (lf 119856431841296) (lf 95118293049477) (lf 95118293049477)) (node (lf 92487031319405306755432466) (lf 882810542271004722) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135043605) (lf 7969885255928744820796) (lf 64327135043605) (lf 64327135043605)) (lf 139104127525053)) (node (node (lf 1237139) (lf 6863008545114027376684) (lf 1237139) (lf 1237139)) (node (lf 138001394393259) (lf 101164197019656) (lf 138001394393259) (lf 138001394393259)) (lf 1925315) (lf 3293461)) (node (node (lf 103914386137229) (lf 105565599039546) (lf 103914386137229) (lf 103914386137229)) (node (lf 1597507) (lf 129752305074196) (lf 1597507) (lf 1597507)) (lf 7449731119) (lf 3227987))) (node (node (node (lf 11208302727) (lf 927848738104918074) (lf 11208302727) (lf 11208302727)) (node (lf 32438747504683) (lf 801722103908155412) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405666967695) (lf 115462680232016) (lf 131405666967695) (lf 131405666967695)) (lf 16712130745)) (node (node (lf 13892706439) (lf 864776894657495068) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864341) (lf 945859282216828988) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973401685) (lf 9003002007648207601732) (lf 5973401685) (lf 5973401685)) (lf 115457138689183988937637950)) (node (node (lf 12416458901) (lf 819750793317351470) (lf 12416458901) (lf 12416458901)) (node (lf 68723570860085) (lf 7748461248061741924360) (lf 68723570860085) (lf 68723570860085)) (lf 16175128745) (lf 3195179)) (node (node (lf 188431) (lf 136352327729216) (lf 188431) (lf 188431)) (node (lf 127008023109831) (lf 7969939277134040809492) (lf 127008023109831) (lf 127008023109831)) (lf 13577380161132323242064) (lf 3342691))) (node (node (node (lf 11342520455) (lf 136352529055828) (lf 11342520455) (lf 11342520455)) (node (lf 1417261) (lf 1062940778773078054) (lf 1417261) (lf 1417261)) (node (lf 14027448465) (lf 7231952437086679138354) (lf 14027448465) (lf 14027448465)) (lf 16980599019)) (node (node (lf 936836693155233932) (lf 10469670940) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9076653869361651826838) (lf 945864779774967878) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 9224371956933029675210) (lf 2105473)) (node (node (lf 3959660571) (lf 12214255668) (lf 3959660571) (lf 3959660571)) (node (lf 103916399599773) (lf 7969885227341442498568) (lf 103916399599773) (lf 103916399599773)) (lf 16040943819) (lf 3359031)) (node (node (lf 1564815) (lf 136353804124246) (lf 1564815) (lf 1564815)) (node (lf 5973352457) (lf 114360618450986) (lf 5973352457) (lf 5973352457)) (lf 16577880275) (lf 3309941)))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (node (lf 1409156) (lf 882810539452432392) (lf 1409156) (lf 1409156)) (node (lf 15906463941) (lf 120958627840056) (lf 15906463941) (lf 15906463941)) (lf 138555110105330)) (node (node (lf 15944059559941) (lf 7084369458605781860368) (lf 15944059559941) (lf 15944059559941)) (node (lf 131403384971431) (lf 14966980688) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158341) (lf 8117459206319666413624) (lf 64327135158341) (lf 64327135158341)) (lf 139105067180253)) (node (node (lf 46732801187861) (lf 113260972589096) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711688377) (lf 1099000919121363032) (lf 16711688377) (lf 16711688377)) (lf 778319) (lf 3178761)) (node (node (lf 85837127663781805736280084) (lf 9150449851752004452406) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564847) (lf 7305739392490930634764) (lf 1564847) (lf 1564847)) (lf 16980517101) (lf 3260741))) (node (node (node (lf 1122437) (lf 113262784528436) (lf 1122437) (lf 1122437)) (node (lf 162730472685576) (lf 891789698409218060) (lf 162730472685576) (lf 162730472685576)) (node (lf 990906280788394124) (lf 120959433146436) (lf 990906280788394124) (lf 990906280788394124)) (lf 16577650871)) (node (node (lf 1140973579) (lf 6715371533333206204444) (lf 1140973579) (lf 1140973579)) (node (lf 102266796662930) (lf 1004411580903374904) (lf 102266796662930) (lf 102266796662930)) (node (lf 119311441748167) (lf 7969885260326791331908) (lf 119311441748167) (lf 119311441748167)) (lf 9445872513899808129212)) (node (node (lf 12282159251) (lf 102266124582956) (lf 12282159251) (lf 12282159251)) (node (lf 7010609527555859234970) (lf 114358336749576) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7315693637) (lf 3440925)) (node (node (lf 6936696433977169445004) (lf 1135009369000935482) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 680003) (lf 7231952420594004721684) (lf 680003) (lf 680003)) (lf 16175194287) (lf 3359067))) (node (node (node (lf 11208417415) (lf 13087752250) (lf 11208417415) (lf 11208417415)) (node (lf 102816082665643) (lf 891794096455729172) (lf 102816082665643) (lf 102816082665643)) (node (lf 131405532684431) (lf 134154378182736) (lf 131405532684431) (lf 131405532684431)) (lf 16712114361)) (node (node (lf 44531361882121) (lf 7084369465202851627036) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772796967) (lf 891820484734795844) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885015) (lf 9002956972751445442630) (lf 16711885015) (lf 16711885015)) (lf 2105567)) (node (node (lf 14564139157) (lf 102266258800686) (lf 14564139157) (lf 14564139157)) (node (lf 35738221977645) (lf 9002839845076273135624) (lf 35738221977645) (lf 35738221977645)) (lf 136355549855912) (lf 3375405)) (node (node (lf 1319067) (lf 117661569302606) (lf 1319067) (lf 1319067)) (node (lf 1035941177349128326) (lf 9003001981259928535060) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16175194321) (lf 3309933))) (node (node (node (lf 11342585993) (lf 14631329882) (lf 11342585993) (lf 11342585993)) (node (lf 59927477723149) (lf 860288695306485802) (lf 59927477723149) (lf 59927477723149)) (node (lf 50033618231379) (lf 7231970454783723536440) (lf 50033618231379) (lf 50033618231379)) (lf 16846315707)) (node (node (lf 3422724115) (lf 131951865233436) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813353) (lf 1099000917913403462) (lf 31339772813353) (lf 31339772813353)) (lf 9224371956382669815962) (lf 8658034801)) (node (node (lf 10537361547) (lf 12482723892) (lf 10537361547) (lf 10537361547)) (node (lf 139101174472877) (lf 8117513223126915891208) (lf 139101174472877) (lf 139101174472877)) (lf 15772246187) (lf 3178809)) (node (node (lf 4362346525) (lf 138553095848026) (lf 4362346525) (lf 4362346525)) (node (lf 12175256455500754599946) (lf 7453313361573549899818) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16309182643) (lf 3424633)))) (node (node (node (node (lf 1204363) (lf 981891931620196380) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 972852292678778888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906463885) (lf 108864268189756) (lf 15906463885) (lf 15906463885)) (lf 8121147479)) (node (node (lf 95117487743115) (lf 837748701165731856) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664260774) (lf 14765514844) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672078421) (lf 9002956965054864048184) (lf 64327672078421) (lf 64327672078421)) (lf 141304224719069)) (node (node (lf 83418980840616371454885892) (lf 119858042454056) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33539064487979) (lf 76974940848136) (lf 33539064487979) (lf 33539064487979)) (lf 876645) (lf 3375377)) (node (node (lf 86322065875085) (lf 1116992771199762486) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788228421268288241696) (lf 101165002326036) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1135039063399415980) (lf 3424585))) (node (node (node (lf 13221601413) (lf 1597492) (lf 13221601413) (lf 13221601413)) (node (lf 1384615) (lf 945832893937762316) (lf 1384615) (lf 1384615)) (node (lf 1695823) (lf 115462009143366) (lf 1695823) (lf 1695823)) (lf 13872528070710259515448)) (node (node (lf 5301985295) (lf 9150341751067296202780) (lf 5301985295) (lf 5301985295)) (node (lf 1089973376620322962) (lf 972882535221231672) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 119311441649815) (lf 7969930296323065118788) (lf 119311441649815) (lf 119311441649815)) (lf 1056887)) (node (node (lf 14429905047) (lf 113261241024556) (lf 14429905047) (lf 14429905047)) (node (lf 9224227823600260169882) (lf 129751499767816) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 2023655) (lf 3359007)) (node (node (lf 8117414155484147122316) (lf 138550948364346) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728707) (lf 7748515297854340235284) (lf 1728707) (lf 1728707)) (lf 16040911023) (lf 3539291))) (node (node (node (lf 1122313) (lf 981897981551394894) (lf 1122313) (lf 1122313)) (node (lf 129205167038635) (lf 1004418175557320724) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092566125265038) (lf 134154512400466) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16711884985)) (node (node (lf 10035389081661512728588) (lf 837755298235498524) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 93696104730989123407855638) (lf 1004418178778546244) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626206978123) (lf 8117540285406610391122) (lf 67626206978123) (lf 67626206978123)) (lf 2056415)) (node (node (lf 14564139145) (lf 117659421818926) (lf 14564139145) (lf 14564139145)) (node (lf 68723839311917) (lf 7969840191345168711688) (lf 68723839311917) (lf 68723839311917)) (lf 1925227) (lf 3408175)) (node (node (lf 1826977) (lf 138552290541646) (lf 1826977) (lf 1826977)) (node (lf 5973270597) (lf 114360350015526) (lf 5973270597) (lf 5973270597)) (lf 1990771) (lf 3408241))) (node (node (node (lf 5033517067) (lf 16913031292) (lf 5033517067) (lf 5033517067)) (node (lf 11611234445) (lf 1062942977796333610) (lf 11611234445) (lf 11611234445)) (node (lf 133605092909203) (lf 8117414170323392626744) (lf 133605092909203) (lf 133605092909203)) (lf 9298289549712696230074)) (node (node (lf 10403094675) (lf 9150359772062875484200) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136297) (lf 990902975072010314) (lf 66524279136297) (lf 66524279136297)) (lf 68725718605853) (lf 17249050865)) (node (node (lf 14698111123) (lf 1135012667535654964) (lf 14698111123) (lf 14698111123)) (node (lf 1135012671898730668) (lf 81373255860236) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 68727060930661) (lf 3506491)) (node (node (lf 12953329821) (lf 105013293342740) (lf 12953329821) (lf 12953329821)) (node (lf 14698537163) (lf 108863597101106) (lf 14698537163) (lf 14698537163)) (lf 68727329415253) (lf 3187075)))) (node (node (node (node (lf 872488965) (lf 1135014319756378152) (lf 872488965) (lf 872488965)) (node (lf 100616656707719) (lf 747674510333100044) (lf 100616656707719) (lf 100616656707719)) (node (lf 15906611409) (lf 118759872987196) (lf 15906611409) (lf 15906611409)) (lf 16712130803)) (node (node (lf 95117487743109) (lf 9664364560) (lf 95117487743109) (lf 95117487743109)) (node (lf 1466419) (lf 15838576735) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 7969876248729490063420) (lf 64327403610133) (lf 64327403610133)) (lf 141304224522429)) (node (node (lf 1237015) (lf 95669054717996) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 81372987424776) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1925351) (lf 3490065)) (node (node (lf 121506572230797) (lf 136351656640566) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027620231151800) (lf 114359142055956) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7584211023) (lf 3260747))) (node (node (node (lf 2617319431) (lf 107214598209590) (lf 2617319431) (lf 2617319431)) (node (lf 1515689) (lf 1098983321835044876) (lf 1515689) (lf 1515689)) (node (lf 131405666967755) (lf 134153707094086) (lf 131405666967755) (lf 131405666967755)) (lf 13872528070710125068344)) (node (node (lf 13892722831) (lf 95667980976156) (lf 13892722831) (lf 13892722831)) (node (lf 64325524299827) (lf 1098983324787834936) (lf 64325524299827) (lf 64325524299827)) (node (lf 9076798002144061571222) (lf 8117513256112264724548) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1007711)) (node (node (lf 12416376969) (lf 117659287601196) (lf 12416376969) (lf 12416376969)) (node (lf 35738222026781) (lf 6936804508817045258248) (lf 35738222026781) (lf 35738222026781)) (lf 16040911015) (lf 3162407)) (node (node (lf 778273) (lf 1135012667535818816) (lf 778273) (lf 778273)) (node (lf 13222035588) (lf 7748524305053594992660) (lf 13222035588) (lf 13222035588)) (lf 70926084186193) (lf 3318163))) (node (node (node (lf 2751602697) (lf 119859854393428) (lf 2751602697) (lf 2751602697)) (node (lf 1053944579064430763) (lf 1099000914557960212) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 5436465169) (lf 129757136912476) (lf 5436465169) (lf 5436465169)) (lf 8389615675)) (node (node (lf 88520417976457) (lf 105563585773596) (lf 88520417976457) (lf 88520417976457)) (node (lf 135801968418983) (lf 1062957271447494724) (lf 135801968418983) (lf 135801968418983)) (lf 121510733439131) (lf 2023615)) (node (node (lf 972878684649324680) (lf 138550143057966) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 68723570745373) (lf 7969876220142187741192) (lf 68723570745373) (lf 68723570745373)) (lf 16040960235) (lf 3227955)) (node (node (lf 1826971) (lf 16643981396) (lf 1826971) (lf 1826971)) (node (lf 5973270537) (lf 101166478721066) (lf 5973270537) (lf 5973270537)) (lf 16577896691) (lf 3506545))) (node (node (node (lf 11476787339) (lf 92368640737296) (lf 11476787339) (lf 11476787339)) (node (lf 12684992653) (lf 12819333180) (lf 12684992653) (lf 12684992653)) (node (lf 1089988771729391762) (lf 7674728341350577111096) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 68727329235005)) (node (node (lf 14161207443) (lf 7084369471799921393704) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023593) (lf 990906273606893648) (lf 66524816023593) (lf 66524816023593)) (lf 16980353243) (lf 17248952513)) (node (node (lf 8043618171440365453450) (lf 138546787287092) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1135012671898615964) (lf 103363488743436) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 13429788193594314407980) (lf 3408193)) (node (node (lf 319523) (lf 107764958093380) (lf 319523) (lf 319523)) (node (lf 14698504331) (lf 134152364916786) (lf 14698504331) (lf 14698504331)) (lf 66528305913909) (lf 3416479))))) (node (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 1409192) (lf 666607518017028104) (lf 1409192) (lf 1409192)) (node (lf 15906513099) (lf 114361557975096) (lf 15906513099) (lf 15906513099)) (lf 112434676543674628493180980)) (node (node (lf 7453250302387237781643) (lf 864770297587728400) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 13556768842) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 9002893914660080746552) (lf 51132995625029) (lf 51132995625029)) (lf 139105067245805)) (node (node (lf 1220629) (lf 864783493069537320) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 1099000918718709842) (lf 16711622839) (lf 16711622839)) (lf 1826911) (lf 3285391)) (node (node (lf 51131384569877) (lf 16912449588) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581247) (lf 129751768203276) (lf 1581247) (lf 1581247)) (lf 16980484331) (lf 3547567))) (node (node (node (lf 4630683653) (lf 13087653934) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981128999046) (lf 846753702135431180) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15906414733) (lf 114362363281476) (lf 15906414733) (lf 15906414733)) (lf 16577880247)) (node (node (lf 10537246853) (lf 131951059927056) (lf 10537246853) (lf 10537246853)) (node (lf 102816619585683) (lf 972875382422962226) (lf 102816619585683) (lf 102816619585683)) (node (lf 65426781003847) (lf 8117459208518689669180) (lf 65426781003847) (lf 65426781003847)) (lf 9445872513900345131228)) (node (node (lf 1237127) (lf 7084369473998944649260) (lf 1237127) (lf 1237127)) (node (lf 138001394393243) (lf 103363220307976) (lf 138001394393243) (lf 138001394393243)) (lf 1990851) (lf 3326229)) (node (node (lf 121506572181645) (lf 9298023806540972556346) (lf 121506572181645) (lf 121506572181645)) (node (lf 565315) (lf 134150351650836) (lf 565315) (lf 565315)) (lf 16175194347) (lf 3277139))) (node (node (node (lf 13355786375) (lf 107214866645050) (lf 13355786375) (lf 13355786375)) (node (lf 32438613270539) (lf 846758100181942292) (lf 32438613270539) (lf 32438613270539)) (node (lf 131405532717255) (lf 118761215164496) (lf 131405532717255) (lf 131405532717255)) (lf 17249018101)) (node (node (lf 13892968591) (lf 85767544537116) (lf 13892968591) (lf 13892968591)) (node (lf 64325524299797) (lf 972880879981101116) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526426882133) (lf 7969930297422576746566) (lf 66526426882133) (lf 66526426882133)) (lf 2105595)) (node (node (lf 14563942549) (lf 11677368366) (lf 14563942549) (lf 14563942549)) (node (lf 33539064438813) (lf 7969822176946659196936) (lf 33539064438813) (lf 33539064438813)) (lf 16711999657) (lf 3244331)) (node (node (lf 778263) (lf 138551351017536) (lf 778263) (lf 778263)) (node (lf 118211393151111) (lf 8117513229723985657876) (lf 118211393151111) (lf 118211393151111)) (lf 1657395039200723024) (lf 3178861))) (node (node (node (lf 9731907717) (lf 138551552344148) (lf 9731907717) (lf 9731907717)) (node (lf 33538124898317) (lf 1099000915765919782) (lf 33538124898317) (lf 33538124898317)) (node (lf 16174948497) (lf 7231970451485188653106) (lf 16174948497) (lf 16174948497)) (lf 16980599003)) (node (node (lf 936836693155233928) (lf 1134992876326518812) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9076653868811560468630) (lf 972886377539240006) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8191345281055680184474) (lf 8658067577)) (node (node (lf 6107144219) (lf 1080963973643681844) (lf 6107144219) (lf 6107144219)) (node (lf 139100906021037) (lf 9002902895471056437256) (lf 139100906021037) (lf 139100906021037)) (lf 16040943787) (lf 3424567)) (node (node (lf 1826959) (lf 138552827412566) (lf 1826959) (lf 1826959)) (node (lf 1477229061658427400) (lf 118758665027626) (lf 1477229061658427400) (lf 1477229061658427400)) (lf 16577880243) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 3539327) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 882780300131205128) (lf 1368103) (lf 1368103)) (node (lf 13624713357) (lf 129754720993336) (lf 13624713357) (lf 13624713357)) (lf 16645005554)) (node (node (lf 24740957921293) (lf 819734302656217104) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384971407) (lf 14094426194) (lf 131403384971407) (lf 131403384971407)) (node (lf 46734814781461) (lf 8707755016679445807160) (lf 46734814781461) (lf 46734814781461)) (lf 139105067180221)) (node (node (lf 10182836931262867980292) (lf 11274977320) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16711622825) (lf 1062970465587028060) (lf 16711622825) (lf 16711622825)) (lf 1827035) (lf 3178765)) (node (node (lf 85837127663781805736280076) (lf 9298023804341949300790) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1581121) (lf 91269397528596) (lf 1581121) (lf 1581121)) (lf 139104396091565) (lf 3293509))) (node (node (node (lf 13221568645) (lf 13086916660) (lf 13221568645) (lf 13221568645)) (node (lf 1333096278779019272) (lf 909804096918732812) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1062963874826322060) (lf 129755526299716) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 9150697582724241866934)) (node (node (lf 1140973575) (lf 6862945485923151052828) (lf 1140973575) (lf 1140973575)) (node (lf 133053390700723) (lf 909832140437930040) (lf 133053390700723) (lf 133053390700723)) (node (lf 135804250415315) (lf 8117459212916736180292) (lf 135804250415315) (lf 135804250415315)) (lf 9335178535360133824700)) (node (node (lf 14429642899) (lf 864785692092792876) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029098) (lf 115457848393736) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7852564549) (lf 3473693)) (node (node (lf 8117288054694580748428) (lf 117660227125306) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1614019) (lf 7748461254658811691028) (lf 1614019) (lf 1614019)) (lf 16040943823) (lf 3391835))) (node (node (node (lf 13355901063) (lf 1116999922454822970) (lf 13355901063) (lf 13355901063)) (node (lf 96218878664843) (lf 909808494965243924) (lf 96218878664843) (lf 96218878664843)) (node (lf 8781650092566125297862) (lf 118761349382226) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 136905641107641)) (node (node (lf 10035172900632860393480) (lf 100066027552796) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772698647) (lf 909834883244310596) (lf 31339772698647) (lf 31339772698647)) (node (lf 16644776150) (lf 9002983994349209714758) (lf 16644776150) (lf 16644776150)) (lf 2105535)) (node (node (lf 12416458889) (lf 105564793733166) (lf 12416458889) (lf 12416458889)) (node (lf 35738221977629) (lf 7231970428395444469768) (lf 35738221977629) (lf 35738221977629)) (lf 16108011688) (lf 3391789)) (node (node (lf 1319063) (lf 119860592590926) (lf 1319063) (lf 1319063)) (node (lf 1035945575395639430) (lf 97867675353126) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16175177937) (lf 3342701))) (node (node (node (lf 756683911430455428) (lf 1135026965952036954) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1351112876580225036) (lf 860290894329774122) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 102158438020456222141603906) (lf 7305757431078695960632) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16846250203)) (node (node (lf 5570207763) (lf 138548935098396) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136309) (lf 936859779543466058) (lf 66524279136309) (lf 66524279136309)) (lf 1810525) (lf 8658034753)) (node (node (lf 12550643867) (lf 1135009369000722484) (lf 12550643867) (lf 12550643867)) (node (lf 139101174472861) (lf 9002956938666584981512) (lf 139101174472861) (lf 139101174472861)) (lf 9224444023324234301610) (lf 3359035)) (node (node (lf 4362346513) (lf 136355548954736) (lf 4362346513) (lf 4362346513)) (node (lf 12175328513094792527882) (lf 101167015591986) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 9224480056519836713138) (lf 3449251)))) (node (node (node (node (lf 1597579) (lf 13087506460) (lf 1597579) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 990866691188293640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14832771269) (lf 111063291478076) (lf 14832771269) (lf 14832771269)) (lf 8121147447)) (node (node (lf 9731940491) (lf 105562780467216) (lf 9731940491) (lf 9731940491)) (node (lf 1071961176664260750) (lf 14764728412) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133264076821) (lf 9003002001051137835064) (lf 51133264076821) (lf 51133264076821)) (lf 141304224719037)) (node (node (lf 10537312403) (lf 131952670539816) (lf 10537312403) (lf 10537312403)) (node (lf 32439015923739) (lf 6567671468958578475016) (lf 32439015923739) (lf 32439015923739)) (lf 942183) (lf 3408145)) (node (node (lf 103914386186389) (lf 117659958689846) (lf 103914386186389) (lf 103914386186389)) (node (lf 11806492703664705601568) (lf 103364025614356) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 1957999) (lf 3490121))) (node (node (node (lf 1220741) (lf 138546787147828) (lf 1220741) (lf 1220741)) (node (lf 12416524455) (lf 972854491702034444) (lf 12416524455) (lf 12416524455)) (node (lf 44535523139655) (lf 118760544075846) (lf 44535523139655) (lf 44535523139655)) (lf 113643749955258445950812216)) (node (node (lf 9731956875) (lf 9297915703657241051164) (lf 9731956875) (lf 9731956875)) (node (lf 33538930286643) (lf 1004421476508172344) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804116164807) (lf 8117504248913009967172) (lf 135804116164807) (lf 135804116164807)) (lf 1056879)) (node (node (lf 10134659209) (lf 11543412780) (lf 10134659209) (lf 10134659209)) (node (lf 1548349) (lf 134149546344456) (lf 1548349) (lf 1548349)) (lf 1892551) (lf 3473695)) (node (node (lf 8117414157133615890572) (lf 113262583201856) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613893) (lf 7969876226739257507860) (lf 1613893) (lf 1613893)) (lf 16040714415) (lf 3178845))) (node (node (node (lf 22541129293831) (lf 13826023502) (lf 22541129293831) (lf 22541129293831)) (node (lf 102816082649227) (lf 972858889748545556) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 120960775323736) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9445854497302812229816)) (node (node (lf 10035389081661512728584) (lf 102265050841116) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 93696104730989123407757334) (lf 972885278027612228) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 9003002015344788996178) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2056383)) (node (node (lf 828750302433935496) (lf 119858445107246) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 68723839311901) (lf 8117414143935113560072) (lf 68723839311901) (lf 68723839311901)) (lf 7315742795) (lf 3506479)) (node (node (lf 1269911) (lf 14362001492) (lf 1269911) (lf 1269911)) (node (lf 4765294601) (lf 129753513033766) (lf 4765294601) (lf 4765294601)) (lf 7852679251) (lf 3441009))) (node (node (node (lf 9597722763) (lf 1135043458626453624) (lf 9597722763) (lf 9597722763)) (node (lf 15906218155) (lf 12819251250) (lf 15906218155) (lf 15906218155)) (node (lf 133605361344659) (lf 8707709980683172020280) (lf 133605361344659) (lf 133605361344659)) (lf 2072701)) (node (node (lf 12013707411) (lf 95668786282536) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542185) (lf 1062960569982378058) (lf 35737953542185) (lf 35737953542185)) (lf 68725718556701) (lf 17249050817)) (node (node (lf 12550627467) (lf 13825065012) (lf 12550627467) (lf 12550627467)) (node (lf 1135012671898730652) (lf 93467883945996) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 68727060930605) (lf 3522875)) (node (node (lf 1319057) (lf 105015306608690) (lf 1319057) (lf 1319057)) (node (lf 15772278987) (lf 114361155321906) (lf 15772278987) (lf 15772278987)) (lf 68727597867093) (lf 3219847)))) (node (node (node (node (lf 1409359877) (lf 878304193461829676) (lf 1409359877) (lf 1409359877)) (node (lf 127005875314855) (lf 765688908842614796) (lf 127005875314855) (lf 127005875314855)) (node (lf 14832771213) (lf 120958896275516) (lf 14832771213) (lf 14832771213)) (lf 16712130791)) (node (node (lf 9731940485) (lf 1116971880478834704) (lf 9731940485) (lf 9731940485)) (node (lf 32439284441139) (lf 16376127604) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045637) (lf 8117450201319434911804) (lf 64327672045637) (lf 64327672045637)) (lf 139104664527069)) (node (node (lf 3691175955) (lf 819749693805723692) (lf 3691175955) (lf 3691175955)) (node (lf 103916399648939) (lf 93467615510536) (lf 103916399648939) (lf 103916399648939)) (lf 1990887) (lf 3522833)) (node (node (lf 121508719730843) (lf 9298276005921082507318) (lf 121508719730843) (lf 121508719730843)) (node (lf 9445602264933595545760) (lf 115458653700116) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 7584210991) (lf 3293515))) (node (node (node (lf 4765048839) (lf 13087719478) (lf 4765048839) (lf 4765048839)) (node (lf 1384585) (lf 12819005460) (lf 1384585) (lf 1384585)) (node (lf 114912858300559) (lf 114362765934666) (lf 114912858300559) (lf 114912858300559)) (lf 16712130805)) (node (node (lf 11745222795) (lf 9297942725255005323292) (lf 11745222795) (lf 11745222795)) (node (lf 64324987412501) (lf 1099000916973879352) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061472918) (lf 9002956971651933814852) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 974959)) (node (node (lf 14563860617) (lf 119858310889516) (lf 14563860617) (lf 14563860617)) (node (lf 68723839311931) (lf 7231952413996934955016) (lf 68723839311931) (lf 68723839311931)) (lf 16577781959) (lf 3211559)) (node (node (lf 221207) (lf 117660629778496) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 9002902902068126203924) (lf 1630279) (lf 1630279)) (lf 13577380161132323242064) (lf 3514795))) (node (node (node (lf 9740061023700435124228) (lf 688163) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1053937981860438154) (lf 12819152934) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 62127843434513) (lf 134155183489116) (lf 62127843434513) (lf 62127843434513)) (lf 8255266875)) (node (node (lf 720655664502898824) (lf 9150449837458353291292) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7010591510958326464662) (lf 1098986074036666436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 138003407855819) (lf 1958111)) (node (node (lf 972878685320429704) (lf 837769590141796404) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115557187757) (lf 8117450172732132589576) (lf 106115557187757) (lf 106115557187757)) (lf 16846266603) (lf 3309875)) (node (node (lf 1237135) (lf 16912449620) (lf 1237135) (lf 1237135)) (node (lf 5973352517) (lf 103365502009386) (lf 5973352517) (lf 5973352517)) (lf 16846332147) (lf 3539313))) (node (node (node (lf 13624270987) (lf 7084324422609508073488) (lf 13624270987) (lf 13624270987)) (node (lf 15906349229) (lf 13154902084) (lf 15906349229) (lf 15906349229)) (node (lf 1089990970752647314) (lf 7748515317645549535288) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 68726792364093)) (node (node (lf 12013756563) (lf 819747496795750440) (lf 12013756563) (lf 12013756563)) (node (lf 11511308765289750364200) (lf 1099000918584492112) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 14832853149) (lf 1157563659344281792)) (node (node (lf 1286173) (lf 14362001460) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 107761535320076) (lf 532543) (lf 532543)) (lf 13429788191944845590572) (lf 3440961)) (node (node (lf 352291) (lf 115461539487826) (lf 352291) (lf 352291)) (node (lf 129207314800843) (lf 103366441533496) (lf 129207314800843) (lf 129207314800843)) (lf 68727329169461) (lf 3441021))))) (node (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 11544100996) (lf 12818907144) (lf 11544100996) (lf 11544100996)) (node (lf 14027415693) (lf 115461069619256) (lf 14027415693) (lf 14027415693)) (lf 139104933028083)) (node (node (lf 1155085) (lf 79170474770448) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594852366) (lf 13960208464) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672045651) (lf 7674737348549831868472) (lf 64327672045651) (lf 64327672045651)) (lf 139105067245789)) (node (node (lf 29139004465171) (lf 105564391079976) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526441) (lf 990910671653404760) (lf 12953526441) (lf 12953526441)) (lf 778331) (lf 3293443)) (node (node (lf 51131384569869) (lf 864791189650931766) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564859) (lf 134149814779916) (lf 1564859) (lf 1564859)) (lf 139104127639725) (lf 3178821))) (node (node (node (lf 9463472261) (lf 107214597963828) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 882810539720867852) (lf 1384489) (lf 1384489)) (node (lf 15906611341) (lf 115461874925636) (lf 15906611341) (lf 15906611341)) (lf 16577781975)) (node (node (lf 11611119757) (lf 136349106503696) (lf 11611119757) (lf 11611119757)) (node (lf 133602945163411) (lf 1004421476105519154) (lf 133602945163411) (lf 133602945163411)) (node (lf 103367511432038939215151126) (lf 9002902924058358759484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9445872513900345131196)) (node (node (lf 1499287) (lf 819749695819005996) (lf 1499287) (lf 1499287)) (node (lf 102816351084699) (lf 107761266884616) (lf 102816351084699) (lf 102816351084699)) (lf 133056612319426) (lf 3375389)) (node (node (lf 121508719730837) (lf 113262180548666) (lf 121508719730837) (lf 121508719730837)) (node (lf 581699) (lf 7674647256766074994708) (lf 581699) (lf 581699)) (lf 16175194343) (lf 3408215))) (node (node (node (lf 11208351879) (lf 963877535123947578) (lf 11208351879) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 882786897200971796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113813078204559) (lf 120960238452816) (lf 113813078204559) (lf 113813078204559)) (lf 141303956283609)) (node (node (lf 7600842263877932630150) (lf 10469408796) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11363716799950966136882) (lf 990895278490615868) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120901719) (lf 7969939304621831503942) (lf 8120901719) (lf 8120901719)) (lf 2105591)) (node (node (lf 12416360585) (lf 1135002771930906670) (lf 12416360585) (lf 12416360585)) (node (lf 68723570860077) (lf 8117396129536604045320) (lf 68723570860077) (lf 68723570860077)) (lf 16712081577) (lf 3309867)) (node (node (lf 778255) (lf 9298276011418640646208) (lf 778255) (lf 778255)) (node (lf 1035945575865442498) (lf 9002956945263654748180) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1657395039200706640) (lf 3244397))) (node (node (node (lf 92918464454789) (lf 14362894422) (lf 92918464454789) (lf 92918464454789)) (node (lf 59927477723179) (lf 12819185706) (lf 59927477723179) (lf 59927477723179)) (node (lf 131955422773392) (lf 7305757427780161077298) (lf 131955422773392) (lf 131955422773392)) (lf 16980598971)) (node (node (lf 936836693155217544) (lf 117658213859356) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1515577) (lf 990900776048754758) (lf 1515577) (lf 1515577)) (lf 9224371956933029675162) (lf 8658067569)) (node (node (lf 6107389979) (lf 1135007169977434164) (lf 6107389979) (lf 6107389979)) (node (lf 139100906021021) (lf 7969930263337716285448) (lf 139100906021021) (lf 139100906021021)) (lf 16846250187) (lf 3506487)) (node (node (lf 8191210140627507527822) (lf 131956025983066) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1477229061658411016) (lf 129753781469226) (lf 1477229061658411016) (lf 1477229061658411016)) (lf 16846315731) (lf 3375481)))) (node (node (node (node (lf 1204359) (lf 13087408144) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 891787499385962504) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906611403) (lf 134152767569976) (lf 15906611403) (lf 15906611403)) (lf 16913441010)) (node (node (lf 9887652990688889487364) (lf 100065222246416) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403384938639) (lf 14966997074) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135158293) (lf 9002902921859335503928) (lf 64327135158293) (lf 64327135158293)) (lf 139105067049149)) (node (node (lf 10182981046450943836164) (lf 1116985074618368040) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1116998273120780456) (lf 1099008064269221996) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 1827031) (lf 3293453)) (node (node (lf 85837127663780156267462668) (lf 113261912113206) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806208975238779568160) (lf 93468420816916) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16175177901) (lf 3342661))) (node (node (node (lf 10000375941) (lf 426019) (lf 10000375941) (lf 10000375941)) (node (lf 12416524455) (lf 936825694683004940) (lf 12416524455) (lf 12416524455)) (node (lf 1062970471896088716) (lf 134153572876356) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 2039929)) (node (node (lf 3154255887) (lf 7084306414808068325404) (lf 3154255887) (lf 3154255887)) (node (lf 133053122240658) (lf 945860937456959544) (lf 133053122240658) (lf 133053122240658)) (node (lf 119311441748119) (lf 9002902928456405270596) (lf 119311441748119) (lf 119311441748119)) (lf 9445872510601273245884)) (node (node (lf 12282159239) (lf 105564659515436) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029082) (lf 118756383326216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 6912794663) (lf 3490077)) (node (node (lf 8117414157133615939732) (lf 119859250413626) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630403) (lf 9002839851673342902292) (lf 1630403) (lf 1630403)) (lf 16040943791) (lf 3473755))) (node (node (node (lf 13356032135) (lf 1135014320964337722) (lf 13356032135) (lf 13356032135)) (node (lf 129204361732267) (lf 936830092729516052) (lf 129204361732267) (lf 129204361732267)) (node (lf 8191291231262545068174) (lf 120960372670546) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17249018073)) (node (node (lf 82209907356971112272592904) (lf 9150404801462079504412) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 65424767508519) (lf 936856481008582724) (lf 65424767508519) (lf 65424767508519)) (node (lf 1794139) (lf 9003002008747719229510) (lf 1794139) (lf 1794139)) (lf 2056439)) (node (node (lf 14563942537) (lf 113261375242286) (lf 14563942537) (lf 14563942537)) (node (lf 68723839311925) (lf 7305757404690416893960) (lf 68723839311925) (lf 68723839311925)) (lf 16644882600) (lf 3457325)) (node (node (lf 1319055) (lf 131955220676686) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 103365233573926) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 17248952529) (lf 3285391))) (node (node (node (lf 2885787659) (lf 16107724912) (lf 2885787659) (lf 2885787659)) (node (lf 11068532865973856059404) (lf 882810541734133802) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 102158438020456222074355730) (lf 7748479288848530505784) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16846250171)) (node (node (lf 5570453523) (lf 774711498374479912) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558569) (lf 945866978798223434) (lf 35737953558569) (lf 35737953558569)) (lf 68725718605909) (lf 8657969217)) (node (node (lf 14698127515) (lf 105558753935412) (lf 14698127515) (lf 14698127515)) (node (lf 139100905906333) (lf 9002983960264349253640) (lf 139100905906333) (lf 139100905906333)) (lf 1941613) (lf 3391803)) (node (node (lf 1319069) (lf 138554572243056) (lf 1319069) (lf 1319069)) (node (lf 12175328519691862294538) (lf 103366038880306) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 2007157) (lf 3506553)))) (node (node (node (node (lf 1597587) (lf 1135014318951071772) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 1062924286098661384) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906513093) (lf 114361826410556) (lf 15906513093) (lf 15906513093)) (lf 7986798679)) (node (node (lf 95118293049483) (lf 9150449830861283524624) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664227982) (lf 14967079004) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610181) (lf 7305793462074738245692) (lf 64327403610181) (lf 64327403610181)) (lf 141304224653533)) (node (node (lf 10537312389) (lf 136350717116456) (lf 10537312389) (lf 10537312389)) (node (lf 94902964506261946789871642) (lf 6789032397843495747592) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 942187) (lf 3440913)) (node (node (lf 121506572230805) (lf 119858981978166) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705568800) (lf 107762072190996) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 7584211051) (lf 3162443))) (node (node (node (lf 13221666949) (lf 138551552344116) (lf 13221666949) (lf 13221666949)) (node (lf 11342766217) (lf 990868890211549196) (lf 11342766217) (lf 11342766217)) (node (lf 100949364644900102929432590) (lf 120959567364166) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13872496543863466033208)) (node (node (lf 9731956871) (lf 774704903452196892) (lf 9731956871) (lf 9731956871)) (node (lf 31339638579221) (lf 990896933730746424) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061571270) (lf 9002947964452679057476) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1056863)) (node (node (lf 12416376981) (lf 1116987273641623596) (lf 12416376981) (lf 12416376981)) (node (lf 35738222026805) (lf 6936777487219280986120) (lf 35738222026805) (lf 35738222026805)) (lf 1892519) (lf 3490079)) (node (node (lf 270363) (lf 12885590080) (lf 270363) (lf 270363)) (node (lf 6778691653) (lf 8117450179329202356244) (lf 6778691653) (lf 6778691653)) (lf 8855513644349823500462) (lf 3244381))) (node (node (node (lf 1140924423) (lf 1117005970372755534) (lf 1140924423) (lf 1140924423)) (node (lf 129205167055019) (lf 990873288258060308) (lf 129205167055019) (lf 129205167055019)) (node (lf 1712209) (lf 129756868477016) (lf 1712209) (lf 1712209)) (lf 2056315)) (node (node (lf 10035389081661512712200) (lf 9297996768450533867548) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 101717107859607) (lf 990899676537126980) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357895706) (lf 9003002018643323879512) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2023663)) (node (node (lf 972865490509791368) (lf 131953073193006) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 68723570810925) (lf 9002857859474782650376) (lf 68723570810925) (lf 68723570810925)) (lf 7315742763) (lf 3522863)) (node (node (lf 1269903) (lf 14630469716) (lf 1269903) (lf 1269903)) (node (lf 5973352519) (lf 134151559610406) (lf 5973352519) (lf 5973352519)) (lf 7852679219) (lf 3457393))) (node (node (node (lf 10403029131) (lf 85771570872336) (lf 10403029131) (lf 10403029131)) (node (lf 103915460059277) (lf 12819300408) (lf 103915460059277) (lf 103915460059277)) (node (lf 1089990970954113218) (lf 9002857885863061717048) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 68727329366109)) (node (node (lf 14161191059) (lf 92364614303784) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023605) (lf 1004418179583852624) (lf 66524816023605) (lf 66524816023605)) (lf 1567320846287716436) (lf 17249018097)) (node (node (lf 14698111115) (lf 688180) (lf 14698111115) (lf 14698111115)) (node (lf 9298023808194401632412) (lf 97865930522636) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 13429788193594314408036) (lf 3350935)) (node (node (lf 1581217) (lf 105015709261880) (lf 1581217) (lf 1581217)) (node (lf 13893197963) (lf 118759201898546) (lf 13893197963) (lf 13893197963)) (lf 68727597867061) (lf 3375485)))) (node (node (node (node (lf 4630585349) (lf 13087637548) (lf 4630585349) (lf 4630585349)) (node (lf 100617059360903) (lf 12818939916) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906513037) (lf 129754989428796) (lf 15906513037) (lf 15906513037)) (lf 16712130775)) (node (node (lf 10537279629) (lf 1134986279256752144) (lf 10537279629) (lf 10537279629)) (node (lf 63225878470707) (lf 16375513183) (lf 63225878470707) (lf 63225878470707)) (node (lf 51132995510293) (lf 9002893916859104002108) (lf 51132995510293) (lf 51132995510293)) (lf 139104664527037)) (node (node (lf 3691175943) (lf 864785690750517292) (lf 3691175943) (lf 3691175943)) (node (lf 103916399648923) (lf 6567806576947399835656) (lf 103916399648923) (lf 103916399648923)) (lf 1892547) (lf 3178773)) (node (node (lf 121506840682645) (lf 864793388674187322) (lf 121506840682645) (lf 121506840682645)) (node (lf 1153027620231151776) (lf 118757188632596) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 7449960527) (lf 3359055))) (node (node (node (lf 9597689991) (lf 1116999922186387510) (lf 9597689991) (lf 9597689991)) (node (lf 12416524425) (lf 9932890132) (lf 12416524425) (lf 12416524425)) (node (lf 131405666967751) (lf 118760812511306) (lf 131405666967751) (lf 131405666967751)) (lf 136905775554777)) (node (node (lf 13892706443) (lf 819740897712701468) (lf 13892706443) (lf 13892706443)) (node (lf 33538930286613) (lf 882808887433527356) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798001593970114710) (lf 8117540277710028996676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 974943)) (node (node (lf 14564139159) (lf 131952938975276) (lf 14564139159) (lf 14564139159)) (node (lf 33539064504365) (lf 7305739390291907379208) (lf 33539064504365) (lf 33539064504365)) (lf 15503777959) (lf 3424553)) (node (node (lf 221199) (lf 119859653066816) (lf 221199) (lf 221199)) (node (lf 5839118407) (lf 7969903248337021779988) (lf 5839118407) (lf 5839118407)) (lf 1657395039200723052) (lf 3162467))) (node (node (node (lf 9731907719) (lf 688195) (lf 9731907719) (lf 9731907719)) (node (lf 1053944578930204810) (lf 1004403883113906214) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 7583965201) (lf 134156257230956) (lf 7583965201) (lf 7583965201)) (lf 8255135803)) (node (node (lf 7674566190327676371080) (lf 9298023790048298139676) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9076653869361651925158) (lf 1099000917779185732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 120410684874907) (lf 1958079)) (node (node (lf 972878685320413320) (lf 864791188308672564) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115557187741) (lf 9002893888271801679880) (lf 106115557187741) (lf 106115557187741)) (lf 15906726091) (lf 3375413)) (node (node (lf 1564823) (lf 119861129461846) (lf 1564823) (lf 1564823)) (node (lf 5436383241) (lf 107763548586026) (lf 5436383241) (lf 5436383241)) (lf 16443662547) (lf 3178869))) (node (node (node (lf 11476885643) (lf 94567664025616) (lf 11476885643) (lf 11476885643)) (node (lf 15906218125) (lf 13154115652) (lf 15906218125) (lf 15906218125)) (node (lf 51133264076883) (lf 7969876246530466807864) (lf 51133264076883) (lf 51133264076883)) (lf 114852675792889672658419772)) (node (node (lf 14161240211) (lf 100066832859176) (lf 14161240211) (lf 14161240211)) (node (lf 106115288719529) (lf 972892974609006674) (lf 106115288719529) (lf 106115288719529)) (lf 139103053766813) (lf 3162371)) (node (node (lf 18143888187405) (lf 14630469684) (lf 18143888187405) (lf 18143888187405)) (node (lf 516155) (lf 108861046964236) (lf 516155) (lf 516155)) (lf 13429788193594314358828) (lf 3473729)) (node (node (lf 417827) (lf 120959097626716) (lf 417827) (lf 417827)) (node (lf 8634058124478159274122) (lf 107764488110136) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 112434676557187077582389332) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p21869 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d823d4c7ed0f511e4e3f687928fc31fec3fc47ad8ff61eb23b7c7fb0edd1d363fd874c8e73201c39c4707900e1c1a3d5c8070f551e7e403879e8edb201c3b64763900e1d8a3e7c7cf0fc11ee63e787b88f6f1f943db45198fe6146237fc7f30dfd1e863f987a08d87203436147c190161b0a3dfc8090d851ce640286c28a331efc28c47378f8214620e4c73703911cd639a81c88e671ce40e447078e660722001c70700051c0e38180028dff1bfc001431786fe0c5a18cc37f06310c6e1bf831a89ab141c26a44a78a12129a254c509095110de285843687d70ea41f543ef87520fba1f4c3a907d100b61d6802c99f3143467c4d73870a35ca6aec50f1ab935d61c38d749aff0ecc6bf4d558ab23552686c3a51a19348e1bf8d2299f70e2c67d498b89fe262a149c38b05250a661c5829888ab144422a44e38a1a138a1ffc3b107fd113e288844e889b144422644538a22114a16fc38905bd0b8e1c482e285cb0e241724477876611da199c38706650cb61c3832c86570e1c1954479876611e21e6c3af079912fe28784be897b143c25e44bb8a1e12ea170c38905c124061c3890087970ebc1e543c7875e0f1a1e4c3af079111f61d9847c896f143c25b44b98a1e12e21cdc38507350e761c2839c87330e141cc44eb8a1a13aa273c50d09cd139628684e489d3143427443cf875e0f3a6cec3051b3935ee1d98d7a9a8307cc6a04d098a1e3422688c3891a211c8e3dd87230221152e2a5851d0c151cfe3f6873e8ecb1fb43b24dad82da06aa6d5c78d0fc536a60fb839e9b4f352c3f14da5808e36841114da38b02149a147c6e1051e079a1e7c04f0a7e0f3a6d0c0c1017a00626cfc00b040d36761c48621024e0b825c1cba1183a06045c1447b876611ea6cdc48f197536660bb80b503cd1cc63c28730898b059c32f846b09a90eee26289bc805b00b41dd4d978a1e13326cac5370a9d364e2d385a50a4d0b761c4812705b91fae3f687ea99ab2f2c661848d19a9364636386cf0d4911ee2f5847a9b1f05ac04b81aa9b1b1bcc2c686a697632ec4654848d193d362e6178ba5091a314a23dc10108f536261d8856b0a4d361e28f801104490cbe1c3832e8f87072c0ea81548e93155c0378519048e1f0c3bb87489b0b074c0f081549b0735e46c0c1ef03aa06ba6bfc0f708f935f602182249af714342878476854307fc1504d7983de05526bbc3b301ee11ea6bac667065d347e3798d1e9ae71bd41ce4d71876611ea676c1f502b932de09382e299630ebc29a83ca995f32bc6588435196d088629b82208ea333b43a84d6f815e0a22198c387066135b61c38667066135ae0b681b09ad31b942fb8680852f0e2c14b4d67870a07cc1cc4b7596ea2dec1338b849acb0a4c2d9c5b30b5e149a6b1c1fd00de09226b0c3ff087610c26afc7410e19357609484ba8feb0ea42ac87f51aa9356e0118d509ab3072c0ea81569aaf0e1c2ee85e1065935560fe80730491354e13d8d489aa314ac1dc478d8f761e326a7c1cb03aa05726a6c0390411352e3dd87229a9300c41054d478d42184268cc3a50306343468c878f0e4b1ddc3924b718072081a5aecb6b16e2122c5ae4d458216062a6a1c59d070602bc14347d38ff21fec3e94d4186da1bd41cf4d3f8dd20e4a69ec1f9073d34ee5be827b182133ae2948cea9a73039c38f4d379a561bc437046518c861944370475980e6091a073c7f30eb1038607381cf01c134d601a820882bf02ec06f415b82b607340af42d387020b4a153c3af009203141e7412b803204ac15382e09a6700c41034d31900e1d42394c7fb0e5134be094815c9a5b33b43cf4d2b8cc619842934d298ac616da1d0c3850741349e0df80d29a4b16742e244518a2203142284d238cbe059c18c4d21870e19bc68fc5a50dc1347628683870ce21b8268dc5eb02020aba0dac5db0a4e187430641b38366072c0da47058a321c142be4d19857a128c07581129a2f16ac2e84d158cce1b82390c6f30d491c163e287f30f7d043e3c587050e42043a3e3c7890fca1f1a06dc1a101b602a2689c6790c093446315813305c11e5e3cb87f30f0d343e0a0813503cd3436296802509460ee2685c5e90ce20ac2684c62b026612ea683c7cf0e4134163cb87f30e19340e31e86450dc134062308cff8b52174267ec1cf039a0a5c36b82e299f716ac14b4cf98cca139a67bc079015133d62a4857f8c82193c370457b8a6e08d416bc2d70a27012c11241438afe144c2bd4137828604dc0f34cf38aaa15f2078c0f301e2079a228c5b508a10a561c582948d5f14442da84548d5b1ab436286ae99e314442284cef8d8617144028ced900e1f423c8c7f30f2d1c0638087908e831fcc3a04ceb8cf215f23d2c12903cd1e8e38287a48f331e643f287a28feb0fb4384c7090e8d1e762be87970fe61f1239ec7f50e790a461c582908e131c243ce473b8fe61cea3adc3ad07751d163ad87e50e8933a607b81188e331f6438c4ce7825a04c400c412b825e04ac00c4ce5824a048c00c439f870a0e7a4c5c66502de139a484c0af01a924061af81f3073d0e561be839480cf03d4157406180c2019c00c48fb91f60bdc17482f5120123ee47d898b05d6242247dc2ed05f223ea671c0f50bc20aba670c1ef024e057266fc1cf03ae06c266ec9e9098a277a66dc02f02313366135826716e9) (ReplayFast.packedGroup 6 0x280400f801b144d2806505802314013b9e53e842515311d1e3a3870f1d853b960ef81d102b929761c48a5d071608cc1104ee38c921522765c2751d953b86290860a9dbf177c6bb4add8d3e183a551c38707122b747638aa29dbb0e1c1c58edb8ad6020c1304d4b9a96044a76cc4ab1daf01141e64ed580e20242769c78d07713b461c38389020217ac1594ecf8eae1b0a760c38707163b02766c0390eb53b2e1c3838b1c0d1c8e2eb80eb0e460bcc6d3c1111b4e180a764c1df03a20552763c5e105593b1613f8d489d8701bc04848c983be07440ab48c3834a336a460c8c311820cf44644ec180f2096275fc4ab1aed3af62558ebb8a6a0f323aec67502fa0dd2391c2a10e461d7275cc38707120aac00482089d6f00dc3ad4eb58bbe35fa759c34f0f753ac61bf865b0e7139be0e781d71cdd3abe19e81210c320a7417482d30f761d8c3bc4ead8dde37a60f68de89d5714741e5847388e612fa712c5e91c493aa632d8682849b00646d0824c9d4f167422f85c49d4b073c6784ea38252055a750c1f707313a7e0bc867109cd017e032805e9b87370c1cb4e9d82c63a6e32d83189d3318a41724e9786d20e7a16ac61902420b5274ac1f91d270c2474947718eca1dc2749c6f907413a4627984f113b93a3e09984be9d1b05a40d540fb81fe03ec0f34e8b870e05b40f34e8982da0cc2743c16f07f213a2742c66b0cde149a721c25d0b5a390a741c5b5018a114a72dc1211cb535b618d8d6d07293a0618d8d6d8ede1dea3a7c56104b91d2e1b38d6c89af197c26b426f84860ce4137874b0e9e34c43bf82870d6a0e5273fc5010d5539f60b68d7491230ba44484e7b82ca13c46a24ddf9cb205e46ef83309a4f07a438d872f1a4d1cd639a80d29cf3009c0544d619ac2062273ace7502e60aaa10ac03b042939762da8e5c9cef07741724e759a360ab42f484e69a171b3c68582e09ce7029c1b18d6a9ce3029c1b94e6f814e06aa736c29d1a4539ae14e83189cd303d41554e67825212f2732c2411b5d398e6d082969cc30ecc1d884e49cbf0a745f74e5d818a0a5a6a1c2431a86394418d4e5b8c320b4a72cc3fb02ee13a272ac3f31ca9395e0b981e69cab1b1436484e91ca7075c6784e4d85fe0e8436386c91c9939463b78752849b093414a4e4f83ae13a2726c217052e07741714e4b8a7e013c1e64e0f86ba383a724c24b1b5f03146d74e478e221e3a001c0030e8d0fc62c783f09c4f0e1c71340418052010400c4e4583ae0392721c56b19e137363328dcc9c8314843064ddf84ba09642b58dde9c7f00ac1054e3d872a063471dc72f0f0138e6379858d1a2d38de37d8da89c6b08ec69a4d3d8df634f2704c1631c1138ce0b4816b003138261a48e0880bf017c00c471d80b6170438e80d68e6b1c6439a4d6580b635926b6c16d1ad938c636386cf0d5538be2be8e2d8e221f32715c2331a6938a631186e09c4f19ac1978e258bca1b82711c6fb073d38860f98d6a9c3f00d41054e1d8046024270dc56904c1386633783309c2f058c19d818c9c2b0d5437483949c2702bc0694e118dea36a2707cda91c1b092c36286c90662075c6f24e0b9ada09046a14e098cb60c6a703c56104b51e9628787a49c0b1ba41ca86831c071f843bd4e01822e045400c4dff8de636fa6fec16f1b99378e3778de29bf707740aa4df9849e15b26fbc6fb1bb937d633884ea9bbb07dc6ee4df3877e37c630c8121095137be03581f501b937b609382e09bd702bc6f4c3951b86034a6f3c66b02e20aa41994de584960a526f1cdc71b72170a6f0c7ab0e4d377e0bc84e89bbb0c1c1d047318e62200a6edc1670cbe0c6a6a8c18d1aa2034a26bc16709ad37660e781dd02ad375e2ca85d09a4f349c0c64dd58a6e088a6e9cdc3072937460b784e89b9f016c06a4dcd87e613a2228c3f308a1372e1f98dc982f219c427445c78142038a2e0c5c70d6a17026e3c1eb1b8b1bbc1ca4dc38e361e026e0c0b9052936fe2c58d009b7b056c093830e9b771f5c2e24db98f061f726dbc02b041136d6020806c9b671c7406a4db18b560a526d7c5b5052936662d182889adf09ec6994d6581aa1c742e24d6181ae354638c872c9a7f1e8c3c54d1f8cb213523e9c7d30d0534660ee815c808300fc02081e68e6f000c39b4cfd83ee0e823e0c1c90f811c7638e87dc996f00ac101490989162e5a406cb13166609a458e480b8fae170a404c5ab0525201e08085eb05612016002800f02311fee34085290d050a3e1c5828e8e9307f43a447f987623582095c38902551fd61c48cb68fe70e2c6b247ed8a1a3662262c50709891f963318d1e8fb301cc3fa47bd870635ba3ddc37d1a7d1ec61d28d508f0b009468c47598ab21d621f8c6fb0ba10fb60e88cfc81b7009c06d439786fa0e5a143c383050d09260fe8248848f07f412343a987520fc21e0c1ed12110b561c082d4842b07ec10a421383f6084a144c38305110a8e1d483ec83ff07fc151439386fa0e4a1c8c37d07210e3e1be838e87730e941dc43a7874e0f02236c3ab08d911be1d5846e89af141c26b47338f0a1cca3c1c7850f051dd63c287748ed31e143b447578f0a1d5a38ec7850e3907263de81c88e5f1ef439747958f7a1ec238dc7bd0e351dde3de87948e231ddc38840038f76000a387c7bb0e1d1f5e3ec87d68e9f1f643a747618fda)) (q (ReplayFast.packedGroup 6 0x22464488982872718541788392874f00f41d34f598b923e22792cf251129331636886d71ef11b7636f86dd01f23dba659c8db13460d244e24b678176113a1c9c6ed07252d8e5b18b6719660f546624c618a720f1a5d4c1cd1eb1086e63b8ba9057a3182095c21b02553eae19b834d069e235a7c7c1cd1f1d3ea605080e09f4f0a0c19782609c7738ec0c448bd869a0d3c45e4fa586660dd27d1c7f9085d3e8603b807503cd3e7e0028007018d0c7e07e831f05553e7602483ca9f370a7472d4f9980fe079a722c1cb1c893e5e32c89ae90db0ecc74f886c99ef00c467b4f95869a39ea7c9c5310a993e4670f81548f7707ac1aa87bb128e18d216fc51d0a4216da103cd33040e00ac070412f85c20b7c09782229f1f07740724f8d83960e7a398c4f50e613e2e2ad85929f1314c42a442ff85fe07e278ac5b11e2918d637285f50c693e1e281842e826312ec25b8131079539361d983af096d207e1d985eb0a4d0fb617f8e4d042e0fb2359c81f0a4d18ee32f816709a918de31d86b30c6d3e1626489b69f0705bc0d64f818bea1a027bfc0c703cd3df627d84e8922317ec2fb89109ee712f47b984b69ef701ec12e4f7989d6075425f47318d021cc40c54f778bfa260a6e8c4ff1ba104ce09982e49eeb04842534f73825a11f27b8c4e909c605cc6b84f6f81fa079a1d3c52f074d3db60bc817108f93d8e09982e2961f14bc5874b4198f62d041ea8c86832303f47b1418f831e06dc0c84f4b9ece013c7a5488b89d6140a442c88b05da22127afc0771ebd0de60b5817506f13dae27d86a49ed305e41994f67809e088a03cc0bd00f10e4e1c989470c713d9602684b307993d8e18f82b09ec30a7479b4f5b8dca17dc31a4ef1800a3bc2498cf5b12520ba44984f5f833202a27aec307061615427adc2ed05ee249203cc07905213d660ee80dc840700ac035820283f307e41d04f57842e341a7aac6150c713d4e0228cb09ea31fac3ea4f4f883a03727a6c04507953d2e2da8f289e9300d410141f183e203727a3c00d04b93c5e22f8f168e470b0c391474984d21d223fcc5630ff104ae292812a9bbf19c46ef4deb83da37aa795c5311e55344e1c38d129e8b008c1dc4cf38a5633ca7a0c1ed1c253a761348f409d0f1bec1d0421b825e086a683c1271a0d11ce31184729c2b0d2474e4dfd89fa3a1a6e6c1eb1c29356e27d8dcc8eb313f46fe43a5874a356a0fec1fd0eb1262e286898a9e870dcc1bd816d06653d060378557048d3cfe01a81a702313cf607881189e770fdc05f844e9e7314c429986e09d2f07cc74b4f378c2a0b4a79ac16f09cd3cce28f854896c72d8c1ef83d919552d8e5b183d116b53cc60ea81cd03593aae007812d1d553cbe797845b08be273a797c89908b22292796c56307fd3cae2ad85269e5314e41e54f278092079a10dc21b05c53c9622d89b49e47116c4c74f21847a36da78fce2505613c7628880bb03cd3c6e28489e29e330cdc19d88c69e2f166c6dd4f158b5a149a789c6d119e13c462ba86e70b85395e058845d0b3610da3f6c6c90da21a9202fc1f50fda017c2868e569a2b1be468a45c788c602ec0fc85c69e1f07cc1ce4e1783d6385a786c33503553c2e2f0860a94833adc5204231846201b224ac49509122c02784c1e103a6055a555c0f50231297e002875a879f143c2888aab079e297a783c07904b93c1615783329e0713cc4eb4f0184c6387a723c3b91c8e0242575c56104bd1e3e287850d0f1d2996287851114ca0f3c5754a81890a2a0277fc5610b253bf62f08efb81ea0ac277cc2391b6d1efe31887eb0f7d3bde3cb87b08f1f11e4004875a8c9b00b475b8d850c9a365a392c7250f1d3bd6041856b07fd3bce350850287571784158410f804203b41d5848d021e356a778c00d01513bbe6dd83969ddb02846f74dbb9b761dfa769ce030d013b1e287850d1d1d35ee2ef8d7a9d1f03dc23c4e3d84fa08126b1c27d1c3d352e3388179066134e62aa85798a5615e268ac1f706160e82689c6f31a29341e18182e2822303ac2eb82bd022234e40ff4b0f807a084a56cc6530a9d2aa633284e294e301c4047413f82a204fc0f34a6f82de13aa151c0710aaa0a8a536c55704d2358a51dc62b1d1d1e7603885550f3a0a8a11fc157047e0562513c1eb1c790436075810c800300040ff4a238c9a18324a3c7830fe120d637683968fc70af43f141138226341c3c583b88fc714b401287e30f1e0ee23f1c0eb0e4b1c9408846019da61f8a2e9c0f719b514661c38389070a25744af833b117d145629a8ed88423145415040e99dd62a7407481fb9aa6287a074cee91dd628ec1c48387055a14841c582ab002609845118a3d0ba603a42b78a271da21b5436686a703f629bc5388ad914d907ee161855703f619e453d41fb94ba07ec1c4838b070a251c4b98967106a084417885190fbe1802511cee9147a0e1c1c482ab01d23ae451d8eeb144e3b4453e8a231aa62aa45464a238476288a554c56f0daa1b343538ad904762aa256cc4a3004a0e1c1c282c50cf2344c4b689730fc60cec6a54a3b94762a62551c2731d8128ee7628a1e944f28ec2968529144e3b1456c4a3b870e0e24551852b1d8e28ec7628b0e8af30ee43e385789dd70e1c1c48ec69a27123c2ea8d1295470a6c5514ee9870e0e247344a0b80e2156426883ee9403) (q (ReplayFast.packedGroup 6 0x2a7c28389d707be128c245806109564132030c3df07a2075c22b8ae301fe114c2d4850713ce0f4403047a3a0d22a7c28387a307be275c251848b209b41345084a338dae111425f47a3a0d2142c28389cd039e115c25584530b520ec478a812d13ce3cec1e883df00c3117c50788a300c23e4a06fd0690a16141c4e680df0956115c3d181e30dbe114a3d1d06901be12bc25583b1153e141c28281e700fa275c251850507a20f7c5258a0f01ee010206fc7a320d241841d88a9f0a16141c28284570822286424589fd1466273483283f720d612fc673802901be284406588a2a0d712cc22381e69433141c4eb47a3953e14b4208906b0916414c3d1878b1a1a0ee40118a18a0d741a454f850714a2128c4eb5069953e142c27d83f31392274c2fe8974a0cf3ce429350658a66188c293506187f24182831c6f30ba14186285850707ea273282fc2630071417601880a8a0b71e5c0395059893a2c1a2acc1830f360ea63dc84f880e7142c28380730ab20ea282bc509135a24ec1a389e4a08f0fa4823904e87d7142c28383eaa0ab2a54827c507209d414e28385090baa11b2828c149148d34fe28385090916175469f87b0a09f19dc27b504d8292294269fcd3f08d90fa628585070aaa0fa21f5c07107d5412e0c184f8a0930fac823c7910f69411607b8018854317641504e118a023842821c6f507350fbe2aa83ee807300e41055041840a38fc70f823b02b54076265901c846300ac0218230a07f181c78a503d8712188437045838b06149a29fc6ef2035013e027853ea0771504293453f8a7e0f2a81cc627097940d62d58cfb206a0a4a594ce250559218e1e98b28905b20b443288750bf620da416cf7710c617dc41640bd801a02f41128cfa9eef17d47bb45e38bce178c37050378c461b842f384bea06b02f412f503384e240c611d8204a05f17742ed86e0a05b08d46ca4d478c96351a815c6670665373e0f68353072936660f6845b1b9d2ad60598d9895672ad455981e6841f168c10787bca053187430d85269b8707b46e15027860a1fd26e1cdc301a940963108f56a0471bc435250218d7a171280fc6a30359407630f84bc88eb11d4275501b8b3a02bc6b2403380661d6a80ccc5918ba124461750178abe0ffa29ec53d0dc1244679c8548921f244448750158eb610aa647c23b0aa122464488c8ea0270f5461750119c960a5c2da8c60a01f045c08a838b1b42079c0b58e00923300646d08043052d243e4c1890f0bfa24622e1c1ed0b8540361d883ad085d402e0f683949e2f07b43778f17072940262ce82890ea2401e37585c49d9f142c1c185a31d9e0a22802c12702a9400e0f68636a00315247ffc51d0c193b8677085929ffb0ec41d685230b2610a27fdc0a71a913fe628e85489fbb30d47edc5350a912e7e7ed8b9f1fb9374e6e980d69fef14747ce4db99b7230ac62e84a317413fd628d85929fe701b401f804508a53fc622e8eac9ea33d442e24fef89de17d466a4fed878e0f340248cf09fd701140364e1186de16443564d6d86d638423b7c0a703651d4e36886c50ba10a1e2a08d2a8487049c17241b78672090c377859d036e0a1c0dc81bf1ad906de3a98d310ede1de418d81b71b893fa62a18d2a9fcf0c2c3064fe38a6a1532298c5311dc53d9e0c1818717293d8e1d78fe299673ed46594f519ea218c2755c6231d5537463328dd09e9718ac7b144738a7e3d9a096c12d08e537f63368dfc9cfb0d9c73e4d6588be359229dc53b1e953f962e48f929fc714e42934fdb9fba125c24c8ba4845b08b439f877c9f8301147944d8b80863f7a3dbc4f70f131edc3c449099fb624246c54db99b722e9424e8b969b73128424f8c2e99db238419d89a6975f2ea4676492b92563f0248bcba902ad170e2e18dc491ff241c47f82f1122d170e6dc85c2975b007c69c4bab97562ebc2458bac9fc3108c3524fdf8a76088a642cc85094612346494c85990a123c63e4b9f98b2128c5cf4fdd985e30a424d8b969fb7362c24784a3184d3f663e78fd78baa18127eac48b1a7130d67ea8c25186a2c9a7eacc31186a0f445944c3198622caa61ac3d907be308a5b1cfd316c52cbe61a8c2907aa2cba7e9cfd307c60f745934fd396563f461f08c249f933f246224e459f1e39140728f1d1f393f3e2668fcd825212fa7dfc33b1f7d3f2e0f585be9f932cbc1ef8c289f8f11146944e2f99ca05725b6c481092e2db244bc023011d17ae2f58896811f155c134806f1c5e023a7e0cfc111b530c61ea8c3098032ffc60083d5164530e66168c3907aa2cca7e2c33b10953f0e5ee8269183d33661328cd917cd36ee3778dbb1b8d3f064d18345125d3efe0b18a269f7b07ac1c946378dda18dc1cb4bc581f611e25dbcbc509162eda7ddc6ef072d170e37785c2921324245ce492b9256235419c88b89f730fcc22745bf8dde16fc7dbcdb91b8924ae1a8833b1255037e0e681dd01bd3ed67da833d06aa23527dac9b3067623b27d9c0f70bd902160ea81dd010a33923b4c37f0c2a0bb414e86c30ed21dd47d8cf37037a0c6231bc9470c6d3dbe1b786d10d9214047b74faf86820d0c46f4fad86b226ca4c6c97305da26324d0c65913413de636886c904fe09ec3534f6f8b221aaa36ec6dd0031225e080847c91232d2c1ea8c84910b224444288969123224417b82f11105) (ReplayFast.packedGroup 6 0x18bc1fe805f0dea1822298c3c50eb20f0c28381bb0c6e14c44f346378de61bec4f58637137d1d6602f85ef0d7e1adc31946378fe21e0c759897e8a63141c28489df078a18bc22b85b908be228c05d89f70a910f161e1904d07fa1b24283845710d627a437b89e708be228c05d89f7078a33c21fec3fd00be177c1e186c70a0e14244ef8d5d0786017c3238ff90c8e11c6379861087fb017c2ef83c30d921b1422b83f307f9112e701839487fb11342388cf08787017c22b83c30c6e0ff42ee85df0bb6112c0af8a19114e11c425d8cf10b5214c2225c3c30a0e0fcc4eb43fd8c6e115c3ac844b07fa3c541f9906887fb115c31b8759089614141fe444b87660ec41d7906687fb3c545098a911bfe149c1fe8cf103c6112c37047598786286231bc5090786275227fc2f10f7511262ee85df1e690f0e224862f00be184428385090786277c02f845709f6141c28489df0cca0fcc7b885df1be911261e1805f0bde1aec2838505038206ec35b850913be219c78d84ff11ce25f40858449066a1cc44f28665207e181c35087591ee23b7c1fe89f30c6d1d66332903f0c0e1a8467c8f7103b20ff431bc1b50dc1112628483c309fe239c4be810b1e36141c4ef805f0a0a18dc4fc8a451dbe1d646ce844901ea07d40a08cdb114228240658a248eb3141c28489df132a338c550829d135a1a0e0bc8671065d11263108d9d024e178477d8179198a347422481e68cdb0c2c1cd463786b20d344f289bd0c0e3f9c1cd44ff8786142402f850713be07bc27f860f0bba14241e185070eb2277a2d6c5df0c1d13fe0b7898b09fe3b7c0d78d5303590f0e2d681dd03c602ec1e1863700be141c28288a313d2117c4f385a9205e192430f84bb08fa00243ad85a908ae27b42a38ff28c6f0f0c2d681e30a0a017c28380bb1146117c4f385a9205e18bc6df860888971b3c25a8470878716b40f1850500be112c81781d708ae0fcc6ad844d075e0f0c31b861f0cda1b8231bc61100bd112e2d681dd0dae112c25e84cb0dae16b40ee844b097e017c2ef81d71ab618222d6c5ad08ae1a0c56585ad0c6e12ac02f845713ea11146fa84fb0c2127d62658aca8c6f115c7dc45ad88ae27d431b8cf1089e16b47b14637876227d422b8acb0c6e12ac78a845293ef16c41e184528c6f2b2c26584c100be17bc28381bb13d227dc1c28389137e265c178863693ef27d422b81291466114c1e18acb09620ec428286e10ace149a4facacb15ca017c4fd85df0bc2141c2828129146640bc1c48a5d13ea27cc4cb82cb029627da4fdc05f0bbe14140948a33205e27f4246848913f610244ff4ae59596115c67885a90a62017a565c05f15961b5c57285df1ab92b9636b8e4d1e292b2e02f850508ae33c42298acb07860ec41e24acba05e177c2ed81df0975284e28e83c31521283e0b9801887c729bc0168a1307ae0f8c5074a1395ca0f645094a919e2a113422983fd03ba40e42934a6f94de2b541e88ae494df0f5c1ee8aca80bf3b3402f83dd14fd017e02f8a9093db27b456a83df142527b61f183dd1419229e0ea81dd1e2613aa341c3f319e111c60eb844709d50f161fa852680bf141c02f850913be1a0c54f897f0bf6132c4f4415f889a113c36b81dd097d01860eb84ea80bf29bc030850902be017c1d983c508e241b44f2447194de018422b847109f6393a238c06114de057c02f83c50b5216c436f850908ae12ac76c89e108be22840fa8e44878b142422b8cf1089a075c2558d5b13c9017e0af8a6f00c2115c2389067075e41a403086d109d6115c537815f08e2419c22586df078a12cc6fa88a708be13ec02f88a8914f018453785a902be115c6fa84fb13dd11c622b8df50a1213ec4f2415f8d062a7c28485fd12fa0184238845714de419c1d790690d0629bc54f85f508ae018423890670da227b4275844b0dbe0f14259845f114e017e0b9817703960ebc00c809d00be057a4f6c5a9099627b2453c4cb114d11c622b8a9f00c21a0c53785fd0766394c25584711e2a1132729c50912f9393e226844f0da2393a6fac4e309ca1b447294cc582f237d2537c683153e142c28489cb099641844e846838a16272428489d514321a0c030845710c2277483486651e2a11c436ec4fb09c51a0e28389d70a16272422b806120d61a0c22683af20d11a0e2d486d10dae115c030906b0d761adc43089d91e2a117c238889b198a138c53784eb0bda02ec1e284ed11c6072c0bb817905361b744d48e15013a0d243b6815f0fee00b4341856f085941b62388f14a0d714244ea5069889a33c425583c303ae37fc2755067998a11326ffc6690cdb19b429340df8b5233c2030c50b0a12018406f8dfe9497142428589ca80c341a46ff83f307f2018454f850b0a0a274432789c9149627fc8338b030916123c56b8eb714ad419e1d890669497142c6ff83f320d227444e4864f07f20ec454f8505093a121c2508a4b13f62b44833c4dd08e2419a834cdff0a160fcc54f89c920c317ec4ba4dff8a16141c4e69061153e115c834850713d237fc4f585f712fd37fe283850b1bfe2732834c9e71f12152422f8535114602ec229506189964132525c02d1d6e281452883d90956292a826c5070a12277a030c5070a1201843d1c9df0a16142406fc3f313950186030840914fd018683490610f46037c04083ff0762)))) (q (q (ReplayFast.packedGroup 6 0x3aa214ac80f10a20a54279490190e21bac43742d783e60db46b942959aea330464e81f30a4a004400a85230a3e350471485ab0df624041d0825f0ce640d416b8295044a075c0f28cce9c5333042918d410b26059c1d683b11c5135d666081f31a823a4c6ba882d0a4a35040f98e930c123274183839903460eb41d883b31b72310462e8c5309a2216a11ac235206935d66a08523075a0ec42178df70b2533061b48a13014e3a5c36481f306d20e64008851f19be0a5c180822489e721446608015001602a440a84f31ae938a623384289aeb345467cc51f0a9d13ce1f681e91c1e021c425883d1ada21cc2798a090e4e1db470a829d106533066608cd780160822669c0150a461b44333825f0529334600b8011002a148c28f903504be05ec1128db1039e07940ee83a1199f0b641474cc987620ecc5544cc1875a0ec42178cc91bee148c6604cc9999240342c7886e9993059c2dc83ad0762119c2154cc18b261bd46ee4cbf8dea0d847c68d7489e7383c1f6881509e621ac425883d106639844e581cb1d2621c265ac81509ea21825b5c10b0bfa1cc25aec3491d511b761d883b30cca1b725aac4fd1939059e2da83af0762031422a40d390c2205435a80d30a4a059c6648b550c12133465f4b5599a232fc66983ad07662d746678b550ca6360c1d683af16d6335c6568cc107b2173465a4ccf875a0ebc6674cd7875a2dac33c8c81058220da669c0110016151c0368149013e06ca65fc3ad076632fa668c5250c1d33260b383b315ba33425b5c3af0766122c66483d502922daa668c0d319a132fe6698cbf0916335a668c5250c120ebc1d983ad025212e4668882d19a933462928609075a0ebc1d9814916ba20b4667cccf07aa330a3cfc6b502ce034c64e8525075a0ebc1d9886b10a221cc3cf8867147620f4668860910e23fbc17885f519ae052c64a4cd187662b723cfc3ad075e0ecc2358cbb19920f441df8cd108c2215235ac3b30992130c4388add10cd059e2c581670d691cd61d683b319a632fc2468bc88d6b367c71f8e1f0476360a21bc0a7085d059e053900c81a732742928523075a147c1d783b1076621ac28384ef10e61bcc2c5842f085238c43558087013e029c22b84610cce203c3598855109602c41bf81671a8221440f6833901a61cd46f4871302361ad43cf84bf086e0efc4334ca58b52113264ec16f1cc12d561d683af193a32941ea8b548d5f031435746378a5a18da403c3ab100e03f467c4e038bce11da6fac4fd035937860f78e8a9bbf07dc37d83010741374e0f78f829b573e144e14da78dc213746ad4d678d2e1a2c3704d5b8bc611f245ac3631b5922b645688b5139622aa68ec5a91f8133b62ad855d0dc1336e7d08f7e849309241cf4cd98b12149a666c6c70741331e2ef847c9957181c2934c8586d2359a5d5c3f50ad92b962b08ae4954314845504249839e0a5a000c31300020922572caeb04b601ec14b4add8252187c26584ba9597162c2e84a6d85e6257a289c1270a2518ae19a8cd916e904ce31581328e8f1d1c5364aa1849e1fca3b8c343053a39b43b88e5a952310e40274a6f844a08840238294948b19244844a338c42409a512c1ed06a202346e94a13860e3a82507c33b1b8d28260b18349031919b637c866c8e3b117c38e48c18dea0db473f4185830a23047d58faf11a127fe1c381d103b20e1413e8371203e0dca4fec49d1e89146616582b50a311c96012872493f7143c71449f98a3a153a4fbc36b1c450c5e0b183168c4f07cc31341b98baa03b46d340d780524112068c0d10372035a31cc6eb0efa1dfc3f587d7204218e24fac0b11fe127ce19d8dc702c63a024f6c6fb073527461b59042939f147430749cb868611ca4d3c25900f63e6226cc4d908ed26566428baa854303bc150498f8a8a149a4c5c42b202e10c227fc4ff1955257628d8548929f38cc0d548a7856a25723ddc4391ea51eb6010818101211e9e324854e8ebf00a479e81971a1d1d667b38b73030a2dea349c4250ba118de2458f451b563f5a27fcccd0916331a25bc003048d11ce176829d0cb617dc239875f058d11ce3b1876d1f61112623980c5009d0f8e2788e7b1bc213121e1c61f096d07163d687a682f314d41e3417789f6273202fc177141d00ce1f185090a160f0c4e58637089212c4260804f0066238428389cd00be17bc35f81bb038a1adc4e486490a6a27442a785490c62341c6fb87e7131e26d43b182f107263cdc27f833519da0a6c4e981791ae918de1e183e30eb6001465843e387c60f0c28585091396017c31b84cb0c1918de28585091396177c2ed8fcc8c4f0da47114449878627b47a98a6e80670f0c2858507139a13f401941b7825200de0f7815680670f0c2858507139a06dc019816f0eb600dc1fe41b79ff6017c1e1850b0a0e273442a85091396141422b8431036e269c3388387089237f429386270c6e183c34885910dc216cc6ef41b78a12142c1e189cb00be141c4e6844910aa37f429386270ade05bc35d85050c6e06c40e881f3136a1a4c4e986910cca162c2c886e1139e24cc2d981b7129d1a4e02f85ef0d7606ec35b833d089619fa31bc44915b90ff60f781ac878b2b1c55f849f14890f0e22b83c3078a0ff402f8e550d26183a298c8eb08be21da1e2c507078a14c431b89bf05ee25fa31bc3c3078a) (q (ReplayFast.packedGroup 6 0x560b3826302fa018400583ad07621404214801501a60d9c425401580c20054291815e82cf3ccc2c5806082bf119c0b382d702bd07e640a86b503f23ccc1d783b3025212fc3678a3b06fa0a540f588710d6a1494291851f107a1acc1a8839286fb0184292837d0c1a36321bec06100160d94425415f8016212a030c87310c2002c1d883b300c213bc40d4061873a218443885f50dca057c285800b0d6a0ec41d9884b06fa20ec662886b0cb21a043fe87f70fd620fc31a85a3104a018417b8832873b20e419a839d10a20d3c419439d876621c441d837d0dca057c28588610d6a0ebc1c681f700c220942d1883f0fce18d4173839d0d8e3f3a21bc61505da18d20afc15f001621c41d883b310aa212c1be883b10e609dc66286e510de21ac3fd85070cb233ba0dec46b094e06f468f44358f0e34320afc8610a4a18240af84d1086e0f4424686b5075a0ebc1d9843509fd10de0af83af09a2149430483b3086d13460af85250c121ad41d683af0766122c25183d107be13fc5dd814916c110de1e88cca886b0f7c5de814916c9057e21a843709fa20b42928609075a0ecc65e83b108ae0ebc657886b08d6215422b83af07620ecc0af8866886f10d421b84570a4a18241d683af07620ecc64e882d198632bc65e84d110a610ac13b80a71ff910d621b84570a4a182443883ad075e0ec41d986a10dba1dcc3cf85f5102e21b42788cbb195a11ac21a886902be21623cfc3ad0766330c65e84d1102613d443647738a4a18240058871075a213c42485f509de330a36ec5250c12002c43883ad075e0ec41d98cc51c9e213c42185f5195d1a8600583b10766206428144378a4a18241d8882d18810dfe33383651b19005e2928017055e39f216bc25d0e95002e005887105ae20f44e5883285af0ebc1d98a3b0d6a07e62668706801721cc36e800a80230eb41d88591086d002e43587bf0622005c00880150b1609dc430800b08ca07e40308851018e0e1416b883902f613340fb87a483f3002c232880f0b160c4443886b5075a0ebc1d883b303da07e4217877306761c1c2668a3b072620f20fcc465071a115c4308871010e10740fc879f066a21120fcc08710e20e3441b8844801721c441d858b0cbe141c379831106fe0eb41d88429085a13b4280808700161bb441587271bae1ce2005c3b1075a162c2148501085a2184379801500160ecc4288839108e02a40fc8d3d02961a84484439f8dae3f3c41c42d78a021ad41d783b311820b5c3678fcf073d1efe437886b0cbe141c480887110c21efc42dc5fb1065215e2358f74909b07bc0d5484783ee27da422c80f0fe221443768de89083215422c886e907f0ec41d987391d62196440d47bf90760df435a87fb0f7d20ee1d783b30c261854667411b875e0ec408d47f1816202bc3f848398d6a1c1a41bcfc5102920ae40a8e17109507fe2ec81fe905307bc0d581d502b1209e24b8c2686fb0df41c180611049206e4358819998a212a408c6ef0b891ad635a88608ff7166c2ce87f190aa059c41247738a0220523b3c7290ef60e3a3a2c6590dd21a0239ac08d144d16860ed86e0873f0e7c0a383ad0766168439a8489093e32e22d0c3ad07620ecc5da8bbf17862f2426884850b4107fe077831303fe1d146aa47499fb21f22399c16d06551c1e0058209047a0e7a237c5090a0e11ba2d0c85b1992327465a88648973345442844738df20e6a1d1c23304490e7e1d683af165d0c0636786c50ca90b6617882e913050a7e0468e12852b21446fb8cf884ef11841d783b11949046e2318b6680c301844288cc10016082405c8ddd142637bc36482771b81018642880610236205441982951982383c1b48d411d2e1be414f8a1310350a7e43889cb1426206214ac22719ad046e030885102360a54180883c852b3214660411b801620441f6820880c3214414a806105b2383c4078167023602c442c88431a2a0a7c41589cb10ad046e16c8e0f101e13b408d829f83d2149400b8d1505620a7c1cf883f1082209c41c86e50cb60d245b5883a873f07dc1808127199a0b8214fc01707620ecc0b0816502c6212441c84eb0602049c685411b82ce0a7c70783b10766046c0b0816502c6212442784eb1a2a195c414884d06b21b9430a8d6905da17dc3fe87eb0c650a7e28588548237383c0f4839f0fe2345414f811b02420e8c23989ed19ad11ce68a834910e211cc41943a3875e0ecc4278829109a211c17686151eb6130425c429f87021c1c0e487270ece1dcc14f884f10520d646a28844853f0a7c41b887505da3d8214fc8030702059c14283a30cb60d245048e091c2a0a7414f882b13061b9430a8b5d0ff61b0c2d08748873f0e040f487330236048466b83af076637741cf886693db0ebc1d988691bba0e7e36384be85b30b6429285230a3e1aca16ccd9f1bee203c046817d002a002c05485230b2621bc5c2857510e5018642882951ae6203c0be806102ce1bd46d484ed066a0d840f485250a46147c3598855109621bc04680b108ba058c6a842358dea33f2030c0150a46018474389ed039e0d8412f8db080c3149400b852300c20fb41578cbf0469018637a80150a460ec41d982d9073e0d84347825f19a201846d842d98b560e2c0e781d319a633ec37082d91b0d35ce6b68850999f20f451d88669983002c10544f38aea) (ReplayFast.packedGroup 6 0x3adc52940e3816635ec326849481670efc27686d30d96143c28685110d4a0bfc80b840b002611e405980e3160a121456f40e3890e0db2059c0b30d961b4c27683bf0d4a162c2c882ff0a22104c20288e303ca074c4e4893508b21814071445983ca074c518808d01c7038c44d43bf81660efc46089dc877f14341be83bf09de23b21dfc50d06fa23a217fc0b30a1a0bfc1df845909a60df42c589e689a71434474445989de13c4476858b11d50efe17f83bf0a1a144426984f108b22732269c2ff077e02cc22c851111c10efe28283bf1d8e134c250878e89a7296c57e849f09a51416243848515fa134e20b8ade877f2c1457b849d082e2b4a17fc0b310ea238c2878511139227541df856f1182277436986cb09da1aa42c589d90b2214344eb84d312ee14444e4859b066a3f2c4db83611352081417f889b0c0a395c69685c085ff14444e4859b0d96141474a82ff13b626443758768918302cc471850d1e0521d628789d50a2227241df817915c106c6131820a816713b40ed81d3016606b46a981b090e71444438c54708cd1e3e52d8487093a294c3c78a488db3143c263c4c713a902ce78080b2894b19246cb43cf9d8e365c3248eb7160a0db624e8ad2816712941e780b309de06c419a84ed0da61b2c0e981db0a2206b404380a5013e029c43f8933128221cc1b6892f13ea24fc2c586a51af6294c24f875b15a512960d88ec7094a0dbc4398a8e894b3b1c1e780b309de21c454740b3879e06c427681e10a1e074c0ed86d90a1a14444e689df127a029c739836906de06b44d7897f137e27ac763865b0dd217f443a82e705d20bd44cb891305c20b8c7ab8efd041a25545828a650166129476748758a1a25fc4f585fd1d8e21d4460847f1562192c58248c183ca07840e981db11822acc3248abc918314344bf89af060a052c7348997053a2a9a43ac50f0a1a33743088abd02962c2a1e7c50d13ae06c41e7893506de27721e7c1b1066a13b428781d303b624d44ea80a71ce60da40d689a912ee26dc43a8771132238d428789d50a2227240f086d905c608341df83ce90eb14444e481e10db20b9c17482f51322243417082e31eae0a6c10689511a46394455a48738a1e143449d893d08d624d20d8c4ed03a6076c0d781b1014e387a438c50f0a1a27944f5846b13b921be006806c90db17f427a868090d7200c2e885430b0506f640087950ffa1ea40de47df8c323dd23a0c5851059181622e89d88003175c29486790aae18143ef874101ce00020dcc2c3037121a63798aca90cf19947b548658c3e1952430c7dd02ad01360268f2690b70bdc42cc1ed02cd215e0468de890ab020c2b5825c90a707bc3e181aa90a3030c00c45238cb6148a427c5370a6a014400c4325864a0dd23f2c5270fca1522425cdb3200d14f629c853c838b071400b484986ae35a2005c00b1955211e0058cd8908b002c731484380162a8206bc00b01ad2106005898e907f002c6ff483d8016419202fc00b00bd20ee005894e9073002c48c4837801638ca419c00b1fd10a1e0058286905b002c814482b8016403a412c00b207d2076005903a8b07002c2c1481b801638ba042c00b010920660058f14902f002c795424d8016093240ac00b1c0116ce00585b29027002c742404180160102408c00b1b49203e0058da29007002c6c947f380161fca3fdc00b1a6d06d600581b48fe3002c69547dd801633923eac00b19cd006600580188a4f002c29347bf8cee050a3a8c7511a4915de2bb842c8b4307642d044b98dd212e2253c347094d1e7e2ce88108f073b144ff453f83da14fa3b9c0b11b3113662f384d88eb319947be47238a5a27f223ac1ed1f7505ce0b984748e0f00cc52746dd80662a2235ac033159d1ace0198afa8d4300cc517463f80662bb231ac03315f118c60058da08257189409545f5866e3eba2dec1eb1f2915de21884fd07fd14ae29585768b4702ec678452590061e0c6e64309861211ca291c16316d5147e094901c89ff40ac1b844f38dd2373a268c0b11b8512e619e900a838b071426244a78dce13ca214c537046e35f21d9c4ab1c950ec6012852d0e450ebe197832b0ad23c1a1d6c59b02cd0e7e31f86470dc10e463748ed307210e4e2308392873b002c335866f20750e4e37b830d0b520b5c2e8437d89e213d44f542d78b1e081214ac759170509de0f581e9112907e600581dd017e030c0ae80d702b1059e3778eee81a70c244e8406183ee3a4a00bc61910ad002e0b3806110de1bbc3fd8017101e117c2e2800b002e203c3f8816710de117c03081ed10c20ecc56e88670fb607e438d886b01aa11ac02980d2802f002c0b3886f0ff60184377886107662b74433851f002e17140fc886b08d6034c035854c83f31f743c1816710de01841d883b3198a212c5078b551029059e00586b50e0e0ecc56e83ad075e09dc433886110aa0efc6118c330916192461d415f883a06aa08dc45508cd034e1d683af07662cb461983d5184d018625c800a802f0ebc1d8845708b22d9c42a40158c420b8a008c35f1e1d002e005811b00c200442b7858b120221bc42087fb002a16f2008c11b0022240443788410ff6171400ac8711076218435a87d50fd6216c3184011875e0ecc232839f20c60182005c6b5075e0ecc0fc80150e0e133451d80610016140400880171039))) (q (ReplayFast.packedGroup 6 0x333e4ee89a9067a26da154c25305520cba666c5210ad2235c2874b3b8faa12ea2b6c8030ad927ee143864b1b19119666a8b3b1b3627da103cf2108ca081a07dc0fb131d081e7d48465040e01ac6a480e0901f1bcc40787f113f5332e02785351e960f1a664c2870ca1139e20884e69987089c1024cc186420ab2111c04b044532fe190887499772bec33c889099731e3c3064cb585ea0bec4c14bbb8da21aaa27fc6cf17750f7627f837a87af0f741eb8c78995f3a7c23d8bb48b7b146c290862d0b7932b602f84e49957230481c852691ff188c5de48fb8b56362a46fc8fb11fd234600586a6915f132c63048ab805e1c920dcc8b311560bc4457401d803a06e21a2c7dd003203c40ac4339868a0ce4468834711bd29b660883e1164923fe47f898305f629b25bacb79181a09ac5fe462b8c563f0c5ba48d78a6618b205ec0bd04b50ce619c835311ad0d161a8835b068a2692652c6f30d4d31a65ef8b7d04d230b25e0cbdb181a09a45bc4ba797820ae41618ba697832f0415b8c689947157c6784ca183ee3a1a64ec6291bd9326641e8fce991b40c471f8ec88af707742bd8296990734047cf4c71861e39dc67d4c6d9c3e056a071c4a301c530ce27e8dd29797073c0ee823e8adb15b42934bc99b2a3a625e3c68910e5204e4098332978b15247fa86990d1a21ca5e1c6d70d921952337c66b0cde21025dfc53520712ef61c3850f126316f44984bbb8ada20f25dbc6cf176d2d266418b4907aa32325dcc9a70b252ece2b48bb2976f15b43144bb58ce23da25d9c32304b52e2e2f18d70971305440a581ac970b25c42fb89c281bb07440f180dc970709645b3c00704152d963c7860a96c301341e64b5d8026031a172c6cf06420b9234dc68f0d352d5602382249073003441c4b53809a0f22416c5ab07161bdc416850e96a3127c4fb4b3b93ee128c66a4b2d8aba24c633585269073001441c489f9262270a44ec52104bd224e27789be911b227c443889d111a272c4494b299bce0ccc3378526962f379c199867108ed2c2e0fb87248d371a6c28743cb8a7a0f2a314c6290c4a149a2b3c5670a1d2c164fd8d88957b1a3434c850e87b317a433943d1957a0f645a783d116990f661ec83df192d2c06258850e95fb20cc3554afb967631ac1ea8c6c95f32c5c5c483d517152bde59d8c6b07c231c2576c139028a079a570cab50b250b6e1068a5d0da60b6c4d3852695bf1bc43534839801e20e2569c1d7039e06ba567cacf06a60d444724acf93760d6c46c4acb83de1e92154c2a90a4d2af66508b5107aa326255ac82d0c992ace3ee894e95631a443c747fb8f1e149a09dc14d02761fea553c13b03cd2a8600487be952f12c4547c461078d2a2e4098330827b053c09e81e6951320dc0f34a8181ea0062103c465040d29e633b867d1841138641f84e092630bb44c4491f9262247448f82f11305299636386d70ba1296e0938014910b17844208f0a802b005417185330a9104c630f81308103020403e86ea85b33c9444282d91e45294e67d8f93052d1efe36982ae8b431fd451985330a9d13862b383fe872f13842d0422d845a0e5a274c83f09d11d2629486770e921efa527c387073a143a524c86702f5242e0ba801888b721ec22d890a94832d4c1ea8ca2946316748034a2f839e37ea513c389024e079a504c0bf016a119a4ffc4f50a190efe15c83be8097012c02381e693fb187c265865493ef27dc4fe8bc7093a2eca4fec485090e2ee24fbcbb7179501fe03f81e68b3702c42cd8d6483e707cc0b6835f03551826186815a8bb7182405985db0bba172c2e7850e81673fe4304404d8166013229ec0b30a791f9605987e4873f02cc1cf49ed81662ca24d7c0b319b5269e0598cec932f02cc6d3498f8166356a4a7c0b31bc124660598d668aff02cc2bf413f816604fa488c0b3134d1d7e059875e920302cc5e248c1816640da43ac0b31e3d21ce0598910905702cc41547fb81663e822f1c0b30bc51e3e059902e8ed302cc6da4767816640f2392c0b31e791bae0598d0e8dc302cc79c46d98166344a369c0b31c491b2e0598e8a81f702cc07d404181660102349c0b31c4d0a3e059828e8ca302cc328464d81661fea302c0b31a0516f60598d208a2302cc67a4137816604da078c0b301e1143e05986e083cf02cc0f3450d8dca3e02282c1eb069a1d9c2de44d383de3cc40ac44a5905a1952209c0b3009a0f2a0f2c2631c7d02ce79080b283c3010c11b8dd483a714742a640e58c5e180430140b3882607940f081d3094a00d4104815d1b2e151c05980e4894b104c6c244958062082222cc5910409104e71a84131b2e3c22209c1d303c2102e3298156816702cc54b81e503a614447a78466879f3c840aa43bf85960a821d1c53707450db620c869283b714dc2a640e583a6039428883be81c71c9468640b38166129407186cb03a6102c1d089b703b6102c1e7836d0a8e074c0f0851102ba01ac43983bf9e5e2a2a0edc1db0c1a02ca0edc40b01c602cc1df81e503c2074c0ed860712ee104c17b86d91565104e07189da88170f3c11d836c879f089c05983cf01c61b2c0e98977074226dc17a8a78879f192c30680b30c9627e21b6c0e312190bfe30289c881c70bfc071848914810bfe54080e3816635ec0718ad3093e124452983cf1601038e0598d7b01c6) (q (ReplayFast.packedGroup 6 0x1f0c0ad85cd0b96173c6a4862b040a082c5c1854300122ef4367832f101e1efa2c1cb650b06203e7a584cc8b0715a42878ccd095a242448e4447964a30441ea8c1285d7037c70f8a2f19f6082c0028ec9040a150c6a490410b9a172c2e785b91726300417583cd095632c458088e51759104e3f886a685d72de45fe8b75030222e20c2c46102f1037e49682eb040206142a18c351916230c7b280df028a111c08a804d0b1e06542c1404d809a079c20980bf0031160e08a8c8b028a230c61a82830b06065c2184583809a079c03d8018888f037c49682eb0a8606144618c8b186a08042c781451eca111c0eb8724888f079c20984471a15037e650892d05d6160c2a1818518c6322c61a8f651fa61f0c5178d7901be0cd42b5ccd30ac3227c17482f71335037e67d8c8b186a150c43580df0b1a320206fc2630ea6037c14180830ad636247d385e11b1a3202175ce1f208224b42a182eb1af23d9461a42eb925a150c10580051c3e3b2465082eb06f61bcc61a8cb11d7616a44078cfe85d724b42a1818518c6387c5178cfb0416002400380051d921f0c650856105d630d44358cb11d7616a47218a8b0c56203c19c456185ba1fd431286c70dae299431482b10ac23862461ca7d150e0f7c503486b982e2c941ef8c1085b32dec60b80cb164906166a480a7030a32844968c631a92160c13f875304f600c40438543186a0b643798cff10d62bf40bc8eab11850b6616c8c891cd224da644c2a902310b6664082d8926f305c5e98bf51f6a0ad4165895e830b24b46318d490b0609cc13d85430f862a2c04b8a2f02b6328413f8263010e30d406f8411030a1bcc57e4185926e305c5cd8185188d24de65982d99a760f7c59240df840e16e406f82d902f231245cd8c25187a12ac0128d39091a310a496c20518c632842c188de80a31f7402845838fea1894299858314c9249e31487f485d70bac6fb891e923b249c49b82f11259241600482b0812f028c04b87dd1af101fe03d807e91df1a4c68742f38862241421642eb91de0bac4c182f3123931fe05280990fb931d624e86770a55307e53b8cb8968b2cfc5a28c8918fd187630e8d1e82bf057c0d74673865219ca5c7c83f09c23e1a5c6c6f710ae21d21d8c26317fe35bc69a82711726128c5d9422998ea2e3411483b095cb308460f867718390ec659a8b2107622c6a295c52b0f6115862b08d2115c92dce5d18b8f04d22dca631cbff18c62c8a132cb7917b609945fe4c8987aa32225d6cc0108722ffc5918c0d175a300a631c3df18092ece5ff8c0d16f234dc5ed4b0197822ecc5808c008baf175c6314d3d804615e269bc0230aae15e2696c66706e12c1670f81b291ff3b6c47f8d888f8f3b74582452b8f8e14aa5dfc7bd0452035225dcbbf0a4e20f425d4c9b9a6a056a63cc2530a4d31d6593822917a12cfe59f8c79167929065208c9a98e716ac422490587e6140a3a4cc7518de31cc63b84870e9119ce2b4867291ef03e415748f391fa241417488f691e30f348088f4691df23cc47882ed11dd34660e78d189a5714d45b049299e92056a175c2f905d624a207dc0fb03cd349637085269a2716d46894d218c522ef268fc61f0799344e06282989a1f38642934a6f8a6e29ba685ceb7085918b6287853d0c59340e6168c1104d62df2088cc2f172e04445f8412f825e088267cc5650ad2181267bc77f0fae2b3a67ac29b1a21321e322863d0c9a1e3c3074b3f87c20f4c59f4acf8aea17024ddc819089926ae47189b7067626a24cfc96b067a2612469c5210b2522de45b88d313760d244cf493993460d0c4e248b791a60d5419d89aa88bb27bc454845d13a507164c489bf137a07144d141cd959e24e44968355116d06860ea81cc80bf017c275417182e22ca20ccc1a10332079a5a8c6d7176d27de00c80f981f2321a232c46513ee12845a84cef86d206ca1cbc9a70d0a164a07dc39701f50c9e0c882b1064e0a0a676cb93181e0af45f6456785be1e3a2b1c5630acd2f5e4f389e107c626c2010c021004a008c5b94b2d965a17b25e6c6b91c091f8e25187e2971b2f345e88b8d07622f5a673c51b0a99336e66d8eda99cb1b5c36885ed103133766108b950946304266dc6831de933666078b9309462ffa472cbff1726123460348d9a0322364614849d18a9236624b84931855234e46988e5067a2362527c1d1035521b640c84528b6716cc14b402196fa00845cb45a388c6168a0e6c1cd0355215e37b8a4e86a30d4442b401d891e0072000c2bb0001148e1a1852286b30d6443641bd89de06f20fcc1cf03f120ae0f7882a99af117c51843b189460ec263dcc7b14ed33062f48cc0997b09cc67b47839ac61e0a0b9c66902e52dae1ac8b6a8e6b0d4439a474784d21d1a1f1c34107c5322e7e98fc8855305c4154486f800e21ba640cc8119160d3c1aa88c697932f242a74b5189122d4465e4c8b92e20d6446d4c8191da27141a68984970b2e144e24c7987b631e25a3cc8119160f545a344bb8bc612ea66ac2711f4932ae12883328663002c32a42a985520cc2643c0fd03cd31ee52e8229140d131e26389da87af0f5c63d83d3190d2a86550820891bb004c0ba8f049197237417988ca8db704a473386db1955334e4b8896313063ef44634cd199a2334c4b883411345334e78c834d12d5334646d8f1911a9) (ReplayFast.packedGroup 6 0x21ae5a58b3d09162d0a392c0350e490aee5fe8c0f05762fb215fc86b174a0afc610486b85820b0c5ca42c597fa303c1628b9290c703e415541c5838a26da2d8ccf1089e16c41e64191832206b2247cc4f1742123c62e45e9965a211a2c1ce8f02de160a10cc2190bd1093610c824c8c47188c6ae45a198260f6c59241ff97f6314c5f481ff188112be5f28c1b187e2fdc0ff8c4c895b168418740fb895e12b407d48519302117c4444827870e0aaa407cef90e8d1f1e2418826864b0dd41c383248ebf1d7c0d5478f9876404c59a47478e8e1a0c39047499e3a2d4a3a3cc8f061a3f8a390cb2f0e420f844314721964e0f6c611432583ce0c9428743c9993e329c1ea8b568183404406080c507911b663f98de70be91a4e41e8e668d07194c647462d8d0a1a44439462b96de122c5b44629800a0822028c0510031189645688b28beb18c414845e9851609322f3c5e711350ac615883411f59179e45484ef1145178e402872516ba0462153c2a7052d16f66138c2f090e30aa2d0c6290485160e6bb8e8f0a3a13a2027cdaf009e1fcc7fb829088ff11fc613456d85261fcc14886d70da218c407a8fb2898f02fc428424384860c3a261c4c70992130c4f1419f833e065c0f3456b8fe21aa22abce6900ce17a4744452b8cca380a22dc7d502f6006425f804903cd0ec62f18d76869f0ec419bc939069e0cdc4d943b1933e25c2196cd4b0bd60cb419585e71ed90bb644989c485d723b427788e88237101408d42b191da0d0c46a421f843e049c4158d78845320546bc4097812e214a0dcc8e3011a226a026c04d0b1e0baa026cca1009a151c0dc86f71466081c64d84cb0c9208a469a820911e63b2400489091a362e2c2d485cb08b62e9c47c4229809a151c64d864903721bdc5198c7b0562172c69a8aa104510ac6026854719361bdc2e88cff115e30d210dc83f09d506e60dc85cd18c506e602685471a6a0bac0268547193615043d3821b0b7206e41d8885283730bac0268547193615043d385b90762328402685471936132c2a087a70dee28cc1038413041200140048ebb0372265468d84790d060ac2175c04d05bb151c102421b809a151c24a41b9921a226c02d8b228223044431282f705d2264a096c98d138d0446312898705da26e206fc1b911960bec17788ce809b086c65084cd1e96061409682dd0222037c2e6821b099a029c175828306de184469a8543034e065409c8117022a07bc13185cb0b9e16e4295804d118222445d98b470a4e12742438dfd131e31f2295ca7d140229ac55c8ab71576155c63a42eb81be1734088812d05ba086c26680a71e96045c08a8c731942172c2e78d350a8623fc217818505d5138615a82c117f50bae10d80df025a0b742668117022a31cc2e785cb1a6a150c47f821b01be173409682dd099a04440538d350a86065c09c8117022a07bc13185b90a02184460084ab009a29f45008ab9155e2ab47ea8aba85bb14ac096421b825a07bc7728d2f19c2353c6958ca1030a2d12096c1110b06080410d812d15560b72096cca1025a06162b0898312e20bc44b1412d825a1334604812d01be061459f412d85d6086c06f8583022208042a18ca10b9a172c2e784e119d2046407980f516520dd4419856b0ada149c09684391d5515b62e685210c1a100c390456b8a8615b427f8c1f0bd9138610d811101be160c10085cd0b960a0c2708c0919d2118420385a109fe3f3a270c5cd0506172c260856b0ba63572175c2eb099a037c65085cd05d6160c08882710a86172c2e78ee51a9e346466685bd19f6149c130878f001a104c1e68b2f190229b2232c4cd18110bae06f8583022209c4139821b0402150c2e685cb0b9e33a408c801301e60bac23287c711fe3974270446588c210bc5c7888a85d7150c2e685cf082618342308eaa8437056c407821b01be32842e785cb0b9a04442c185431aa617d417583751066056c764850f19721c8413884cd080613fa175c2711d921f0c13185b906220d945de881306422d942f28d1b0a4e15b42a9840308ca0baa312c98312de0bc44b042eb80420baa2fac0df0b06044410d82711d921f0c0ad8ca10b9a172c2fa87f5199610e45db45f58a86172c2e785f506ea20cc54b850e8beb2ef440986cf09621794316421b81be173465085cf0b963b242c18cb90a86086c2098c81088d15ae20384fe85632bec7da8b49197626942fa89728437037c2e785cb0222160c2a187c30b7a3b2465c821b05ba3d2c3fa86250562003c75d421b82b6173c2e587c30b7a3b2465089ed0436173c2e585cd082613040c284b10956143c41f850308ca22dc2b5421b82b6173c2e587c30b7a3b241318ca10b9a172c2e78185082616e425884ab0a1e265441f88b70a06086c3a445bd8d2631e447743b18762303a2d0c8051961160e2d08ca111be300429a854e8af330ac59883d5186d044670f81110a571f0c7648a2f159613340ad41119c3e0442175cc390af230ac5be8b9717be060c3a3411182b60bac650837b06e2354c40780df0042172c36c83110cea28bc67d8ec90f86056c2e685cf0b72082c00380090f7e40ac12e85530b7a12c42568cb918722424295811085d7037c76487c305d632842e685cb0b9e18ac48f82dd0fea14cc105862919720024209887511de3b242c1815a8c57037c5178cfb1d92))))) (q (q (q (ReplayFast.packedGroup 6 0x27744ec8575181a00442ba84ef18be0b0c5d14123899605b40f786cb144e31fc091884d116a3cc41b384fd082a048423c8a44844b04fc18584cb084900ae0b6838703de00ac57686cb18fe22d41024121926a04844ee402b827e02fc06188150802006c0b6838703de00ac3b4413f82da0e1c00d8467027e05240a58115022e2bb44388eb7009a14dc408413f8036119c0b6838703de0d4c20a83930d9604f4513813f024a013429b854704490e4e1c984018ca628ba1c9c01b08ce0e4c101854710dd0e4e2d5864110ad0d4e00d846702da0e1c0f781ad035e39cc63f894f06a6151c06d4353945e0c346b7430b82da0e1c0f7801b0802101c2018b89035a052408a811715da18c4263807d018e119c023804c85a7045408b870e8243006c44d830b02da132c26089d513b2264468a8619024226dc374835320161df43d487651be637c43ef89c9077a11a44bb82e905a60a6c25381a70b5211842298393145e00ac08144a782da0e74197435b85363672185c4ed0036226c00d80110aea238c0f4835b011a22cc38e81f71d262432008c66d0aea006c459830b0df2004444d845f1352129c3ff87d70b8122ce44d857508be26dc2e181ed179919b619a835306ae19b44b740839dba020c4fb41cf9a9a3c844484029839e077401442d78b1e0b5c01c854a9157073c0ee8158913b3b342a5489788360a0a0edc23303b522462a88d95009919a634f8ee08a2314d407b8ebf095611e43348179087e1442021c2370086009c0364629846618a46ea483384760822415c23b0a6a2b6206dc0271ebe21bc06d8768904f1b1c37d8242836b143c1cf8e4103691836720860d036a177c59d47fb80e233cc7168e1c8f97198c6fc4229814e3adc11444138de2151420947c98c0e2102114c36f04511e7e0ec8a4e8ddb0dbc0538d35045118ce37686328ea71d4c652478d9a6a152e11d854a832306440d947899ffe1fea14cc2990d5d1e1635287598cc6198442047498f120ee22dec5bd11a222ca387c4c715d900a601481588d0b07a40468d60826b04d441545818de61a142c085c915623492353c50f10662d92339c01b005608f47f545ff9a363a7c73a45e998162e4c5bc8bff17da1e1460745db8c7211d22ebc78707710ab615582ad002622722becfb70f3d09e613c8efe86631bc43a085850661159e3648bba8aa7172c3028cb880db006c036454b846608f402644e98272045c08a81ef09d2003403d882b11e513a612f825d0c62253a212c0c10d5d0f2632485da845314040d9421b8012003c0364203807e031a0fac42508461ab20f8c4251fc1038629c8fc681bb1d647fa84e8816f19ec53c8c5e816b316c33c8c5c81431b4c339850e813f33541bd406b8c92400200dc01b013e3c8400d806b03e2006c05a80b7102a3762035c20700d61544329801b03e22ea405a80b70451026e2a5860f0c8a159a035c06b003607c405a80b7102a006c03581f1047628ba049c4c91305019636486d10d4d006e00d80931c7d006e032801b03ea026c71a80a081273c8404940a180ca006c0fa8f8f02ad026e7c7815c81273ea4032c0651c7e006c04981df03ea057471a88c880cb026c03580650411026e04980a101b9024e7908092812b304c60883d31835024e049801b03ea057404a809a81b3183c34386048137024c00d8bae812708ec0498cb70135032629e83cc813708ec0498d33003607d4049823b17523d240ab40939e42006c0fa80c901b2024c04d88ab10c1032611d8d3503ea006c48b408f89062d6200dcf2103ea080c00d80a1011e2ea469a8154817703dc79f408f8ca6023a05cc66715bd023e103855100372444324806b0406244448580b7016a07740fa830d02aa00d45408ce903c6075c26587491d2602ec05c80a101c2115c76682070c82193c2a2801b04fa16442f48cb315f60f2404782b9104d023e6328b3707aa319a00dc0a11d9a006c209828319b6086c217401b8142038422b8ecd0c5e098c10380c9066a09c440983750cea193469485b70aa6006c413878f18720ae42948b7717b2225c5f8401b91222be45a485290afa1f2c3e4870f0f1a1f3c2eb886b0036023c5388bea8baf14a42ff83a50bad244648580bb016e077403581f5040e08ec0aa84cd006a33a4658895d1931242e77682038406352410281f5175208ec7c848ff8012082a47bcc6f18ee122c63548f3827203c4576890b122123be3528d2d0d592396324855091bf3d2c51984cc85bf14144f340f981f20b7a41bcebb16c5027675d8720812b025404e87dc85bf23dc16f87be8533392c14c8d1318c10e5e36786c5072d209e4a289711302231c2ce8dba8207077408184c6842f085c72e40a9803220dc05447bf904e1efa468c49d090a314a467cdb116aa0a4a16dc2db124d203e2c7880e914f0b2c45342a980260aa413048cb8cb63e5a16dc2db193922ce627848b18b9161e2c38ab4810b103c042421b8436140a277c977130a13bc4bf4837906e040a449c6c51165099e23d88928003099c000435f86be3882146c5650519212e22f884a89ff1b5c27f48c39d722a82460c695178d22ce3688cbe915b1bc4468489f870a2c2a449c0ff162d0bae17588e285ff0bfc44d439b87360e643648ea480df01bc7618d5f048d222e2af8592851b0a347bd42c58606401215fc2bf0589) (q (ReplayFast.packedGroup 6 0x26144188963105e25d4463896b0dca196c05884c912ed02c60b181e90162142c30a838100b63d543f787e70eee1c6c0e48d310eda1ce41f380cf023e0474107831b0b3e008c04484b681f703ec0fecd6d03e740c465040fb83c238dc6fb8d150df6377c65081f7070a081c0f885cb16ca3c8410482051a6a230c6a6903300120d743138a6f101207f40f9888d12122e2c7518c8301f507f6487862517f62e9408588fd053a240a0f9cddf03e2172c6fb8ca11c6e40cc10282631a9a1bec4618d351e4235bc68a838516ca07842dc805b164e07cc59a8b1b057a128c58f8d37167107ce5888b15057a2c620f8cdf703c21bec2e885a71a2a153a0f0cdf71c7a38da0dac8730dc20cc20d2c4391e99068e2bf8651125101b641c806c826b07741708b548243375402640f399ca115205bc5470c9e15142b5807c816b2b9405b80b4805f00bc70f40e997de308415c8bfc805f04d413d8a13005d01e6079847f185100be71a807903c201ac76680e9005e029c08c801300f203dc0908805013903ce2428491189903a611e813481b319243084079814e00bc13d827300f206d406c8c2117fa2fbc15c8bdd03c2021c082811901ee3064074848b090e34ec2118c1c81d325a4443896f12f2231418a86ef201607b471d4079805e068c139827b01b209ec0f1827f00f225a44b7833d067625ec46281a50d5901e613d81e300f209cc13f81f317ce317c5fc81f101e60c4c074896d0cf6316a0f9c27b03c609cc13f826303e62fa45fd831303fa1ab420880e903fd07f6659896d034a19f462e41f384f6078c03c81f301e704d40f0827304fe09ec1318001005e1ab47bc81a50846104407487c7095e10740a285e3089a104c7ed407984e636bc1428135044e09ec131802f044a15b442187f30bea01e42ef851d01e608741ff822317ba30545e781fd0e861cf4587804f1825088e1128273005e1fcc28e86d904fe09ec128822303e50946017856d05261b643088567034a3342112c2330269088e00087f1027e22b420885af0f95087641f84e709d507ce0538cb281b3036419541f198a2122c2438c2d0846316a0f1c4e10575078601781350eb6152a0e5c6f70ca906d601781a3814e2aaa09fce310ace1932091c6c70d9e1b5c0da412195ba1832081ca9d09162a32000c103027e048c53e812100022a742458a8d01d306942e94001827e021c09180e91546068c53a8a7b14ce00042138a988347048454e413f810e048c07481211546040c36686d50d520e1c54e8a751526299c53d867b062626ca081c087024603a413d81028247006c0918121081a2a741da86d50dbe078c36681f10832108c7738a8719e22a4c33b845c8247048c09ac02f0411048e36f86cd06da152a090c6df0d9a34d470f827f0242174420c854a824334d411d8f21022701ac77241039d8207641c281a307b903e64c1896705e225ca06cc3870396075c0b687248187087449340a98046391a04dc0250225020e2c0862c80fb3fd403e8548808f1b7c36486d70b922ee2016c8cb072100460f78011005a011c040cf2102ad011e008802d008e410203fc0690a99011e0f78363116a363c05187dc805b00b408b8832805b045c08a801102da0e1c0f7807b001a01fc09a802d03c228ca016c38702da01fc375804703de004408a811700f601d466f836306be131c040800d026a020c3a5802d01520c041ce866f013502a61c388dd1e86147429085e10bca2f0c5c68ae1085d01fe041801119c201fc1b19040810707bc1c3816d0022045408b80c300f7010440d4047822e0454008816d070e07bc0d3804700fe02a41978d1b19c60abc3118bc301b201ec26386cb1a560494041845481b306940d38117022a05b41c381ef0c6209543af881a80f7069c03f811703de01ec36587dd01870944820407b8036346403d820281530e1c36883010cd6036203fc16d0aae0caa023c117022a00440b681ef14663384513863103c100ae226828d089d00461c381ef0056011c3658c7f116a00442bf866f040900462658011008e07bc365812502da00ac63f884d116a0e1c79884fd120201fc05481f306ce34ac513813d0da23d0c06185b1081230d2061c64f05ba03e2054c6410c9e19241c3885506460c742d8857f0dc217b42b2881d0b6d01fe265802b070e05b402381ef0d9631fc42686410c923cc427e8901024a289c03f825706460c742bf85ed05162104529407f87460a42023c02b008e194c71f8a2e80fb193c3208bb8808f0d8c737402b802205b41c381ef0272045408b8aed0c62131c02384fd034a00ac03f807d04a609d476685768057132c008811702da0e1c57681150c62131c01581ef1d121ccc2ab8a330a6e19bc111407d827207bc77a807f0e9e342a023c4cb0022045c0b6838715da0454318801b098e00ac09c81ef1ad639cc4d783af008e28cc2ab80670a4213a2015c3630346069c80a807d10aa32bc75b898a802305b41c3813f05a600ac1868123145e00b409f81ef02da057c112836306ce048c015830d145e01a4263844309960e1c00881ad09fa099c0818321054a0e7c4848120802307bc0b6815f06c6006c09f812300560c345178069098e110c06180bf03ba0894230830b099606a420f8dc9002202a4133c47704ce14847bd401186c60d9c265838708f60c841cf8909126a) (ReplayFast.packedGroup 6 0x394a247ca9f093a12167668a7e88b701c428585072092116a22ec3a91535110e255843914950ea62478a7f090a0ea422e8a9f0a5a110c23f848b093a129c359844d160612bc57384910b160ffa257c3d508f5129e20d86dc8887110c51044858752123c22e8443153e121453f852d090e11fc51a83e11c7e280a243c49720b1121654f8443091e0ea420d86a10d6a18d4296849708fd0ea61d4848f090e110c54f8a2d0c7e2b34526848508362bca242c4850cf6358c56044919d7e12ac28e8a8f11a50ea654f844308ba121c24783a888b7141c82543a9892212bc1d48a29145a173420d8d0d146e1e1c3c587910f7201cc22d8a1d0cea3bfa1d4c4af0a0e129c566841b1a1a2bcc1d4878a895f128c250841b15ad129e253852d08fd129e283841b07d6156456b43a983060ea2248c6a10c7e1ad429684a308fd123e2438443153e105c350863f091e1084359448f8a0e0fac3cd87b91d6e1c1c250904a890f101436e44858a0e1c8c24e87b688ff0fac3cb8f4488f7052450a445d88862a7c13a8a210dba29a420b8a7f08ba127420d8a9488bb14b436e845d08f502a60c380a888f71014542445da0b63d1222dc50709ed113624e84a314ad110e20f86dc884b196c4d040379b7a00da20cc1ef1b1e2182126c06900c60932206ccf709e5102e1738c848277123c09d8b9d090e2e92204c1630631100645c81eb03d221f209dc48f091212846294001800204ea0dac0010369048e000812280f7000403d407d800201f209fc001027d020e0008082816f000405b43ff800214421f7c0010f110f7600086a681b7000406d43c980020f22064c00101910f6e0008552879f000439240a1800202821e5c00110c50ec60008586875f00041d8419f8002067a1d1c00108b50e7e00085e2873b000425d4397800234aa1c9c001190d0e460008cf8871700045dc438980020e5a0ccc00103310e1e0008562870b0004664438180022af21a2c00106890db60008aa686cf000434d435f800223021a9c00116c10cf60008b6486770004576413d800204f2198c00117890cbe00083ca86570004565432780022ad2025c00100950c8e000853c864300043f2431580020e7a189c00113d90c2e00089a685e300044cb42eb80022462170c0010afd0b76000887485a7000443942c980021da215ec0010f490aee00086ea856b0004369404180020102159c0010ca10abe0008604826f000409b40f1800203c2154c0010a1d079e00081e6824308246a6800502410a961758e9106fa275a087c49f021d0a8643d845f12290a667668db885230784519426786f600441b9425b87e61aba12cc001022a045c0cb870e834700040d142538d9e24c20a0c00102820102067c6fb019d093600081ef1511092e126884483f7000437041e39db6101c14141df880611520ecc0b1061d07461358cea83573534407820482ff0004322863d0a8a269c0058bb882ab29040aa83db07a62d320aacc9707c22d3a015ce8310aa00aa089c52704c219ac154410f893a2e92081c06302a903a612586d881bf107444b409b83c603a2000cecd0001024600d84668003040c04d8a7d14ba0e1c0e881d907120e2c53d8a671db62a0c0008e071d82096c12c8a99143e1484009826b056629d404882cb14ee38d4089409184d60e1c1c483851246249419d833d0ff500061c583871db62a0c53d8a7d14ba098c06f8001143e008c038810f02fa0244386871101ce1e443e68ee905323b2c53a8a7715320b2c15a855507de33ac15084cf153a3ad4546410f81be38d453d80df14ba29dc774851914e9037e14c80df05323b2206fc1df03a2043c06f8158821f029c3cf40df803629ec06f810f197a287a06fca77147a006c1c583871db62a0c1c483851d9632f411e8a99143e037c13386491539040e04d838703a207641c2810302fe29ec54c8c8d04fe06ac2c88cb282ff026c7748a5d070e0e2453d8a7505320c4c4538a768207090404d856f020600041418e1e822706ac45c810f84a628f2081c29903be07441e740cb80c601a400c409b822628f419a8a5d041a0e240fd801b021e026c53a829914ee3c8415b82cb140e013414880cb1105026e53e8387070a3b447758a8d02062a74076852d1a1a1e2c3e7817f01361d747eb417f85860a6453b410f83f628f453e8783153205fc1528ed1021e2a32152ca75147a07ec0bf8a5d03be0e2414c8a77056e0b2c45f8f211af10a6611d82a482273ba453a801b066a29f452e8389070a38d469a8f2114ee152c50382cb07be044c4af82991105044e69a8ee914ea38d453b8f210a960ae40898a9c854b077c0e88389070a38d4790840b061d0a660f6829187120e2c1c2894312be15f44b2428d895605e2097c537025d0a2e00d802e85130a24415823b1a9a3c8461c428998ae3c84599823b1a9a0f84616426784d615540388ceb1c5a1eb212bc431085e118477a42559fc630d2129c18114f5094611d854e844b3c442ba86e70fa5088e2ce8288843b0b2416381051e19083e00d885083ff006c11841fd845200e20f9c0c5053105d60ba8caa83e31b5444941e18466081207ec0fd064d047e5b6862a823b14d47f640fb8016408a067c2d70ba102c607d8df711f2081c6ef8ca105ce03ec68a898303e6189c0f086fb1a0222240f884571c6e0d7413181fd066a))) (q (ReplayFast.packedGroup 6 0xcc06f8a210a162384046801b113100ce00d80df0dba12141da802f0a1200cc23383f3085e08c445c893b071203dc27181870bbe1a7c30585930c3e1be418542318dba119c24283b507e610bc2c8802f0c1e16b42ee84e2830f012c24283b514422b045ca83c508b62b1a07bc04b144206040c38a568067037c24283b500661b0428580f7126624fc497887f1b960fcc495842f0ade170a0d2c04b034a288207bc6dd01ee0fcc23341a594b2060c58640f781be12141da802f0bde1aec35b842f1b9215bc2c88cb301ee06944f789c10a4a19fa0d2c0330d82378c01785ef00661b0435d86b7138a19fc40587fe81ef00cc360887711d6170c46d40df8dba2884242802302fa037c23080f7080a106c0d2816f01ba098c0778a84834b00bc07b804b0dba106c0d9869f066a15bc06f846108c617bc01986c10d76141c35b89e7114627ac2e1867f137e1ffc67787d71e2224f207bc0df0dba11840be8485005e141c07b840309fa14044f389eb13ae089424c83c9144212140118b09034a2bc2112c04b144212140118a4d14b206962ba80ee81ef1b7406f804b090a0ed4798842f087203dc1fa81a5107a12f20d2c5070dba037c1f9846113ce03dc21c843d0876012c798802f0bde00cc36086bf0d6e13041958169034a3d444f441a58c3e191c17884be82ef012c36e8485005e296424c83c91611037e06f85070a16273402586dd0806374a06fc5070a1627340b7802f1ba213f42d684e4809700bc06f85df0096183a063cb6b12e9012e01780df0bbe031c0258485076a199427d842f0d2216140fd852682e70cac08b84c681bf012c063802f01be2aa427181318bba183a06fc0c70096331436e8a21090a008c01986c10d76142c27684fb09fa037c47188e111da235423088eb026203bc1a3822482631214017804b0dba2bbc24083c915e1037e06384fb09da012c08286dd144200bc2f786bb0a1607040dd86b70262062c393872f0eda200434089d31366118c18d88a9048202344a084fb01be183c0b98f3e8263031c27e84fb056225ac06384fd09f60ac41a48984818f141c4eb850b139a14244ef802f1d6a1b742f780330d821afc35b8add13d2031c26084611ea2279a063c5070a12277c0178eb515ba27a40258a211a12338c2648af115fe2a941f5879900e5012e36e81770036119c02585070a1627344e480f7090a0ed401786bb038206ec35b8975018e274c30889cf16d6132c0988f9d11c2137c19540c795221bcc3328323065e3e740d28805009a05bc09b404b809605dc2858507139a0fe407b86dd090a0ed4349814b003605240268466809703dc28f802f01ee05dc2858507139a0fec1fc86930dba006c09c814508ce08c47e784dd09be0cec02580c708e20a3a118c5070a1627341fc883d01ed05de017817707e63ad20bbc6dd087203dc1fb83f5107a12fc01a87d481ef141c28487a281df0fac6828ed480e71764077846e80871574157402f9d9a03dc54f81770036010c0398a2915ae12840178a4680e7010c00d817701ee2a7c24e844d005e28da021c1770462010c00f837b003600bc0bb82310086007c1bd801b0dba0ea454f850704b20e9c1f083d50f221e8482984070886343457a8b0d0f1601cc3dc8a7309f205f465e43a78462010c00f8a9f0a5a175a12cc3a9153e295c12c8a58846305dc36e80f707522a7c5148adb074e2b5a021c1770dba03dc1d48a9f008628a456d8ad704620e9e8238407159908c60218a0d02ee2b5c54f84930942414456a404382ee2a7c021849d089a11ec24340438462006c0bb8043074e00bc52b43a7875205dc58686dd004a074422e404384620ea454f83e9004a096450b804316120f4c3398ae880870ea454f802504b2010c531802708fe2ba41d38701086911fe36e81770a0e1eec28a8045195a275a1f4c01b046200bc7908a0484632a7c00d81770dba03dc1d48a39146e280c24e904f0f6a1c043c883e9145a08c450d83a70f7628aa22ec40715e50966296825888872a7c29683b90f161ee436e81d1209e2c0c5798ae708862c1a1bdca9f0a5a03dc1d48a39146e09663a4904e83a33bdc1f441778dba03dc20e8a2081ef1b7454f845d0a5203dc0bb80231a7e0ee423f878b0f72413c0e88aef08062c0a0e8ca9f08ba03dc0bb80230a520ee43c587b9209e1e1c38081d104b2100c583837b07c228521bdc673003608c457383a714c10966221840315ce0f541d38a1503fe29820e8c52908fe2a120bbcecd02ee2b3407b8a1907e6067e28589c882ef03dc54f845d14fe105428582a30f361ee482a40f7953e123c0bb80f7090e3b3456b40f782ee117454f819f04b20dec20a80f703a2100c56641d18a16155415187910f8a3cfc0e88abe86f709641bd849b082a291a1bdc41515a90966294850b0946125c52a80f706f6100c578879d0cf209621bdc26b04b33cfc562419f882a067c01184971a7e2bfa0cfcad509062b420bbcecd14fe12442538177153e117429480231a7e128c257819f06f6096451f437b95c629441ea81491421067e2858403095612c4220843f09662bbc528819f0f3a098c1358ac3006a0d9c44f837a895f141c28489e509f6277a1d3c50b0a120e9a12cc491094e05dc07b8259006a04620bbc50b0a0e05dc4e944a7891e2a52248ca9f0922132c7bb44918bfa) (q (ReplayFast.packedGroup 6 0x1263258fff02a90076033801d00d603942558e8f09b63af4024833a81cb3b346128f211861019e766806680d73b340358067973603a444e823304762f4c6028067047901ae79080e9113a3adc6128c471c6a076c0358c0517a6312c24e80e50542019c5fa82cb12c103a6766801d1e4230d41d9882b009a3f8a072ce35180a00d415c82b0803b03a46258c43003a2e6c01a8ecd184a122c71a80e505162e041d2878701ce0a94158cbf5041238ac44e8066854b38d460283bf1c562f4a072cc4901d2312c00e8b9b1e423b346218c25091638d46028d63182e0b0459585d5186a14b400f853501ca055200ec0e91d9a0072118c649113a3ffc77140e99e423b341188c3480cf30147908c350542309429a8673044a055468d8b2b189618bc3278c43003a007c296848b0baa2e6c01a8e1f01ea39a403382630f7e0c44074852101c216dc61e8433054a180c16087d9182e09c45f142a58c023092150cc8b186a0054149c5351ec900766128c431e422cac625852d003a0a3e61a825f8a6a055200ec62f0ca60074602423d97ea0adc0758227059608f4595889d017a1dac17e862f1d9a3f7212dcdb91afe16f20dac11b08a504762a6830d02a901de351841b0842109c27d858b0b22047434b868b0d3a19d40da82d3099601dc2c886a30b16006c34e88511c3e0afa03bcc171702312c61282c10c6e01dc62141b58b161a5c34581b484b309dc46d411d8d2e1a2c108841b023a3f9411e811d0b92156c34e86a317861a5c34581fb0b22103c2138e1f0036132c5178c0501ba3cbc22788f104c9047621086970d1607ec17582e1064e187c604855f023a0f5a129c25b08cd093e28d81548143028433882dc849725c4640824b118e07a4444424b928a15f44c04215913a3532108c1fb02a9072e0f6857c82ab153c44e8548826319bc17040bd8e76039c10882148103194c014406d913a073c014c541113a1bdc2d580290af60e1432182b310ae01b44678569073a030405880bd1c6a07bc2bd8080817b0dd46598f211a9a0552036c30500531bdc2d580290c4201cc3b38131039500a62a0889d0b56233c1c98301105a093c05e842900da00a414b42318a6a0892061c51b018508a613e8668844b3b8c44e87a6817b1bdc2a081a3119e094c2b480bc83fb2dc444841f3852609c412441d1850e0b820e4cb670e9d071e64586530099070600d82a081af006c0948d2f1aba0564022886f01ad06ee1ea8b98834b24bc2be891a833f0d9c06f41878786177c7b94183913a125205ec0bd04bd00fe01f84548127024c4bb4123853a2fea06cc64901b23ffc3d340d981b2048c2a186490de60c841ee85df1a3a3f3a035c78d00d503fe0648c3481ef0fd44dd40c7887e0f1a03ac07501ee031c07f869d0d3e387c76281b28303360c6c08ad3049900be01787c082ef00bc0e44143805e1b0a09ec6950d120aa207fc0f71a9214040f780f7018e387c0fe8b0501de06b46e98695061a05ac7208fa307dd03de2c881ef04520dbc28080a70ede1bb47b78e73050610bc08a811704963b6a063ce110a02387c06380751a9203be0f781ad1e62075c12687c281bf1bc43c240dd90fe117c49f40c7847601d203bc8ff08f101d6376820480e70a1c3b3403386a206fc39a402f890a00cc762802e806700bc36e8a9b0066101c51f8a85004a074420e849f1529010e40b85490086149a025c07500ee04f2019c28b005f012c36e8485144200bc285850701be00cc4e688e9018e0edc23188a3011a01cc06e841b1de6140c33a80ef030229343ce8a5881df142c564879d1581037603985070066037c4748a210dba142c4e68485018e118c451808d127a0ed4217859106fa2a52039c0330a0e121406380df11d2142c4e686dd144200bc21e8439080603740c1807309322b9c2ef847d160e0f5407f813d1429037606380330a0e121436e840300960ed406f88e901ee0f1428589cd07ea118c45181bb038e1b0435b846113ce3594489802f14ae0a943e4835e818f141c4eb80338dba288401785ef0d76142c0e086b7006613b4201841b09f6031c66280ef028627244ee80dd1352118c23081811136276434087f70ffe1db43eb831b048236bc75389508287012c51f80ef018e00cc27d802f0a12042c3088add12f903be063803309f61b7420d840301be288424280230a16238447188ed02ee11844758575044a03bc2468aee81bb012c5108485004629340e88a58818f00cc01785df09f6183c0174073890a28840c180dc806700cc10385b901be012c36e84851442142c283850908c2238444c808d1266163c0d280c700e60e9469e87870a2e1e842368a5103062c0a039c0c70a16037c01986dd08c22384510820711320234499858f034a03dc2dc804b090a00bc2f786bb038206ec35b807313a61cc427a80dd891a2c0a039ce9f0a1600bc33a814312ea201c3e2810b14861e840398a50818f12141da80330a161b7423080df11c228841038899011a24cc2c7842f005e13740cf80c713a61bcc1ed40c78a16037c47086bb038206ec35b80c68067037c36e8485076a00bc01982630462372c1f98463085e0e2406e8e5909c6075c57585df1032115412c81f3096a3b841c586f906720ddc0c341f384c61aec0e08509135a415c45089e103e6350c4a942598d22161419185268463) (ReplayFast.packedGroup 6 0x28607a9031113a16ac040811d0b9a173c127883304a21254004902d042214cc1418249014212b208ed0310202345c7068081113a27e408e80812059047644e8833120a209a080c58f206103d681889fb113a27e4379858d1066094424a80070012200c108902d0a660a0c3338e1b05ba07cc63840c78c86215a000c0011cf1029603a86f10d1a0c8c07a83cd000a1d6c378868d064603d41e680050d4602940638bc30762082a07ac6f113f9031e1e682e1018e111413e8ef10855029612f80a5051a2b740bc40a58de221940bc40998a66055204bc0f500f60462031c4f51309012e03d8096803325c403a80a502522e1400c8dab18b10066052807b02522e145d28133125e27141ab811d02460264013812b120e018c0a9804b003204044db81250ac207fc46f412598ee324c0d48489192904760958907013208e40948075170a01ec0528bfb174a0adc67640a580ea04a43084099824602640528273125d029603a8099048207bc095890700f60b1409489c30246021c4db811d12e2270c4e289b7131210dc3f4874d014904762608ea3077502964b8835704d9026609489c303de04ac483807b058a262430a8123013228bc6ec82e7098225c4052874b138a3d6c3f487e1026624bc4db811d1a960bc45da411d938a26fc176865910910296095890700f625c40f782c5131204a44e189a31396049204cc1ef0256241c03d82c51312048c0538099014a31fc4978ab3033204744d18971067e397a095c227026634cc09141298246021c00d88950256270422f8129120e016c068871b0fb6029c4e0892f159e0492094c129024601ec0f7830d0302066c0af812c8267029c091412d8036225409589c108be0072095c183024504a6091801100ea39c2091c07b02560cd44b881290f661dd40918011134604b461989be825b348c736829b1b3a2622091c1290f661dd44b8812302560cd403d81ef025a06b46e984d302da26fc4d18d231cda0a6c4c48d11099904b64e181290f561fdc4b8812b066a13b428089c51ad219640964129824a26dc09984ed025200444d1812d098a18ec4de846915b904a609984fd138604ac09984ed12e2048c4db8335137e19646b487fd0fd6052c4d18129077626f430981bc825304ac1b186750c22270c4db8971024601ec0f7812902b2130421b89891a2217ac09b414b8cb235a43fb876d13961314691898919ea26f2099c9b712e217f433a812300f607bc0d68dd301de05840b689bf05da109448384d51346131423489bd15ba270c30882f9192904b627e89be824726dc095833500f607bc4b88075138a17f409981ad1ba605a40b689bf05da10944d1812d02460c144e1850d10021e5431d84690275048e0918970825b27141738611060a04b44c441338256351c099412d937e331c096413392e201d44e2812b02660c3418189c31312272c4d18363206104de01c8908826713f44db897100ea27142fe82e7137e04cc4c4830f0022268c14e877117f626f42f58adc826701d44e289bf0cb204ac0ce84ed136e25c42fe82e7066a07bc18289c30a1a1ff43b0813305360872099c12b066a01d44e289b7137e1964276830513861434400879503de0674513820506c6268c262863b137a11a409984491475048e4c4831f024504b656e8771137904ae4b8807500f621340b781b309da07bc7468dad025620a477c8d58825726dc4e285fd066e26fc4d1807b098204ac26581c5137a11e46ce846b075632a2095c9b7138a17f432f89c30c2235a440087950c7611a47668bb0824b01d44e2411f8c9602ca047c11f011d047636583ca822f32140f783691c463d72051c07b03de055c20c80a3034101ee03d8d34822b02c415840f99eee303a079c0f9025a0ba417b899c813b10e4217407b80f6006c08a8117098e2274797809d003901ee04e80f3113a045408b813703de0cec03d82bd072e006c79d82b0813b03cc0f7801b022a045c44e8467098e079c0b9833b024a0aec3ad809c81e701d40eb81d5049a05ac08b81ef01e6052c419881a81e7387c00d81d703aa09340c9819502de045c3ad8197183a179c16c816d02d60454079842f05061fe40f18219108903ce44e801b03ae07541268193032a05bc08b8197183a179c16c8467022a284c0b5884f02da07bc08e8155108e10140ae8649099604ac2c182ab19ca03cc0ed82a6829705b40ca814b1d420d3a153c2a7013621440e58970817b03ac16580bc83fb40c40fe40d986820362081c1250205031e29c80c681870c0c06142fd88be176a06dc01b01b50bc60d485fe85d71dfc3eb86ef1d4d0b4e1b9807506e101e603c8c4f18aa1204615408f96b6023c5af42b188ce3cbc00e42a98aca15a415942a581623d720a0c21b10de05020e5c8891302072c4a242a385ea25da150ce9d0e120a8a020c1d7008222aa11ec6f10e820aa2072c1ed01c908a66dc84d9121103a60748b791782098c1328bdb1816387c11e841717fe0a841148c0f0bd21c8c3c3879100fa1a3434c81fb080a161440f8c031416301a114c38904521a7c7c58314854330245ff82631c7e0f84591423d8b9a2f02074c41b17810396374844b0e89037632d829d06860c6206cc1631cd5035e00d80dc808b0364472403f808a00fa035c46707ee1152033c12901ae12f200ececd1e422cac00e8fd11889)))) (q (q (ReplayFast.packedGroup 6 0x47a013c01b004d05de00d81b48207006c081410180360402052c01b0149050600d8140822b006c08a41758036072a035c01b00d505ce00d825882e3006c125416b8036094a0b4c01b0801058600d8f2482bf006c298415d80360e7a0abc01b05fd054e00d905c82a3006c13b414f803622220a6c01b1101052e00d88a48287006c43b413780362252097c01b1151000e00d8002812f00d404b4009801204ba095c1270256028a099c8db10ee23ac096c1ed01b504ae44e8db6825300c441941258092003c0368121913a36dc09041238cb627fa08fce5d056100be0578143005e1d5c16687bc823b1b6c261411b80d2030c16d4115911e117c4cc41079df234d46ec40fd8036047207dc1ef06560e5a077cd4d00990376261846481730d9405c40db9f6e170206cc61f030d033e67682c305722e4202fc5030806017a066c07b01dd02ae37880ce80e73ddc62c404582ee1d5411140298c66251c41a400f8462003a013c1ed03d621e2007cecd008a19244fc8a231121003629b815480171954004c621044100060008009001638e4314400b913a00046ca889d000200241438f21034616ac7ef8a5f113a23ec29d8c34800b14dc44e851280030024434800100520024379889d040e17242d38075044a1fb43a98423000a0134437821b004e036c0a782c906fe2922002c00102a600a42e485a7044a1fb42118009186a17242d3822500ea16a436b82070de63184794828d000a00340078ef102a2219c1bf83a28003227400089f910060b5c004906280030b5c00486f30ba2081c143854100ea0b5c01480090de622742d485a50b56002c25280fb0846071c437821b00020534101837f10ce05ec1b64057850e0aba014c009040e1bcc44e802900d233fc2e885a50b4e002c4338ecd085a3cb4006886f196230d2014c58b00121bcc2e885a50b4e00a4005c00b02a900a600486f30ba233fc44e88671d9a081c026842d10de3cb2004c029008200a412786f3113a028479081fd04120dac0048d95042207c42564041913a073a014c5cd0b961bcc44e828700e6074401483851e420abc3528221082a0132001c04100ea000a020cd15136e226c02089a913ba12e43bc876d0f021c6c667800303da25dc0f7807b00ae02ac4c880dd1cda05846fa89d6815727646ce8127060a0a6c0518e9b00a606fc22f80d480af000c4bb80411352345444d89b7010e015c4c880a70521015e03d84b90ef21db43c0871b03da037475781bf13aa03342658053036d000e02089a91a2a26dc4ec88e3141e1de43b689770006015c4ee400393b234544db80411352238c4d58a0f0efa1d843bc876d12ee000c0dc8935015626441ad88e313b2345402089a91356000c0dc89350b221bc44db8a0f0efa1d843bc876d0efe1f5c4bb80ab1322058c18c8d230cae275c3b38867104a0bfc04240ab82c60ba406e829d1cda27744eb86f10b22219c2f782c6800725dc4db8a0f0ef21db43c0872f0efa1d940b1889b03da27d40c689c909da015c4ee800313220ba414e8e6d0156275c03485ff17d9000e50787790eda25dc3c0872f02c607b40c481070e36217442f82911b3a098c14d845f06320c5c32e800281571bc417480d91f36195c4ea86ab0d4a187c02cc8250279015e0b18e1501ba0a6c02b40038dde3ab46f580d1015602b412380590005015e6ce89908083276468a89b7113601044a889770022238c1a682eb1b8d010607e822713b2226c22f8d15136e1bbc0f6885d10be0a14081893512ee0d2c6e2877d0f021ea43b2872f0022409447181b9132228941a882e900a6016402b81bf038602ac0c48105020e182438184c109961cf44ea82d50082084a081ce49056103f64ec8d15136e1bbc44d81ed121a14fc2cd805b12a2272472e820d054608b2067cbc30caa0c0411e8d90814701ec6bc40858d621ae42e24069847606aa033c07b03de040c42980691075010630b852f095100fe01f8041101e0c1c6a64041807e0c1c102403f846a028c01f84610b52033a01fc1f70732010404280fd0146020c7c585930abe00fc2d188d300d2019c08083451dae0de415e40679c3e22aa020c0fd0146046c494801b016207dc10d886f07421b1c3648067022a01040da411b81fa028c2c785c703ee0e8436386c900ce04540da81d71a3222ac01a82c8822b3b5c6a783528203206408d886c81fb020c0588ff48167006c15840a380360452042cc6d010709f4750407f81fa227404180b30c7a1914324830b0716221405188410bba040403f8cfd113a09e42a2837502ea05c4065407f8502227413c854500f607bc03f84d3010a08fa08ec8510039040644e80830166191431e830b1082177432480fd014622140808279023a33f41ba411d9a9e0cca080c07b0c11028e44e80830166191431e830b1082177c324838b1e4209d46ab80a31e420c246598add0a8a18244028c1b079a1682041c89d010616440bf40fd913a192c041811e81eb13fc5a888d6814320cc0038005113a12540508d4d1e4240c407a865305ae0a0c1548261018e172c2d48f2916c503d644e8495014218a46a68e351e4203d4818824f13f2094429a811d024612b408080fd109a32041e841238142047444e89f910060fc4818411d84a214cc1278833000e227424a8629206217342e782830422098419480b10485) (q (ReplayFast.packedGroup 6 0x36ec4cc89e705d21412047cdbb17ad020e02b80df0fda01f201ec03d00a6015c37886550002006c18086a51786219403a8ecd02b6346440288370c3a077c048403d80ae006c3788ecd0caa186c432886708ee000400180571e42023a00bc6f1002e058422f8dbf1381005e0128033136e042c26589bd00ea00fc260801b00b20cd402b86f1007a23bc497829109da02344c4818f0e561cb43d48719002e37c46f980d11c2626fc1de89b500b6253474189070a8e05aa01ec025006626dc26589bd00ea00fc00d805900ae1bc41b289a307c6219c4df403380ea00f445c803f11b601d40128059066a00cc3b187791b8a0e3c47582f50a8e22c2019c075004a00cc17382e905ea233445888df0a8e076a019c0750996239c02c836511aa009400d833500ae1bc41c78f9b0ef223343b68d9d0536348c019403d80ea00fc01284c10036016419a80570de2098c46d84cb0522238c47388cd05d20e3c3be87a9002e00ce43388e8804b01d40418025118e1bc4054801b00ae098c03a88ef09da02640a789710dde00ca012c0610162083c02c8361010601d4260833500ae231c0a78831105e25ac47c898103d202340b1805b0e3a1a1406881050e2e1c4c38a871b0f261cfc3b687290fb60f9c1f2818d010a009408787b1063610243c3824501d608ac01e86fe8107020c49080750036015c37888c70152029427686a50cca25fc27889768153000410740a58036015c37880a510ce25fa052c8f900b20d944b5836b12e2053c03a88c7066a197c05484d7014a25c40a78059066a25d405589810a7e1bbc09689f305423efa055c6f11b7d02a60a7805b0f5e1ecc38c87750ee60f046ed89751cca2512052cf17013300044c040839242015c00d80df0106016434782e08107151c10780d300b20cd404185b50131020e0ba897080fb016402b864103a60d9c12d407992ee258c4bf801712f9016602c80570036104a02cc05900ae006c56f82871d9a132c69a82290005016602b801b15be199c33083010cc6207400d90310252076c00381070b65015e378807d0106003c00d80570d5604fc332853501b214ac766807880af015c31e80590165020e303808310062064059409981220072041c687055d01f603e8083055d0256790815a8107181c401800280af181c401805680fb0a1c001406b827a01aa03bc349024501ce03d885280d301a4144407180360bca035c381033d004e009811280cf0b5c12b4037806e3b34790807b1ab201aa01bc683005b227403385010162028417384ed00e23c8427e81fd066a01ec1b1889d006e1304016807313e227742fd898480e73ddc4bb85f713b500b60168019025e400c4f8402d805a0062038cf2100ce3b34050819d00f6194c035cdd901f61c82033c0a1113a019c03d80b103de0b4c05381ad00d6076479086531ab101ae03d81ef1e62227418289f903222f22033c07b03de05b40d781ad06c63522023c07b02b50116504806a80870e0c16782d1008900fe0a8813302e500ae58d81bb172d009e76687208037019c16b806900363fd403e804711160554059802b007e115c01380c31fd900fe033801b1d9a0b5c4698ff5008601f400e841b11b2055416b80028057006c03382d70b2602cc766807d007e234c7fa80430a9a055407b8101083623645e5807b039a099c04a402785ae164c7c58ca28037019c03a82d70166006c7ac825f02ee02fc0a981550a6e01a404c81dd05c6047c2c28f7b0662410c03b8027030a0992013c1531172387c14a401b88b201a403382d702fe1d6403a8077015608f405b8335016616d468a801b02d224fc06b81a48037345422c806900ce0b5c0bf8759047a02cc2da8077015602dc19a859500ea009c16b856f0036117c0af813702a216fa00dc2d70ade170400d87db02a2378c38d8137053e2532013cd1508b201a403382d702fe1d6411e80b30b6a01dc05580b7066a161442080750ade270447589570296009c04680af04de26c46e580a51302279c0b2802b003a3d0420f81c90e2a03a45c3872905860622015c2d70166019c22b8ecd00563cec61a8de70195019e034808300ce0b5c03485890b2201c400e820f00e6061464e8f0b00d209f404b82be80e73b340348f2118c501c616b80b300e209d46d7407185ae019c7c482d7083e106c22b80670b221bf42c4807300d20cf408d8071019a05c2038c41b0b22019c03889f10ac201a46058c0f04fa19ec5fe4071882e107c202841b0b22019c131806901ba17ec2fc85f701e62ffc5bc8c03181609f403880a917f9037603380690ac2303a039c06705ae1542033c2d700ce36dc6a6825500ce01a413e8d3504fe01cc20d82950ede231c03fc00f057d019e16b806904fa019c07e807f057e025c04d406785ae02cc088843f01ba115c13a8daf00d209f4239827f0b121644039864f10820ad404d806702e1044606e8417083601a413e8f210b221e3c2bc8c01088e19ec160898481bb003c039cf2100e5030e0fc8adc80e73b346458073028201fc16b8ecd08362364001407385ae154412f824f0d2601fc01f8f590186164416b86fd00d2037408e811100e603ca061c2d702aa030c2a8414185ae01a47f181d3016604040eb88ab028234620bccf21145d050e790821e800f0a0c70d8007106504ce0f681428037006c099411f8036) (ReplayFast.packedGroup 6 0x53c0f48117118d00c60188039054a25c201cc051007623e40a780390dde07b429f822d0152251201dc03900620144036814f007625c437784d11b8625d40578945045e397201dc307006100e60188051029e016c47c830d060e00e44c1403180a201b40a78031128a167401d885912e100ee68a803a806300c401e8061007600c201ec083164600f40a7403181062c8c0a78031007b016c47c4031829e01444b884750efa1d94041803102b6130400580a105fa085c106898312c6132c16a897c80770034490897713a2261430880f88063053c0418b2300f620144bb803100b623e401d88c700da08d46ee89850c22018c36280351eee3244674805f192900ee4c1814f00a200e64b8809305f900c67668d1512e2053c03d88c703d20144036838d02ce0eb400b8c810b2a16744ba8945018a00c4265814502721904007864f00060ebc19288f68063053c028806d071a005c4c2840d124201ec46381e902ce16744a28f2119022bdc0488374805f003449040258b3a02bc1c18043005d008603d83fc801b3c0404382630072098c818800d19b200544bb400d8036003401881b0801b0034012800504c638fc12f80391a0602ac1ea8b7f04d6304a006c263007202b40078f21008a098c01080150076330c006403b901a00f4032400d804a0034002805d18d200f401d405d815a097c00783d500ba2dfc01e826917c101761ea825f17e61f8c3c7403b96fa2fc45e880bd00761c2c38f805d011a0432032c0b1164d01160f282e7145e2dcc0128263001a023c032824f04be0a5c022825c81632c843f18b34804b0094043c00f015900960568263010e00947668e1f0029021e68a8f21011e115c82f82632062078470f801504c6099c03980a1010d011e01b8046815b098c70f82631c7e40c40ad40ab962609ac592408380a6020a054c20d0141029610b800a811f023c7668c8a811f3b34003800f002a023a051c1ef00f60562000c0010d050286000811e8007000400140918002040a047c00101f901160008044810f00040b84081800205aa03ec00103b501c60008ff880db000410740698002074a033c00119cd01960008f8880a300044c0404f80022702026c00112ad01060788050805710cc005401d9a9a005600e8f21002a010406740159e42007402082bf009a005401582c318010056000803d1aa6076c12f804f0526005466082e101c2019400d842c80cb000421f8090809b3c840ad804180021d1a01ec27100f900767668f21003a00047f1878e803b00047908b351d9a30bc5d2823b0466303c15b8bfb07c20f7c62c801d0f1e097c0488293087e193c32082e302620c4a016c0010aa1007e0008090801700040594009801200c4145800f1e4220cc0ad400984f609fc004800b0d5a0194000803105161074208801d02ae20cc0bc8cf080170024053827f04e600c413d8263010e007c05a841d0822002a00fc9dd00130a2c14c828b04f609cc053801f001200c42118cdd1966284c104401f84f6029c139828b1ada07d466e8909065a3342005c00113b2001400e85bb09da140c0ab8d4b001620cc1cd400b8002055c21988e3136e22dc7df8c150fb22f72004c32d1212108c09d40079c3e001c0078001006a007441980970136083a003c00103b600d400d8eb7001e09c4104856d0012193c3208545051610c421680bb034e001c1c3809700e23394193400984be3adc61a4007806a01ec01e4005800a3c845994005800e00040298005076a007c1f083df1872315c00e800f07fe317c628852d09160ee43c380e700d2076c6068bd5077e025c5fc400580d2001462b8f2116660f84003cecd18590016766800117463034790800f18be0b0c61c8293185a076c07187e3002a03b45fc8d1b18a100060038005205a0002003c0050081000644e80011e4203ba000c0b1113a00140ec8037024e001c000837505ca002410a8f21051d002600285cf03f60942003c005113a02840e740058162227479080050b96023c3298d4d191500160028215000e3c84005804c800f00b406382b3070a0204004818305ae001a016c0051e4222748188928801300dc1ba40059e42194c00282150099001610a889d0a82190432981d110ae0b8441f806d07b204d400481831e4236c40338503000a00b2036c54105c220fc320865303a21bdc0c1889d05ae0e1c2b4842f14de04ac281400b8dee227403681250015026605680d4811f16ac09040198032236a016c02d0145020e7908b2280fb0c741568b83040a0fb4169403d828a0572019c6bd02cd005e00b80330002000c02b807d007a3b340a38c8a80fb015c048803d1d9a051c02c805711b21c84347843f056500f67668b9e8067194c00bc03d002e00940198075007e006c02c833500ae1bc432080010006020c766807d0d1e0d9c2ca808f01320ba4085864109960294054801d0056045411b8a5a8153132c4578e4b0b6a1fd44a48999022a15f2052c149100a03fa04cc059007a132c00d80250002005c00180330216020c766807d0d1e01d402b86f11726052440280c91682117c43382de811f000c08584cb03a6023c02d82f5172605246bb886a811f07046dd891480fb015c37886a501be1fb4332807c81073b34378801b00ae219c22b8641004a00cc03a803f0996016419a808306ce165404780b90522))) (q (ReplayFast.packedGroup 5 0x13400688bb069a0534411882108be216c06d80210b2e16642fc85f1002e1c1200cc01900ea256a00cc025002201344ac814d002f07b422f801e80230e34006891b0052029c0a68023002e000c47a830d00220064066895112aa00941a784ed0bfa0392014c04d029a07b41c68017004a22f46e2877f0fae1dec3f080230dde22ec22f8951010a0d62011c38d12b6005e00b814c803f17dc17b8020800f003448d800311ea252c6ee86e3004a045c003895b029a22ec0f4852312a1001e37a80031bba23d2001c22700050016006891a800700b468a814d000601d44ad804d003600142b8800d1236029c0be88f500b63b347908b271626008c0378b1d006e09c40394003809a23d4001801b117600144a888211046117c0f6800712b6005c4ac82fb106a132431c400788be016c0f686ef1b9a0d542b9857109ea1e043bd8dbb1a4e1cbc38d87e10d721664044808b005e035434081bf0be600c40c54001803e052400384030016006c0078001006a025c03d8145004a34d4674820b079e026c672844104e200a403880f51f9d00a668a864100d604c41ba401f80363adc790807d000e00d4145800b003e10bc21e83f7028a0102010c033005100660b780a709fa0082001c02d0006241c00c8151026e013c00b89c50dce166c4da901b129a16d4062800d125e00942918de5134500c60848736803f027400f402f80aa0262015c35d142500960178025006200ac01c8983030a029401d814f128a02bc028803105ce01b4804820d11bd00ee0a7805100da00c41738025005600e40c280a5128a02bc2ce8127130625c40f680a319ae212c3e8857d00a634c419a8cd11902353c70540398056053c012897103da0144377806d00720e543bc876d1e2e25d400b8985007615f44a28e5d1c9236bc11b896b0482011c70488c68077053c0288025007225c401581ed0dde0e5478b89750efa1ea426084cb007a251410b803b00f100f64b8814f03da01443778039072a1dfc3eb8ea680771144060808080730cd402c8c8100220d3a015c031004a25c447c8cb5029e0bbc4b18a33041a00ac463805b002e26146e6877d0e7e08aa015c14f00a201b4018802512e232d4177896314660834015894505ce050a015c6ef0b3a1d443de40259a2a01440a7802511f200e4015897500620b9c0368983007625142ce80af14621f6c3e8871b1a622efa01dcdaf04e23a82012c05100620b9c4e889850dce00ec4638039005625d40a78d151d42260c1ae896b0cb6058c01e8963004a25146d782411c121db43fb807712ed00f66ee86c700a201b40a783ed1a0e251410680af201100ee20580308073) (q (ReplayFast.packedGroup 3 0xe00580031d9a01a4033800f0a4e14d479087208017002c01a80030411002e012801d00070c340014009804a001e766800c8007001c11980030015001e7908009004a080400d85450466004402582830026182400a8391000e046200acf210096004c1808a33191239a404d4013800201fa008c2331466151476680251e4234541388011008e18246a7801300ae338c4098374802700441808bc31e42011c138801b00260c9c5d5800a8027345479083011a9e025c04f4011800200360078014800f0a1400940039cba000a002c0150049000e002800311ea00344a6802b000d00360088959004a006417b838d007e) (ReplayFast.packedGroup 1 0x300020092001c00320810006000800680073c8400180050002009a001c00304bd0016004800500920252002cecd0009))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21869 : (runProg 6 (evenMask 217) (s21869,get4 s21869 0) p21869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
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
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h36 h48 h76 h82 h88 h90 h100 h102 h106 h112 h116
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u116 (R u113 (R u82 Z2571 82) 113) 116)
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s21869 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3878,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 Z902 82),Z5954,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u102 Z1951 102),(R (R Z7503 u24 24) u88 88),(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z2987⟩,⟨⟨(R u65 Z238 65),(R (R Z4809 u48 48) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1122,(R (R Z6364 u24 24) u88 88),Z1122,Z1122⟩,⟨Z2138,Z7648,Z2138,Z2138⟩,Z3200⟩,⟨⟨(R u65 Z452 65),Z5245,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1426 76),Z6656,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u102 Z2394 102),Z3318⟩,⟨⟨Z688,(R (R (R Z5581 u48 48) u90 90) u112 112),Z688,Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6952 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2781,Z3618⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4353 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z965 u81 81),(R (R Z6047 u24 24) u88 88),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 Z1967 102),(R (R Z7521 u24 24) u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u127 Z3051 127)⟩,⟨⟨(R u102 Z289 102),(R (R Z4890 u48 48) u112 112),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1259,Z6407,Z1259,Z1259⟩,⟨Z2155,Z7698,Z2155,Z2155⟩,Z3222⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5336 u48 48) u90 90) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1480,(R (R Z6793 u24 24) u88 88),Z1480,Z1480⟩,(R u113 Z2534 113),Z3417⟩,⟨⟨Z711,Z5658,Z711,Z711⟩,⟨(R Z1657 u88 88),(R (R Z7091 u24 24) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u63 Z2823 63),Z3697⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4468,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1023,(R (R Z6116 u24 24) u88 88),Z1023,Z1023⟩,⟨Z2010,(R (R Z7545 u24 24) u88 88),Z2010,Z2010⟩,(R u116 Z3105 116)⟩,⟨⟨(R u79 Z343 79),(R Z5103 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1301,Z6503,Z1301,Z1301⟩,⟨Z2242,Z7764,Z2242,Z2242⟩,(R u63 Z3244 63)⟩,⟨⟨(R u76 Z602 76),(R (R Z5414 u48 48) u112 112),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1506,Z6822,Z1506,Z1506⟩,(R u116 Z2678 116),Z3517⟩,⟨⟨(R u15 Z734 15),(R (R Z5747 u48 48) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1791,Z7157,Z1791,Z1791⟩,(R (R Z2882 u24 24) u52 52),Z3773⟩⟩,⟨⟨⟨Z173,(R (R (R Z4660 u48 48) u106 106) u112 112),Z173,Z173⟩,⟨(R Z1075 u81 81),Z6279,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u102 Z2059 102),Z7567,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u127 Z3151 127)⟩,⟨⟨(R Z402 u88 88),(R (R Z5168 u48 48) u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1390,Z6572,Z1390,Z1390⟩,Z2340,(R u127 Z3263 127)⟩,⟨⟨Z618,(R (R Z5514 u90 90) u106 106),Z618,Z618⟩,⟨Z1530,Z6850,Z1530,Z1530⟩,(R u113 Z2733 113),Z3566⟩,⟨⟨(R u79 Z753 79),(R (R Z5857 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1833 36),(R (R Z7402 u24 24) u88 88),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u113 Z2947 113),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),Z5987,(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114)⟩,⟨(R u102 Z1955 102),(R (R Z7507 u24 24) u88 88),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R (R Z3012 u106 106) u114 114)⟩,⟨⟨Z249,(R (R (R Z4822 u48 48) u90 90) u112 112),Z249,Z249⟩,⟨(R Z1154 u24 24),(R (R Z6375 u24 24) u88 88),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2143,Z7655,Z2143,Z2143⟩,Z3210⟩,⟨⟨Z466,Z5266,Z466,Z466⟩,⟨Z1438,Z6683,Z1438,Z1438⟩,(R u63 (R u15 Z2420 15) 63),Z3326⟩,⟨⟨Z692,(R (R Z5604 u48 48) u112 112),Z692,Z692⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6972,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u102 Z2789 102),Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4376 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z978,Z6063,Z978,Z978⟩,⟨(R u102 Z1971 102),(R (R Z7526 u24 24) u88 88),(R u102 Z1971 102),(R u102 Z1971 102)⟩,(R u127 Z3062 127)⟩,⟨⟨Z294,(R (R Z4900 u48 48) u112 112),Z294,Z294⟩,⟨Z1280,Z6450,Z1280,Z1280⟩,⟨Z2214,Z7722,Z2214,Z2214⟩,Z3226⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5350,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1491,(R (R Z6797 u24 24) u88 88),Z1491,Z1491⟩,(R u49 Z2546 49),Z3452⟩,⟨⟨Z717,(R (R (R Z5689 u48 48) u106 106) u112 112),Z717,Z717⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7107,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z2840 127),Z3719⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4496,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1048,Z6132,Z1048,Z1048⟩,⟨Z2019,(R (R Z7550 u24 24) u88 88),Z2019,Z2019⟩,(R u116 Z3111 116)⟩,⟨⟨Z353,(R Z5114 u90 90),Z353,Z353⟩,⟨(R Z1312 u18 18),Z6527,(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨(R u36 Z2256 36),Z7783,(R u36 Z2256 36),(R u36 Z2256 36)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u76 Z606 76),(R (R Z5439 u48 48) u112 112),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1510,Z6827,Z1510,Z1510⟩,(R u116 (R (R Z2694 u100 100) u114 114) 116),Z3525⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5819 u48 48) u106 106) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1813 u100 100),Z7163,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u116 Z2886 116),Z3814⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4692,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1086,(R (R Z6295 u24 24) u88 88),Z1086,Z1086⟩,⟨Z2083,Z7617,Z2083,Z2083⟩,(R u127 Z3162 127)⟩,⟨⟨Z406,(R (R Z5183 u48 48) u112 112),Z406,Z406⟩,⟨Z1395,Z6595,Z1395,Z1395⟩,Z2345,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z645 79),(R (R Z5525 u90 90) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1540,Z6869,Z1540,Z1540⟩,(R u113 Z2744 113),Z3579⟩,⟨⟨(R u15 Z760 15),(R (R Z5864 u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1892 u38 38),(R (R Z7410 u24 24) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u113 Z2956 113),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4140,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,Z6007,Z935,Z935⟩,⟨(R u102 Z1959 102),(R (R Z7512 u24 24) u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R (R (R Z3017 u90 90) u106 106) u114 114)⟩,⟨⟨(R Z272 u38 38),Z4836,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1176 u88 88),(R (R Z6383 u24 24) u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2147,Z7672,Z2147,Z2147⟩,Z3214⟩,⟨⟨(R Z483 u12 12),(R Z5297 u106 106),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1447,Z6713,Z1447,Z1447⟩,(R u127 (R u79 Z2447 79) 127),Z3380⟩,⟨⟨Z697,(R (R (R Z5634 u48 48) u106 106) u112 112),Z697,Z697⟩,⟨(R Z1628 u24 24),(R (R Z7082 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u102 Z2799 102),Z3642⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R (R Z4407 u48 48) u90 90) u112 112),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z999 82),Z6076,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u102 Z1976 102),(R (R Z7532 u24 24) u88 88),(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R Z3092 u52 52)⟩,⟨⟨(R u15 Z309 15),(R (R Z5069 u48 48) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6472,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2223,Z7747,Z2223,Z2223⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z556 79),Z5371,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1497,(R (R Z6802 u24 24) u88 88),Z1497,Z1497⟩,(R u116 (R u113 Z2621 113) 116),Z3458⟩,⟨⟨Z721,(R (R Z5702 u48 48) u112 112),Z721,Z721⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7127,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z2849 127),Z3739⟩⟩,⟨⟨⟨Z139,(R (R Z4540 u48 48) u112 112),Z139,Z139⟩,⟨Z1057,Z6147,Z1057,Z1057⟩,⟨Z2027,(R (R Z7555 u24 24) u88 88),Z2027,Z2027⟩,(R u116 Z3115 116)⟩,⟨⟨(R Z376 u24 24),Z5127,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1351,Z6547,Z1351,Z1351⟩,⟨Z2300,Z7819,Z2300,Z2300⟩,(R u127 Z3254 127)⟩,⟨⟨(R u76 Z610 76),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1514,Z6832,Z1514,Z1514⟩,(R u116 (R (R Z2699 u100 100) u114 114) 116),Z3536⟩,⟨⟨(R u79 Z745 79),(R (R Z5833 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1819 36),(R (R Z7310 u24 24) u88 88),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R Z2909 u88 88),Z3826⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4716 u48 48) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u82 Z1107 82),Z6326,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2121,Z7638,Z2121,Z2121⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z434 65),Z5195,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,Z6611,Z1401,Z1401⟩,Z2355,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5538 u48 48) u90 90) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1547 u90 90),Z6880,(R Z1547 u90 90),(R Z1547 u90 90)⟩,Z2755,Z3593⟩,⟨⟨(R u79 Z786 79),(R (R Z5871 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1897,(R (R Z7491 u24 24) u88 88),Z1897,Z1897⟩,Z2969,Z3864⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4208,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z949,Z6031,Z949,Z949⟩,⟨(R u102 Z1963 102),(R (R Z7516 u24 24) u88 88),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u63 Z3037 63)⟩,⟨⟨(R u102 Z282 102),(R (R Z4879 u48 48) u112 112),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1181,(R (R Z6394 u24 24) u88 88),Z1181,Z1181⟩,⟨Z2151,Z7690,Z2151,Z2151⟩,Z3218⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z5312,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1470,Z6730,Z1470,Z1470⟩,(R u49 Z2524 49),Z3395⟩,⟨⟨Z705,(R (R Z5647 u48 48) u112 112),Z705,Z705⟩,⟨(R Z1653 u88 88),(R (R Z7086 u24 24) u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u63 Z2811 63),Z3665⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4424,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1010 82),Z6095,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2004,(R (R Z7537 u24 24) u88 88),Z2004,Z2004⟩,(R Z3096 u52 52)⟩,⟨⟨(R u79 Z334 79),(R (R Z5084 u48 48) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1292,Z6486,Z1292,Z1292⟩,⟨Z2237,Z7754,Z2237,Z2237⟩,(R u63 Z3238 63)⟩,⟨⟨(R u76 Z595 76),(R Z5402 u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1502,Z6816,Z1502,Z1502⟩,(R u113 Z2632 113),Z3467⟩,⟨⟨(R u15 Z728 15),(R Z5736 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1737 u38 38),Z7136,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2859,Z3746⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4648,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨(R Z1070 u81 81),Z6163,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u36 Z2036 36),(R (R Z7560 u24 24) u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u63 Z3127 63)⟩,⟨⟨Z383,(R Z5141 u106 106),Z383,Z383⟩,⟨Z1376,Z6562,Z1376,Z1376⟩,Z2327,(R u127 Z3258 127)⟩,⟨⟨(R u76 Z614 76),(R (R Z5504 u48 48) u112 112),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1519,Z6842,Z1519,Z1519⟩,(R u49 Z2719 49),Z3553⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5847 u48 48) u106 106) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1825 36),(R (R Z7398 u24 24) u88 88),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u49 Z2932 49),Z3830⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4765,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1111,(R (R Z6356 u24 24) u88 88),Z1111,Z1111⟩,⟨(R Z2131 u106 106),Z7643,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3195⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5231 u48 48) u90 90) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1409,Z6635,Z1409,Z1409⟩,(R (R Z2370 u38 38) u48 48),(R u127 Z3297 127)⟩,⟨⟨(R u79 Z660 79),(R (R Z5569 u90 90) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1551 u90 90),(R (R Z6947 u24 24) u88 88),(R Z1551 u90 90),(R Z1551 u90 90)⟩,(R Z2776 u38 38),Z3614⟩,⟨⟨(R u79 Z792 79),Z5911,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1905 102),(R (R Z7499 u24 24) u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z2980,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),Z5955,(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨(R u102 Z1952 102),(R (R Z7504 u24 24) u88 88),(R u102 Z1952 102),(R u102 Z1952 102)⟩,Z2989⟩,⟨⟨(R u65 Z239 65),(R Z4813 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1126 u88 88),(R (R Z6370 u24 24) u88 88),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2139,Z7650,Z2139,Z2139⟩,Z3201⟩,⟨⟨Z455,(R Z5251 u106 106),Z455,Z455⟩,⟨(R u76 Z1428 76),Z6659,(R u76 Z1428 76),(R u76 Z1428 76)⟩,(R (R Z2397 u106 106) u112 112),Z3319⟩,⟨⟨Z689,(R (R (R Z5582 u48 48) u90 90) u112 112),Z689,Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6955 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2783,Z3619⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4355 u48 48) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z966 u81 81),Z6054,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 Z1968 102),(R (R Z7522 u24 24) u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u127 Z3056 127)⟩,⟨⟨Z290,(R (R Z4894 u48 48) u112 112),Z290,Z290⟩,⟨Z1260,Z6410,Z1260,Z1260⟩,⟨Z2156,Z7700,Z2156,Z2156⟩,Z3223⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5340,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1482,(R (R Z6794 u24 24) u88 88),Z1482,Z1482⟩,(R u113 Z2535 113),Z3418⟩,⟨⟨Z714,(R (R Z5659 u48 48) u112 112),Z714,Z714⟩,⟨Z1659,(R (R Z7093 u24 24) u88 88),Z1659,Z1659⟩,(R u63 Z2826 63),Z3701⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4484,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1025,Z6119,Z1025,Z1025⟩,⟨Z2013,(R (R Z7546 u24 24) u88 88),Z2013,Z2013⟩,(R u116 Z3106 116)⟩,⟨⟨(R u79 Z344 79),(R Z5104 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1304,Z6511,Z1304,Z1304⟩,⟨(R u36 Z2244 36),Z7765,(R u36 Z2244 36),(R u36 Z2244 36)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u76 Z603 76),(R Z5418 u90 90),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1507,Z6823,Z1507,Z1507⟩,(R u116 Z2680 116),Z3519⟩,⟨⟨(R u15 Z735 15),(R (R Z5748 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1808,Z7158,Z1808,Z1808⟩,(R Z2883 u24 24),Z3774⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4668 u106 106),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1076,Z6287,Z1076,Z1076⟩,⟨(R u102 Z2060 102),Z7568,(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R u127 Z3152 127)⟩,⟨⟨(R Z403 u88 88),(R (R (R Z5174 u48 48) u106 106) u112 112),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1392,Z6579,Z1392,Z1392⟩,Z2342,Z3264⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5517 u48 48) u90 90) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1534,Z6851,Z1534,Z1534⟩,(R u113 Z2738 113),Z3572⟩,⟨⟨(R u79 Z754 79),(R (R Z5858 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1836 36),(R (R Z7404 u24 24) u88 88),(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u113 Z2952 113),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),Z5990,(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114)⟩,⟨(R u102 Z1956 102),(R (R Z7508 u24 24) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R (R Z3013 u90 90) u114 114)⟩,⟨⟨Z258,Z4827,Z258,Z258⟩,⟨Z1168,(R (R Z6376 u24 24) u88 88),Z1168,Z1168⟩,⟨Z2144,Z7656,Z2144,Z2144⟩,Z3211⟩,⟨⟨Z478,(R (R Z5288 u48 48) u112 112),Z478,Z478⟩,⟨(R u76 Z1439 76),Z6688,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u63 (R u15 Z2421 15) 63),Z3351⟩,⟨⟨Z694,Z5606,Z694,Z694⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6973,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u102 Z2793 102),Z3637⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4392 u90 90),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R (R Z993 u18 18) u24 24) u52 52),Z6067,(R (R (R Z993 u18 18) u24 24) u52 52),(R (R (R Z993 u18 18) u24 24) u52 52)⟩,⟨(R u102 Z1972 102),(R (R Z7527 u24 24) u88 88),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u15 Z302 15),Z5060,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6460,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2217,Z7736,Z2217,Z2217⟩,Z3227⟩,⟨⟨(R u79 Z550 79),(R (R Z5359 u48 48) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1494,(R (R Z6799 u24 24) u88 88),Z1494,Z1494⟩,(R u49 Z2547 49),Z3454⟩,⟨⟨Z718,(R Z5692 u106 106),Z718,Z718⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7108,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z2841 127),Z3733⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4500 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1051,Z6135,Z1051,Z1051⟩,⟨Z2022,(R (R Z7551 u24 24) u88 88),Z2022,Z2022⟩,(R u116 Z3112 116)⟩,⟨⟨Z366,Z5116,Z366,Z366⟩,⟨Z1343,Z6535,Z1343,Z1343⟩,⟨(R u76 Z2278 76),Z7786,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u76 Z607 76),(R (R Z5450 u48 48) u112 112),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1511,Z6828,Z1511,Z1511⟩,(R u116 (R Z2695 u114 114) 116),Z3527⟩,⟨⟨(R u79 Z742 79),(R (R Z5824 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1814 u100 100),Z7169,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u116 Z2891 116),Z3816⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z4696 u48 48) u112 112),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1096,Z6302,Z1096,Z1096⟩,⟨Z2084,Z7633,Z2084,Z2084⟩,(R u127 Z3163 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5187 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1396,Z6600,Z1396,Z1396⟩,Z2347,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5528 u48 48) u90 90) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1541,Z6870,Z1541,Z1541⟩,(R u113 Z2745 113),Z3581⟩,⟨⟨(R u15 Z761 15),(R (R Z5865 u48 48) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1893 u38 38),Z7426,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u113 Z2958 113),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4172,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z940,Z6011,Z940,Z940⟩,⟨(R u102 Z1960 102),(R (R Z7513 u24 24) u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u63 Z3024 63)⟩,⟨⟨Z276,(R Z4842 u106 106),Z276,Z276⟩,⟨(R Z1177 u88 88),(R (R Z6386 u24 24) u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2148,Z7677,Z2148,Z2148⟩,Z3215⟩,⟨⟨Z484,(R (R Z5303 u48 48) u112 112),Z484,Z484⟩,⟨Z1452,(R (R Z6717 u24 24) u88 88),Z1452,Z1452⟩,(R u49 Z2510 49),Z3392⟩,⟨⟨Z702,(R Z5636 u106 106),Z702,Z702⟩,⟨Z1629,(R (R Z7083 u24 24) u88 88),Z1629,Z1629⟩,(R Z2801 u114 114),Z3654⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4408 u48 48) u90 90) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u82 Z1000 82) 116),Z6079,(R u116 (R u82 Z1000 82) 116),(R u116 (R u82 Z1000 82) 116)⟩,⟨Z1977,(R (R Z7533 u24 24) u88 88),Z1977,Z1977⟩,(R Z3093 u52 52)⟩,⟨⟨(R u15 Z320 15),Z5071,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1287 u81 81),Z6474,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2224,Z7749,Z2224,Z2224⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z557 79),(R (R Z5393 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1499,(R (R Z6804 u24 24) u88 88),Z1499,Z1499⟩,(R u116 (R u113 Z2622 113) 116),Z3460⟩,⟨⟨Z722,(R (R Z5704 u48 48) u112 112),Z722,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7131,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z2850 127),Z3741⟩⟩,⟨⟨⟨Z141,Z4632,Z141,Z141⟩,⟨Z1058,Z6148,Z1058,Z1058⟩,⟨Z2028,(R (R Z7556 u24 24) u88 88),Z2028,Z2028⟩,(R u116 Z3117 116)⟩,⟨⟨(R Z377 u24 24),(R Z5131 u106 106),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1364,Z6548,Z1364,Z1364⟩,⟨Z2303,Z7833,Z2303,Z2303⟩,(R u127 Z3255 127)⟩,⟨⟨(R u76 Z611 76),(R (R Z5495 u48 48) u112 112),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1515,Z6834,Z1515,Z1515⟩,Z2700,Z3538⟩,⟨⟨(R u79 Z746 79),(R (R Z5834 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1820 36),(R (R Z7313 u24 24) u88 88),(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2912,Z3827⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4720 u48 48) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u82 Z1108 82),Z6343,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2125,Z7639,Z2125,Z2125⟩,Z3175⟩,⟨⟨(R u65 Z437 65),Z5206,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,Z6615,Z1403,Z1403⟩,Z2358,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z657 79),(R Z5541 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1548 u90 90),(R (R Z6887 u24 24) u88 88),(R Z1548 u90 90),(R Z1548 u90 90)⟩,Z2764,Z3595⟩,⟨⟨(R u79 Z787 79),Z5883,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1899 102),(R (R Z7492 u24 24) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z2971,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4252,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z951,Z6039,Z951,Z951⟩,⟨(R u102 Z1964 102),(R (R Z7517 u24 24) u88 88),(R u102 Z1964 102),(R u102 Z1964 102)⟩,(R u127 Z3045 127)⟩,⟨⟨Z285,(R (R (R Z4885 u48 48) u106 106) u112 112),Z285,Z285⟩,⟨Z1235,(R (R Z6395 u24 24) u88 88),Z1235,Z1235⟩,⟨Z2152,Z7692,Z2152,Z2152⟩,Z3219⟩,⟨⟨Z512,(R (R Z5323 u48 48) u112 112),Z512,Z512⟩,⟨Z1471,(R (R Z6734 u24 24) u88 88),Z1471,Z1471⟩,(R u113 Z2530 113),Z3397⟩,⟨⟨Z706,(R (R Z5648 u48 48) u112 112),Z706,Z706⟩,⟨(R Z1654 u88 88),(R (R Z7088 u24 24) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u63 Z2814 63),Z3666⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4444 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u116 (R u82 Z1011 82) 116),Z6098,(R u116 (R u82 Z1011 82) 116),(R u116 (R u82 Z1011 82) 116)⟩,⟨Z2006,(R (R Z7538 u24 24) u88 88),Z2006,Z2006⟩,(R Z3097 u52 52)⟩,⟨⟨(R u79 Z335 79),(R (R Z5098 u48 48) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1295,Z6490,Z1295,Z1295⟩,⟨Z2238,Z7755,Z2238,Z2238⟩,(R u63 Z3239 63)⟩,⟨⟨(R u76 Z599 76),(R (R Z5404 u48 48) u112 112),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1503,Z6818,Z1503,Z1503⟩,(R u113 Z2633 113),Z3498⟩,⟨⟨(R u15 Z730 15),(R Z5737 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),Z7139,(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,Z2873,Z3756⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4656 u106 106),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1071 u81 81),Z6168,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u36 Z2037 36),(R (R Z7562 u24 24) u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,(R u63 Z3128 63)⟩,⟨⟨Z390,(R (R Z5144 u48 48) u112 112),Z390,Z390⟩,⟨Z1382,Z6563,Z1382,Z1382⟩,Z2328,(R u127 Z3259 127)⟩,⟨⟨(R u76 Z615 76),(R (R Z5505 u48 48) u112 112),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1520,Z6843,Z1520,Z1520⟩,(R u113 Z2727 113),Z3557⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5848 u48 48) u106 106) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1827 36),(R (R Z7399 u24 24) u88 88),(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u113 Z2940 113),Z3831⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4780 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u82 Z1119 82),(R (R Z6358 u24 24) u88 88),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R Z2133 u106 106),Z7645,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3196⟩,⟨⟨(R u65 Z447 65),Z5236,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,Z6639,Z1412,Z1412⟩,(R u102 Z2382 102),(R u127 Z3299 127)⟩,⟨⟨Z669,(R (R Z5571 u90 90) u106 106),Z669,Z669⟩,⟨(R Z1552 u90 90),(R (R Z6948 u24 24) u88 88),(R Z1552 u90 90),(R Z1552 u90 90)⟩,(R Z2777 u38 38),Z3615⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5915,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1906 102),(R (R Z7500 u24 24) u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z2981,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114),Z5959,(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114)⟩,⟨(R u102 Z1953 102),(R (R Z7505 u24 24) u88 88),(R u102 Z1953 102),(R u102 Z1953 102)⟩,Z2990⟩,⟨⟨Z244,(R Z4815 u90 90),Z244,Z244⟩,⟨Z1129,(R (R Z6371 u24 24) u88 88),Z1129,Z1129⟩,⟨Z2141,Z7651,Z2141,Z2141⟩,Z3208⟩,⟨⟨Z459,(R Z5261 u106 106),Z459,Z459⟩,⟨(R u76 Z1430 76),Z6672,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2401,Z3324⟩,⟨⟨Z690,(R (R (R Z5583 u48 48) u90 90) u112 112),Z690,Z690⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6957 u24 24) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u102 Z2787 102),Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4356 u48 48) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z967 u81 81),Z6059,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 Z1969 102),(R (R Z7524 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u127 Z3057 127)⟩,⟨⟨(R u102 Z291 102),(R (R Z4898 u48 48) u112 112),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1273,Z6431,Z1273,Z1273⟩,⟨Z2203,Z7701,Z2203,Z2203⟩,Z3224⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5341,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1483,(R (R Z6795 u24 24) u88 88),Z1483,Z1483⟩,(R u113 Z2537 113),Z3420⟩,⟨⟨Z715,Z5662,Z715,Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7094 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z2834 127),Z3703⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4488 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1031,Z6127,Z1031,Z1031⟩,⟨Z2015,(R (R Z7547 u24 24) u88 88),Z2015,Z2015⟩,(R u116 Z3108 116)⟩,⟨⟨(R u79 Z346 79),(R (R Z5108 u90 90) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1307,Z6515,Z1307,Z1307⟩,⟨Z2245,Z7777,Z2245,Z2245⟩,(R u127 Z3248 127)⟩,⟨⟨(R u76 Z604 76),(R (R (R Z5427 u48 48) u90 90) u112 112),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1508,Z6824,Z1508,Z1508⟩,(R u116 Z2682 116),Z3521⟩,⟨⟨(R u15 Z737 15),(R (R Z5749 u48 48) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1809,Z7159,Z1809,Z1809⟩,(R (R Z2884 u24 24) u52 52),Z3810⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4672 u106 106),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1084,Z6292,Z1084,Z1084⟩,⟨(R u102 Z2072 102),Z7578,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u127 Z3153 127)⟩,⟨⟨(R Z404 u88 88),(R Z5177 u106 106),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1393,Z6583,Z1393,Z1393⟩,Z2343,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z622 15),(R Z5518 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1535,Z6855,Z1535,Z1535⟩,(R u113 Z2739 113),Z3575⟩,⟨⟨(R u79 Z755 79),(R (R Z5859 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u36 Z1843 36) u52 52),(R (R Z7406 u24 24) u88 88),(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,(R u113 Z2953 113),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3886,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,Z5991,Z917,Z917⟩,⟨(R u102 Z1957 102),(R (R Z7510 u24 24) u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R (R (R Z3015 u90 90) u106 106) u114 114)⟩,⟨⟨Z261,(R Z4831 u106 106),Z261,Z261⟩,⟨Z1171,(R (R Z6378 u24 24) u88 88),Z1171,Z1171⟩,⟨Z2145,Z7658,Z2145,Z2145⟩,Z3212⟩,⟨⟨(R Z480 u12 12),(R (R (R Z5294 u48 48) u106 106) u112 112),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u76 Z1440 76),Z6695,(R u76 Z1440 76),(R u76 Z1440 76)⟩,(R u127 (R u79 Z2443 79) 127),Z3372⟩,⟨⟨Z695,Z5607,Z695,Z695⟩,⟨Z1606,(R (R Z7054 u24 24) u88 88),Z1606,Z1606⟩,Z2794,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4396 u90 90) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z995 u24 24) u52 52),Z6071,(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R u102 Z1973 102),(R (R Z7529 u24 24) u88 88),(R u102 Z1973 102),(R u102 Z1973 102)⟩,Z3068⟩,⟨⟨(R u15 Z305 15),Z5061,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6462,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2218,Z7737,Z2218,Z2218⟩,Z3228⟩,⟨⟨(R u79 Z551 79),(R Z5366 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1495,(R (R Z6800 u24 24) u88 88),Z1495,Z1495⟩,(R u49 Z2549 49),Z3455⟩,⟨⟨Z719,(R (R Z5694 u48 48) u112 112),Z719,Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7112,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 Z2846 127),Z3735⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4508,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1052,Z6139,Z1052,Z1052⟩,⟨Z2024,(R (R Z7552 u24 24) u88 88),Z2024,Z2024⟩,Z3113⟩,⟨⟨(R Z374 u24 24),(R (R Z5123 u48 48) u112 112),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1349,Z6539,Z1349,Z1349⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z7790,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u76 Z608 76),(R (R Z5460 u48 48) u112 112),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1512,Z6829,Z1512,Z1512⟩,(R u116 (R (R Z2696 u100 100) u114 114) 116),Z3528⟩,⟨⟨(R u79 Z743 79),(R (R Z5828 u48 48) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1815 u100 100),(R (R Z7307 u24 24) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u116 Z2897 116),Z3817⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4708,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1097 u18 18) u24 24),Z6306,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2104,Z7634,Z2104,Z2104⟩,(R u127 Z3164 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5189 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1398,Z6603,Z1398,Z1398⟩,Z2348,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z647 79),(R Z5531 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1542,Z6873,Z1542,Z1542⟩,Z2750,Z3589⟩,⟨⟨(R u15 Z766 15),(R (R Z5869 u48 48) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1894 u38 38),(R (R Z7489 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z2961,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4176 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z941,Z6015,Z941,Z941⟩,⟨(R u102 Z1961 102),(R (R Z7514 u24 24) u88 88),(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u63 Z3025 63)⟩,⟨⟨(R u102 Z277 102),(R (R Z4855 u48 48) u112 112),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1179 u88 88),(R (R Z6387 u24 24) u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2149,Z7684,Z2149,Z2149⟩,Z3216⟩,⟨⟨(R u76 Z486 76),(R (R Z5307 u48 48) u112 112),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1464,Z6718,Z1464,Z1464⟩,(R u49 Z2515 49),Z3393⟩,⟨⟨Z703,(R (R Z5639 u48 48) u112 112),Z703,Z703⟩,⟨(R Z1630 u24 24),(R (R Z7084 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z2806,Z3658⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4419 u90 90),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u116 Z1005 116),Z6083,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z1978,(R (R Z7534 u24 24) u88 88),Z1978,Z1978⟩,Z3094⟩,⟨⟨(R u79 Z328 79),Z5072,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1289,Z6476,Z1289,Z1289⟩,⟨Z2229,Z7750,Z2229,Z2229⟩,(R u63 Z3234 63)⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5399 u48 48) u106 106) u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1500,(R (R Z6805 u24 24) u88 88),Z1500,Z1500⟩,(R u116 (R u113 Z2623 113) 116),Z3464⟩,⟨⟨Z723,(R (R Z5728 u48 48) u112 112),Z723,Z723⟩,⟨Z1712,Z7132,Z1712,Z1712⟩,(R u127 Z2852 127),Z3742⟩⟩,⟨⟨⟨Z147,(R (R Z4636 u48 48) u112 112),Z147,Z147⟩,⟨Z1063,Z6151,Z1063,Z1063⟩,⟨Z2029,(R (R Z7557 u24 24) u88 88),Z2029,Z2029⟩,Z3120⟩,⟨⟨(R Z378 u24 24),(R (R Z5134 u48 48) u112 112),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1366,Z6551,Z1366,Z1366⟩,⟨Z2318,Z7839,Z2318,Z2318⟩,(R u127 Z3256 127)⟩,⟨⟨(R u76 Z612 76),(R (R Z5499 u48 48) u112 112),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1516,Z6835,Z1516,Z1516⟩,(R u49 Z2706 49),Z3542⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5839 u48 48) u106 106) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1822 36),(R (R Z7318 u24 24) u88 88),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u49 Z2920 49),Z3828⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4732,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u82 Z1109 82),(R (R Z6350 u24 24) u88 88),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2128,Z7641,Z2128,Z2128⟩,Z3177⟩,⟨⟨(R u65 Z440 65),(R (R Z5218 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1405,Z6623,Z1405,Z1405⟩,Z2367,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5562 u48 48) u90 90) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1549 u90 90),(R (R Z6932 u24 24) u88 88),(R Z1549 u90 90),(R Z1549 u90 90)⟩,Z2768,Z3596⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5903,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u102 Z1900 102),(R (R Z7494 u24 24) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z2977,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4268,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z952,Z6043,Z952,Z952⟩,⟨(R u102 Z1965 102),(R (R Z7518 u24 24) u88 88),(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R u127 Z3049 127)⟩,⟨⟨(R u102 Z286 102),(R Z4887 u106 106),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1236,(R (R Z6398 u24 24) u88 88),Z1236,Z1236⟩,⟨Z2153,Z7693,Z2153,Z2153⟩,Z3220⟩,⟨⟨(R u15 Z524 15),(R Z5327 u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1478,(R (R Z6779 u24 24) u88 88),Z1478,Z1478⟩,(R u113 Z2531 113),Z3399⟩,⟨⟨Z707,Z5652,Z707,Z707⟩,⟨Z1655,(R (R Z7089 u24 24) u88 88),Z1655,Z1655⟩,(R u63 Z2815 63),Z3668⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4456 u48 48) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u116 (R u82 Z1012 82) 116),(R (R Z6114 u24 24) u88 88),(R u116 (R u82 Z1012 82) 116),(R u116 (R u82 Z1012 82) 116)⟩,⟨Z2007,(R (R Z7539 u24 24) u88 88),Z2007,Z2007⟩,(R u116 Z3099 116)⟩,⟨⟨(R u79 Z340 79),Z5101,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1298,Z6492,Z1298,Z1298⟩,⟨Z2240,Z7758,Z2240,Z2240⟩,(R u63 Z3241 63)⟩,⟨⟨(R u76 Z600 76),(R (R Z5408 u48 48) u112 112),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1504,Z6819,Z1504,Z1504⟩,(R u113 Z2634 113),Z3500⟩,⟨⟨(R u15 Z731 15),(R (R Z5739 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,Z7144,Z1765,Z1765⟩,(R Z2880 u52 52),Z3763⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4657 u48 48) u106 106) u112 112),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1072 u81 81),(R (R Z6238 u24 24) u88 88),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2040,(R (R Z7563 u24 24) u88 88),Z2040,Z2040⟩,(R u63 Z3139 63)⟩,⟨⟨(R Z400 u88 88),Z5146,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1388,Z6566,Z1388,Z1388⟩,Z2338,(R u127 Z3260 127)⟩,⟨⟨(R u76 Z616 76),(R Z5509 u90 90),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1528,Z6844,Z1528,Z1528⟩,(R u113 Z2731 113),Z3560⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5849 u48 48) u106 106) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1829 36),(R (R Z7400 u24 24) u88 88),(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u113 Z2943 113),Z3832⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4788,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u82 Z1120 82),(R (R Z6362 u24 24) u88 88),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R Z2134 u106 106),Z7646,(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3197⟩,⟨⟨(R u65 Z449 65),(R Z5240 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1418 u12 12),Z6652,(R Z1418 u12 12),(R Z1418 u12 12)⟩,(R u102 Z2383 102),(R Z3316 u112 112)⟩,⟨⟨Z671,(R (R (R Z5573 u48 48) u90 90) u112 112),Z671,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6949 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z2778 u38 38),Z3616⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5931,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1911,(R (R Z7501 u24 24) u88 88),Z1911,Z1911⟩,Z2984,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u114 114),(R (R Z5974 u24 24) u88 88),(R (R u82 (R Z913 u81 81) 82) u114 114),(R (R u82 (R Z913 u81 81) 82) u114 114)⟩,⟨(R u102 Z1954 102),(R (R Z7506 u24 24) u88 88),(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z2992⟩,⟨⟨Z247,(R (R Z4819 u90 90) u106 106),Z247,Z247⟩,⟨(R Z1153 u24 24),(R (R Z6374 u24 24) u88 88),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2142,Z7653,Z2142,Z2142⟩,Z3209⟩,⟨⟨Z465,(R (R Z5264 u48 48) u112 112),Z465,Z465⟩,⟨(R u76 Z1437 76),Z6675,(R u76 Z1437 76),(R u76 Z1437 76)⟩,(R u63 (R u15 Z2417 15) 63),Z3325⟩,⟨⟨Z691,(R Z5601 u106 106),Z691,Z691⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6958 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2788,Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4372 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z970,Z6062,Z970,Z970⟩,⟨(R u102 Z1970 102),(R (R Z7525 u24 24) u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u127 Z3061 127)⟩,⟨⟨(R u102 Z293 102),(R (R Z4899 u48 48) u112 112),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1277,Z6432,Z1277,Z1277⟩,⟨Z2212,Z7704,Z2212,Z2212⟩,Z3225⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5345 u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1490,(R (R Z6796 u24 24) u88 88),Z1490,Z1490⟩,(R (R u113 (R Z2540 u81 81) 113) u114 114),Z3451⟩,⟨⟨Z716,(R (R Z5683 u48 48) u112 112),Z716,Z716⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7100,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z2837 127),Z3718⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4492,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1046,Z6131,Z1046,Z1046⟩,⟨Z2016,(R (R Z7548 u24 24) u88 88),Z2016,Z2016⟩,Z3109⟩,⟨⟨Z349,(R (R (R Z5111 u48 48) u90 90) u112 112),Z349,Z349⟩,⟨(R Z1310 u18 18),Z6519,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u36 Z2250 36),Z7782,(R u36 Z2250 36),(R u36 Z2250 36)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u76 Z605 76),(R Z5430 u90 90),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1509,Z6825,Z1509,Z1509⟩,(R u116 Z2691 116),Z3524⟩,⟨⟨(R u15 Z739 15),Z5752,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1812 u100 100),Z7162,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R (R Z2885 u24 24) u52 52),Z3813⟩⟩,⟨⟨⟨Z179,(R (R Z4680 u48 48) u112 112),Z179,Z179⟩,⟨Z1085,(R (R Z6294 u24 24) u88 88),Z1085,Z1085⟩,⟨(R (R Z2081 u100 100) u112 112),Z7579,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,(R u127 Z3154 127)⟩,⟨⟨(R Z405 u88 88),(R (R Z5179 u48 48) u112 112),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1394,Z6587,Z1394,Z1394⟩,Z2344,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z634 15),(R Z5520 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1536,Z6864,Z1536,Z1536⟩,(R u113 Z2743 113),Z3578⟩,⟨⟨(R u79 Z757 79),(R (R Z5863 u48 48) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u36 Z1844 36) u52 52),(R (R Z7409 u24 24) u88 88),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,(R u113 Z2955 113),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4036 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,Z5995,Z922,Z922⟩,⟨(R u102 Z1958 102),(R (R Z7511 u24 24) u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R (R (R Z3016 u90 90) u106 106) u114 114)⟩,⟨⟨(R Z270 u38 38),(R (R Z4834 u48 48) u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1174,(R (R Z6380 u24 24) u88 88),Z1174,Z1174⟩,⟨Z2146,Z7659,Z2146,Z2146⟩,Z3213⟩,⟨⟨(R Z481 u12 12),(R Z5296 u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1442 u90 90),Z6710,(R Z1442 u90 90),(R Z1442 u90 90)⟩,(R u127 (R u79 Z2446 79) 127),Z3378⟩,⟨⟨Z696,(R (R Z5628 u48 48) u112 112),Z696,Z696⟩,⟨(R Z1627 u24 24),(R (R Z7068 u24 24) u88 88),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u102 Z2795 102),Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4405 u48 48) u90 90) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z998 82),Z6075,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u102 Z1975 102),(R (R Z7530 u24 24) u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z3071⟩,⟨⟨(R u15 Z308 15),Z5062,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6470,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2219,Z7740,Z2219,Z2219⟩,Z3229⟩,⟨⟨(R u79 Z555 79),(R (R Z5369 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1496,(R (R Z6801 u24 24) u88 88),Z1496,Z1496⟩,(R u49 Z2610 49),Z3456⟩,⟨⟨Z720,(R (R Z5698 u48 48) u112 112),Z720,Z720⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7117,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z2847 127),Z3738⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4512,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1053,Z6143,Z1053,Z1053⟩,⟨Z2025,(R (R Z7553 u24 24) u88 88),Z2025,Z2025⟩,(R u116 Z3114 116)⟩,⟨⟨Z375,Z5125,Z375,Z375⟩,⟨Z1350,Z6543,Z1350,Z1350⟩,⟨Z2295,Z7793,Z2295,Z2295⟩,(R u127 Z3253 127)⟩,⟨⟨(R u76 Z609 76),(R (R Z5484 u48 48) u112 112),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1513,Z6830,Z1513,Z1513⟩,(R u116 (R (R Z2697 u100 100) u114 114) 116),Z3531⟩,⟨⟨(R u79 Z744 79),(R (R Z5832 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,(R (R Z7309 u24 24) u88 88),Z1817,Z1817⟩,(R u116 Z2902 116),Z3823⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4712 u48 48) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1100 u24 24),Z6310,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2109,Z7637,Z2109,Z2109⟩,(R u127 Z3165 127)⟩,⟨⟨(R u1 Z426 1),(R Z5194 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1399,Z6607,Z1399,Z1399⟩,Z2354,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z648 79),(R (R Z5535 u90 90) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1546,Z6877,Z1546,Z1546⟩,Z2753,Z3591⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5870 u48 48) u112 112),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1896 u38 38),(R (R Z7490 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z2965,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4188,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z948,Z6023,Z948,Z948⟩,⟨(R u102 Z1962 102),(R (R Z7515 u24 24) u88 88),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u63 Z3035 63)⟩,⟨⟨Z281,Z4857,Z281,Z281⟩,⟨(R Z1180 u88 88),(R (R Z6388 u24 24) u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2150,Z7688,Z2150,Z2150⟩,Z3217⟩,⟨⟨(R u76 Z496 76),(R (R Z5308 u48 48) u112 112),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1468,Z6719,Z1468,Z1468⟩,(R u49 Z2518 49),Z3394⟩,⟨⟨Z704,(R (R Z5643 u48 48) u112 112),Z704,Z704⟩,⟨(R Z1631 u24 24),(R (R Z7085 u24 24) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u63 Z2808 63),Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4420 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 Z1006 116),Z6087,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2002,(R (R Z7535 u24 24) u88 88),Z2002,Z2002⟩,(R Z3095 u52 52)⟩,⟨⟨(R u79 Z331 79),(R Z5081 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1291,Z6478,Z1291,Z1291⟩,⟨Z2236,Z7753,Z2236,Z2236⟩,(R u63 Z3235 63)⟩,⟨⟨(R u76 Z594 76),(R Z5401 u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1501,Z6807,Z1501,Z1501⟩,(R u116 (R u113 Z2624 113) 116),Z3465⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5734 u48 48) u106 106) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1726 36),Z7133,(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2855,Z3745⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4644,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z1064,Z6155,Z1064,Z1064⟩,⟨Z2030,(R (R Z7559 u24 24) u88 88),Z2030,Z2030⟩,Z3124⟩,⟨⟨(R Z379 u24 24),Z5137,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1375,Z6555,Z1375,Z1375⟩,⟨Z2319,Z7845,Z2319,Z2319⟩,(R u127 Z3257 127)⟩,⟨⟨(R u76 Z613 76),(R (R Z5503 u48 48) u112 112),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1518,Z6838,Z1518,Z1518⟩,(R u49 Z2707 49),Z3543⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5843 u48 48) u106 106) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1823 36),(R (R Z7319 u24 24) u88 88),(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u49 Z2921 49),Z3829⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4764 u48 48) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1110,(R (R Z6354 u24 24) u88 88),Z1110,Z1110⟩,⟨(R Z2130 u106 106),Z7642,(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3194⟩,⟨⟨(R u65 Z441 65),(R (R Z5228 u90 90) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,Z6632,Z1407,Z1407⟩,(R (R Z2369 u38 38) u48 48),(R u127 Z3295 127)⟩,⟨⟨(R u79 Z659 79),(R (R (R (R Z5568 u48 48) u90 90) u106 106) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1550,(R (R Z6946 u24 24) u88 88),Z1550,Z1550⟩,(R Z2774 u38 38),Z3613⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5907,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u102 Z1901 102),(R (R Z7496 u24 24) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,Z2978,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4300 u48 48) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z960,(R (R Z6046 u24 24) u88 88),Z960,Z960⟩,⟨(R u102 Z1966 102),(R (R Z7520 u24 24) u88 88),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u127 Z3050 127)⟩,⟨⟨(R u102 Z288 102),(R Z4888 u106 106),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1248,(R (R Z6399 u24 24) u88 88),Z1248,Z1248⟩,⟨Z2154,Z7696,Z2154,Z2154⟩,Z3221⟩,⟨⟨(R u15 Z529 15),(R Z5329 u90 90),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1479,Z6780,Z1479,Z1479⟩,(R u113 Z2532 113),Z3412⟩,⟨⟨Z710,(R Z5656 u106 106),Z710,Z710⟩,⟨(R Z1656 u88 88),(R (R Z7090 u24 24) u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u63 Z2820 63),Z3680⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4464,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u116 Z1016 116),(R (R Z6115 u24 24) u88 88),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2009,(R (R Z7541 u24 24) u88 88),Z2009,Z2009⟩,Z3100⟩,⟨⟨(R u79 Z341 79),(R Z5102 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1300,Z6495,Z1300,Z1300⟩,⟨Z2241,Z7759,Z2241,Z2241⟩,(R u63 Z3242 63)⟩,⟨⟨(R u76 Z601 76),(R (R Z5412 u48 48) u112 112),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1505,Z6820,Z1505,Z1505⟩,(R u113 Z2636 113),Z3510⟩,⟨⟨(R u15 Z732 15),(R (R Z5743 u48 48) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1770 36),Z7147,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R (R Z2881 u24 24) u52 52),Z3765⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R (R Z4659 u48 48) u106 106) u112 112),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1074 u81 81),Z6248,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u36 Z2049 36),(R (R Z7566 u24 24) u88 88),(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u63 Z3140 63)⟩,⟨⟨Z401,Z5147,Z401,Z401⟩,⟨Z1389,Z6568,Z1389,Z1389⟩,Z2339,(R u127 Z3261 127)⟩,⟨⟨(R u76 Z617 76),(R Z5510 u90 90),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1529,Z6847,Z1529,Z1529⟩,(R u113 Z2732 113),Z3563⟩,⟨⟨(R u79 Z752 79),(R (R Z5853 u48 48) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1831 36),(R (R Z7401 u24 24) u88 88),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u113 Z2946 113),Z3842⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4795 u48 48) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u82 Z1121 82),(R (R Z6363 u24 24) u88 88),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2137,Z7647,Z2137,Z2137⟩,Z3199⟩,⟨⟨(R u65 Z450 65),(R (R Z5243 u48 48) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1425,Z6655,Z1425,Z1425⟩,Z2384,Z3317⟩,⟨⟨Z682,(R (R (R Z5577 u48 48) u90 90) u112 112),Z682,Z682⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6950 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2779 u38 38),Z3617⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5939,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,(R (R Z7502 u24 24) u88 88),Z1923,Z1923⟩,Z2986,Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21869 ok21869)
