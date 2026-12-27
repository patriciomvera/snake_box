import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s29179 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 115461874925636) (lf 57349)) (node (lf 8633913991695816810658) (lf 963880284506996808) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1089988771729391762) (lf 900822185693216826) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7449927727) (lf 8117450172732132589576) (lf 7449927727) (lf 7449927727))) (node (node (lf 900799099506311300) (lf 3391835) (lf 8117540285406610391122) (lf 900799099506311300)) (node (lf 11363716797751741530132) (lf 7896026197850478526480) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 15101272279) (lf 1004400582834143244) (lf 15101272279) (lf 15101272279)) (node (lf 139104933028069) (lf 101158828146708) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013723795) (lf 107212852977692) (lf 12013723795) (lf 12013723795)) (node (lf 1597507) (lf 113261241024556) (lf 1597507) (lf 1597507)) (node (lf 12987084341976450695200) (lf 1004418177570586674) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445854496202495295672) (lf 891810587452260388) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10478164982626875768844) (lf 14362632278) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 15638012041) (lf 119861129461846) (lf 15638012041) (lf 15638012041)) (node (lf 1908841) (lf 1004423677276291154) (lf 1908841) (lf 1908841)) (node (lf 8658067569) (lf 129753513033766) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597575) (lf 3473719) (lf 129756465823826) (lf 1597575)) (node (lf 11142328850567594852390) (lf 131954482479188) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327403610181) (lf 9150593976835685220424) (lf 64327403610181) (lf 64327403610181)) (node (lf 1657386792662171752) (lf 76968230027276) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 15944059559947) (lf 3228003) (lf 15944059559947) (lf 15944059559947)) (node (lf 30239992635415) (lf 95667980976156) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357895706) (lf 122607894986772) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986798647) (lf 882803388063301652) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 900827137522073616) (lf 1237015) (lf 1237015)) (node (lf 15369576645) (lf 131953073193006) (lf 15369576645) (lf 15369576645)) (node (lf 1925349) (lf 1099000916973879352) (lf 1925349) (lf 1925349)) (node (lf 16846315707) (lf 13556596772) (lf 16846315707) (lf 16846315707))) (node (node (lf 778255) (lf 16912449571) (lf 778255) (lf 778255)) (node (lf 14832722117) (lf 7600869300864496861228) (lf 14832722117) (lf 14832722117)) (node (lf 9150666052579048063176) (lf 630578717038575624) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3219847) (lf 8117450191423830261802) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 3342661) (lf 9002902928456405270596) (lf 4630814725)) (node (lf 1974445) (lf 1135039060579942512) (lf 1974445) (lf 1974445)) (node (lf 103367511432038939215052822) (lf 1135026961187029076) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1990771) (lf 8707610877302113878028) (lf 1990771) (lf 1990771))) (node (node (lf 11611119757) (lf 3441009) (lf 11611119757) (lf 11611119757)) (node (lf 66524279136309) (lf 6641611578635998052380) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398294557) (lf 122607894986788) (lf 51133398294557) (lf 51133398294557)) (node (lf 66528440295481) (lf 15838576660) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14564139159) (lf 927848736091652124) (lf 14564139159) (lf 14564139159)) (node (lf 8486466154191170060422) (lf 12214501430) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852597349) (lf 16376389748) (lf 7852597349) (lf 7852597349)) (node (lf 139105067245789) (lf 990900775847247908) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1368227) (lf 963877534318641198) (lf 1368227) (lf 1368227)) (node (lf 13893198023) (lf 1116987273641623596) (lf 13893198023) (lf 13893198023)) (node (lf 16040943787) (lf 882780298319003656) (lf 16040943787) (lf 16040943787)) (node (lf 3375377) (lf 8560181060790966075442) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 9003074065242245660740) (lf 13355786375)) (node (lf 8929061901273753084066) (lf 119856431841296) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48934106603593) (lf 122604673597448) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007157) (lf 129751768203276) (lf 2007157) (lf 2007157))) (node (node (lf 1224988445433233416) (lf 3187075) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11585104751532957909034) (lf 1134992876326518812) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101304989) (lf 134155384815652) (lf 15101304989) (lf 15101304989)) (node (lf 136905775456441) (lf 1098993765584617492) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550627475) (lf 12080144436) (lf 12550627475) (lf 12550627475)) (node (lf 128106595147973) (lf 123158724870216) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986815079) (lf 972886377539240006) (lf 7986815079) (lf 7986815079)) (node (lf 1007711) (lf 1044956066809085988) (lf 1007711) (lf 1007711))) (node (node (lf 819750800901554310) (lf 107214598209590) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1974417) (lf 927840484922605620) (lf 1974417) (lf 1974417)) (node (lf 15906726061) (lf 9002812823478508863496) (lf 15906726061) (lf 15906726061)) (node (lf 3473695) (lf 134152767569976) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 90119) (lf 3440943) (lf 129755526299716) (lf 90119)) (node (lf 1417261) (lf 1080973874818842696) (lf 1417261) (lf 1417261)) (node (lf 48933972369477) (lf 927851480038883400) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175194319) (lf 7969885227341442498568) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885902347) (lf 3293533) (lf 9003002015344788996178) (lf 2885902347)) (node (lf 12349513906) (lf 8265069165716397735952) (lf 12349513906) (lf 12349513906)) (node (lf 136904298930377) (lf 909804096918732812) (lf 136904298930377) (lf 136904298930377)) (node (lf 1135043461982863588) (lf 111055640756244) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161436819) (lf 13086916643) (lf 14161436819) (lf 14161436819)) (node (lf 680003) (lf 123156845821996) (lf 680003) (lf 680003)) (node (lf 17248821465) (lf 1099000916571226162) (lf 17248821465) (lf 17248821465)) (node (lf 8389615707) (lf 1044932977064558628) (lf 8389615707) (lf 8389615707))) (node (node (lf 14765236378) (lf 15033172003) (lf 14765236378) (lf 14765236378)) (node (lf 58829174300683) (lf 138552827412566) (lf 58829174300683) (lf 58829174300683)) (node (lf 66528037642313) (lf 990910671653404760) (lf 66528037642313) (lf 66528037642313)) (node (lf 8657969249) (lf 8560235097389424853030) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597587) (lf 3359035) (lf 129756868477016) (lf 1597587)) (node (lf 11745452175) (lf 1008923977362178134) (lf 11745452175) (lf 11745452175)) (node (lf 51132995510293) (lf 981897974504915022) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192107241) (lf 1098955282677137420) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 24740957921293) (lf 3178857) (lf 24740957921293) (lf 24740957921293)) (node (lf 93696104730989123407855638) (lf 109961632350236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410684874907) (lf 122608700391444) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130791) (lf 12348489748) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838921751) (lf 981891930814890000) (lf 5838921751) (lf 5838921751)) (node (lf 56630687948871) (lf 102266661453876) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925351) (lf 14966898758) (lf 1925351) (lf 1925351)) (node (lf 9298289549712696230074) (lf 15570108452) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826971) (lf 819749701120606252) (lf 1826971) (lf 1826971)) (node (lf 1810629) (lf 8855247897879028072492) (lf 1810629) (lf 1810629)) (node (lf 1117024664621465800) (lf 8559919828922833928200) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3293443) (lf 9003001993354556440618) (lf 3293443) (lf 3293443)))) (node (node (node (lf 107761535877253) (lf 3260743) (lf 8117513256112264724548) (lf 107761535877253)) (node (lf 32439284441139) (lf 7379400270195359711248) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804250415303) (lf 1117024657037197396) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852679219) (lf 101164465455116) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973575) (lf 3539313) (lf 1140973575) (lf 1140973575)) (node (lf 12416639157) (lf 837755298235498524) (lf 12416639157) (lf 12416639157)) (node (lf 68725987057693) (lf 122608700391460) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926621024345) (lf 972885277557686292) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14497022102) (lf 981891931620196380) (lf 14497022102) (lf 14497022102)) (node (lf 57729259987013) (lf 136351656640566) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 1004413780731969604) (lf 7315693637) (lf 7315693637)) (node (lf 9445872513900345131228) (lf 972888576092618788) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10773348927599370608674) (lf 1116999921649516590) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 16040714383) (lf 8855446056262632734764) (lf 16040714383) (lf 16040714383)) (node (lf 1941613) (lf 990866690986508296) (lf 1941613) (lf 1941613)) (node (lf 3490065) (lf 8560235103986494619698) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355901063) (lf 3227987) (lf 8560262136579375169606) (lf 13355901063)) (node (lf 1482805) (lf 138548129792016) (lf 1482805) (lf 1482805)) (node (lf 66526426882121) (lf 882780300131205128) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727597867093) (lf 8560172032700990390284) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956873) (lf 3416479) (lf 9731956873) (lf 9731956873)) (node (lf 138001260109979) (lf 9298140883638609985564) (lf 138001260109979) (lf 138001260109979)) (node (lf 794719) (lf 1004410480183771174) (lf 794719) (lf 794719)) (node (lf 141303956283577) (lf 1098999263142838292) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698373275) (lf 13087719478) (lf 14698373275) (lf 14698373275)) (node (lf 13490512009) (lf 13825114190) (lf 13490512009) (lf 13490512009)) (node (lf 7986798631) (lf 1062958370959122502) (lf 7986798631) (lf 7986798631)) (node (lf 2105595) (lf 1099008059235991588) (lf 2105595) (lf 2105595))) (node (node (lf 1400875) (lf 1135014320695902262) (lf 1400875) (lf 1400875)) (node (lf 50033618231379) (lf 963869282075836468) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104396091565) (lf 8560117987306438590472) (lf 139104396091565) (lf 139104396091565)) (node (lf 3195173) (lf 8560172056890246201400) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3162419) (lf 127556637229126) (lf 1106053)) (node (lf 59926403915789) (lf 981897981551394894) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327672045651) (lf 981894675970031688) (lf 64327672045651) (lf 64327672045651)) (node (lf 16040911055) (lf 8117513223126915891208) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476770955) (lf 3408225) (lf 9003056061838852423768) (lf 11476770955)) (node (lf 16376070325) (lf 1116971880478834704) (lf 16376070325) (lf 16376070325)) (node (lf 1117015867454570696) (lf 1062926485121916940) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1135041812513980596) (lf 127550328438804) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 46731190509573) (lf 734172510832263184) (lf 46731190509573) (lf 46731190509573)) (node (lf 1728707) (lf 98967723868206) (lf 1728707) (lf 1728707)) (node (lf 942181) (lf 891813887665029176) (lf 942181) (lf 942181)) (node (lf 8255266907) (lf 909828284765110308) (lf 8255266907) (lf 8255266907))) (node (node (lf 270359) (lf 16107044899) (lf 270359) (lf 270359)) (node (lf 12175328519691862294538) (lf 131956428636256) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13282196222757368004680) (lf 1099000919121363032) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 2105597) (lf 108863060230186) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1409359877) (lf 3522875) (lf 134155183489116) (lf 1409359877)) (node (lf 16040452239) (lf 1008926176385433690) (lf 16040452239) (lf 16040452239)) (node (lf 102762974726248130400632852) (lf 8265105228598277226574) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974511) (lf 882782497342259212) (lf 1974511) (lf 1974511))) (node (node (lf 86321394720907) (lf 3178861) (lf 86321394720907) (lf 86321394720907)) (node (lf 135802102669491) (lf 119857237147676) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675162) (lf 122609640030228) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577880247) (lf 1098979471933243412) (lf 16577880247) (lf 16577880247))) (node (node (lf 1761431) (lf 10469269532) (lf 1761431) (lf 1761431)) (node (lf 98531217821732469624815622) (lf 117659824472116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 14496292952) (lf 1990891) (lf 1990891)) (node (lf 70926889492573) (lf 909834881834975268) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 2214830097) (lf 963877534184423468) (lf 2214830097) (lf 2214830097)) (node (lf 1810573) (lf 900814489111822380) (lf 1810573) (lf 1810573)) (node (lf 7315742795) (lf 882780298318872584) (lf 7315742795) (lf 7315742795)) (node (lf 3211529) (lf 120958225186866) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3162443) (lf 8117540277710028996676) (lf 2617319431)) (node (lf 63225878437907) (lf 95667175669776) (lf 63225878437907) (lf 63225878437907)) (node (lf 135804116164759) (lf 9150593986731289870426) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846332147) (lf 8707691942095406694412) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956871) (lf 3342709) (lf 9731956871) (lf 9731956871)) (node (lf 16711622839) (lf 8855337961075482624028) (lf 16711622839) (lf 16711622839)) (node (lf 12839492374438441861148) (lf 115455096930340) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 113643749955258445950812216) (lf 990900775847247892) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3959660571) (lf 11544059948) (lf 3959660571) (lf 3959660571)) (node (lf 57729259986953) (lf 12482936890) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 1004421477313478724) (lf 6778560549) (lf 6778560549)) (node (lf 1139548161054703836) (lf 990907372917112868) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1368103) (lf 107214463991860) (lf 1368103) (lf 1368103)) (node (lf 1974479) (lf 900815588623450158) (lf 1974479) (lf 1974479)) (node (lf 62129722662957) (lf 93467615510536) (lf 62129722662957) (lf 62129722662957)) (node (lf 3277077) (lf 9003056040948131495986) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1188959098322862084) (lf 3408215) (lf 9003056051943247773766) (lf 1188959098322862084)) (node (lf 29140480991253) (lf 6862999522521609830416) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769417) (lf 972852292678778888) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727329169461) (lf 9002902897670079692812) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1187981) (lf 3539325) (lf 1187981) (lf 1187981)) (node (lf 137451504287898) (lf 9150666010240467468316) (lf 137451504287898) (lf 137451504287898)) (node (lf 1843423) (lf 1044926379995160614) (lf 1843423) (lf 1843423)) (node (lf 141303956185305) (lf 11140382756) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 18143888187405) (lf 13423108168) (lf 18143888187405) (lf 18143888187405)) (node (lf 14564270277) (lf 136353267253326) (lf 14564270277) (lf 14564270277)) (node (lf 15638257863) (lf 1004421477716131914) (lf 15638257863) (lf 15638257863)) (node (lf 2056439) (lf 101166210285606) (lf 2056439) (lf 2056439))) (node (node (lf 90068884532266470469812234) (lf 963877535123947578) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438002440724053245970) (lf 1135006070466052148) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 15906676909) (lf 115457848393736) (lf 15906676909) (lf 15906676909)) (node (lf 3326245) (lf 8707773031077955321912) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 134153975529546) (lf 1597573)) (node (lf 129753983303820) (lf 117660831105108) (lf 129753983303820) (lf 129753983303820)) (node (lf 64327135158293) (lf 1135017065582329928) (lf 64327135158293) (lf 64327135158293)) (node (lf 1974385) (lf 8560280116893024223240) (lf 1974385) (lf 1974385))) (node (node (lf 13624369291) (lf 3514795) (lf 13624369291) (lf 13624369291)) (node (lf 65424767508531) (lf 8855446040869469945872) (lf 65424767508531) (lf 65424767508531)) (node (lf 67626206978123) (lf 91265840758804) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121147495) (lf 11140382740) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981059645553156114) (lf 878297594512916496) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 11953868501719538221060) (lf 113261375242286) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 942187) (lf 990893079265796152) (lf 942187) (lf 942187)) (node (lf 16980599019) (lf 1062950674377408548) (lf 16980599019) (lf 16980599019))) (node (node (lf 221199) (lf 16643981347) (lf 221199) (lf 221199)) (node (lf 1663173) (lf 138554572243056) (lf 1663173) (lf 1663173)) (node (lf 136904835915977) (lf 1062977062656868447) (lf 136904835915977) (lf 136904835915977)) (node (lf 2105569) (lf 127554758180906) (lf 2105569) (lf 2105569)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 7969885260326791331908) (lf 2483134469)) (node (lf 1433773) (lf 1117015865977405536) (lf 1433773) (lf 1433773)) (node (lf 65426915254343) (lf 981902372551442516) (lf 65426915254343) (lf 65426915254343)) (node (lf 1974509) (lf 1062926485121433612) (lf 1974509) (lf 1974509))) (node (node (lf 86321394720901) (lf 3342701) (lf 86321394720901) (lf 86321394720901)) (node (lf 1107986675685277846) (lf 138548935098396) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 53332555817045) (lf 127550328922132) (lf 53332555817045) (lf 53332555817045)) (node (lf 9150697582724241866934) (lf 14093533204) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642887) (lf 878297595318222876) (lf 14429642887) (lf 14429642887)) (node (lf 127008023109831) (lf 136351522422836) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990819) (lf 15570108479) (lf 1990819) (lf 1990819)) (node (lf 14020102025499227619420) (lf 1044942872669356068) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 303139) (lf 878304193596047406) (lf 303139) (lf 303139)) (node (lf 1695823) (lf 9298059827641410191404) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 1044909887320129544) (lf 16040960235) (lf 16040960235)) (node (lf 3244301) (lf 7748515314347014651954) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 3293515) (lf 8707854102468317904964) (lf 4765048839)) (node (lf 133602945179827) (lf 109960827043856) (lf 133602945179827) (lf 133602945179827)) (node (lf 9076798002144061472918) (lf 9298276029010826690656) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880243) (lf 115458116829196) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706439) (lf 3424633) (lf 13892706439) (lf 13892706439)) (node (lf 2039993) (lf 963856087936303132) (lf 2039993) (lf 2039993)) (node (lf 16980353243) (lf 120952655151140) (lf 16980353243) (lf 16980353243)) (node (lf 136905775554793) (lf 972892974139195412) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537361555) (lf 11677491246) (lf 10537361555) (lf 10537361555)) (node (lf 57730333745161) (lf 113263120072776) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443613413) (lf 1062972120760156228) (lf 16443613413) (lf 16443613413)) (node (lf 1056879) (lf 990910671452045348) (lf 1056879) (lf 1056879))) (node (node (lf 10847144912193109418018) (lf 1135006070465789987) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1974473) (lf 7896107282434980642868) (lf 1974473) (lf 1974473)) (node (lf 13429788191944845590572) (lf 97865662087176) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3490077) (lf 118759604551736) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1188989885118226436) (lf 3211609) (lf 8707854105766852788298) (lf 1188989885118226436)) (node (lf 64325255864357) (lf 7896017190651223769104) (lf 64325255864357) (lf 64325255864357)) (node (lf 12691900403601495457864) (lf 76972189450252) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 112434676543674628493180980) (lf 9003001976861882023948) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1812111379) (lf 3441023) (lf 1812111379) (lf 1812111379)) (node (lf 516151) (lf 98967589650476) (lf 516151) (lf 516151)) (node (lf 1843297) (lf 1004410480452206634) (lf 1843297) (lf 1843297)) (node (lf 9445854497302812360888) (lf 11408850980) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85837127537679366701088780) (lf 13825065027) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 119310502109321) (lf 15033172052) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781959) (lf 1099000918181838922) (lf 16577781959) (lf 16577781959)) (node (lf 2023647) (lf 107763280150566) (lf 2023647) (lf 2023647))) (node (node (lf 102816082649227) (lf 1135014320964337722) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605092909203) (lf 9298140896832749518900) (lf 133605092909203) (lf 133605092909203)) (node (lf 7584211051) (lf 129751499767816) (lf 7584211051) (lf 7584211051)) (node (lf 3309863) (lf 8560280143281303289912) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90117) (lf 3326251) (lf 118760409858116) (lf 90117)) (node (lf 8633859947400709554314) (lf 981894683016511560) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1089990970752647314) (lf 8265042167208377647162) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7449731119) (lf 8560172030501967134728) (lf 7449731119) (lf 7449731119))) (node (node (lf 1138699) (lf 3178845) (lf 8560262143176444936274) (lf 1138699)) (node (lf 11363716796102272647188) (lf 837748701165731856) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136903762043081) (lf 9396019212) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104933028021) (lf 294932) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161207443) (lf 1597475) (lf 14161207443) (lf 14161207443)) (node (lf 565315) (lf 11543412780) (lf 565315) (lf 565315)) (node (lf 12987084341976450662432) (lf 972875382422962226) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2056315) (lf 945853783786012708) (lf 2056315) (lf 2056315))) (node (node (lf 121506572230797) (lf 14362894422) (lf 121506572230797) (lf 121506572230797)) (node (lf 128107668906121) (lf 123159664394326) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642343) (lf 1044950569250971730) (lf 66528037642343) (lf 66528037642343)) (node (lf 8658067553) (lf 7969876236634862157862) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1204363) (lf 3522871) (lf 134154512400466) (lf 1204363)) (node (lf 11142328850567594852366) (lf 136352529055828) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933972254741) (lf 9298167929425630068808) (lf 48933972254741) (lf 48933972254741)) (node (lf 1657395039200723052) (lf 9395404812) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 24740152582155) (lf 3260771) (lf 24740152582155) (lf 24740152582155)) (node (lf 65424633258023) (lf 98966515908636) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439179) (lf 778260) (lf 121510733439179) (lf 121510733439179)) (node (lf 7986667575) (lf 891810587452260372) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691175955) (lf 927848735286345744) (lf 3691175955) (lf 3691175955)) (node (lf 1026930679425286276) (lf 136351119769646) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990885) (lf 13154115652) (lf 1990885) (lf 1990885)) (node (lf 16846250203) (lf 14093533220) (lf 16846250203) (lf 16846250203))) (node (node (lf 86441664369572614215221262) (lf 16912769148) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13624713357) (lf 810742496564248620) (lf 13624713357) (lf 13624713357)) (node (lf 1117024664621465828) (lf 76974940848136) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3227907) (lf 8560172049193664806954) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 7969903274725300846660) (lf 9463472261)) (node (lf 1974417) (lf 85771570872336) (lf 1974417) (lf 1974417)) (node (lf 119311441748167) (lf 1080987063388209236) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986913395) (lf 93467883945996) (lf 7986913395) (lf 7986913395))) (node (node (lf 6346382602072256233604) (lf 3457393) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 171527639580724) (lf 810733700471226396) (lf 171527639580724) (lf 171527639580724)) (node (lf 68725718605853) (lf 778276) (lf 68725718605853) (lf 68725718605853)) (node (lf 66528306077785) (lf 16375513108) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14564139145) (lf 85767544397852) (lf 14564139145) (lf 14564139145)) (node (lf 8486466157489704943750) (lf 117659958689846) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047258181) (lf 891820484734795844) (lf 7047258181) (lf 7047258181)) (node (lf 141304224719085) (lf 1044943972181000228) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1400995) (lf 981891932828155950) (lf 1400995) (lf 1400995)) (node (lf 13893197967) (lf 1135001672419541036) (lf 13893197967) (lf 13893197967)) (node (lf 16846250187) (lf 891787497707962376) (lf 16846250187) (lf 16846250187)) (node (lf 3408145) (lf 9002902918560800620594) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 7969939304621831503942) (lf 11208351879)) (node (lf 8929043885775664726162) (lf 123154966773776) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526426882133) (lf 828737104602660872) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306159701) (lf 134149814779916) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1224996691971784716) (lf 3219847) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11585104751532957909018) (lf 8265105201110486532124) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103322218653) (lf 11140587558) (lf 139103322218653) (lf 139103322218653)) (node (lf 136905775325369) (lf 990910671452045332) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14698111123) (lf 13087703092) (lf 14698111123) (lf 14698111123)) (node (lf 110514274869385) (lf 131954818023496) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 1004421477447696454) (lf 7047274567) (lf 7047274567)) (node (lf 974959) (lf 1098999263142838308) (lf 974959) (lf 974959))) (node (node (lf 1035927981531652258) (lf 981891933365026870) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15101141137) (lf 7896134304032744914996) (lf 15101141137) (lf 15101141137)) (node (lf 139104396091621) (lf 101164197019656) (lf 139104396091621) (lf 139104396091621)) (node (lf 3490079) (lf 7305793459875714990136) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155655) (lf 3457327) (lf 134153572876356) (lf 155655)) (node (lf 24741897609229) (lf 1135017070347386952) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327403610195) (lf 7896134315027861192776) (lf 64327403610195) (lf 64327403610195)) (node (lf 16175194287) (lf 8117459179931387346952) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033517067) (lf 3342685) (lf 9003056058540317540434) (lf 5033517067)) (node (lf 134152768102578) (lf 963849490866536464) (lf 134152768102578) (lf 134152768102578)) (node (lf 15101272265) (lf 1004418175020449804) (lf 15101272265) (lf 15101272265)) (node (lf 9298276040563618513076) (lf 115454224138260) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 945853788618670227) (lf 117660831105059) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1614019) (lf 131952938975276) (lf 1614019) (lf 1614019)) (node (lf 1153045214564942040) (lf 14966784056) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8389615675) (lf 12348489764) (lf 8389615675) (lf 8389615675))) (node (node (lf 120956816408716) (lf 15033720928) (lf 120956816408716) (lf 120956816408716)) (node (lf 12175328519692063694914) (lf 123159932829786) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 108807751488355205487820872) (lf 1004423677678944344) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 17249050873) (lf 97867943788586) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 134154915053656) (lf 7158066364012550996100)) (node (lf 16040452267) (lf 1080981571400237142) (lf 16040452267) (lf 16040452267)) (node (lf 64327672045589) (lf 1008919572671791182) (lf 64327672045589) (lf 64327672045589)) (node (lf 16175194349) (lf 747674506507878412) (lf 16175194349) (lf 16175194349))) (node (node (lf 24740957888517) (lf 3211625) (lf 24740957888517) (lf 24740957888517)) (node (lf 93696104730989123407757334) (lf 113260167282716) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855771) (lf 108858027065364) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712130775) (lf 882806686598234132) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237139) (lf 1008913528579162128) (lf 1237139) (lf 1237139)) (node (lf 98531217821735768226848834) (lf 109963242962996) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990887) (lf 13556768842) (lf 1990887) (lf 1990887)) (node (lf 2072701) (lf 15838576676) (lf 2072701) (lf 2072701))) (node (node (lf 1237135) (lf 900814494413422636) (lf 1237135) (lf 1237135)) (node (lf 1941701) (lf 9297969755648862617644) (lf 1941701) (lf 1941701)) (node (lf 1117024664621449416) (lf 74769206771720) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3318163) (lf 101167015591986) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3293511) (lf 8560235113882099269700) (lf 1105927)) (node (lf 30240126951443) (lf 702640712344371216) (lf 30240126951443) (lf 30240126951443)) (node (lf 119311441649815) (lf 1135043453861691476) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986896947) (lf 7748461250260765179916) (lf 7986896947) (lf 7986896947))) (node (node (lf 3154255887) (lf 3195253) (lf 3154255887) (lf 3154255887)) (node (lf 12416639157) (lf 7600959364060951412764) (lf 12416639157) (lf 12416639157)) (node (lf 68725718556701) (lf 108858027065380) (lf 68725718556701) (lf 68725718556701)) (node (lf 66527500640313) (lf 990899676335603732) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 118759605059720) (lf 1008913529384468508) (lf 118759605059720) (lf 118759605059720)) (node (lf 40136939708425) (lf 138550679928886) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 945863680263340100) (lf 7315693605) (lf 7315693605)) (node (lf 1153060609606975724) (lf 1044946171204288548) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10773348923200854310916) (lf 1135014320159031342) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8781650092016033906830) (lf 9150593961442522431532) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727060930667) (lf 1044909887320260616) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522833) (lf 8117540267814424346674) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13356032135) (lf 3277139) (lf 8560280150977884684358) (lf 13356032135)) (node (lf 31339638579237) (lf 6641602564839673528336) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287332425) (lf 1004410478170505224) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727597867061) (lf 9002893890470824935436) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1187983) (lf 3441021) (lf 1187983) (lf 1187983)) (node (lf 138001260044443) (lf 8855446047466539712540) (lf 138001260044443) (lf 138001260044443)) (node (lf 778331) (lf 909818390569893926) (lf 778331) (lf 778331)) (node (lf 136905641238745) (lf 1099005860212703252) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8043618171440365453450) (lf 12483584058) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 128107668906183) (lf 119860592590926) (lf 128107668906183) (lf 128107668906183)) (node (lf 6912794663) (lf 1099000917913403462) (lf 6912794663) (lf 6912794663)) (node (lf 2105591) (lf 93469628776486) (lf 2105591) (lf 2105591))) (node (node (lf 32438747504683) (lf 900827140340645946) (lf 32438747504683) (lf 32438747504683)) (node (lf 63228026200147) (lf 981883680853753908) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175177901) (lf 107761266884616) (lf 16175177901) (lf 16175177901)) (node (lf 3227941) (lf 9002893914660080746552) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3277107) (lf 129755660517446) (lf 1138821)) (node (lf 11611234445) (lf 1008919579315667022) (lf 11611234445) (lf 11611234445)) (node (lf 51132995624981) (lf 1008916274136907848) (lf 51132995624981) (lf 51132995624981)) (node (lf 16040911023) (lf 9002956938666584981512) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 3440993) (lf 9003056064037875679324) (lf 11476787339)) (node (lf 1499191) (lf 1134986279256752144) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 1099000914021089292) (lf 1794139) (lf 1794139)) (node (lf 1135043461982748852) (lf 129749620129812) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 46732801187861) (lf 878287698908119056) (lf 46732801187861) (lf 46732801187861)) (node (lf 1613893) (lf 100067235512366) (lf 1613893) (lf 1613893)) (node (lf 827459) (lf 909828286174543928) (lf 827459) (lf 827459)) (node (lf 8255266875) (lf 945857082320945188) (lf 8255266875) (lf 8255266875))) (node (node (lf 270351) (lf 16107462768) (lf 270351) (lf 270351)) (node (lf 14698537163) (lf 136354475212896) (lf 14698537163) (lf 14698537163)) (node (lf 13282196226605860044872) (lf 1044956066809110620) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 17249018081) (lf 111062083518506) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 129757942218856) (lf 2483101701)) (node (lf 131403384971407) (lf 1080983770423492698) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762974726248130400518164) (lf 9150548944137946316878) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16175177961) (lf 909804095509135372) (lf 16175177961) (lf 16175177961))) (node (node (lf 95118293049483) (lf 3244397) (lf 95118293049483) (lf 95118293049483)) (node (lf 135802102669479) (lf 123155772080156) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029609626) (lf 118753631862804) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577781975) (lf 13153894420) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 10940022812) (lf 12282159251) (lf 12282159251)) (node (lf 98531217821735768159698950) (lf 119858847760436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925315) (lf 14967046232) (lf 1925315) (lf 1925315)) (node (lf 68727329366109) (lf 945863679390810148) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6509830173) (lf 981891932693938220) (lf 6509830173) (lf 6509830173)) (node (lf 1941645) (lf 7896107278036934131756) (lf 1941645) (lf 1941645)) (node (lf 7315742763) (lf 891787497707831304) (lf 7315742763) (lf 7315742763)) (node (lf 3293449) (lf 127555295051826) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764803079) (lf 3195211) (lf 8560262135479863541828) (lf 4764803079)) (node (lf 92487031301390908245950482) (lf 98965710602256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061571270) (lf 9298167939321234718810) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662547) (lf 107761535320076) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222795) (lf 3252619) (lf 11745222795) (lf 11745222795)) (node (lf 1515701) (lf 9298059818845317169180) (lf 1515701) (lf 1515701)) (node (lf 15101305051) (lf 122609640030244) (lf 15101305051) (lf 15101305051)) (node (lf 113643491687329514818043960) (lf 1044943972181000212) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6107144219) (lf 13087637548) (lf 6107144219) (lf 6107144219)) (node (lf 57730333745221) (lf 123157785346106) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906709733) (lf 990899676537126980) (lf 15906709733) (lf 15906709733)) (node (lf 1153060609204256988) (lf 1044950569250865188) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 30239724199943) (lf 963877534721294388) (lf 30239724199943) (lf 30239724199943)) (node (lf 1695889) (lf 819754093865517108) (lf 1695889) (lf 1695889)) (node (lf 68727060930605) (lf 7231889363602151653384) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293461) (lf 107764488110136) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740205138888510980100) (lf 3424599) (lf 9003074066341757288518) (lf 9740205138888510980100)) (node (lf 64324987412517) (lf 7379508356586416799760) (lf 64324987412517) (lf 64324987412517)) (node (lf 103972048137830297584173128) (lf 990866691188293640) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 112434676557187077582389332) (lf 8117513225325939146764) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1187977) (lf 3359103) (lf 1187977) (lf 1187977)) (node (lf 137451504222362) (lf 9298239962830412316700) (lf 137451504222362) (lf 137451504222362)) (node (lf 1827035) (lf 1062940778773078054) (lf 1827035) (lf 1827035)) (node (lf 141303956185273) (lf 972868784883023908) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51129505521685) (lf 13422362691) (lf 51129505521685) (lf 51129505521685)) (node (lf 15638012101) (lf 138552290541646) (lf 15638012101) (lf 15638012101)) (node (lf 15638257831) (lf 990902975072010314) (lf 15638257831) (lf 15638257831)) (node (lf 2056431) (lf 7453313359374526644262) (lf 2056431) (lf 2056431))) (node (node (lf 90068884532267569981440010) (lf 981891933633462330) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102158438020455122562727954) (lf 8265105214304626065460) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980484269) (lf 118756383326216) (lf 16980484269) (lf 16980484269)) (node (lf 3162407) (lf 8117513249515194957880) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 118761349382226) (lf 1138823)) (node (lf 1433647) (lf 119859854393428) (lf 1433647) (lf 1433647)) (node (lf 51133264076869) (lf 8265105225299742343240) (lf 51133264076869) (lf 51133264076869)) (node (lf 62129856946281) (lf 9003001974662858768392) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624500363) (lf 3539297) (lf 13624500363) (lf 13624500363)) (node (lf 31339772698647) (lf 9298167898639304491024) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398212635) (lf 97862910623764) (lf 51133398212635) (lf 51133398212635)) (node (lf 8121147479) (lf 1044926379994693652) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981059645083369476) (lf 878301992559493136) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11953940559313576148996) (lf 11677630510) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 876611) (lf 990893079467360312) (lf 876611) (lf 876611)) (node (lf 16980599003) (lf 1098979471933243428) (lf 16980599003) (lf 16980599003))) (node (node (lf 778267) (lf 16644333688) (lf 778267) (lf 778267)) (node (lf 1810635) (lf 138555109113976) (lf 1810635) (lf 1810635)) (node (lf 132506789388489) (lf 1099005860212703295) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162371) (lf 129753781469226) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 8117459212916736180292) (lf 4630618117)) (node (lf 1433745) (lf 1135030264486920288) (lf 1433745) (lf 1433745)) (node (lf 65426780905495) (lf 1008923970718318676) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248952553) (lf 1098955282677268492) (lf 17248952553) (lf 17248952553))) (node (node (lf 10537279629) (lf 3285391) (lf 10537279629) (lf 10537279629)) (node (lf 1107986675685179542) (lf 6641602571436743295004) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 68725987057755) (lf 129749620613140) (lf 68725987057755) (lf 68725987057755)) (node (lf 2039929) (lf 14496235540) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 878301993364799516) (lf 14429905047) (lf 14429905047)) (node (lf 8486466157489772093634) (lf 138550545711156) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8929278100447367282850) (lf 15571083368) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14020102025499227553884) (lf 1062957271447273508) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 319523) (lf 900827139535339566) (lf 319523) (lf 319523)) (node (lf 61028197556295) (lf 8265069181109560524844) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846266603) (lf 1098953083653881864) (lf 16846266603) (lf 16846266603)) (node (lf 3260685) (lf 8560172053591711318066) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9597689991) (lf 3342667) (lf 9003002007648207601732) (lf 9597689991)) (node (lf 102816485367955) (lf 113259361976336) (lf 102816485367955) (lf 102816485367955)) (node (lf 9076798001593970114710) (lf 9298276037806919712880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315731) (lf 118756651761676) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892968591) (lf 3449251) (lf 13892968591) (lf 13892968591)) (node (lf 1531963) (lf 981870486714220572) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 127550328922148) (lf 14832853149) (lf 14832853149)) (node (lf 136905775554777) (lf 990907372917112852) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10537361547) (lf 13087653934) (lf 10537361547) (lf 10537361547)) (node (lf 12101532535098123534344) (lf 13422461000) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15906676933) (lf 1099000917779185732) (lf 15906676933) (lf 15906676933)) (node (lf 1056863) (lf 1044953867785797668) (lf 1056863) (lf 1056863))) (node (node (lf 10847144907794593103878) (lf 1135006070465912884) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646737) (lf 8043681235024925491252) (lf 1646737) (lf 1646737)) (node (lf 139104396091627) (lf 7748434226463977652232) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522845) (lf 120958627840056) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13490004103) (lf 3277145) (lf 9003002010946742485066) (lf 13490004103)) (node (lf 64325255864341) (lf 8264952072126085890064) (lf 64325255864341) (lf 64325255864341)) (node (lf 12691900407449987498056) (lf 122604941901836) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 112434676557187076642734132) (lf 8707908114877520871436) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3422724115) (lf 3473791) (lf 3422724115) (lf 3422724115)) (node (lf 516143) (lf 100067101294636) (lf 516143) (lf 516143)) (node (lf 12987084341976450695256) (lf 14966734898) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 9445854497302812229816) (lf 909820588183601188) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10478164982626875818004) (lf 13826023502) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 128106595131529) (lf 16107044948) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 972892974609006674) (lf 16577781927) (lf 16577781927)) (node (lf 1958111) (lf 111061815083046) (lf 1958111) (lf 1958111))) (node (node (lf 129205167055019) (lf 927851485340483656) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605361344659) (lf 9298167918430513791028) (lf 133605361344659) (lf 133605361344659)) (node (lf 7584211047) (lf 134149546344456) (lf 7584211047) (lf 7584211047)) (node (lf 3326247) (lf 8707854095871248138296) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3359023) (lf 120959433146436) (lf 155653)) (node (lf 8633913990596238000266) (lf 1008916278633300040) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8929206034056095482002) (lf 1116994970223018042) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175194347) (lf 8707745983091911983112) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885787659) (lf 3244381) (lf 9002984000946279481426) (lf 2885787659)) (node (lf 11363716797751741415444) (lf 9150422809263519252496) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14564384969) (lf 882782499154460684) (lf 14564384969) (lf 14564384969)) (node (lf 136905641205941) (lf 107756703219732) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12013756563) (lf 1335363) (lf 12013756563) (lf 12013756563)) (node (lf 581699) (lf 117659287601196) (lf 581699) (lf 581699)) (node (lf 15101305049) (lf 1004421476105519154) (lf 15101305049) (lf 15101305049)) (node (lf 8389615731) (lf 972875381952888868) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537353356) (lf 14631067738) (lf 10537353356) (lf 10537353356)) (node (lf 8560262138234951729288) (lf 131955757547606) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500755017) (lf 1062964968028889170) (lf 66527500755017) (lf 66527500755017)) (node (lf 8658034801) (lf 8117450189224807006246) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1335435) (lf 3277113) (lf 120960775323736) (lf 1335435)) (node (lf 11142328850567594819598) (lf 138551552344148) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327403610133) (lf 9298276015816687157320) (lf 64327403610133) (lf 64327403610133)) (node (lf 1657395039200723048) (lf 882782497342128140) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 24740957888523) (lf 3309923) (lf 24740957888523) (lf 24740957888523)) (node (lf 65424633258007) (lf 100066027552796) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003542139091) (lf 1826836) (lf 138003542139091) (lf 138003542139091)) (node (lf 113038991888536552793096246) (lf 972875381952888852) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 3691175943) (lf 107212048072720) (lf 3691175943) (lf 3691175943)) (node (lf 1630279) (lf 138550143057966) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 14966882372) (lf 1876163) (lf 1876163)) (node (lf 16846250171) (lf 14496235556) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269911) (lf 16912449603) (lf 1269911) (lf 1269911)) (node (lf 14832722061) (lf 7896017206044386557996) (lf 14832722061) (lf 14832722061)) (node (lf 1080992019110461640) (lf 7231754255613330292744) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3260675) (lf 8560181056392919564330) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221568645) (lf 3211591) (lf 8117477227315245695044) (lf 13221568645)) (node (lf 131953073684624) (lf 6641530507245635469328) (lf 131953073684624) (lf 131953073684624)) (node (lf 135804250415315) (lf 1117015860944044116) (lf 135804250415315) (lf 135804250415315)) (node (lf 8255348851) (lf 6789203536828359393292) (lf 8255348851) (lf 8255348851))) (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (node (lf 1405189058262908980) (lf 8264952078723155656732) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 68725987057749) (lf 1826852) (lf 68725987057749) (lf 68725987057749)) (node (lf 66528306077753) (lf 891820483057057812) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12349259912) (lf 107212853379100) (lf 12349259912) (lf 12349259912)) (node (lf 1646665) (lf 123157516910646) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 1004411581708681284) (lf 7047258149) (lf 7047258149)) (node (lf 141304224719069) (lf 1062958370958917668) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1466531) (lf 1008913530592428078) (lf 1466531) (lf 1466531)) (node (lf 16040714439) (lf 8265105209906579554348) (lf 16040714439) (lf 16040714439)) (node (lf 16846250155) (lf 945830694041714696) (lf 16846250155) (lf 16846250155)) (node (lf 3440913) (lf 7969939293626715226162) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355835527) (lf 3539279) (lf 8117513257211776352326) (lf 13355835527)) (node (lf 8929061900174174208146) (lf 131951059927056) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53332287348809) (lf 9127583752) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329415253) (lf 7305793435686459179020) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1224996691971784712) (lf 3375485) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11585104751532957843482) (lf 8265123215508996046876) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16980353181) (lf 14966636582) (lf 16980353181) (lf 16980353181)) (node (lf 141303956283625) (lf 1098997064119549972) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12550627467) (lf 12214255651) (lf 12550627467) (lf 12550627467)) (node (lf 14564270279) (lf 136352864600136) (lf 14564270279) (lf 14564270279)) (node (lf 7047274535) (lf 990900776048754758) (lf 7047274535) (lf 7047274535)) (node (lf 909407) (lf 1062977062656868388) (lf 909407) (lf 909407))) (node (node (lf 1035923583015338118) (lf 1008913531129298998) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1080987069697294480) (lf 8043708256622689763380) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16175177957) (lf 7231952413996934955016) (lf 16175177957) (lf 16175177957)) (node (lf 3522847) (lf 7748515317645549535288) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 155659) (lf 3506479) (lf 115462009143366) (lf 155659)) (node (lf 59926403964965) (lf 113262784577614) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933972369429) (lf 8043708267617806041160) (lf 48933972369429) (lf 48933972369429)) (node (lf 16040943823) (lf 8707754990291166740488) (lf 16040943823) (lf 16040943823))) (node (node (lf 9597722763) (lf 3318163) (lf 8560280160873489334360) (lf 9597722763)) (node (lf 134152768102578) (lf 981863889644453904) (lf 134152768102578) (lf 134152768102578)) (node (lf 16711950553) (lf 1004421473555382284) (lf 16711950553) (lf 16711950553)) (node (lf 1135043461982863540) (lf 118753161674772) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 46731190509587) (lf 119859854393379) (lf 46731190509587) (lf 46731190509587)) (node (lf 1630403) (lf 136350985551916) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 882806688410271800) (lf 843877) (lf 843877)) (node (lf 8255332443) (lf 882806686598234148) (lf 8255332443) (lf 8255332443))) (node (node (lf 14765236364) (lf 15033172035) (lf 14765236364) (lf 14765236364)) (node (lf 12175256455500754599946) (lf 131956025983066) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13282196226605860044900) (lf 1044953867785855064) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 17249050865) (lf 101166478721066) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1089541) (lf 3440955) (lf 127558113624156) (lf 1089541)) (node (lf 11745419407) (lf 1117010368419266646) (lf 11745419407) (lf 11745419407)) (node (lf 64327135043605) (lf 1117005965339295822) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194345) (lf 828739301008506892) (lf 16175194345) (lf 16175194345))) (node (node (lf 9887652990688889487364) (lf 3309929) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101717107957927) (lf 10469670940) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 111057050353684) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130743) (lf 990893079265738772) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237127) (lf 1134986279256350736) (lf 1237127) (lf 1237127)) (node (lf 98530627489893313900199942) (lf 113261777895476) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892547) (lf 14093639762) (lf 1892547) (lf 1892547)) (node (lf 68727732084845) (lf 16375513124) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1826967) (lf 900827139401121836) (lf 1826967) (lf 1826967)) (node (lf 1613965) (lf 7379517379178834346028) (lf 1613965) (lf 1613965)) (node (lf 1925227) (lf 801715503818244104) (lf 1925227) (lf 1925227)) (node (lf 3350935) (lf 107764085456946) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3342663) (lf 8707809066472044118084) (lf 1006706695)) (node (lf 63225610018867) (lf 9150287701274697891856) (lf 63225610018867) (lf 63225610018867)) (node (lf 135804116164807) (lf 8265123247394833252438) (lf 135804116164807) (lf 135804116164807)) (node (lf 7718199347) (lf 8117396131735627300876) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301739535) (lf 3277173) (lf 5301739535) (lf 5301739535)) (node (lf 1515703) (lf 900805693018800156) (lf 1515703) (lf 1515703)) (node (lf 12839492374438441861204) (lf 122608834625572) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 113643749955258445950943320) (lf 1044942872669356052) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14497022088) (lf 1080971123422527516) (lf 14497022088) (lf 14497022088)) (node (lf 57730333745223) (lf 109963645616186) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564549) (lf 1004418178778546244) (lf 7852564549) (lf 7852564549)) (node (lf 1153060609606975708) (lf 1098989367538040868) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10773348927598900822020) (lf 878301994975412276) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1695945) (lf 9298167914032467279916) (lf 1695945) (lf 1695945)) (node (lf 62129722712109) (lf 1098953083654012936) (lf 62129722712109) (lf 62129722712109)) (node (lf 3178773) (lf 9002983983354093436978) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 9003002008747719229510) (lf 7305658333200028598407)) (node (lf 31339638579221) (lf 8264916043329066860560) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526963769429) (lf 891787499385962504) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528306045013) (lf 8560181039900245147660) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 9731940489) (lf 3473789) (lf 9731940489) (lf 9731940489)) (node (lf 102816283967642) (lf 9150593952646429409308) (lf 102816283967642) (lf 102816283967642)) (node (lf 778327) (lf 972868785353195558) (lf 778327) (lf 778327)) (node (lf 136905641238713) (lf 801731996492808228) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1286173) (lf 13087752250) (lf 1286173) (lf 1286173)) (node (lf 119310502125705) (lf 123159127523406) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040927463) (lf 945866978798223434) (lf 16040927463) (lf 16040927463)) (node (lf 2105583) (lf 97867675353126) (lf 2105583) (lf 2105583))) (node (node (lf 58827831894059) (lf 927848738104918074) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438020456222141603906) (lf 1008905279020630068) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980484325) (lf 108860778528776) (lf 16980484325) (lf 16980484325)) (node (lf 3260709) (lf 8560181064089500958776) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3309875) (lf 118760812511306) (lf 1204357)) (node (lf 15906218155) (lf 1080977173353726030) (lf 15906218155) (lf 15906218155)) (node (lf 64327135158341) (lf 1080973869248577608) (lf 64327135158341) (lf 64327135158341)) (node (lf 16040714415) (lf 8560262102494514708488) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624270987) (lf 3473761) (lf 9003074085033454960744) (lf 13624270987)) (node (lf 31339772796967) (lf 9298122862643030704144) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 6375637012) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023543) (lf 134148203511828) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931262867980292) (lf 10939924496) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 55531042054213) (lf 102266258800686) (lf 55531042054213) (lf 55531042054213)) (node (lf 876647) (lf 945857083193573432) (lf 876647) (lf 876647)) (node (lf 8255135803) (lf 990893079265738788) (lf 8255135803) (lf 8255135803))) (node (node (lf 778273) (lf 16107044931) (lf 778273) (lf 778273)) (node (lf 14698504331) (lf 138553498501216) (lf 14698504331) (lf 14698504331)) (node (lf 13282196226605860028488) (lf 1062970465587028060) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 2105593) (lf 118758665027626) (lf 2105593) (lf 2105593)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 134155988795496) (lf 4630585349)) (node (lf 131403384938639) (lf 1135026965952036954) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 8265123242996786741326) (lf 1761367) (lf 1761367)) (node (lf 16175177961) (lf 972854491231846412) (lf 16175177961) (lf 16175177961))) (node (node (lf 10537246859) (lf 3260781) (lf 10537246859) (lf 10537246859)) (node (lf 828762948696850582) (lf 131951865233436) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9224371956382669815962) (lf 122610042732564) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577781943) (lf 13288128532) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 10469531676) (lf 14429642899) (lf 14429642899)) (node (lf 118211393167559) (lf 123157382692916) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925283) (lf 14764728412) (lf 1925283) (lf 1925283)) (node (lf 114852675792889672658419804) (lf 972885277557686308) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6509830161) (lf 878300895061114926) (lf 6509830161) (lf 6509830161)) (node (lf 15906611397) (lf 8265042159511796252716) (lf 15906611397) (lf 15906611397)) (node (lf 8255266891) (lf 945830694041583624) (lf 8255266891) (lf 8255266891)) (node (lf 3326217) (lf 129754318340146) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764852231) (lf 3244363) (lf 9002983993249698086980) (lf 4764852231)) (node (lf 102816619602099) (lf 100065222246416) (lf 102816619602099) (lf 102816619602099)) (node (lf 8191327264458147414166) (lf 9298276025712291807322) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443662515) (lf 108861046964236) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706443) (lf 3277175) (lf 13892706443) (lf 13892706443)) (node (lf 16711622837) (lf 927827290783072284) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218715) (lf 118753631862820) (lf 139103322218715) (lf 139103322218715)) (node (lf 113643749955258445145505848) (lf 1098987168514752532) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3959644179) (lf 11677319203) (lf 3959644179) (lf 3959644179)) (node (lf 48933166948361) (lf 131953878499386) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443580645) (lf 1044942872669577284) (lf 16443580645) (lf 16443580645)) (node (lf 1056891) (lf 1062964968028782628) (lf 1056891) (lf 1056891))) (node (node (lf 56628540203047) (lf 981891933230809140) (lf 56628540203047) (lf 56628540203047)) (node (lf 16175079631) (lf 9297996781644673400884) (lf 16175079631) (lf 16175079631)) (node (lf 13429788193594314408036) (lf 7305676339897124077576) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326229) (lf 108863999754296) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740205138888510980100) (lf 3490135) (lf 8117513259410799607882) (lf 9740205138888510980100)) (node (lf 64324987412501) (lf 7600869285471334072336) (lf 64324987412501) (lf 64324987412501)) (node (lf 12691792317210438565960) (lf 1044909887320743944) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 112434676557187077582258228) (lf 9002956940865608237068) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 1126002723126591642) (lf 9298275991627431346204) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1827031) (lf 1099000915765919782) (lf 1827031) (lf 1827031)) (node (lf 136904835801273) (lf 990883183660941348) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 51129237020685) (lf 13423370312) (lf 51129237020685) (lf 51129237020685)) (node (lf 13490495625) (lf 14362001492) (lf 13490495625) (lf 13490495625)) (node (lf 16040911047) (lf 1044946171204460618) (lf 16040911047) (lf 16040911047)) (node (lf 2056415) (lf 7748461264554416341030) (lf 2056415) (lf 2056415))) (node (node (lf 102815948431499) (lf 1008913531397734458) (lf 102815948431499) (lf 102815948431499)) (node (lf 102158438020456222074355730) (lf 8855401024664405458996) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9298240007368016167084) (lf 120955406614536) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3211559) (lf 8707809059874974351416) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 120960372670546) (lf 1204359)) (node (lf 25841409253391) (lf 123158389325908) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672078421) (lf 8265123239698251857992) (lf 64327672078421) (lf 64327672078421)) (node (lf 70926084186217) (lf 8707908112678497615880) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424767508519) (lf 9298275985030361579536) (lf 65424767508519) (lf 65424767508519)) (node (lf 104575551798932480008470554) (lf 122607492284436) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8121147447) (lf 11408850964) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980840616371454885892) (lf 878304191582781456) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 97926681115941660810297348) (lf 119858445107246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 1044936275599810616) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16980598971) (lf 13153894436) (lf 16980598971) (lf 16980598971))) (node (node (lf 188431) (lf 16643981379) (lf 188431) (lf 188431)) (node (lf 1941707) (lf 6715425585324827770924) (lf 1941707) (lf 1941707)) (node (lf 136904835899593) (lf 1099008066416705644) (lf 136904835899593) (lf 136904835899593)) (node (lf 3187075) (lf 134151828045866) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 3260741) (lf 8560181070686570725444) (lf 2483200005)) (node (lf 1974447) (lf 1117024659922944112) (lf 1974447) (lf 1974447)) (node (lf 103367511432038939215151174) (lf 1117010363385823316) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248952553) (lf 6789149493632830849036) (lf 17248952553) (lf 17248952553))) (node (node (lf 95118293049477) (lf 3375473) (lf 95118293049477) (lf 95118293049477)) (node (lf 1107986125593821334) (lf 8264916049926136627228) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332555816989) (lf 134155384815636) (lf 53332555816989) (lf 53332555816989)) (node (lf 66528440393833) (lf 14764703764) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12416376969) (lf 878304192388087836) (lf 12416376969) (lf 12416376969)) (node (lf 7896134315035445444742) (lf 109963377180726) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876069) (lf 15838576735) (lf 1876069) (lf 1876069)) (node (lf 14020102025498824900700) (lf 1098986069003108388) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 352291) (lf 927848737299611694) (lf 352291) (lf 352291)) (node (lf 12322920488879339945998) (lf 963864884029325356) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 15906726091) (lf 801715503818375176) (lf 15906726091) (lf 15906726091)) (node (lf 3293453) (lf 9002893911361545863218) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10134560903) (lf 3359055) (lf 8707908145663846449220) (lf 10134560903)) (node (lf 133603213615283) (lf 9664364560) (lf 133603213615283) (lf 133603213615283)) (node (lf 1777753) (lf 74773166194696) (lf 1777753) (lf 1777753)) (node (lf 16846315699) (lf 120955675049996) (lf 16846315699) (lf 16846315699))) (node (node (lf 7600842263877932630150) (lf 3473785) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 32439015923739) (lf 1008892084881096732) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053766813) (lf 129749620613156) (lf 139103053766813) (lf 139103053766813)) (node (lf 136905775554745) (lf 1044950569250865172) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12550643867) (lf 12080021539) (lf 12550643867) (lf 12550643867)) (node (lf 13490512069) (lf 117661166649416) (lf 13490512069) (lf 13490512069)) (node (lf 16443547845) (lf 909835982755938374) (lf 16443547845) (lf 16443547845)) (node (lf 1007735) (lf 1062968266563715108) (lf 1007735) (lf 1007735))) (node (node (lf 10847144912192639614982) (lf 878304194132918326) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1974497) (lf 8265042163909842763828) (lf 1974497) (lf 1974497)) (node (lf 16175177963) (lf 8117369107938839773192) (lf 16175177963) (lf 16175177963)) (node (lf 3359007) (lf 127555697705016) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13490004101) (lf 3342681) (lf 9003056054142271029322) (lf 13490004101)) (node (lf 64324987297813) (lf 8855247882485865283600) (lf 64324987297813) (lf 64324987297813)) (node (lf 12691900407449987481672) (lf 76972189581324) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 139104933028083) (lf 9003056020057410568204) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570207763) (lf 3506559) (lf 5570207763) (lf 5570207763)) (node (lf 2105529) (lf 102266124582956) (lf 2105529) (lf 2105529)) (node (lf 12986944728738600517664) (lf 882803389875388466) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 9187586568371679461560) (lf 11945787428) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10478164982626875817996) (lf 1335380) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15638143177) (lf 16643981396) (lf 15638143177) (lf 15638143177)) (node (lf 15503777959) (lf 1004421478253002834) (lf 15503777959) (lf 15503777959)) (node (lf 1153058960071049438) (lf 120957419880486) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 129204361715851) (lf 927851487487967304) (lf 129204361715851) (lf 129204361715851)) (node (lf 1089990970954113218) (lf 9298239976024551850036) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7584211023) (lf 7748515291257270468616) (lf 7584211023) (lf 7584211023)) (node (lf 3162411) (lf 9003002001051137835064) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 548869) (lf 3408175) (lf 127556503011396) (lf 548869)) (node (lf 8633913991695749628042) (lf 1008916280780783688) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51133264076883) (lf 9298167921729048674362) (lf 51133264076883) (lf 51133264076883)) (node (lf 16175194343) (lf 9002893888271801679880) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033271307) (lf 3277149) (lf 8560280157574954451026) (lf 5033271307)) (node (lf 134702591025331) (lf 9297996761853464100880) (lf 134702591025331) (lf 134702591025331)) (node (lf 16711885015) (lf 1004410478438940684) (lf 16711885015) (lf 16711885015)) (node (lf 139104664461493) (lf 108856349065236) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161240211) (lf 107214866432035) (lf 14161240211) (lf 14161240211)) (node (lf 614467) (lf 119858310889516) (lf 614467) (lf 614467)) (node (lf 17248821469) (lf 1044932977064927282) (lf 17248821469) (lf 17248821469)) (node (lf 8389615723) (lf 990889780730806308) (lf 8389615723) (lf 8389615723))) (node (node (lf 120956816408716) (lf 14631329882) (lf 120956816408716) (lf 120956816408716)) (node (lf 1663051) (lf 136353804124246) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 1099000918718709842) (lf 66528037642341) (lf 66528037642341)) (node (lf 8658034785) (lf 8560172046994641551398) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1597579) (lf 3326265) (lf 127557845188696) (lf 1597579)) (node (lf 11745452199) (lf 981902379597906006) (lf 11745452199) (lf 11745452199)) (node (lf 64327672045637) (lf 963883575726997582) (lf 64327672045637) (lf 64327672045637)) (node (lf 1657395039200706664) (lf 945832893064839180) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 15944059559941) (lf 3342691) (lf 15944059559941) (lf 15944059559941)) (node (lf 93696104730989123407855654) (lf 102265050841116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439131) (lf 107758515421204) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130803) (lf 1044932977064558612) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838659591) (lf 963877532305375248) (lf 5838659591) (lf 5838659591)) (node (lf 47834058006599) (lf 100067638165556) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876131) (lf 13288333382) (lf 1876131) (lf 1876131)) (node (lf 16846119099) (lf 14764703780) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269903) (lf 16913031292) (lf 1269903) (lf 1269903)) (node (lf 15906463885) (lf 8264952087519248678956) (lf 15906463885) (lf 15906463885)) (node (lf 1117020816129425608) (lf 7305541231908302716936) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3285391) (lf 8117513241818613563434) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 3227975) (lf 7969939303522319876164) (lf 13221601413)) (node (lf 1466419) (lf 6862891436130552741904) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 1135030259721961556) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852679251) (lf 97865930522636) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140973579) (lf 3506545) (lf 1140973579) (lf 1140973579)) (node (lf 171531867463732) (lf 8855247889082935050268) (lf 171531867463732) (lf 171531867463732)) (node (lf 53332555767837) (lf 107758515421220) (lf 53332555767837) (lf 53332555767837)) (node (lf 66528305946681) (lf 945863679390810132) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14496743560) (lf 963877533110681628) (lf 14496743560) (lf 14496743560)) (node (lf 48933166964805) (lf 131953610063926) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852630117) (lf 909834883244310596) (lf 7852630117) (lf 7852630117)) (node (lf 139104664527069) (lf 1098987168514752548) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10773132750418740527108) (lf 1080971124630487086) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13893165199) (lf 9150548925446248644652) (lf 13893165199) (lf 13893165199)) (node (lf 15772246187) (lf 972852292208590856) (lf 15772246187) (lf 15772246187)) (node (lf 3457297) (lf 8117513246216660074546) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3162451) (lf 8560235114981610897478) (lf 11208417415)) (node (lf 8929061901273685835922) (lf 136349106503696) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526963769431) (lf 14966390792) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727597867109) (lf 7748515293456293724172) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1224996691971768328) (lf 3391869) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 102816351084699) (lf 9150566931048665137180) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135030266232520860) (lf 882796792805621798) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141303956283609) (lf 1044956066809085972) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14698111115) (lf 12215148598) (lf 14698111115) (lf 14698111115)) (node (lf 15638012103) (lf 138551887888456) (lf 15638012103) (lf 15638012103)) (node (lf 7986798663) (lf 1044943972181205062) (lf 7986798663) (lf 7986798663)) (node (lf 115457138689183988937637950) (lf 1099005860212703268) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1035927981061849222) (lf 1135007172595253302) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 9298086853637220974644) (lf 1728595) (lf 1728595)) (node (lf 16980517101) (lf 7305739390291907379208) (lf 16980517101) (lf 16980517101)) (node (lf 3178789) (lf 8117450199120411656248) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522863) (lf 118760544075846) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 963883583041880142) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132995625029) (lf 8265069196502723313736) (lf 51132995625029) (lf 51132995625029)) (node (lf 16040943791) (lf 9002902895471056437256) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403029131) (lf 3375457) (lf 9003002018643323879512) (lf 10403029131)) (node (lf 16376045746) (lf 1008885487811330064) (lf 16376045746) (lf 16376045746)) (node (lf 16711885001) (lf 990868890211549196) (lf 16711885001) (lf 16711885001)) (node (lf 1117027414004498612) (lf 120952453365780) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 29139004465157) (lf 123158389325859) (lf 29139004465157) (lf 29139004465157)) (node (lf 1663171) (lf 138550008840236) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 1004410481391730744) (lf 876645) (lf 876645)) (node (lf 8255332411) (lf 891813885987192868) (lf 8255332411) (lf 8255332411))) (node (node (lf 270363) (lf 15033983072) (lf 270363) (lf 270363)) (node (lf 12175328513094792527882) (lf 136354072559706) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13282160193960349040712) (lf 1062968266563772504) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 17249050849) (lf 107763548586026) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 872488965) (lf 3506491) (lf 129757136912476) (lf 872488965)) (node (lf 16040452263) (lf 1135024766928781398) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632900) (lf 1135020364117213262) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194345) (lf 9395535884) (lf 16175194345) (lf 16175194345))) (node (node (lf 9887652997285959254020) (lf 3342697) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 101717107957911) (lf 117658213859356) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191345281055680184474) (lf 115455096930324) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577880279) (lf 1044936275599491092) (lf 16577880279) (lf 16577880279))) (node (node (lf 1499287) (lf 1135014318145765392) (lf 1499287) (lf 1499287)) (node (lf 98531217785703672605851654) (lf 12080283700) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892515) (lf 14966997074) (lf 1892515) (lf 1892515)) (node (lf 68727732019293) (lf 891820483057057828) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 122056126677134) (lf 107213927120940) (lf 122056126677134) (lf 122056126677134)) (node (lf 1941725) (lf 7379535393577343860780) (lf 1941725) (lf 1941725)) (node (lf 8255283307) (lf 9126969352) (lf 8255283307) (lf 8255283307)) (node (lf 3178761) (lf 118759201898546) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543577607) (lf 3424585) (lf 9002956971651933814852) (lf 1543577607)) (node (lf 63225878470707) (lf 94567664025616) (lf 63225878470707) (lf 63225878470707)) (node (lf 118211661586583) (lf 8855446081551400173658) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577896691) (lf 8560117989505461846028) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301985295) (lf 3309941) (lf 5301985295) (lf 5301985295)) (node (lf 16711622839) (lf 8265042150715703230492) (lf 16711622839) (lf 16711622839)) (node (lf 12839366271999406669852) (lf 111057050353700) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 113643749955258445950943288) (lf 1098986069003108372) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1269787) (lf 1135014318951071772) (lf 1269787) (lf 1269787)) (node (lf 48933166964745) (lf 113262180548666) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564517) (lf 972885278027612228) (lf 7852564517) (lf 7852564517)) (node (lf 1153060609606910172) (lf 972892974139195428) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 88255274414894044026257412) (lf 927848737702264884) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1843407) (lf 9298276000423524368428) (lf 1843407) (lf 1843407)) (node (lf 68727060930661) (lf 91268592222216) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227925) (lf 8560280139982768406578) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122313) (lf 3424597) (lf 8707908146763358076998) (lf 1122313)) (node (lf 64325255864371) (lf 6715425569931664982032) (lf 64325255864371) (lf 64325255864371)) (node (lf 66526426865737) (lf 909801897895477256) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528305913909) (lf 8707754992490189996044) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731940489) (lf 3506557) (lf 9731940489) (lf 9731940489)) (node (lf 137451504287914) (lf 9298167905236374257692) (lf 137451504287914) (lf 137451504287914)) (node (lf 778319) (lf 990883183862710310) (lf 778319) (lf 778319)) (node (lf 136905641107641) (lf 828753594659684388) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 51129237069845) (lf 13422362659) (lf 51129237069845) (lf 51129237069845)) (node (lf 128106595147913) (lf 131955220676686) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 972888576562495562) (lf 16577798375) (lf 16577798375)) (node (lf 2105567) (lf 8117369124431514189862) (lf 2105567) (lf 2105567))) (node (node (lf 90068884478223274941366282) (lf 107214866645050) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102157552558725185994768402) (lf 1080962874132299828) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104127590573) (lf 111059801817096) (lf 139104127590573) (lf 139104127590573)) (node (lf 3309861) (lf 8117477220718175928376) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 127556905664586) (lf 1335429)) (node (lf 15906218125) (lf 1135020368882270286) (lf 15906218125) (lf 15906218125)) (node (lf 46734814781461) (lf 1117002666804412488) (lf 46734814781461) (lf 46734814781461)) (node (lf 8855513644349823500462) (lf 9002983960264349253640) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476885643) (lf 3490145) (lf 11476885643) (lf 11476885643)) (node (lf 31339772796951) (lf 9298140877041540218896) (lf 31339772796951) (lf 31339772796951)) (node (lf 51133398278171) (lf 14965571604) (lf 51133398278171) (lf 51133398278171)) (node (lf 8121147507) (lf 828753594659684372) (lf 8121147507) (lf 8121147507))) (node (node (lf 10182981046450943836164) (lf 13087408144) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11953940565910847266882) (lf 109962840309806) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 843811) (lf 972878680957845560) (lf 843811) (lf 843811)) (node (lf 16980599027) (lf 1044936275599491108) (lf 16980599027) (lf 16980599027))) (node (node (lf 221207) (lf 16107724912) (lf 221207) (lf 221207)) (node (lf 8634058124478159274122) (lf 136355548954736) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132506789404873) (lf 1099000919389798492) (lf 132506789404873) (lf 132506789404873)) (node (lf 2105585) (lf 120957688315946) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 134156257230956) (lf 1409392645)) (node (lf 1071952929991475342) (lf 1080987068958376032) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48934106587207) (lf 9298167932724164952142) (lf 48934106587207) (lf 48934106587207)) (node (lf 17248952557) (lf 1044912086343516172) (lf 17248952557) (lf 17248952557))) (node (node (lf 11610988683) (lf 3309933) (lf 11610988683) (lf 11610988683)) (node (lf 1107986675685277862) (lf 136349911810076) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1810525) (lf 120952655151124) (lf 1810525) (lf 1810525)) (node (lf 16577650871) (lf 13556596756) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159239) (lf 13087506460) (lf 12282159239) (lf 12282159239)) (node (lf 127008023060679) (lf 131953475846196) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990851) (lf 14967079004) (lf 1990851) (lf 1990851)) (node (lf 14020102025499227619436) (lf 990899676335603748) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1335331) (lf 878301994572759086) (lf 1335331) (lf 1335331)) (node (lf 1062970471896088716) (lf 9150485875051465343020) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7181262891) (lf 990866690986377224) (lf 7181262891) (lf 7181262891)) (node (lf 3178765) (lf 134152364916786) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764917767) (lf 3260747) (lf 8560280149878373056580) (lf 4764917767)) (node (lf 100617462112403) (lf 102264245534736) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798002144061571222) (lf 9298240000213807661152) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880275) (lf 111060070252556) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 3375481) (lf 11745222791) (lf 11745222791)) (node (lf 16711622837) (lf 8265069172313467502620) (lf 16711622837) (lf 16711622837)) (node (lf 123709890977949) (lf 122610042732580) (lf 123709890977949) (lf 123709890977949)) (node (lf 113643749955257345633878072) (lf 972888576092618772) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 6107389979) (lf 11678277678) (lf 6107389979) (lf 6107389979)) (node (lf 57729259970569) (lf 136351925076026) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 1062957271447494724) (lf 15638241477) (lf 15638241477)) (node (lf 1056887) (lf 1098993765584617508) (lf 1056887) (lf 1056887))) (node (node (lf 56628540137479) (lf 1008913530995081268) (lf 56628540137479) (lf 56628540137479)) (node (lf 1843401) (lf 900818887158333492) (lf 1843401) (lf 1843401)) (node (lf 13429734148749317144620) (lf 8560054936911655288840) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3391773) (lf 115461069619256) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1188989884648439812) (lf 3178841) (lf 8560262138778398425162) (lf 1188989884648439812)) (node (lf 31339638464533) (lf 810727103401459728) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691900407449987498068) (lf 1062924286098661384) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 112434528969722038816768052) (lf 8560280119092047478796) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1543675923) (lf 3408255) (lf 1543675923) (lf 1543675923)) (node (lf 516155) (lf 95669054717996) (lf 516155) (lf 516155)) (node (lf 1827023) (lf 882798991828877354) (lf 1827023) (lf 1827023)) (node (lf 9445854497302812360920) (lf 1062940778772611108) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10477894764999764770828) (lf 13825761358) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 128107668906181) (lf 14630469716) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 1062960569982378058) (lf 16040911015) (lf 16040911015)) (node (lf 2023663) (lf 8117396146029278461990) (lf 2023663) (lf 2023663))) (node (node (lf 129205167038635) (lf 1080971125435793466) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410953375891) (lf 8265123228703135580212) (lf 120410953375891) (lf 120410953375891)) (node (lf 1957999) (lf 127552476479496) (lf 1957999) (lf 1957999)) (node (lf 3227943) (lf 8117540271112959230008) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 127557442535506) (lf 1335431)) (node (lf 61026049810471) (lf 131952334995540) (lf 61026049810471) (lf 61026049810471)) (node (lf 51133264076821) (lf 8855446071655795523656) (lf 51133264076821) (lf 51133264076821)) (node (lf 13577380161132323242088) (lf 9003056017858387312648) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1155085) (lf 3195235) (lf 1155085) (lf 1155085)) (node (lf 65424767508503) (lf 94568469331996) (lf 65424767508503) (lf 65424767508503)) (node (lf 104576584825608357357961242) (lf 101161445556244) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986896951) (lf 11945787412) (lf 7986896951) (lf 7986896951))) (node (node (lf 10182981059645553156100) (lf 900809545336029200) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 11953940565910645915652) (lf 123156980039726) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892581) (lf 1062950674377728056) (lf 1892581) (lf 1892581)) (node (lf 16846315739) (lf 13288128548) (lf 16846315739) (lf 16846315739))) (node (node (lf 778263) (lf 16644595832) (lf 778263) (lf 778263)) (node (lf 1663117) (lf 7379508371979579588652) (lf 1663117) (lf 1663117)) (node (lf 136905372803273) (lf 630578715964833800) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195139) (lf 7305793452179133595690) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 8707755023276515573828) (lf 4630683653)) (node (lf 1417361) (lf 1117024662070427760) (lf 1417361) (lf 1417361)) (node (lf 103367511432038939215151126) (lf 1008926169741606996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1974505) (lf 91268860657676) (lf 1974505) (lf 1974505))) (node (node (lf 10537246853) (lf 3408241) (lf 10537246853) (lf 10537246853)) (node (lf 1515577) (lf 9297933718055750565916) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 122607492284452) (lf 68725718605909) (lf 68725718605909)) (node (lf 66528440295513) (lf 15570108436) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14563860617) (lf 900827138327379996) (lf 14563860617) (lf 14563860617)) (node (lf 8486430125394151096454) (lf 113261912113206) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 16375513183) (lf 7315726437) (lf 7315726437)) (node (lf 139105067245805) (lf 972886377069330468) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 417827) (lf 107214061338670) (lf 417827) (lf 417827)) (node (lf 12322920488879339913230) (lf 1008900880974118956) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 15906726059) (lf 9127100424) (lf 15906726059) (lf 15906726059)) (node (lf 3326221) (lf 8117459203021131530290) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208302727) (lf 3440975) (lf 9003056050843736145988) (lf 11208302727)) (node (lf 6863008549520194945170) (lf 117657408552976) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332287348821) (lf 74773166325768) (lf 53332287348821) (lf 53332287348821)) (node (lf 16309182643) (lf 127552744914956) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187857) (lf 3506553) (lf 1187857) (lf 1187857)) (node (lf 67623924949035) (lf 1116978477548601372) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980386013) (lf 129757338239012) (lf 16980386013) (lf 16980386013)) (node (lf 136905775456473) (lf 1062964968028782612) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14698127515) (lf 12080930868) (lf 14698127515) (lf 14698127515)) (node (lf 119310502125765) (lf 119860189937736) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892455) (lf 1004418178912763974) (lf 1892455) (lf 1892455)) (node (lf 1007727) (lf 1098997064119549988) (lf 1007727) (lf 1007727))) (node (node (lf 127005338427527) (lf 927848737836482614) (lf 127005338427527) (lf 127005338427527)) (node (lf 1843345) (lf 9298059832039456702516) (lf 1843345) (lf 1843345)) (node (lf 16980484331) (lf 8560090965708674318344) (lf 16980484331) (lf 16980484331)) (node (lf 3440927) (lf 129754720993336) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13490069641) (lf 3359067) (lf 9003074068540780544074) (lf 13490069641)) (node (lf 11363716797751741530148) (lf 9297969740255699828752) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 136904298930391) (lf 122604942032908) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641320629) (lf 93461307228180) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5570453523) (lf 3539327) (lf 5570453523) (lf 5570453523)) (node (lf 2097336) (lf 109962706092076) (lf 2097336) (lf 2097336)) (node (lf 106390194929471084095537184) (lf 1004410480989077554) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445854497302006923448) (lf 882803388063301668) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10478164980977407000588) (lf 1597524) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14564270217) (lf 16912449620) (lf 14564270217) (lf 14564270217)) (node (lf 9076870068535266164902) (lf 990907373118521426) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8658067577) (lf 127554489745446) (lf 8658067577) (lf 8658067577))) (node (node (lf 6862972516324592599178) (lf 109964249694280) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 981902380672499858) (lf 8265042165009354391606) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7584210991) (lf 7969876220142187741192) (lf 7584210991) (lf 7584210991)) (node (lf 3244331) (lf 108864805060676) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p29179 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x458286bc4f521ad44360e2910ca3bb1a4c0f38573070907962be81e4a3b700fc18e51d9823a475e8a0831ca3ab15542d191d38a561a2a8cac131232a051a43ac89910e9207e46d881ea3a305740c251cf8cee233e18e883f119d473607d919aa39708a40498202a39318f446751c780be01ac1c242358efa08d40d751c580d615f41a140d781ae034c015431d86060c728e1c52d004244628e0c12f057107d60b281f4a37f46fc205842508423b1a8dfd1bf0832105476451bf9db210b48234401862210028cbc131232d46f60a8817aa3771064824504b885a106482548718f0e13b48da83e910fe220447a88e9111e21c43ff8191087d46e62a985a6a36f1e1c23684c7234606cc44d817b0fb720d43ed51b582ae1c541f4849ea3671c7417751b1a2ee3ccc74284131e6d140e2748502a35f11b42318b828647011419151ad89ea13c424851ab8ae6169a302c6070c0a14ea8d4c12f0569469e27487870ffe1b348d2c89311b3236c46c51a389d206cc26384fea34315cc2d1519f9d9e4154206904ea33b3ba482d84172111466e181803f0236450418e44018cbe10028ccc15b016606128cbc4f50d660cdc22c519589ea1a4c8bf86b308b1464e65e8d87082e356a811cec32046105c8054401821210028c8ce591c46105c729518f82a60fa424e518d8426431a8c5c1a502894626245850a900720cc4015187835a05128c2c145230706940c4518184ce00ac0fc816505e545fe02f81e6a2fb13cc27a83fca2f715ec2bb877c84a706fc12951798e3a0bc28bbd1771d16103c74751778852105c7a8510f8f1a443a8bac79105fd45ce1888400a2e3158c029859100ee22b645687b3911a1eca8b7c12f057545b6186836b0ae20cfa8b5c1c10ae6078a8b4c0cb044915a62b4864b054614740ee87ad114d459e2729162a2cb1c74179516382ba062a8b0c5c7013608128afc77f0cd61ce28aec5430b21456e21b847886330c0c18c5159837a02140f85157870a0f141a15069a0d2414c1a89038a0d30d5c1a59068a2ab0d5c2a1831ca2a71dc43b486fea2a31e0439c514f8262115a8a6c03b228d452e0d28146a293194432a82eea28f152418f483f911a20fa8a2c1a50295450e07e803d04fa106486c87d3a19e046a31ec88d0fa518be31e862f0ef9450642087d590661f5270dce111c361054700513f8a5214ac394513d8a42148c39446938afa1a4a89dc11302f520162a9857322351ffe23684fe8fef1e6417f47c78f221d3a34fc1b50f1213a42ff82fb01960b6c447889511ea23143ee880511e61f1c4619139044a038c07286230c4a07a42b28051010a00bc2d9853f03e220043ff888d11a61ea445087f7001e14740ee81230d3e068c3b3814f0e060bca89cc5ff05f6032c111513791ce23a445f51358bfe174c311513389d21e2428046f3a2361e2c3be46e18dc21bcc3be5131884a046a897c08b03dd20464708810a0c344bc2a7854b20c144be79d85471e7944b6084840485530be41544073806a0c6c039912b8f6220e2894c035063507960e0806b045e0792893c2ad0d25449647a8804a24713a428081792243224488fc8e90fad4476098814aa17b42f442e511b8e321c5c29d511983820792349c1c10d25445e2aa86ed0b45445638d84dd0e9d444e2ff8624912f226444b51118e2a055c17147258e4a443e302877ca21b197c0848262a217193c29d86a90d1d43d628e90f50bb144262a281cca20f15ac02c8330a20b01d4881c7e90f63238c3d8510181de0e0404050ff80a601da380c71d0ef91bf6380876b0df943f645987eaa1f71ccc2ec50f98f3a20da87bc5250a3e0da419f50f59162238444e50f3837200e410881cea1e316c42eb50ef8b66083c2eb50ed863643ae2ec90e9907622ce46988b2a1cf186412247ab907e1eac3f781caa1cb1adc09d82b8a1c703cc040485190a2238441b50e18036004c04050df90a223843f350dd8a9a00fc216831ea1b7106407e811ca1b3153c13e81cea1af1adc09d8456a1ab06cc0d184ff0fba23d444750d381ca239c47487c2a1a30474867c7ed0fa322ec3e850cd90a223843db50cb8db21b943be50c98e3612c2863c091018543162d885d8a17314ec30b86510ef942de0488227040542d685c90b68ea713dc30a83ca8ea31d443b487528ff7001c00190b48f5b1eb43fd50c38ff2212e446884aa183089c12250bf8ece189447990bd91ea22f2421c8e110a11e763ce88429df716cc2d88efa8ffb23843fe50bb908a214a435c131035d209e3d688268f4f1e9c43548ab8ac60cba3d0c7a1115542e61d68035006600c474248138f4e204a422c7a1108942de019802f0062388285ac5b1071d42ce185832290b3216440050b18bb242be42888e1116142b63c086248feb238c3fa50ab8c7e169242cc7ab10b142a63c286d08fe723843f950a78aca1642852c0e721472254850c8c50f8d427e09a81390055427609b813300552a3e096812b00551a4e03581e68d1b1a4c291868c95172a4454784671515426e1a083cd068542660d2818a9c13069c0c54da186920d5c1a98e08839706e40e5426f84de368284bce471c5e09cc731426f84de3cb41358fb683eb1da40fa82f284df09bc13c8efc9b433c2c7d582731fc1367e6d08d9f005e00cc7104d9f9b4236ac01c8d9e9b4300c401b803d1b41) (ReplayFast.packedGroup 6 0x116a3d2c8130f49499e0ac815b005549960af818aa4c742843f05261917a188a92fc15d22c949762ae868ea49b17fc065886510ba1f2c40788bd2499496e2ff80cb111e225489290a11186493689c924d01c549663b587710e9d495e06085f322c6062c3a7815b0e32081c10c52558e3a1d3a929c5e70e9d4946357877c8cb319643be524f8c06088a926c20f0c45492e2c887a10fd1492601d80aea48f1c6c26a874ea48b032c2ff9154a48747a40715241a21a12d291fc4c90f06140291ec5f30e3a1e3c26f874ea477054438582e4a47316fc10052378aba42ca435c4f510d548d6352851ca46721cc22051f9a3f2188a8e7c789239e477a918c7f1108148be8518502a45b44943e0522b83560512914c0cf077d489e2649222a44b1c9c25a5223836602a48ef9209112a066485080e2a2471a8c09484408d431c2c0a882f709921e0c0d984e9111e2244414911f11760b94171817b02fa1cec39c9123010a16cc32480fb0bae22c43fe8811113a07bc12986a10c02228a901c5fd240523c63ed88f0a443055c38a82e4a43f06ac0a3521d80be446290dd1cf0a0148660af84b2a42f15f41a052158e121282909c54b24230844879920fa1fa1762904c1b3241148363c0920d23bd47de38588fb0bfe07ac45e9125105247dc111475982d21c9c25946278eee1162310c6270eb21882906c891112a22ec461873b0ebe188a905c1eb044548268ef9207a24205f2902c8971019480e06683bca40315542d351ff82a205f28fec71b096547ee2fe8327077d47e68f68502a3ef066417251f580ba02028f9c1530e1247c61f4849ea3df14048f6c897118d47ae46480e4a3d321743e051e78d4604a41a58440a3cb15cc8bf51e38f4e20f28eec709093d44de89b873aa39f1cec8dac8bb1121469e8ef90a301c9467e18d9195907e1f8a8c7c8a3111d017602d805d035d460600787e2a2e3154c2d150a5a14a477a8b4c1a3114d4556071862311931f2c46451478a9a473a8a1c33508b144d606680e4a2631e0c26484fea25f20c444d51298212197c13251238e72151c39d510f838a460286ac4e921a943b618190eca21307048ee510183824652438c69b10e143ee23691a68ad306ec2b450d986a245c285bc1b3224501ce1818072a13746fc8cf48ff89d6463a47ec03122611ffe3c387fe91f71e0489a48f98a8e43ea47bc4eb236923d601a915491d31c6488748e785f645a2402c1c11009238e0dc914291c30c0c8a348db860644a2469c5b7225d22ae18288aa918b00f486c489983724422446c0432201218e0e190b6838f06e40e3422385f6088a0f8c1bd03e107ce0de81f283df06f40f7450189d21402195c30506550cc6182833085570be415541dd837607720ecc1bb03b1076e0dd81da844b0bec112438f860e0e3a153c2f9054d0b8617b82e084430bec11041cd837207320e4c1b90391073e0dc81ce906b0c3484d431b86060c6a18bc303062d0c7e181831e87e30c241f8432d860a0cb2197c305065d0cce182833287db0c241f643f586120fd21f7c30907dd1276275849c894313ac25043bd89de0ef23efc8350fbd20c641a8830904720d4411480f906a203a3e5c8350f95068e44c81a28fb322643ec48339132218a3e4c8990f911fc641987f08f7f20cc3df47b590661ed2007c88d001d222644688888f7b22343de48c3918a230a430c8c510c1202e462880a90df236c437481991b62062439c8db10e5213e46d884e917723a4473488191d22202436c8e910d920ae474882a914723d445147a991ea1ea243fc8f510fd217647a885c905323d4414481b91ea206a352c8bb0d49233645d88cc910f22ec443487b917621ea412c8bb10492216469888490ab234c42a47b991a61ee243cc8e310f12276470889c8f3723843cd486791c2219a3b3c8fb0ecd23ce47f876691ab23dc3b348a791fa1d9a452c8f90ecd228e47987668d4b2354352451d91461472450c8a10a39227e44f851c913b227428e47e5914e14723f1c8a50a39068e3f181a28fc31f840d147df8fca068a3eec7df03451ea63ee81a2801f1ea400747a58f4a003a3d1c7a3001d1e7e3cf800e8f371e6c00747d7836613a4280889111d21f5c0a8817b11ce1c2c39c888f11ea20a413a82e385ee0b8a172c2f705c9127e275849e887b13b421e443f89da10fa220c4ed08810efe27783be871b0c1c1c64391860e0e421c5c30707150fce18483f289ff13a427f44fb89d213ea27ec4e909f9472e0e191ca86470c2c19150c989e643228c4c4f1231145fe0e0917ea29f13d48a751678176459a8f0c2d305fd449e2be9126a3bf06d4899512d8cbe44b286ec30321b943ce2a590f2a1ef018487b511185ee4442883c305220d0f2e27b83ca83ff070c0ff42038386080a100c1c3040112b627984ac872f0c3c1cb43fd86220ff20f3c1c103cd078e0e081e2840b070c102425f838a097a131c1c504c51016188840487ff0c441ff41e1838207821a0c30d0681116e27a845a88b313d422c445789ea115a133c1c504cd09860e2826084cb071413242078386081a1a1c30d06850cfe186833e86770c3419d433d861a0cf2201c3110805114e27a845288ab13d422a450b89e2142a25ac4f3096912c627984b0895f13cc25744b389e612ca8e2c30d2389465e2429196a2fb0c448be51618386)) (q (ReplayFast.packedGroup 6 0x50861a683491aa1507e1d48c86a14b06d4852541d8986132461f46738e6619caa0dc09f04314a3e18f928f015d506642193a2a82f0d5c46d541582da4faaa09c16d09cd50462b2805103b5503e2a281caa81b09e459c533986ae4ce2a05c5bf040950261a9831aa80f061427353f5802a4fd29f0c4f509ee4f82a02c35700ed48be06681b5245e0392a01c05f055a089c0f0540181e60f929ffc5bf0be94fe698493f8a71b15449c648a58d9a2364452432f80b215ac19753fda34a1b523eec8730fb94fee42888e090d316c443487a710aa20f41c8800311c14fe68c386ef27ef0dc48d653f586e242ca56dc09f035213cc0ba8187092a104c56d48f9841e23e29f9c53108094e4e9c98840988313c42798ae1188212f462353f189e613dc9f7c09b0b8e0e5a9f6c65504c94fae39584e6a7d3006c06153e789ea13cc9e753e580821eac18f524f819e493a9f1c3b30e9d4f861b693caa7bf06cc9ec8500a283450408b53dd88ea21e643c8838a7b71e248ef93d9a3da18929ebc46908e211bc61d53d590821ed487f53d38ca645f29e8c83f06354f3e188912ca79b09f40e653cb80c20cf239ec7830e794f2625d8adaa78f1c9c0b482f2a78b16c49b2c54926c9485e0359216a78713a426286690ffe469436847018f1a1c029e0c54307ca18649dfc317277b4a242c753bb8d9616429dcd2c922e54ede02c81daa6af021c9ab53b5842223126dec82b05c536b66d6827304ea36aa6d6cdad04fa36f29d9c51907e54ec62b8833ea75f1f443dd50d1a1a243ca9d6c71b0959162e361858aa75714a488c53a9844e4462056c08701594e9e0a081aea74b057c25a53a3810e4e7a9d0c56306a2014c197539f8b620e3a9cec5b3041e45629cdc2ad03cd4e6638e874aa56f159495b53978fea1e7a9cac2ad04c54e4e3ea811a8fa71f4c87948e38422238a9c8c13108a94e3e1a3831aa5a31adc968538d8082073a858c0870b6242c41c7538b807200cc6d25389a3c60c7a9c3c7f50fd14e160208551063d4e0e3a393818ab21a429bfc083040d4df607d8114a6f70a5416253798aa24d8e0209362a6b74d6c0e753778b6617629bac5210d1d4dce377868ca6e314849b7c5310d111eb63d68840a6db0d9c2d0536b8fe6076a9b4c5b30bad4d9e29585230b4d4d9618f90e90bad234646887f103994d8e9ad81cca6c3014403b535f81de02029aec417063d4d6e3f7883f063d4d6610881ca91f316cc47c5357892a0e429aac1c926a743f42eb53518a9600cc0e5534f90860e3a9a6c0112165200640087bd26254d2e3299172a6930734918831aa68f14c41035339806a4ce29a2c03526754d0e2ac87470d11473621691cca6831b1459c533f8a621a2a99ed26d03994cee18d933990821ed403b5103a206072a99bc7b300ed4cd62db838ea39309a413048fd81f609d498d91c911f94c6e2a0827526354cce3d38848a49715149258898a207440c03b5331a206072a997c8450f3d4c6e324931aa65b003c3f7532b8aaa42aa994c0870fde1ef405753278ac60caa992c443264701841a05321811616dc1c8531f810e02ba98ec55d06ea0c8a98dc6c3084a19da98cc6530d114c5e084865f04cd1ee63dc80aca62b19541305313810a02ba3dcc7b90fd54c461a88563261f014c198530d8aba0c8a867c03d0236433c0e6515d8692158c8ae530b8c9a03fc1f853098aba0de61bc8322a60f13943a7530388ba051a1bdc37b26054c163248676a607155c1915301a1464b9a97fc05f03c14bf62ff8622a5f70bdc38588a2a567069c95943f98a560cfc1fc845a8cb3197432c473b8e161cea97cc03d038d4bde098850b0ed6116297ac7cd02354bce0988146a47f12ec384878303664aa491f43bd836a03341de8502a5e30d4c8ae52ef80ee440c0e644b182d21c9c25852ab8f064aaa976c7930a154bae0a892e98e160b8a937c1b524dd4b9e0da8502a5cb07ac91d47e58fe21f92971c661051d4b862648b7ea5bf154418e52dda36a1cf284ed09d0056095c15c52db8bfa188a96cc1b302a612f4903d20709fd4b5e3af861ea5ab1a7415552d38ba61cf2968c13b08b54b3e384921aa59b1a6c36852cb82b20612964c107020606ba963c3810b514b161698144a58705740d7528ba5160c6a960c5bf04054afe0ae917889c7138c8b1526182a6130489d45ab914649822d4c5a90a3e16aa95ed23f2577428c071526b8f1206d49355263a4c6038a95cc04301854ade02881dca56b06cc91f51eb8e121cea099c133056923ee06591eb11f50ef61de886190c22252959c0c103094a9e09492a6a56304ec22c52af82621162956c4c524194aae27f92a9a36a1ce2953c4ed05ee1a8c12482a9104623ca90dc78324354a96188830f095d4a8e0ae8188a5430e540b384b2a53f19c40898ee8a53b1e040d885d3246702a48aa485fa466217a94dc1290d4645a294cc8f102f94a5e3ec882e900f20ac403520d8ba648323ebc4c90fad4a5612382b8a527054c24f529182aa0b8a947c7bf10814a3642a87a2a5171644944c7a110714a1e8158ebb085a400a942d1b509fd4a0e06781e9249d4a060978148a4ff057c26b818aa4fb05a4178527b840649e629085310d1d49de38c8204a4eb1554347527391022242938c2cd0fed49be06680e2a4db48c418e526b8bfa03348aa52698262) (ReplayFast.packedGroup 6 0x3cbaa45c3571ba1522619a8616a2b31ff48ac472d8e5a228aa1dc56b06654ede0b4816108054e1e9c381cca6d704ec15d506fa6d61f9a70ece1d20ba0d2c8375299808250ea86fc56b276d37860a9929923d536ee37a85a89b5b36b46dd82711bc1060686f839082ff05fc0c78180a5a7044c8db51b589924ad48da92d28faf1e0c3eb548780ce079aa42c2d90b513a1e7a38e8704ea3c02a41c78728d144ae035911880f344ac03c548180a201ca70acdad1b9937fe34e93c29b4338546d08dfe9c1f383c70f83491c0d112e034844b068151fe7668fd11dd551f63bf866b0da14fa600893e8a8f720cc46f54798ff2212c88354779b9a0d2c7a3547580623702a39c69d0da140fe1a88357207d51c61bf850507c951be38a918ea8db2e8c5e1866b178151ae01180c2a8d311c49fed3fd0a05519e34e86d4a8cb0dbc03093b0a8c74694281546191b22302a2fc89528bb230c30f545b8ce219bc5e7545980c20cfaa2bc7f328214ef69de831aa8ab0a4c0ec5453823a00340574071806601c29aac54b26a9434601c90d08fa700e43e953b9a7a64ee2876c54921d92e0625c8b808ce7151c339535d807e4d7299ec5432679502601d9408a71f00ec9c753c38efe4f0a967c4bb259d4b4e3c092d2a53f132c94f487188ce21c28edc1b323b544b60da912c998315446604adb897a2b6a9acc03926b14e6e01e939a830f150c0c353b583724ed2a28c03b063d513e2a490c4a3e713048f948ff898223fa3ffc4e90ffd509e2a8942683df083c0f7544d8066503a9c5c04127154bde24092f6a29b0c0c8a648f5860623d2469c1bd11a523160dc88c490c7084c431544b8f224782a0bc543282d51262a88429198107be04285b303dd511e2a1944580820732958c6b72561510e2aa86eb070646aaa20c56d0ade1df2a1fc655050e1a3a9bdc26b26f550f62b993a8a39f13248e753c388da4f0a9fcc69d055121862808861077d41de83b908d092a420a9fac52d0a4a16829e8c06906790fe600e813507f14ece2ba833ea66301940d74fd1884e10b47734fc38aca076a751cea304e609c476a4ea39d4609f47e14ea7a6623f4413e8ea6a66309cc1388eea80e34cc403853a18cb209929adc1c1061a15f488d51db897a13fa56cc46715b10a0612482808c1b183429d512d81964aec8ef4d8b8ba61e043114d71819a17f41df4d018f32142a672c6550d113306020935a991b02441024c7f85ae052261cc40d084a108c63f8d5a95b7054c56d4b8188be23dc93984fc95b706cc0be4ad98f0e4b32540c64904a5204e13e8275197d061e1a491da80ab204c02a93d31502061c6468d7d075232946c58adb073235c20c3c055075234dc8e28a812766101c21b84b709ea06a45c0818715b12e06203843709e213d45c084bd18752e0627a84f3086e101c61c4a81875a015602a8ca4871310dc985405580aa0e2240ac28704c50e264098d3280ab3394660806f1a4a0e2440991c52842150c01f831d107a21ec42087d5106e1e740798055086e015c40a93d319a63404364c0fb04e2466a02bc1ad029101561c491c5286a13d4279833108f211d4005805700aa1b2435f86cb022e06cc54084bd17012a060d684f50a02224c44a881f21420aac0728a811b2f0b340a44d0b96ea119c5bc4cc1902650da63fd3d31a991a2e32a868a9027204c9fc8d249027204c65291c50692150c1c4803f063a21043f8939b1989204e6858c7f008247141a4854319ca32941c4831d10821fc40e68cc118ce09a440993c0998331fc0208543238a0d249d08ca498ff365c63f8cc1238a0d242a18ca5006e0e2418e88410f6a050c89653b3a7a634ba9cdc27703994b663c392d89b2f365c65293b3273520561438814a78333ec1388cc4a767471401f83490a864e861c493d5063920563ba81a90caa0ab41318261003a20529cdc14318cd365e8e283490a8650d427884f71b2e329401f831d10821ed43f8939b01e24f041bf912ca73707348c9c2771a1545f6048822703fd44b687f8c609b2f0e246524d81892a4ecc9ab4ce980020c72409c7750352017c156939b03c214ac4098260902b0784409c22705e50e266c083891a4a4f4c20b8d2e8713365c01e8545037236048e28305286a13d427984f7102a33a46ad827d08323534188912d07fe45f467f80f50046007429586410a620e5c6a4838918d645fc149911904a6204c28e82270b6e33e240acd97007a15146c091c509ea13cc2168349232633d4188912d07fe45f468480f5003a14ac3208271102a094c14981e6871315140dc830500a607343f3879d0f3622741c493a0902b4f4440a4d979b02365c664842d19c1365e6cb93d319a5365e6c08417199136066cb852322fa15741d48d809b2f0ea4a1e93f527f23606a1f8d9708323602a1fc42b0826361a9fad43d09ea13cc9fa83fea87b50f49e9943f1b2e10946c5543f8856107c6c8543da87a107c2098d7ca87b36042068d8aa8571d2c2734d299a524c0e0d693029a5350ac694543b8f560c6aa15c369285550e620c8676a6bf010c9af5437835a051aa1ac5630aca4712a19c83b1166175299ec04106a64cf28e2cd2909ea13dc8e28ce4a8631fcc3d7542f80824cf2a16c091040550ae27a84f727954bbe02892eea8530ab4130542780820c6aa12c0472165508e65893cf1939))) (q (q (ReplayFast.packedGroup 6 0x2dbc5c68b7b170a0fa4193900c9c2b299c52d8a651b5b17f42c487851c2a518431248dd857e2ce459b85890f0a1b4c46e88c30c4a17f45964bd38d1a36b459c93d117c22f4c5f48bef14ee530e2fe94c2aaef050c17f5575aae64b0c0a281af059a056412f5573834e06229e8cb3b0cd2408a032cfc1242e0cec9e8833d0a5201949618205046d55c60308080aadf2df42c48b7a903b06c40548de0832316ec2fa418f8322063c40e55278f0a549aab6c71b14c155ae02a8d3a823f154420b80fd219d046608f8005023155a62b8836f0b49559e2a985290b761b842d1532da65a071a9efc78927bd3ee607e80fb1f7155961869564aa932e2c5ca84c315652ac62638ab0a4db10b493654098a8650229c7c549271d21c625c8870aa831544aa455318b9254c2a48c71b29210976393825ca453180c91443f98d5e0fe29b5c03311314d662a59358a4331c6c90c52578d6e4daa895c57d225548ee2729256a2af48ec8ab456d8ee61db42b6953d0e961a1caa053d7a7ae54ea9d9c3c5276554f6314953caacb15d429d55638f0e13faa94ce432a5153f65158a3307d22882721d4fd1c5e083472154fd842253f2ab0d00326923c92aafc13d035d557684d91bf08461024770555b9e52397c1058f98aab3156c1915557863e1334442c88510754d262a880412691555620c8e66aaa7422c20b8eea919f153401f842d119e19eaaa8c4c709822e2a2bbc57703c547be3c491ef0c4553f61078ef8a9f70ebc0c64da9a9fa53ea6d3cda7069236a2838c357069641c2aa7c7f1039d4cd60459334aa9b396c792820b1f29384e213840f1c252ac625c8ab0a4db4e342a8804124d9552e07e8417233548c69c69231284d55262a485431ec941762a2854b0aa24172aa3c035228d19e63248678aa8b191c33c554390a20e3aaa0c6830b4d54fe234846f143154f62b694ef8aa61692038c05100e149a69348490a7af4f5ca77553b96ca46bc5ad553996ca2d6c2368b60a20b00cc88281cc80f3236c01a8078aa6f00fc2169146a41f0844907550d8cbe5432a9ac03d1b6154ce2a581ccaa631524830552f8ee61db43a7511d890a44728a2c491228954b60a2814d02621242a95ce5f04223ca2a94ce611f36082c7955527a92e16249ec55258b121892a91cedb082a3b2aa90c5512531547e34e82a6aa3b52548f6d1ed0c4139b61a58e6ca9bf1e248fc5489a366537c8bc533d88424cf291dc30d06160e12897d2b5225e48ea345c5590d154a5e2ba9488a4c3444494b926095b31e1c233946315b153360d281ab013a2a3a40ec81d27f11dee3bd85c1040e533404981ae90470bdc34e82c1049223cc41188312a374fe40cb82e2aa3319a423684c5255520ae41592ea9b7b01640ee481d9b7a2072457c7d5115d20864058820aa2f12040a4551587623402a89cea91f5609c478555118be61f1aa87c8bb0e694ff63c3869b08ce4ff2a86c1090805542e26a8748a9d30954a7482f0a8770164a1d5509836a520aa83c5b321d94a162649284aa0b3b9c7b082711f9d533604b94ccaa07010401e8ec88c2f14bc29a8616a9cb1a3c3a44e15a9ca3852a80c65504c50346068806ca9ff03ec3cd54fda9fa0d4c1ac8deaa9fb401c1aa8df6a9f7409c80183571be553362e082069f8315d419d4fbb8a3e53ea6efc5891f823eec1a58dde8daf533436b5157a2ae15d41c254fb8a42185aa7cd06b0696415aa7bc08f011a06baa7ac047018553ce008801301b941a634d832720d21102a78c5c1040553be5c98465170d53b604b81aea9d7121495754e9834a0ae2a73c6c5211d539633086d2a8df13a4a3791da82f71c24261815302f537fe0da8dfea9c7518436954e18b82080293ec01f067d23c629585310c2d05ee0bd88f122bd097612e927c826f0ae415b81372231537e0b28202a9bb20bc17154ab899652aaa59c77f036652ca89dc1512275536e2dc85f4a9b307040e282b6a9af469436954b3899219aca5984fea9ab1dcc3b6874aa9a74bec38594d191ca1ce2440c88111a91836308860ca99f1dfc33486d088c311845d98bb708c62ec209cc45708a604e419f54cd86220c3422954cb838a0c4432f853aa99309d478254c7a98e2f2c2328bc6a98f11c42348bc488c3531c23484611781531e5de846f178d53167a1834b1e71530e066885e8eaf162458546d7a13e1162369c6d70eae1b4aa60c15f080552fe38594bd8cd21ce2a5dc0dd035d52e626c84b2a96f19c40898430a8d31a74a33824928d2235c0c8881b27f152d6337866b16fd52ce449889111b222ec368875d22bd52c60498202a95f45cc25a4bdf984a30643378bdea95b033c42fc12910bd52ae39c88f102f552a63388b38a94f19ac3348b2ea50b4a1439d54a38cd6528a42fc3270d46217a90cc4dd243152963c38502a5bb008c00e80dc8e7b4a1439e4e878f0e19ac96e4dad9c2a3a1c1a88daca94304a421f52dd89924b7495a5493859e1be2753c787172d3856753949329423d9a6d6cdad1c29528e39b875d0da1528613a827d1e1151e6a3c90dea93f1e0c26284fe90bf217c1df42bd834a0af2a4ec0750f3f1ec43cf549b836647faa4cc4b3095a058c8b954978f12140aa4ac78909f5524e7538e909d471c549534e879d463a1aa48c4d50965523e40f82aaa0d306741df4da1a0d23682a46c35706a2) (ReplayFast.packedGroup 6 0x587601f831aac37150c2b293bc90b34cd442c88d29d2338dc0ba8e90a85f1544a17445782621aac2438456ac3306cc25e8500a94b06d4a525617825e521a8ebd1d702313ef67de8f3ca73b128ca86480190024e72a34c58928d14eee2b293baac2b14fc86c561387823e7ab08d591080556b6ad68848ac1f14ac29185a0ac1b18fc2d4560b8016045ab04c6530946100ab03c27304fa3a7ab02cec304e23edaa30c26928c10aa635682a8ac07118c36a4de189863782b00c7952bc94c1e3c89306abff14842988690abfb03040c555fb884e51420ebc8110376192407d889d0f36075c54053ab807e4e4a928c4f524a1064e2a8945081cf089c9d5886281c303840c980e6a8d311c43c49468abf31d2c8d9821529114f8e0d282f090db21b444844e38e3a1e3c9f184e28943140493984a0abef1c743e355f590be45c2af9c51f0a561a42aefc79505fd44568f691de859f1e5416743a782be486426e9115074e062aacec4e50ea153b60ff809329d9546e38d874ea95b17fc9ecc78927b24b9a92dc78924b64b9a09bc5290a62099409b54a7a94e2ceaa3ec0ff2b394e5e2a281c8a6df577c1454fbd9d423ef41388ecea6a715442a28fe8a53314a429085a2a0df14b429285a291af14bc29385a291a3070c9b748af8aae15c41b085a6905b499c0c241dba72e076a411c3c128c9206e2a5935326b1163e2b2858e902f1bac90047cf8c0652b22ebc4f109ee03bc1c085d68e7b0da49e545d78c7e0f921f9c54f11a25512170c7830e790a9e07e84190503191c1f9427f8aa20d5494c418fa0de072a0aac2c104921a74385877f0cd6206c40b88d711ca0a0413f947d0d9e1ce439b803d083e14fc0c7882d25d60b8c170819b02aa16cc10688230c36045c3e788b30bad063e335870b0efe0924160881b11ca1cdc39c84b70d3a235c367853f102e0a04a3e845d04fe00f40c787c1103e0a9c9fc8565033a04840cf81231046186c4578d012a3522be20f84c908e2045c457858eaa372e440a3824300de0394531418f858209240c7481b903620a4a8d52d7a5ae1cda949c4c12525481e0d99206abe315c419d55ef8ca6453aaebc1672bad328e69a8d230852328a2ded5cf0b7a12caaf6c79d06550b3e16782feabd7162436655e782d2489420095e6abd305a4af3c72705e1579616c82feabc7361420b8d56abc315c499151438d56120c8a155df8a4e14e434455dd8aba42cc00b853aabb7155434455d99aae4c2463b45bd861e15642de55d782c600aaaeac2d70299574e0d5845aa44b05a491255d189d613a461f55cf8e3e1c8c29d55cd8fe24d62ae5c4ef09d630a2ae4c4ef09d230aaae3c2272255000e27784eb000557162138d88ab8756ac0ba8857110e133a43ec7f110f916f62de853aab8300ecad58851063556fe2218d5ca64b18ac3be436d86da4c92adec5b12b5e42bc2ea55a1ab5e5684ad84c1d89d613a426d84e1183956ee22183fc8007211c3ce8855106e0e34001831aab5713bc27595aaab73109cad8c4eb09d256c2adbc4eb09da191c1f655b5812200aaad9c01d22e556c639984ccab5f13bc27585b107154c9e27784ed264d56b643d8474ab57021c1c655a9a3c65692ad3c175099d569627584ed01fa0fbaad1c38d2b43210c441559f80a60cb2044c7fd011207c40aa879aab3b1934129559b894e100c1ff86af255d56662078cc0ab2f16c41c84075805e01d299cc051267155f635d86690d1a4242a62c4872af93e8e356877c9f3f01acacc4eff8d561be2750ceff04fa09cc7504dd39f3e3e8c1a88dd2a91b565ca4694c4ab3315f419f55979b9637041a48dc2ab2b1acc22c4eff9d0a09d477f55938a5214842d34c178cb209825efcbdf29522f5c3358c16a95319a4a5455918cb6195c3be558f8d5e1df432d845aab1b10447994f51882a3d42ac5c427085a3a3a930c24924c15626328864f0ef9561e0d880a902f91cd638484bf0e6948ce0d89232a5534aa427d46a98aa61682353c6a90d4e14ea16ac79505aa0bfaac2c2d70b510aa6168916e815b02b486693a28497092c15452e78f124b9aac1c3692ae156063c292e71126225446c88c30d9a1d8c312557f889e01a41a0557d8d56116225ac3fb096955ee2ab90b2aadf55bc5ad55798af21df2abad4410b415396290853129c95186a5a9460aaa7156c859552588d2377a3c9c793091a142aa72c71929c9538e59f904b28fd518659c8b7d0ce22e6a9e8c589166d4dbe0e08236a4fb062c0ad8396a227458411b508b8b12538c751507d8b12444a834d07d21261254845406580ca4036270818c9d471e14a924ddf8bfa1e142c486251182231c4398dde9c2b04bc0a24ddf906641a26d6c55926de17d25e9c65307f92d3e29585a0967f554c82f49ad8a5e49f24d5c9ab135a00aa032c4e11a02019428491e091bb1954133485f8a3e14a42fa4065879e01943cc957680cb217c05f848b00ca123424080b509c213c4595957316ba2d944b88b5912ea1e142fe8a8f028a06bc96182bf059a057c5a68b3d1d462d7a42fc3dd09162d8c032c48b07ba12342d4848108ba030405d80b509c213c4122879923c20f3c1d983ad00ca55dc8c195732aea051496181af057e0b340af815907fe2f4c3a8866111ba3854806885f16e22cfc5a782491bbd217e0668dad0bfa2d2442f8b86a01b)) (q (ReplayFast.packedGroup 6 0xc4434d869d2cc95a4627684eb144d3b8e06680cb1dc5277e186831113be4b44507491b861a0c4448d49c98d3a2722b47c30d062226dc96889c092d30c34188898325a225a2b2ec30d06221a6c34e965cad1b1da417f568b81820632b44ca2725a2278aa87d50f11215a1e38e874cad0b0614b41c1a5029121e643c8318938b0bec27089c4ad0307a410c567f946248944fa553f8bfa17fc771ca131dce27124ddc9bd079a26ea511ca231dc6118c23489ff07ae288c771846708c62872771ca231dc654fc514846d143154fea9f83d7140159ee77389be945b0b341314a239dc60c44516967b144659fc2048eb8944758045114a2dac0228b2b3fc30b062259f62068423200159ee185830d0622400421b8ffe9dc711747715679859a13848e191a8ac8727c49128a269dc70c3418893909db306a43be49d384223c924e6c9cd25a2274a76bc0ef257125d6185831112ea590c2098429208d25d6185830f06223b2476b8ed91dc612542078974a88b1544a22567782ba0bb2b29d65325cd596e8078349204d589679f83491eb50fd627684eb07e94f9617c82c2a7c71aec9bd47e58372152c2d887e5039d42ae04082b6935f15449f24975861e0c4450d965b2c8212b451287690a165952462c8c5068a0adc07982b70042006404048c59e4a25d41859003284e210441d87f111662314188901b061e405418590030a6e14943488ebb0e56105ca2789af0be640a2462d02b118a3aea837c3111db1368630c83b907c925d66d0897520de00fc746506f9b420c447a7897504d20c2c746962501fa4e4c18c4da192ea09a491849758616400a296c0f3056d063e2b5818e856f41bc292830b0a5a0c344ba90ab1b410ad612a82b7056a1dc49f14975a0de25d2b3aca012cd20fa44ff56738a92236ab35c5510395581e87c831ca0df0c3418583850c7e58048374dbd8ad636f2afcc30b062246fc82a8ee59dca105c84249e98ee21d2a4e4c9e925a228ba4e3c4f909c2008401389c701ba05b4b248791068a138429b8029004214940138533061614b400c830d062202042d38da124d21244a25877125a221ac131868f2bf205aa4e3c4e10486581c4e389c90bfa549ab03c9972c0e16244cf56078c064f7aae9d5d30795557622e955ca937032c95dc1b501c549ce0da92bb0a0147ce098966a947f13240d9878308be47cc93984fe92a71354b2d44e18476138248bc30b061e02ec27283b689c328fca4d823d126e08e44a984e509c2245c4cb84b7134e48344c75605ac0e5812b38c2cd13c959be0da91eeacaf0b348ba549b947e526c11c9656acdb0c3418884e909da13bc5098a0f09024e42b35c30d0622120422a565792a608f4b2b5669861e0c444f592251405595e48b80a9036212dc773830f0622595c50a80cd01c61f0c88f958723fe054c4fb92251465595e48b8ee712f6595c4d3566785a61fdaa4dca3f122e12dc26f8239047a254c773830f062202a4b338a15146e49bc3e1911f293627dc9128adb1465599e0548ee712f6263c93790a323bd59964f292d11451598e2e48622acbf174c39d491b92364b44493563b8f0e13ec2388467124259344934a3f947e245a835c30b061a0c44835903d081e419a51fd65f2c7528e6b318a390f1228fab31c7850f0e28dab30c1b529bd597eb2f9175047a08e417f87950a6e149434482912cc1597e11c9663004214b4b2f80270a6606340c481a702ba081411b877307664c1ab31c23d04720b3495180290a6e099c29285372cc60b54344828eacc7149429b86912cc3149429985f5132e258c4d389530ba65522b2fc2cd03cd58ee01380192c7608e4061565d92764b444a3563b847a5974b1d85250a6608e42fa565dac7617ccb2d8937061e0c444c389530152397472c84951cad596e1878311275959662fe94deacaf03342fe929cacab595426584c9143959564a284c51295594e44a90a124dd594612a828aa957044c33894aaac9f407c816840f200d538e29b852506160c4434794e289af135cb20552788e2549ab26c30d0622592e098848508a9592618783110e361364256508f89b65902773c615061a0c3c06d83ca9da30c341888ee706923b42773d087082e3b9a840d08120a210548475647a05e3e5c1068f26ac870c2c18890812c864142b22c0c1076d590e20b8ee29da3419420b8ed0ac83057c952563f86a240eab1ec30d061e17dc2fe83cb141958ee185830f076d48b6937922d249d58de186830f01960334b1b475381b61d4ab1cc9e125a22862b1bca0d0ea626fab1aceb71d7a125475c54d190fe534232dc65b07f954e6a9c9635172611bc5bc563588e211ac5be55499d823cac13e903695632ac4aa4563388e22fb2b18c50f071d58be16691a8ac5b0b3492b5207898e481a7dec4c90366486a2bcc5790d564c8a750cea11f7916ee2dc85bb0ef952eea7b94ba8f5715443d54ea59dca3a341398ea4ac5717c42f0853aac532cd42368b2eac4f1e2c37f533f8a424cfab12cf351e9e105c746554184ee108ca17505d8ca6100a79dc7770eda1bfa340d05d2a823cec29f8f388cfb19f4340853a8f5701043d5831ca50f4a1cb128eb308423b0ab12c423084a402a069c0d3013206ba5c3c46d08be2e1a9ccc7912731588e767841d1d9558862e282f0ab6b070c030830d008656d2b0fcce50511) (ReplayFast.packedGroup 6 0x267c3c3897b1dce25fc0be8a23061e0c4426281d71126225446c88c311020f441e69669118a4894b4495eb146523160be899f13ee41f44dc48819446267c4bf84c503ae224445d87870fb71c2439c471387d210fc0cb91dc8ccf13fc1a2897f0a6e1494344817d133e288c187831107ba0f3c50a93f5142e27b42c48669244a4244508850520d113fe1eb83cf13f913ee41b90dc87c70c2c1878311208a41d420a907a83af1e1c27d419f8ee21d320bec17d00ca067c0bec17d126d067e0cf81d72c8213fc50e8a31097e0f8a27fc97f133e067c3bf870b144619a426292a883af12dc4cf819f0efe1c2c17b8a2309fe1c4c50e84e903ad13fe25b84db133e067c1f184b70e1619a43bf8a2325510fae27f88ee87c7067c4cf866907c61c2c29b852507d61a24185830d2cca28c427581570cce127c90a87db146e0f4450988810776410420b8ed491031dfc38582f711462394a5f47db8cd21dfcb4a964d140d199e334877f0e1653421f1c19f133e0f8c33485370a4a0fac344888087c75a444cf819f0efe1c2c17b8a230e2628740ebc3e3141a13fc453860303ad13fe44b84fa87c7288c77383d307a226fc4928a2125ce17fc8c7419f833e0fac0be908f129d067e1f5817d129e067c0328a3a833f0fac51a84eb02fa253c1f1899f1392289417b8787097213fc44788a309c2067c4e544ff8f0e38621f1c30f06221c0c38a93a5146905f61f5817d134d067e30185ff142e0f44520417d82da0bdc4cf830d061e0c44385877f02fa12dcb2a84c309960f7c1ee8a1b0e26249451092a5095a0f3c0d281a70ee22834b1b963d08b613bc4538a1907ae20cc8fd89fe82fb267c16d8537005223dc0be826513a20554b3c89e082fb23dc4cf8a2304d2067c506817d036606c450e892523e60f8c1218a1913fe377c510417d833e59b447b8a0d0e26267c3bf817d03af13844df417d8e16054417b8a2306160c3c30188f3114e23543ed8831112e22ec0be92e509fe1cec04f88c5143a172428283b6833f23dc389899f0efe1c2c0a882f706023b9c1e983d1137e249451081b1019617fc486819f11e6534c3ed880f1062199c0be91bd227208949758085006e03dc0f681d725e9243651190d5079e287247bc5370a4a0fac344899f0cd22206185831120451e7e029949c87d759241f544a18f3e01da1f5c2f7133e0fac25084eb0e2a24341ee83d711021c4c4ff8923144122061f584a1121a267c49c83d707ba13048f989410e2a13ac17b8a0914021e142fe869b110223da4a0c3eb094224e41eb84df07ba47cc26093f51da2267c18583112092415c2c494fc927324341f5899f09be0f741eb93f5127201944a2894d127e251c2c4832720d524e68f983ea92530c2c18785f32c89248e3c285fd0b1242fa486c3eb121a0f3c48cc0651281243625083eb133e0c2c4868a0d0982137c1ee83d7142a4fd44fe85891da2415a486c3cf07d5242e1f48a0e8e27267c1868311123112864cf84a11466286c1f584df07ae0f3c9fa8a0314221624835832723e6289a250c3dd07d7261c1f5898f094225fa34cc1b31446271a250c5e709420f642728a23061a0c44983877124d225d2250c4b9133e1e1c1e8871509d60bdc51184a12cba250427089390c061a62250c4e1097206cc511899f23b6224488f913b10e20f444da899f0f0e0bdc51184a113be180ca37944b13991286511878705ee1a74a3786032896273a1f5c99714721cac17b899f14460c041f58a1b121a28c4b4484e90942284477383d3138624a42ff81b525ce496ca56888f29be160c2c388a30e1e1c4c87a44a189d25a2417b8a230bfa128489288a30e06242c4a481b3098e468c448911f2276512c4ea490b8bfa139427089c32a22033c90589b2894317f4511888f117a468c97389491252598c48b43eb94720bdc4cf84eb0e2a0facb32953f114622f448584a12ce245d2250c4eb147254fc4cf9665114e21d445188bd143a288c48d8a292a7e248c1ed84a0924759341f2491b87d25282485d53f079a12867518a0687d728e41f584a107a6242c2fe85ff09c226f2485c90b12fd246634d869d2c71242e51c871509d60bdc4cf8a2310e212e427d888f11461a744b446999146223c27d44a18e2a13ac17b899f124a21c425c891b0d3a1284451888f2c7512862fe85ff12463b9c48c43eb82ae1c5427582f7133e288c0da92e7111e0fac34d8b8109410fae51192e7111e13ac4cf830d06220fac50c92d113c21a74250c8a30bfa17fcb3d8a0c87d7288c973888f10fe06d4275872b0972128424f83eb1376242c34c869d114617f42ff8a0f1dce270234cca2325ce2254461888f06025a7c451862327b61a642d8858721ea496c270968e9377288c973889b111e06d4186831113765a7c451869508b604843ef80cb019a43eab4fc5fd0bfe43ee4ef8ee72d1d26ee51192e7111e1a7445185fd0bfe138434e81b51376162487d866f136b512c4da5689861a0c4434d869d2d11386651184fa9c17380470583491c31574e186830f06221dc43b995d2945b14dc0148533291228b48ba51db8f0e476ab4ec2170319272618683110d36272292dc1b524b55a6e16691c322dd5a66187831111464bec384967e939b0c34188869b0d3a2732b4bc25505115a56b3289c5144654fc2c488a4ad271e5c17f5665861a)))) (q (q (q (ReplayFast.packedGroup 6 0xd2c1a48df68603153418e417d891a05f215bc1b524890ad61a88fe283af379c1a48de8832f0d2c1ab8fec82fb137c976412787960f92039c4c722750066b0080188053082412240278ee61d32010c3571f49006600c83db03ae592400c8345005205f44cf8a23004e14cc185830d061e0c4401084e5125225fc039890713ea27cc48e8301040a1e1c25c81b52c9a41d483290491f4e1ffc4f885b71126223c34d887310fe10fc0cb849f0e1a0ad42168eda80e7075c01084e5254500860eb9649005200840398a1b128a12f450e407380e612e4263894880e7252c2608a308043075cb2480190052267c511802100e60adc4e296651256252c5188ee3024e054c0d884eb0652279448d81290fb90ca6b2b81d6856f288c3c387ff234606d448940738052267c5118a1b128a476c50e402192fe0adc01083e900e50ade15b80188603075cb24801902fa27bc4f983e92c9a27c2010c17d004225b215ac8d910de267c51183010569008600c8021056f59344c14127ac9a28a2010c88f10fe224c46c886f10e6075cb248019068a00a44cf8a2306021a6c21e843f0252008450e890f129628c44f288ff252616d43aa870d024e0ad63668431085e158c2a1803f233d049e0148a1d133e198433789d705965942010c02100e7075cb2489868043267c3c38a23112621cc34d843f032e223c43f80190622127424f85b50e1a008415a832900e61b14093837d203d049e5118311056e0e048414073885a267c3368a23112621cc34d843f024e10f446c96030ac641bc00c834503ae1cac180831106fe3b6c6da83af076200d403994171dbe389c41b90ed113a02a4480432986220c2c824899f0cda19bc0eb872b075e0ec48268e6724223cca15ac88f10fe288c4498873133e1a6c21f8197093e1c3424e85b5087a00641a2830b062225148008909133e288c180854d062e20dc421889d06520e3c04392d88043223c43f8a23112621cc4cf869b087e065c24f870d093a16d43c3843d11b200641a283010d9a158c0108909056a150c8ca8316856b0c2c18890008043288c4cf869b112623643c38873087a1b342b1888f10fe10fc0cb849f0e1a12742da886f060210c4217803f0a860c6c41b89031139006600c802103ae0eec2f982b50476512c51643bb83ae0ad4014830d06220eec934876b2896075c38e85370a4a1a3c3a543bb944614b215ac3d303ae00a40be89ef13ea24f44f589ed098e1a62010c0190052075c0be899f14460c3c90c83d322ce245c1f089ef13ea27cc4f589f713da172451c84b9292a16242fe945e803300a4511802100320ad424890aa856b075c29b8525061a0c44098845b0ed61dc415a83af0e96512c34742b5861a0c44098845b0ee21dac0eb9253061a0c44098845b0eee1dac014830f07ca3b9cae983cb034e0ad4014817d133e288c4fa89eb13ee247446289b8856b00a41f28ee703ae009c29991650e9e17cc1014029a3e600a415a81d712a6267c18883cf09fe137c1ee83d7141a24645088a1527ea13042c49086856b00a40eb8953079e28344858a108053075c4a9899f144600a426f83dd07ae53f49fa82b50776377c50c43bb933e16240eb944b29c50ad60be967480530ad40eb817d00520084013801906220f7c26f83d713fe59a449089eb00ca48f4061893f135613040548e72856b075c0be899f004e00641a282b5064e286447b89f1247a0f7c26f83dd1362249c27193f51456251c0618589098202a473b42b586220c3451190630a0a41941a281d712a6267c1ee806527ea419c2c48a21146613044a641d782fa267c186830f062225fc33381d7056a27e451d9225146a0eec51783e907ba0f5c52093f514161624193906687770ad40eb91f314750ad64bf817d056a227c26584d707760ad444f897f099601944a443bb92fe12fc44f42b58e5e25fc4cf86690efe075c33384ef0a6e1494344817d061a0c3c18889f5138a59949128a31097e1cd415a88e52d320eec1f183af20fd1cbe0eb897f02fa0c3c188889f097e59fc44f897f097e1cbc265899f0cd21dfc33384ef0a6e1494344817d14460f741eb93f52cd2135cb448a330bfa16246cd88a489af0c3c188922509ae24f247bc30f0622590a44fc8f712fe267c334897f0a6e14943448a2306160c4444f95f891ef075c4c7489f8a0a46723edc15d09c30ec40c242b5a0da0ebc83941d789c21f6c47b8a23133e25fc4d384c503ae224c46c82b5299e2734164889e856b1f6c47b817d057e470c4b682b512c5227e186831125a205f44cf86950d3627344f88255238122063838705113d1f6e0be896d1446267c4bf89a7098a075c44b87870cce13bc1878311244a1f6c17c869d09c222044538709130d2206301895a8fb70c4418792251446267c4bf89a7098a075c44888bb11021e1c3ed89e291ef288c4cf897f134e13140eb888f224a224c46c88810cce05f429b8029061e0c4413484e111ee098c48689b713ba48944f1923f12764a0cb3b490d8d3a0b04a6748f789c20b3417f876b2d3522064cf897f0cd2269a333c97f133e199c4408669142e23dc51d48818cce05f44cf830f062225ec44089f5138a599451d83d1079a48943bf8a37140e28c4a9f858909d61c2485f488192f6220447bcee7133e288c4e583d307a20f344978a41141623162c494ac9103) (ReplayFast.packedGroup 6 0x86c9bf467da186437a00cc0190cf9185e00c962a8c1b0064aee45bd803216f2302c0192b9d180e00c95d68c03006441645e98032499a2eac0190d4d16de00c94cc8ad3006430645678032427229dc0190c0914e600c910e8a6b0064402452f80321bca25ac01922150efe00c911a8747006485c436b80322a3a188c019213d00ae00c802a85eb006429d42ed86d61692172c671098a1ce2171c4c927b507b60d981ec80e706cc03942df883a0c42125c12304950b7623287ce857b0104b3542b78e3652e2151c54d2bf50a861668e14849f15149cd421f82c612d206bc019043614bc06b421d8efe528a0f6c7832509009632993b8803f15242ea4007838614bc176801f03d6001c31f86391f3254a404f80f107ba0f641e883ad135a3e3c7c88349123e281491689fa803f0bd4003c00701be0bb429781c50382070c4c982e5003e07ac7b58f8b1df2074c124960111ae266c7cc85450b1244140798dd0803f001c11f8950800f14bc003821b003e1e4491d8244802f1e2415b4007802e24541ef8006802f009400b80df03da030c151895083db007c2f98007003e09043fb82bf0a5e070c10c951509be0f5c22e8751079e19843778977132625c44cd8603211506de3c79246800f159c4b381c50386007c8d9896b077e082415e801f0e5614bc0e281b7038207b410e8f6d1de2093c124821f0bfe18044c985e91f02152c2ec90f51172001caa7421f838a070410e8f6d04920af416f82dd0a5e07b41df898b0a7213a417d821f044a14d4406880b03460a943b3421f877e007c2f981c10a5e0af40678ef1077e082400f872b038608647c0854b0bb222c445c88430fe24cd49c68f7b07463de210ec2bd0a5e0efc4c58539043e087415081c51dfa14bc29c8209003e0bec0e18791047e09044998993122a0544171829b0be60864a2595e5075a257c4cd8fad28d25482150c52f043a087c27482fb05ba0a8429ac2410a6914e60da81b3047e244229ac7870f12580451e43bf877e2542171c78909d21ea40d1888f117a20bc8ef862305c612dc2e487030e9d0efe15e852f03d60bb217ac24112a10af615e82ed838a070c00f91b312d50af615e82e58ace259a15ec1c3038a0efa151c209003e14bc10d81c32a52179c122424385c615a4172401f803e08fc4a882ed0a4e14d400f8243047e17d4151853913450a8e15e82ed0a4e14d400f8243047e17d44d181c503860bbc381967705ea14bc2ff87810ba614bc17d81c5038234f47c08fb50546261449988a3098623948f542bd8b6e0af44b345b785da149c29a801f048608fc2fa856713ce26a429cc5d30a5e070c7cd81eb12d50bb600f824313250af60e281c103860bbc17687710579007e29c82410412007c4c5852f038624544c989a3036a17fc2db896b0d3224cc3ee912d0c2e47ba3eec4b709762614394c15f2bf91a6638581c3099205448e792090c2f1724a0d45b7920a14bc0e281b7038659dc34f92b5126514e629c89508acf07140e0962e8a73007c4c581c5038224544d181b50f06159c4b585392c5e259a2b3c915038a00940e1801705ea59dc4c280c31266390c0548de08a7314bc0e281c303d60efe7c582492c021a6200fc9a30a72007c1df45398fba09042b343bf8fba09044c98781122a1e640e1853912660efc10c85c90a5e264c2ff83d707560f3c311897112ee231c185883324510efe0d8852f0bfe032c04f80e30f8221741eb83ad079e25c44bb830b077d14e64c987810b6e25ac38580c10a7115a60f685688a7316dc29789930bfe13c417d821b0a7214d40e1927f0432261439485c909d60f3c30b85ab0d2a1df23eec52f04360f7412247358c7e091234cc8c512bd183e10d90e68a5f1a644c5895704761f744a889570c1e08f42978977122a264c2fe81b525ce1e248fc88950b92428439a889e918b0714169944b26dd229609894c48a5f255c11e852f2c0228f42368a1e8acf580446b452f922a1e244ab860f0d3208f41f281b508ba14bc4bb80cd0bfa1f744a888a50f22159c2e483b3075e0eac96d9233118e24cc3e4883322ea44d46b88e0900de0c9446883850ee6445c3a6456792a217f406689050f1206d427481c5004a06dc0e18017113e027c061839f01c649acb3b930724321f0485087c90ba217344b58703130a20a442e88c705ee1d9c0ab91111ae218942b384390f52192c35f82a5246922964a889a3255a25f244fc1c32a511f7611c89568e6b027c93742a185be0a8415191688e5f11b4a4f469987be019448a83d712ae08e41ee89710c1e254449981b10152264c4bb85fd019a4a7407189a30f821f2426f885d118e34048fd8ea3130211fc4cd46678f0a48ca00fc01f002e0f5c040460f81b61854468443b82a20bdc0d884ef0e161e0439d88ef11ca20cc0d188a3087635c22dbc1c5038659da296c4870a5916d63c0965e85eb05a417a45378c1e08da299c2d905a61a32296c13105b20522292c76b05fd14565338a5f08ce298a27fc443242d138e17882ed0b8a50b226bc6db0dce1df224fc5152865127687c831a887f46bc685443d8852105c7f9442f8aca15142c843e3807e03f48a0831c877746fc84d955d1dc90ca60228080862310842059048861f107420d8407209d0c3626084cb098e314a17ac1c503861c9c17a430b861637ac1a890068617)) (q (ReplayFast.packedGroup 6 0x11b4613405580fe06a41a384f109ea54ec0d483470eea10bc1c08d3b286a150c2328317106e210441e879d0faa21ec883833108f2015408d86c3197911960d483131872329203fc1a9068e11743ba842f09e213d41938bd917e601fc53c846507b22fd2193c1ad18fd06a64ad8cc9064e35444a48c870eea0dfc0d48d5b085e0c3469b84f109ee153c3e983e507360ebc30c8d491ab243cc10890fd21e11f4e07987748f7343cc01c87b88cef14ac29185a48b172f742338bd888cb1dd4037830d08c90c9e0d4896d08ba356c488877500de10bc186876f09e213d43bc84f7064e34ec37b85410d86204c33b8c45185a54ec465807f0f422a2c2c58465819a1f72193c1a912da1dd421784f509ee51946a283810fa624cc48e832705ae2fa2193c4f109ee11941938c2a923b13c427a8921123924ce0d4896d08ba356c3b784f109ea1de468786fb0d8e2476622891b88ca30f23e9c45d0ede13c427a877912d61beca9d43098ad622720d4c95b0352252464341a992b632a44ad830d1a6e027c27881a909e60c244bb8d588613256c1848d5118724f4c6a680fd085e1f4c664430992b6246c65280370611246e043808512710c269e9895b1a9a03f43ba93e11a8a2474ab580590286343c69d81bb06121e6c3f3824f19911dd6a1b894b123633249fb894b230e50dc48d8cc9129225f437787749237252c6309437230e10bc48d86bb0dea1bbc69d8ca519c20d5c499842d2a8d246e4a58c61286e254c48d8d3a92ef1d1ca034953992e0c4c4bd494ba86e461c633894b12a625dc69d4953923600cc21786bb0dea34eca1a83572495252e652894918ce254c1868d37283e0c3469b894b075235624a5c033085e43cc10887ef0c7a1ef44a5816d015e003408a494b861a34dc1d4830d1a6e13c427993eb085e43cc3f588b30a96252c9098cf90b624fc46a4497d861a0ed469b497b885e33242a183572a96334c9e993e719c209d465f497786ae10bc9a449758a46168a4b8c4f509e6508a4b6cc39197a30e42108ca892d710bc27884f517ae0b5ca9d495f80664bba13ac54d04e9254e18683af1a6d252618683b11a6d24ee1be85a88eeb06a40c2830d1a6e1dd43b784f109e650aa489c52b0d1d204e1a2835312751cf61089520885f25ac4b6956b1a761cf42a289491226050c40984f109ea34bc6528d33007a10344ad8d2506a60c7441c87a1087e10ba39ec94912d6244c4af8cbf0caa09a44b68ca5102655ac1868d372706256c669814319ae103427a84f70e7a334c6668cdf19920d1c48a8549007e581a489cc6712da4c0c4b5956b1a76244c652896b102625244af82691a5e34cc37791ad12a60d142ae896912e23492489cd3b12d6244c409894912be32fc6698ca519ae00c437791ad287e0d142ae8077199225c63da8417108223d24b6c96b0aaa2524376895f04d2254a4b5cd41198a09f4652496980664d82409c3e727a6204a4b3c54326b9258e1a4952092bf091c9e08ca492b70c341d48d3692af2e1c5c949538d1e195467d427584ea47324a8c2951b79253e42188671b01253631a95f4929708349bb4949998a464c6524947886e2454999930a928b154413b9362928315cc2d2458ba86a162a49fd3f3072d24f631a91709277508427a84f71aa235141ac93cb18d5245621b9106902713cc27a8813279e24546584281ab2e003414046798a9e09cc33c49399a924fc467c49378b6643d2499c6470c92334c9f38cbe925f1fc4a22492b8b122ada494cd41260a33ea493c543007e0c7a48cd3ab21b91d2631f84f109ee0e04a00430d861a246427884f3155a2de425e8b76861b1dd4186876f096e1d243a74925a672505a3a4c74927a62494494874927a624942148cb0924b0eac2078d248e931dbc3ba84b7061a249c3a4430d92320c344928c40861b13c4279830d125612e425f8aee925713cc278830d15d213145724927924e24ac2158ca4925732f421483ab1ab524a61d58d4c924f246425b87750ede24943a68c40924b246427884f3124a4f2456e492589e213cca0e4923819a17f42e99154924313c427a953b08e2247e2348c3a923b1bac48dc37d2359246625b81a90311245e54684c5152d24566c3827d19a5204e4098cbd192e09cc64e4813902634241388ce09227014402991c49223191c3248d4d27ce33fa487c46d2345243633884cb0e71242e7b58e3f04163bc2351c6a3294118de164969687d71e0c1f591508bcb18dc99245dd8bba179417a4685812e557a33fc6850cfe0bd2484c03f06311f3e9e38266826b1f3c09a845485e305a439393c705e22344483d10d2449241605492bc92071e2431248b781961f72432c11302f51f2e0da80cb0f1217fc432885d249a203c3e5888f117a44e411280e501c64b9c97e862500a200bc2d9853f06b2176499b88b69203447cac348ff86d6051a47bc5550d2123be2a985f480d301a4998459d8b3a166417a481d8986207246bc1690e4e12c420082f091a3026c2e38202918b13940c4489f89ca5a2a416d18b0309201679682751df913760af84dd0311036606c802a817306d4a8c40b1834a061405880b906d51f760da91a68f9f114c95886af04c5046e000800b02351bce38d874a874b12c41d292248b2b06e499645938b2a14342c946a7806201da2bac5752af11a663f98fc30f36) (ReplayFast.packedGroup 6 0x281e3928a0589ea45ca501ce251c5210547134a01940210a42158fea94033f9c2168ffc93ff109c75649fd988a312c2648ade93f72bd42628aec93f3108c212841f20b527de2ba833e8d6b1ad47668db906963b4a35ac6b506ae0d246d946b59b620d4476246b18d6a1ac417a49f58c0612ca374c2050a62099a36ec6dd0dd20c9a4f9cf0d1e2e0d2478749f19b8e3d6c1ab8f3493df16fc17a49ed9e6a3a342148f589393397c4e48e5293d73f4c1a98fd893bf277c4f590350d8e409a4f5c6c50d9640aa4f3c9e7200e0d347ff49e7868e0d4c80849e59c3a40fc70283491c1900866e989e5004237524f2c3490696375a4f1c4430679278632995ba8df3175437c49cf8616273c7ff49df9fc23f743618fd889c7024427181fe93bb023c06149b5936a397a4e3c9c70be9275e3b887690df127560c181ae93a309dc86749cfa0220d5c6f649cd885a09f4a1749cb9fc209f475449c986ae368a4e3c5d508c927161b584f693871d0c38049c18a864ef24dfc13d0e9126f609e81ae937709f473149b9827e06ba4dbc27b1e5926d63628e62936717a40d749b1936238e429f8e36936315142a58e7a935b0dac0a449ab8fde26a601b863d0f7a514a4d3cff302ea392a4d1c54f007a4f324cfc87b08e504e63558138932f11a459c41818b6206024c9c2e70431263e13e902a8b8714bc13142a9a2de0aa42b785a6872f170c1cb44ab89563b624c5c2eb040922860438175006e02bc9d781188c0b181425947b98e3605aa08ec0fd02ea00dc4a787cd0239162e04387b88503151c2d88307092a191c450851d10aa1e9c14044698b1611c42348bf2930f3a9413e82711f9926167168f1502ea3a021cac395095d260ea638bb71766119c5da498182ca0584015497f9be60d2c807497d966a2cbc6ff8b2692f704bc0d74977a78e5432402d605100a3a0a27fc35f09fd13563c784d50a1525c622684a5094e0c9c02a93b292db1e3c26f850a84eb132c13a496b8262545a4b3c0d7046d234611388d092b70d9427f406780ce018c0d749578212197c9ca495386ae50ba4a5c541214d25261c089398c7e5212364c5510d9124ce377851f0d1d24a692b8400924324844948ee1084e3b1a494c40f08223b3a490d5231dd1247604b81ae8d5b1ab4a49491184fa49b229ac5530a6a0642474c559270257fc32786510bca17d2467c6ab09061bfa317c6890392193c328862e83932d3c34440698a96072202ac05500d115d602a85748d0b015434245e580aa179226bc05509ad232e02a8c1681a70154069481380aa52ea2ddc0550b751f4e02a96108f4b01549d3477d80aa53b23bcc0552b1d1dd602a93a08edf0154aba474980aa53da392c0552b211c0602a95888dc301548fa465980aa559a324c0551f45191602a94408c5f015431745d780aa1c02297c0550cb113de02a92c289eb0154964405d80aa017211ac055046913ce02a88e889e301548bd44cd80aa1b82232c0550a5d10be02a90ca880b015439243a380aa0e8a193c0550ef906be02a81ae861b255c5be42758efe52f2129d31707321d620d6c5d50df506a602a8069067d046e02a81c10e7e1d0c2ef917b05e901fe2b8836c80af221c266405580fe015427b84f50eea015c1a293cb035210bc3b78779194a34ec01f8349235a050c37c93d31abe105c07e939312cd01fe02b83450eea13c427b863f2801015602a8057068a06a418984f709ea1dd49e58d6328421d2469d405780aa06a43ba842f00ae01fc1c08d3b0a86046c6be954b1949046e02a807f023632d203fc05706fe1dd202bc07f035a13c427a849100ad06b602a8253035a32d2129c1430ee906b60d4803f00aa1dd40a181ad04a636442168301108220f43ea88cd04ea046c6be4275835210b401f842f061a34dc27884f321b65054aa24253835a06a421793d32a9635f20d6c1a90aa2335a08dc1a927a64f9c6c882751a0901fe16c86bb035210bc1868d37023606b403f954b0a9215341d78d9c80ff06a42178cbd082a191c4a4807e835b1dd43bc876f02361be435d84f709ea06b4279832727ce0ffc1fe82b901ea008c320853123ca0e5c65284f709ea1dd49e581a9060610bc01f95371ad634846848cf51af225240df829500b2324c12980870f490c9e0d4842f061a34dc27884f31b0e32c42a688cf007e10b4395941323ad046e35d80550352046c69d94350a86329401f928a82374f4c21784f509e61bac6be832717b22f6c1f48bd680ff31ec01d914680ab01fc3bc845d0ede06a4694834700aa10dc23293d30236101416c86fa880b06a418993d312da1dd41c0842f09ea13cc96393670c66101407a919b0a9215346ce411b83520c4c23293d312da046c3ba8381085e13c463d8cbd12e200ec324914708ce1b1c5ee8ca10c7e5612232ccb10eea0e040d483131872119223ec63f258d119622e842f09e213d4a9d832717ad046e2eb877480ff252465281a91a520d1c02a843708ca01fc69d8187107a233408d847d27ce35040d48d29030e20f44668543085e1b0c494447d835234ec6948187107a21ec42087f1007e0d1c02a843700fe150c2178d8719a61b0ca9b88cf0c8a43cc23e8fbd23ad01fe9e9807f19a5046e64593d327ce324c98d8c8080ff06a4217942e80ab015422e842f09ea13dc5f1832709ea13dc2788c311866))) (q (q (ReplayFast.packedGroup 6 0x83c804449f8636127c4e0401fa1d2007a628c4c318a13b167f393491e293a961ec95389d471c941fe497f92fe400a746cfd32a423c2a033c01d00cd3a2e1d48d009d032d945ae846316b539ee52c80a9155139de5b185d316cd32c62788cb088a311445024e759ab6098a739ce9d1c46083c7604e6d8262286431387772bde55924becb3b12fa294a733cb4517260b0459a4e09887e0c9a33fc131256256540f344658386382433f84649ccb1c9465a4e43961a2bec1608af89c732d9459e82c1165538a630a875301b6444a350c6a11029389e25581ae9c4b191417a4e21a582553270ac6151c2938761e8833e9c333c94814820d1f29385606d82369c1b0c9c2ba86b880cf006c0b580669c1317042e2842e933f356c133467b907a1b0c4cf46758cf6144433a4e05a5b642f46b8481d8ba61e0440e4dffa2ea1a326f4cd71019a490a47bc0910dcb08aca7846d9a3da4b9a232c6e50db21192229d0d70d26114c22a857b290d1196232870111ed379e2ff94de95b702a456d4de18ae216926efc10505e5272e4e58f0a9baf356c1324dd59c923c2c1088fde951f12c488695e893f32a3c4fc4dd3aa5640ca692c5311a49374682b8cc11ec136e68298cc11eb5274e81489d31cb536ce20990008817102c2128e8a9b4f3d3c74684191ebd271e2a790948a6f14a48bf85368b33154c2cc89c69b4b356c29c4d9d9d06108c78e4d9b9e124c2c7a94d918eda08da6c3cd3b039d36063a1873f146535f60d281849af3147c8e94a1d807e4762490ca1b124210ac50e4d6b8e3a19126b1cb391a9a2cbcabe8b3a8fa715642dd873f0be90e5e3a0871b072e0eda255c4ab0fa5357ea808d5b820a04040d74d4d96724f445954d21a8fe35346904bc78f222f1a6acc8f10e01087646c88bb043928a66858f288c9319245144d518b8a170436e46d78e8e28f2313c6270dad34ee0208d3a9a9b51fc7e88429212535261738d45a68e099a6a0c5290a421692357c03b0d5d34ee01c803d1c4933160ae8cc49a6f01849d949758a5625d2699c40f210934be80192311e4934a64fc92312b16287c74a46f78f161bda692c5230be924ae4958ab49a43417c21590569a1f40ac75d842b2049342e7d982711d7d284e1898a12823717b408d4d09899652da1f1c41707c50b963c182e48c03001c30047cf8caa1f3a484c429121102c600380b095d31e145744815836644c21cac6551029059e0b383949a0b1e44b43490f8f0e243a67fc04125bd31fe32e8c7e99f70dbcaf0471f86ea556210fc71f043d33e62bd83268877033421d41db89da4a6a0dec1bb03b502260de80889003083c400481b8422206a32cc1072b3516e62dc86588acf53642b34cf58bd24ae2547c41b151d27e667a89f92c4533d6828905508563b22670d3c7279d337e98b81f729951a16049868499af0b2c8b74a8f88422a3a669c62d0c763b6250ec413143a413a48fc91f188933365a28b95166a2e4c0aa8b5299933aec79282711f5d28365068c22996b32d48a74cc5812e081a50dd19d143646ec490491b88d611c448d47d389ea1f4a65fc7832a1e14020a5c8a50262121ca32814a8a7714ec1934a1994320c9a65ec78d0e9d32d63b88a188def175437b873f064d2f165e281489963019c88c459b8b360bd2654c7870cde535c4874ca58e0249d2650cca1194a2ed42378bca994b11ac2368bb6978f1c6c1934bc58dd60a425dec42d0832400222fcbbd08be2f2c2318bc488bf329422f8bc6977b2f045de8bbe994b11b45dec467177932865d88bc108e22efa202c5290a621ae420247e5860e1f9264ecb6716c213245544c978c0612ba649c20b1ba10476209811c99174b845564c879ca63c741058f8e990310041dd4c7f85d2041413342ef9c923c2c1058f8c82c30bcc0b085c305dd31ee7cb8e5d04163c9a635c727295d319e26384c5157131863348b5a8ef3132417046d78ef2565417a46af807e38822eec6b30afd0c4618886d72b2a1abc2ee4019800e00643a54c579e5208347cc4c419de208347b54c3b9f1a3c2c1068fde98730104b0d4c339b7e08346e84c218a3e14ac3444c17884209e4a174c038aa25202100c5c504012ffe2e2832685bb2cc45938b11166a0b745964bf5a01237e41ab903297e70bac76c4be38e0214bc1474bdd967258cc5eb46b18d6247025edc1ab02912f6600e83c701b9246621689189767025c1024b878aa62a2a5c0c645222d2d3e5a9870b17291b563c286d495d31e1c3bf8c5695cb15342a895311ed12a5e380868e951f27e47744a8d8ae2565237bc5d50ded2a2e2dd85f4948304042e14a3d8ab24cfc2fa48cf8f2a233a1a1c055068528366018bff141a2f7251dc0a9158d1ab63ca86ac947301541a0443f8e021a3c28f86b8861b10fc1864a3780ce078251ad49907f928ce35883269463018c0f34a2f890a4bca512ca251b4e0d5c7364a2d8a5645ca515c3af1a0128a627881e6944f06cc0d88a62944b399473483511b49288e8868134944310a42168fa8943f10a42168f62943b10a44904a1b924210b48ce4a19a4a21acc17a4a178efe2072509ca132c49261e752898729923d7a50ac5310409284e5098f2f069a3ce2509c353068e3d0a508c1b501721d749e14a0fa86201da506c1551841245e48b84b909762a4a505c4c52435282620b842d1ce9) (ReplayFast.packedGroup 6 0x1c1b2839d066e08a4113822b0f4a01b4193860305d644f219bc18d066e31644028ba698b3241c62c4337866e2be20e3c3af077645d4afa94fb05fe1da4692848509160d142e483cd06fe0d941ce949907fa071c3338ab11435071e19b81c698b32ac463d43bb861e0a4462c41c7956237440e383bb1c36014ca90903a9ba337445be4c598be60824245845d068a17247348c589d8b263cab04d339a662fb2576d1630316056ca054337961e0cdc5864ae78eb21c6c950940a93fb27f45768af509762b9a6efc4c9177d37467628dd10d8a3b8c82d4c55804e536a5d3cb3b14a62cdc59a922715452aee5d58abb09922e9a19bc66b066d27f64fe84c9097a3152130c2631bbe09825b4c5bf291248e2333cb69155a29745bd8b7d019a17f43334343a2960e1497983429ef70d943a94f6b84c609840829164846708cca584e139e4e09e481849cb939626de70989b71d053da603e8f6380f600aa488c76b1221384e13b82791d85071e1dd938b038e1fbc3d980771c26386a7accffd1fee1b0c7fc4f519ab6097a74ac3ab061d102e2058f57081a3a527a1cebd1e4e09f4818498f9d76263c792432980be0ca279bcab3156e119c55740638d261d4c03149e793ce596c8014db9885636e2713c447088a389a79ac10700553cce81c90df1f053cbe759827d20153c36030836927653ba678e8fad04e23aca558cab119153b9e0339118920f241c1304ee3aa423d8a32ec25f0cba0bca76cc73f0e862e02769c73f0e861dba633c75f23dd316611c8ed298a3319c64549fd98a231624fdc9fd13f6131c2658c589dab1e1c3684dab806a00fc6d54e6984d21a34a308336816702cc05e88fe9c6f1d0c6f0cd590d1d36e62138eb285d3069c0c242b1855e0ac41748ed9035d07867948f250d863cb2031d12b03c215dc03183ca98b707848b591c695d317fc45340d995d21e0c3c48c5a81ab035406c4c11836a5962013c76d004d2f6671b93791cd1067e3b5819e94f7247c8d8430fac020c3c16985f30d1928ce19c85dc922f17fc2fe8b18843f087c12f47758aa63782187c3af061d079634981e5146517be48b8a7a8b6f0efc3a642e9835e0ba46eb457f8e36196a19bcf2d2a42402a187c33700ca0c3a1ddced51b723b9a187c30f0776001c10a82170092051c1ce85b6861f189c771830f066e0eec10a8209047e0bf411c96670afe17bc9e3848b155a30445bf8b7709863b822f7d27104be232c1308d5b079223c22bfc0070bde34143a687710ee61c5c1df87752852375c2bf802317b11226244847f06793b8e187828f1dbb20145974c119dba306456684c318213b866fa900506ae40b276ecf270f564012187c2151dba3b8216fc30f05bd3b7676e8c8112413b8619b828f1dc22014771848b1b753b8e690879309163532770cee31dc13b9eac68f3c9dab3d8c7a88f369c27384c6fe84111c0d34ce5f884bb17d50c3e1878d33084e3b52699c30f1a664152772c4b9098a2fe2645cc8b16f13b8e771841b083a402a771d02b084e400a16fd08105be416c20490889dc34094818842120093b761658edd051d049e1ce8126866f0b4c19b4edd92ee2482732c2630256051a640cedd2a190cde11c823f0b92580419b8b51967258a4769462786fa36ea19bd601059a17cc11c82fd0776085410b8ee316a20cdc2d4893d232e320219bc5e10be217cc003820928c23b8418695390262189c19b92971cca185a5a8c2170be60b34b0085c916a13a1e520814696a32df45bc8b4116fe3a1c0aa8aad22c62d42771c2bf08ba0634402897712422ab45be8b7929662dfa770ce171ebe41548488edf86ae548276ed3c722513b6e0f18a3718fe13c2769cb37166a294c58885ff2cc136e6213840f1ead358e1d787928777050c51583ba82c3058413088f1119505861798161034e23c473a4cb59a6e247c78e831910821efc7178ed11ac5247e65a891e9ac74c4c05780871f2534de69d86af1e3932d613895211f59247e74195211d65246e886880487770b341dd49118ee21ddc50c43bb92220d140a182d9290a0b4c17e8007041217cc2f885e10a66358c402910d077636e448d93911a6e32d248dc91b123d36e6a30902a9ac70d146a68b391b7211bc6b14db997ba36e2488c2cd05a62442694ce150d261d4a488ced301e60ebc0a1813d0be6082417e82d90a66244403093b32ae200542e188051a522f5a76ac411208d3b4e1698ed292ef25dc98b4ed385fa0da41bf82d9027a2442640cc811009244600382090be617c42f0868d0c4e0c344884ed19e4e3a0c0ba8e2e92233aec792902b1222400a767d0032a423c923dcc1e309e21c740f181e1146e13c400d801d0f713b2659f904b1dba10547664e0f9c1e41c4820835120bd3b1ea458f989317025c4c54e6ba8c2529c59c4a09806a014499d4a0394062824aaa8e6a9d6305a4af4825b18d53aae2148f8e9cf7132c5594de594ce29541608a52920b06d4482491d9cf62bfa366c78728c61e1c36642b5856a20b21fcc571102d0ad605e80b306d60512049c0931239075e00a946a835302fc05a836a82d70fe40d4833f003605aa0cbc2b5032e075a00fc4270e66007a4f2c9e500420834a4644e189c20622500cc331bf1007e00f88e08cfb19f419749ff94023aac4ff8eb097ff2ffc64642b59fd20ad46f249c19f1e)) (q (ReplayFast.packedGroup 6 0x37860d8892285670acc0f14c93875604d260ccb5f16b613045544baf9b46324c6df4bad90ce0fba4ddc5c50405244e71189bb1c5d1e7e75d8e5b02ea4092390c76329051b5e7a88e7502ba1c8461882f28c033cbc78e45778e66306228dc2ad1ce90abe1578a15035d144e5cf8bb9175a05545d74447888e28120eec3050f3d03ae28d85130bb103462b281dc81771bac2bb40b181d602ec07980d10162051a068c3e101a20f6c2d480eb0dea20b22bbc97524e902c605880ea81a303cc07880d083ff3534690418b859a078a0b0c46f16710346b0080eb1bc20f6c07580d1231654b4282818a81a30b4c0a083db01d60f840c681850a0a056c0af815d092213941d483af0d1a0b3411f823b05fa15dc0ff80d1088605847648b030dae244a068c0eb01a2012430041618d1a1d5c0b0956e9bc302c40a34dd1825605223aec75d0d9d3706a5896210ef924fe2a5920f26b103ae07980ea8d231bf4b13869081d724fc075814c927f03cc1ed83d307be0b4c0758147025e4bcc15f83e105b208ec49f4659a5ee19649c84db38aea0d026adc35506a6372a6acd56f17c2044c6a64ce5a34a1b52075c23f01d52fa6043959697c324ac5544bd796722fbc5f48be12a4a2f5a652c5890da531ae74d8f89082e3e1a075c0f301d52afea54945b17552af655e84c7098a2afa075c0f101d530c6a1684e30a6239d260ac73f0e863832572cae520c130062148db297a3105c7084bc98aba339255ecbcd09962af2075c3df01d60f6cb00952c97033f9c21e8eac94070a24af949c98dd616a24e0c3a90ea1244e5e88c01182a47dc60c47738a3e244a374c71b29311b5e5fa89c9041e3b1c4e043bb979216245e540eb87be0b4c0754097812e356c17386e882c3280c7399023085a2702075c14107c20b3416c823b05fa1dcc0b0868d0dae0eeca94877d07a635646e080eb1ce90eee17e83e102c21dcc16c868d0e822e0411d82cd057e2be41e9868d0e8237446ac868f1f760c9c21d8449090a273c3ab8a9f176e2ec41dd8bb482c31dcc11d82cd028205843be82f109ce0ebc9cc416181d61e943b98141075e54a457c816110091dce17e823b05b230c43468de10e9e1c741008c3105b21a3417e823b1bc21d3c3288773194a0b347b58c6a9bc31a341f0855907a638da635c3e12a520f6c57c8757153e342c7488c6a986308ec166814118621df468282d907c203ac3d28cf9100a2cbc5518b3b15f22cdc59a94a9236930c60a080eb0f4a05844028c31165d05861e98160942b025c1738a151bad37462ae868d0e8a37826e0d4891ab24dd26a4c6551ed534ce1668d2f8a4a45ba67cc2e71ea132d65b493fe995309ec9a04021a91a00841058a2498ff37041ac8f38938f485c11b8e151f8124fe17e89c727ae332449f4099820e0262635c7572a0912a60d384a8927f353459c8b3515462cc40d993fc8fa71dc43b487d28953356c1ca4099813212a449f4c599ff23abc0ba8e4e96ff1b2ca7347238d9643620b0c3e1059a08ec17e8160896312c48b082050e4612b20b0c78b18fe0582520d4b3161d0b7616e8b2a8cbb19747324757961a1d5c57f49c79cca23c452041cd839a54cc4e3478b835e356c3c54a239cea52c4130472d8c361cb250bc7830a0527be5838b0909762c3a48dc20d1f1d199e9588a2283f3246c490416588862482085c0070056042c061409d82ca07e404e413585b204d232dca5d155a2df45bf8a1716ed04d633382fd026a196c3a38d0105a6071c39f85590c7209141a2800718d627bc29889c3076639b4115830d18b131ae2ac891298b3553476749ef800e177c17a465b826a0bf43338007059a0b4c1d785ed004e067c682874d178e232c1df9197100a196c16f8b2e826b071c31c8dad0c72199c16682d3038e57d442f83d7075e0f341a283431d8a0da44f78b2f100a443409a830c98a358a459c4667838e17241a28639048a0bac2ac839d079a0ebc1eb82d30a6650fc34789c30ca608ac1d9818d0cce46c4618891f18f646441058eab1d3930c657c8aa3166a131c63d4667831a2cbc3338cb496a3104c7f248ff89d213b42778c308df7314473d8b948df301ec47f45eb891e1a322bbc1e30aee44fc67c41c7838e0e8e2f58e94838f0f5c37c81c70be217cc1d1826904120d14b0086892632193c8a783ab061a34ba37cc2910745071e1d185f10be6123c2f582172c3e071a2ead61f05210e8e1d185eb0be61a343fb82390b92272c5a843a3847217c42f085eb0be6001c3ca85d50df20e8c37d46f986fa001c2f085f10f2a175411c85eb0be60e8c37c4bf793be2ce25e2c38102992e9e7098fda9467409480d8e5b202a047475d49f9801601da25fcd331dca2fec25f8bf6874716ec2ac95f3079a0e8a085c5e90215190632083fc92471e0449149ef88ba27e23c5c0971a91162e108858a8c23184451940d989f20362313c63f0c4d08ce2e082328d73070c4f7469983761a62121c75d048510fe16b8bc488771dac21f44118bfa10ea140c411050118be2aa862e83b70be40ed45bd8ab216f2301c72b2af90eee2368ca880331e2c00c433782d231aa175c3b3038f0eac24283bb038e0b4c16682fd05d617b41d78c55033e34145e38ea31196248476e42eb891612141dd8245038e0b4c0a182cd10be34941d782fd0d722a2c0248141068a) (q (ReplayFast.packedGroup 6 0x18d437a8daf0aa60eac75988ef04363ff4602814d1d320df449d87750dd63ad4761854d0f591bd6b0092c68d5336bc74c8e8314120d141a583550c6a3ad475d85710d521bac37a8ec313964de41d784271d7928267418551141236ba624ce832006312474c50039d06082406f83b31c46082c74e8639218131266d7941710821ed46244ffd9b5e04d47598635061e1dd42bc8dbb1d6a3b64943834b16b53fe67118e2f04ee39227fbce631e5a084481b475d814e02848c047378eba1cda574c2fb15d119d612787ed119a09dc362842b0e6619d2703c7ed119a381a7f6c54b12bd3fae3378ed58d3a3b527f4c54325153f9e221934a9237246c8044fe58f22089c3dc4fe39d663eee75e8eb9081e26ba456cfbb1d811a9e02886a70d8622b2353c3590d4d22b6456894a9fa3119cab14fcd86ae586a7ddce6102ea40ba7d4d02d02ea397a5decbbd20453e9e1db83cd27dd3e9606c85009a1f343c212841f20613e8e1a2957113cd3e5e21a9478826b0f6c09a4f958102100a1b1c06106c6438a184c305061139ce2e48e729237246c78e4f91a91e202248bc91729bd3e266c585d30f0244da142c5ff04490a0e1428283057e4a523aec7550eb912c610484b095cf158c1a6859086f30de428f836c952f007400a836921c51dde156839488771ddc21d47a98852249a0c0c54b0301130626087a88cb3120432c494d8be62b9a3c7c78f1f21167e1b4894c89fb0c4c27e45998b7e3e2229dc0070f1a14ea0b5c52b02d5127e29f849e83cb167c2cc41c18382079239fc55d152d0e5e39f83968623001c1884ae789b22b9a758c25d1d6111460d5845088cb15542324f938162293a394c4db0e513e4638d950a8eff0be43bf869d0ecd3e3e049820296d308544e1865504562da26efc5ed077e286255eca9f157a377c5e14f8d88da2b82464c0e51192240a499c52b12653e2610a91ca9f07084c8e54f63805a030c6cf4d81a6024aea60acd8118293cee00681169e6b01442a4835726891eb61a590df0f5a236a797c211135d25361e094588dbf1b7c4a64c05980a2502775d3cb12d60f92772c0f3038d06060439359030216c41088411098624fa771c85b0fe2503a76ec0432b053b4e02195709d9f08f416692fe9d8f573442d490787361d4a10fd10d120e489410f4ec580a64cbc9884eaf84822bfa756d0931cfa05d47754a31831a2a7a387c1ab057228c2289c513176d072637581c884a31c3c12892909753136c0c64ba580764a3a314c5590c523b4a5d0c55310be1b7c2d04b9d8cce1002535cb9f174229ac5ce8ba929862e92059c00701653aae0608ea7800e06149658f6922953a8e0038189031a452c047815900863d8a74dc15d0dc2010c8e84b8782925a14378c00703511b7e37886df170d1f6e3ed92a29d23357c66442b18a5e0ac273dcf81042238fa736c1e70a56267a712c9b7147a3b02710c0b108060ff404092f28ee31aecb0644f188de2cba159c7710ed613c41594e1fad26091270bcba30cd22eaa703c647287119268a98f3b0c9136ce87987ef0f7a1f9c42180390b62021c1c89213015e124ca0a4d3b84ee047a694c355285d322e138947c86df03cc1b7957098930d5c4b4407580a60d2c03a4c3d80be4d7a616c1c729dd042e02f81c1008603b409e89bf02163cd40d7473584321cd2602c37d02992ece5d98e1f1c0e0d4c70b4bb397660d541ab90909767417c1ac905493fb28646d944b5864e135c93c84b493d31dac4f449f58162071a341c7450e821a0c32285a2938f1d143a087011c49221602881c28cb70dfc370455b8aae2502293c3cf27dd114e442831e882300e4994836a82cf1bbca1f409d942e0e7405886390ab6027409a8a2b07ca1d4c06d85ed075e1f142ac85230a42147c0b3957f08224edc0d7441181b60b346948bb3035d059e3a980db026a0b7c20881670962385422989c68823172416c865b1605027604e80b10c72147c0a6839d0fee0f94122875326460a360988148813b1fdc2f68a170ab2154c37e87c501620ecc31c8527075e0e741e68c8b029a0da404e8b3900f601f417f8ba70ed227d44fe409d8b9215642ad8553029a149c29186fd00fa2f6c4d68dd113f6027437e828d2562213c6028c2d18922a4456f8c4b082230f2146c2670519322e2ac855313bd285e31c88ef81620912427d17305bd1f161d994fa85630ac473a46298f1a155439f85db0c52270c71247a982a647c237fc369242d1bee37d87891d4d1bee5c8878517251abe71089d28d470d9c9d842818aca0a020f8c5b303e115e62dc88ee89fb34ec35741c98aaa07221adc6fb1915053e59a8a53036a2c9c037835b1622032c072814f21422cc444a94a50a5a2ce21adc23d166a294c0da806f166e1e24a4b922f112a2cb4850835b01c21d4c1ce839b013e08e457c80a91546458c8b0952886b7224c439884f068a2c9c037832506b6448c2c08d4d166215e4243879505b21bfa24bd0a301c1053e09484e905f206d407287c50f82428443987a9112a1a8c0a784fd142e0f9c25b8497167643245994e69881e4e12727c42926f138de8b9810302910dae01c81ca838700cc88140d783860dac102820301ae13da70dc6eb06fa18ba6b5c2f51ad63232709c63f127524a649489769c2313940c64081802a007404040dd80b603722eec4430bb9) (ReplayFast.packedGroup 6 0xbfc6dd80eb165e46c4635816b00e2257c5968b371622032c8fd416b839e05aa1c7c093040d03ae075816b039e55bc6608dca839f46c40e78bd11b6d073ea2495991b6905ae7018db11c0237f4209956e81d71a040b58f1d0066073c3f387eb11660e3c1cb8ecb1f0a415c82c8fb900a203ac9bb86991f410e5e6008082871f55bc803416b806a05ac8d8956f2712366a0b5ccc124620d5cb2740d38f320bfc16983df07ae01944b683cf02fa1e6417f849f09be0084afb874f047249640db8651090205ac0a187192a5e0f746dd845d126615fc306833b24e20504069839f17fe0e3c53589e516550e3e4e78a292ade2f845af81132c69034e1cb80d3076d05ae1669314804325b43cc82ff07ae127c0be83cf07be001c26f806507ba0eac1ce83b30bda17cc16987d302ce1a3c25a838f0ca645249d6802102d63f02010c79905fe050c6dd845d00ca120493884b1236200844e7891f183231ea010ca6b00422caa258d56f14522f645358a7701522b0a24fc4df0ea21e6417f82d307ba0eac4b683d702fa0f3c2408799004e1d34682857f24e22484465880517ad11fe7b591b288cb0d4caa0438f845632d2187c3b5061d0db6a9385890e410096221802486c7020437082e704c90cbe0228362860702c432d42c7842a4ffa13fc409285d09364bf824d069e0d1c6f5424d9ffe0d546f640e78c7e156a041ce8300ea3acc01c8ec1075a0e641d48e231d6e060475e407580ea36bc041805f00723b04741824d0422083471180e71d390936741824d1d7e09fc4b18eb484ff01d46d78083016200e4760857d22560da42cf95831f3e571c10d8eb700860ee474e8e7310b1093603a8daf013718fc37a40839d3200e47608e830106026c75a827f1d7e04a62b58059008206ec2a48303284e30e47f49521269220dc2e6820d0f3a1fcc44e88ab0662437c6de924f05820934094882127f109fe74c809b1d6a020c74180751b5e09fc41b879d065e0ee42b58059066210d405883810c7e5834040867707ca123475d9173122a3ae213fc04100723b0406fc5490635026e03a8daf06d2020c74180391d8202c4ab880430e7a388a041c34501063afc06f8eb5013601d46d780b12ae2010c7119465077215c467d831300723b044118f0d2c1a3adc232848727464a1c42188372299037e0418ebf068e3aecb008e12813700e403a8daf01063afc1a280b128ca55c470a80430e69020e1a28e831d3206ec03a8daf00723b042a48313060616042b2834906a61aa475a8ebb01063a742d9820d057a26bc3f387eb113a22cc9b485d90c321cac33280df1d863eec1b689291405020e03a8daf06923ad418983450b021aa41a98ebb008202c404d861901be3af47758061016200e4760800707720f041e38eb70106060413f409b86923ad41a98ebb00ea36bc0308581068a010405880391d82001c04d83b907820f1c75b85b10106206c13fcee31c460824021809104fd020e01c8ec10b6202c400393a3071e388c0418043042609fe67a89b8813701d46d78f0d016200e476094592796177404d8eb70b62206c7698e2281370e6c04d93ef09623eea03ac0751d05082e23f83e4823700d47e6407580ea3afca0b88390f420d5c9a4826900723b0408d820d1d3a082439e8e23006a02c479a8e99044e218c1228619093e164c39586bb0cd64cfc761411b80ea3b7c75f407580723b0408d8ebb041601d474e820d04fd082e08d806f029901d631f811b1d760d5403a80b100723b041228229044e08ac17e8e990e7a388c10582691fd9082e18980070562082c94388051a51082e2aa86ed23aa1c0494c8d6a823701bc01c8ec10a920c4c31f862706fa037c75e87ad0aaa1bac60285a11d3215c40288eb506964d1206fc0b100723b0428283b107ca388c1dc839b26b23adca0c87e680eb082403a82bd2a421fb41a2834b104a3ad42b886270c7e24ec40b8ea913961aec1634075841209fc75d403980ea3afc741854501be0ecc7118039123a0d1427e8eb3026a18e418d952126923aa441b820b139609ac3f98e9d0ab21f4c74f93ff0caa1d0c35c811b13f913f627e871f1b5d247627e8daf2ab202c431c83b31c4613f46d780df00ea26dc75486a90286247475d900d13875804a9c49b79d663a0c1d98e23007201d475f854501be001c4e1831b2a424d2441b820b136e1fcc74e85590fa616fc9ff8b6905ea046c3a189fd8abe3a642ba8fe91d6a0b046de49c3857e3acc1d98e2309fa36bc74180df00ea3afc2e4800706a60d2475d8eb5075e01847868ebd0f5a15643e984d7138626bc9bc820b04d23a7471285bf0e8627f24e1c7d309ae1564003840f1b5a3ae42ef89c3088630523d6ceb31d063b0c4e58db926f11aa67598ebf06a6050c75d44fd89fa0ecc71144fd9d060eac03a8ebf1d660d5c03780df0c725484624820b18063a7474c80b12181037e03a8ebf04123a0c06f8daf289a1fbc41f83ab282e3aca06fc0751d7e3a0c2a282171c4600e4104871f01e63acc0e3808103961fbc41f80df1d760d4ca1340df9d06085c7118039041201d475f854503961fbc41f8eb3075e3af415195211fc63b0c1a4865322e6110c75a40758c6a1bd41d58eb30f5a3a0c2a8821709fa388c31a82090aa636bc0e587ef0f661aa42b98941185a0d9c06f80751d691aa63548eb28f5b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x114a39dcd3f0a9a026432d8c91191e114e22995b08e5f00d401f8c5c8deb13bc27684e9068e11d443b887b0f3a20f437a466586de35a2293d3fb2b5d11ee1d8809919050c7e9da827d1355026623d85271a7e02642a386a90cca0c7c1cd8cac8cef13bc2748c13079e302218fc03b0a8e0c7c41e88872b6234d2332cd3f013211ec293803b0a8e0c7c42087f1276a20f444395b10cca0e6c66c46658a8e1aa4695452788f6026469f872f0a4e0e641d48ccf1ae632b4ad886652769149e3978d4708f6026432d8d3f09de19dc6a987332b62221c45a88f919ee1cec293878f072630ba39dd5d10726572233bc6770e5f11ec69f80990e5e348a39ac3cf18511cbe1d484ef2746215c44395b119b213bc9d1885b0fe24ed465b46778736351a23dc47b1a46150669f842d00e9128e27784ed287511ee23d80991a7e128c33883a909de336487987e710864e8c2a044a3813234fc2a3847b09de0ea41cc8cd9054635ca23dcd3f084e10ac04c8d3f0e66151c653839909de325465682a3842242c204cc65b1a7e02646ab82a3075236542158cba8843021c27784eb2b461af220ac4ef09da13a41a780532b5a0cb2151c65b0132355c1cc8d77010e196c04c8d5709de13ac1c68857110e32ec35e83a91b29026623d865b1a7e153401d82a31b1e108439286a91b3235dc18080991ad10c0669f842109da13a41a393dd060102662778823078231dc1aa8c0880ab110c1e0833d01320152151c03b1a7e153432d82a31b0a10549c495b68547196c69f854d0546365428284a3085a32ea251c4eb09d21aa461f84a31aed0a8e32d8d3f09d613a41518427107a221c2678175197515061cc8d7288f70d1432d867708f60dc41be836506fe355c6a18d5518d24c9c42687f10df2331a23dc677068a196c69f847b1b1e355c1ae83731ad2366499385410d861e744548ae688f719dc1a284ef09da11ec3978d2306e60dd46b38c7500a60cb4423885527460e646ba472f86ba0d9c6aa447b8cee0d1469f84ef09da13a439a86c30e760d74397841d1aa60e6c6a393a308f6215a39dcd3f0cee1cd4361834509de13b4274873b1a861d34239887710864e8c1cc8d5c8e9b34fc20e83a91ac91cee39a86c3068a13b42749327109211ee43d847a8e6b0d146a7835d06ea35846389327109a1fc466a86f98422513233bc6770df1037e33d80de8cef19dc1a28d3f0a9a570401d865b0e6a35dc6b48699084e0e6c6ca47358a9a570401d80df106e20f43ce8887264e35741cd95b91ac91be633b803b068a196c37c837d06fe359c6cc8c7501be43e42d146f9868a34fc2a695c10df21cbe27784e907ae0f346154677868a34fc2a695c10076196c1b383650e5e0c0433b883d1b3235d444395b10736364a397cd3f0df3108437c839b1add19de69f854d2b8200ec32d83010cee20f46c78d6f110e56c41cd8d888e4b108433b47219aaa0d4463446f98842571237acce9065919de27684e90ced1af627584e92b4d1ae627584e918de570c63946a9ab562144a28469986920c0433dd0f9264d19de1a9867b0601196e1d9865b1a7d19963f8888a8cb70ebc1ce83ab1906348c69a82a3106e210cad58d2a8ca3109c2168cb68c530d2499345dd8076037a2d1c4ef09da014c1a5832c8b3f13bc76393a28adb564c9b380072bb6155493a856d138d090e7c888e6811317fc06585cb0b9e13a489687dd23be00bc4479125105244e414288012626014497d87b70112090a2c9c5550dd6168a2bfc4f71bad15aea3b8f3c8ab7343c04144fd842633140c2401b8022006c37c44df830a056c75341838086060c37040b3a29602cc0c244b5875a0e12258c5d323dd127e73d8e2a87bf53ac22f4397800e18a212ac63f0dda16a20e6c8990399073e7ba8e3d1d2e3dcc08e8f768383023404789b8836f4d6c0e0417d8f1a1c6c32240eb80c24d7a06bc21301d658042ea80d701d658049b88c8d184214f42aa80b101224ae47b194f501624fa4144825503ce09a4b33952d06b60d141d8900526920c6c7b08dc926723bd206bc0eb2c024dc46468091017e035c12d828881d702c4048868d2bfe32343ed92b9029a1b9c17f40d396c22d9c5b18b65016229640da80d3169a03ac899889502fa230c73b8d8b0ebe318465f40d3836e2d840588a59036a2d945b380d901a6027c0e7872f16b5073e5b28b6316c2224445d81cf0eae0e5c2da41cf912222ec44b870b16c613a40e79151072f12dc25d926516bd073e3858b630d7a2ba411c8b16836f02c452c8b6516c62d9c5b080d909d22f8464e9227256a223c44888bb02fa2d3417b870b0e761ce435e872c82fb2bfc4b9896f04721a7c58b416b848e4b8a075c4c516b5034e5b08b6701a62f845b180eb162e47dc57f872916be12ec896823f14b103ae11d8a5904722d840da8b670e161d5c73b8a0b16b5034e26481b3256a44848ff402991e21c92010c0d307ba0f7c014802080e3044c04140218f320f7c4b683cf093e137c010874f036e54bc069816b05fe57dc1eb83dd02fa478407586510d1e14f438c89330c1a19846dd80711452073c19d81432ade273c53d41cf890225b20b5c57f1c4e4b7482e40718f321d3c38c81b72bee01943958071090215fa038cb390f320bfc15f845d02863b9c6a6807128f61b4a075d3ed25ba0ac2038cd4d0f32) (ReplayFast.packedGroup 6 0x320c151803b09de13ac27684e902ea133c441888b110e1e743ea883d28a21434b05833283930dfc01c8509015a01fc1e08061276643dc24489f70e02572c38d868883371e742d184a318ba510c64c40df8546150c641803b069219ec18d40ad854602b40cd80df0343108c20d8cb681bf320c05680df2b56210c41b82a3270a1be464a40df8336117405682a3190613ac2748d73195a037c0ba84cf110e20f49c28cce833702b464182a3007601fc27584e9033635cc6568d6f02ea10a42678887107a249c8a683191aea35dc1a281c8833702b464182a3007601fcad588571086221c41b819b0342149c18c8677068a0c540e4c6eb0c660e5c0e443158546320c35485431b261af465c41a1990602b4ad58843106e0a8c03f8315196e103c65781a11972150ca0b95c118ba0d141a48025195506860568039034201fa18ac0ad00720a8c03f8429082e35fc18a8d93034306842408bd2862b02b4151807f0a86505cb0e8c73068a0d246b2802588864f2c1e380248343194c28485551c360df437594910e361ba43b7844519a5066e1518c831b1232cc21486bc832b105cad240ad8072134c056803909de13ac39a40df8546134465640ad807214141518c8300fe02b46568cb32b5610244218caf079e0ebc41b8653080632eca04938f003a32e43518caa815b1e3c1514039807213ac2748b8a807313a45bc8039075e0e6c641859f015a0a8c20b8d2c815b00e426c83af07361994151807f09de13b427483e70d3202b45718ad70c9a2b7457783f707a22bac39284230d72072432840ad80fe00e426c839b096e320c151803b0cc21d943b0875b09d202b4ae48c4707a2310c39c88ed118634ac29386a90a86187a056c039075e0e6c641859f0d32320c27784e9015a02c454483e5015209045dd40ad8546108c0898c8303360c5434c803909b20ebc1cd84b70eca1d8427483d307a202b40548a9b1f122a62056c4b7015a129c1518313190601fc6c3873b0fce072442195ab1aee35d406f83571aba31bc1e389b8815b320c151803b00fe19843b084ef032a06843ad8ccf19aa337405681c92162336c39c835721a5066e34c803909b212dc15187650ec213bc0cd81950eb613a46078c2307a252ac60f8f892462330a34cc039075e0e6c15184ef09d20d141e68c2b0d321d343c7c4231a611d361518c83195a32ec2a495c08d33121447f4335866a592a01cc2a3062600e434c45758ab21d0c2ef857505e91a66ae4842185460c4c651403987260edc1518313190634ac01c8ca3084234d2332d4fb0cca0f441e6816d05460c4c03f84eb09da13a434c839b09b6139460e8c4d189e314c61f87250846105c35c8e1b0ca23664af18349088635a2328cc83054600ec2e986511aea35b406f95be8d73320c151803b1b1e1ae46b7472599060a8c01d8cad19761ae62e986508d331994151831309d613a41db839317150fde151831300fe32ecaf1842307ee363c7f38e1b1ad219161a48d9889a3108c6b743518f1a546a06fcc83054600ec1a480de8547320c1518d2309a201fc1cc83ab0c8a4c741a846778d3232ea1a8c3510b3f32b465d859f19290d461d483510d721a6433b86f999b2108466746999b2a10846bb467789d613a42cf86f91ae61fbc0ba8889099d0d4603f855d068a42cc00a83511ae633642cf8d9486a301fc20f84130cee1c9432991730e76110c34c83512bb2167c637473b9ade167c6c747259ada167c6c246999ad2167c6ae467780fe317c66a8cd106a2194c8b98443199519166ba8d990b3e336a268cd230732134469e83ab1a4513466918c83075234ac03f84ef09d613a49d1859f10ae325466c888702ea1084268841f0e56386c66a463ba9b6135c6d645a788265692217c5550c7610bc32285a68ccb13bc27584e9175230d232dcc1b079e302a151cd23075206341514651ab56433498f42a399060ea4151864d02ea34d2326c4ef09d219341eb83cd15ad0a8e32883a907320eac2778cb7197632b4ad58853108a109c655835d0c9a19dc2658c950a960a8a328c07f0ca24c7462e465187520e6403f931d18e61ae40ba841f0c9a0dc46384415883e1052326c4ef09d22b2c1e78ace8a9b0f045ac4541a64e109c63a44fb8a1a57b443b43f58ae20d9c995807e81ff193407f83f488f70d4c2a1831c88a713ac2748429007e1524aab41878a860d4c9ee831c81330d2433d818680ff026403f845308f60ea4647447b8132114c63c865b192201fc69f842b2b420e646444453875a01fa213c4ef09da567a03fc07f1a450c06ad78d4680ff150423d830100fe00d439d865b073e109c6ca85271ae5109e69f865b08a634f2180c47b0132196c69f8c851aae109c6a9407f88f6026432d8d3f00fe32146ab8d530602109ead0839f1a8d0c0603f847b1aa634fc2158ca680ff11ec69f8651084e11ec32d807f1b2a336402085270a9901fe213865b1a7e1d3401f845318ee010c34c8d9900fe363c180866480ff196c69f803f08a61a646cc8381187a33cc021807f1ad2128c3ce84fa80ff001c23d84eb09d2208c03f806119f6325c2408c3e8d33010c69f803f08a6001c32d87250d32363c6b48061027e050c3a48d1f005609ec07a89188e9b325432d8d3f0082114c65d44279a7e11ec04c8c8f084e1cec0208c7c8a9b0e7c6b944538a9a)) (q (ReplayFast.packedGroup 6 0x1402b8cdb19a2026464a401d800a015c00184ed003a335403f8cda803b001402a8057000613b400e8d171a3a01fe1b2844306ae2d7200ec00300fe00747f38d30803b001402b8003021202b4a2293490fda0d5c4128d8d1a0e256c00e93e319e102b613b826b1935001602a807f09da001406f80f11a1a354c0568d4b08863f9c4ad840119ce04cc67e8295168502b600280df1aaa331c2a280551a1a02b400280df194d02b613b80fd0826433a02ac0ad062d0076078836500fe194c2218fe700aa0ff400e810723fa30841a040df807201fc023835f246d02b602b8003015a363466a80df000635ec04c8cb281bf000c65980030072072400188f512a620dc13482710fe6340c886895705264adc67640ad80fe13bc27680f1015a364c65c842901be360c2218fe7184e041c1e387a481bf336c0ca87a7107a39a2056c07f01e21bbc02b8357015a03bc04c8cb7081e037a077c05706ae0fe2056c36509de13b42218c0b079e124202bc05718ca03bc00180010286358202bc0ad0006000401c807f09d6015c68b8c631a2203c41cf8d1b1a26327c1d980250852347c68a88692b49015e632800101de32ac07f8001015a03bc6658039049e1fbc41f81870852015a0c3c0ad124e03fa077c0ef007100961bf802481ff000c00080391b1a359c63a836501d502b603f8005015a4c2426840ad800200e403f8c6d062a31a2002c00300fe353c2ae80048133105cad488f4800b000c00080391ac206846a7400381fe001401f842300060d54195400380060c6462f4003830e0c6404c800501fe108c03f84ed09d215440018c7504aa318c31f80ad0d764e6c43e847684ab0954001c00501fe108c1aa800284ab061c18c809900fe31d41b3825486330cb418c8cdb030f001407f8423007e13b42748186865b00e41cf83190072001407f8423007e000c1a98d750a4e0ecc6cc4319813200e4021836e8133000404c832d063231b401c80ff06a6359c22e888d025a052204cc32d068a000407f83530132359a196c00501fe108c01f832b89da13a443c84748633000400280ff08460d540018cca81ff000401c831701fd03be0778edc862f348c01c831500fd0016000803900fe00146538cab062b15740d0c35d284903fe1d68d4281e30ec401c405787623592002c03901e200141eb800500720f3407f95c8800b015c62e8355007213a40028c1301ff0ec40d0400580ae31741aa80ff000232ac00284ef09d60c546068c090342141c4b84315800232ac01c83c1195a0ecc65d819bace62144ad740ff89de13b4274865a8133095403f4057800232ac76e8038800b13ac27684e9195e102402b80ff19720d4c04c8475000a2eb443b40ff800232ac1b48571104633ec64a8cad08ae010429391b91975015e6578409000232ac27684e90e5e317407f83551972015c1b3877108e503fe3978caf06a6026206fc07f09d613b447a88370fe6219c1f780ff01ea326c1ca8293055a0c52056c5550ae24db2001c4ed09d2000a04cc4ed09d2102423a805789d613b443b887b10ce20f41f685110639000e9ee8cfe8003000404c8cb9015a18a406f8347015a015c01c819b07620e7c00143018d964bc206fc0ad0002015c6c683490c521e7466a8837284d0266056800100ae00e406f8d8d0132072621482a281bf02b427784ed09d20d1c211847509f61bd2056c00100ae0c646aa8d4f069a0fdc993400180ae0c6401c83b10002353c6a9830110a621142518ce7194e10540568c68800300e41cf83b10336015c000884710aa000c1a38d8f2b5e35ba001c79d106e000c06f8d6e8007211c42a84ef09d6000c287838a81bf35dc6b9854908360c5a000c039073e160402b84ef09d613b42d184a301be0d1c196832b00120004286831b106e210c1c68c6f015a33aa02bc42700fe072470d872b033600e427584e907620ccc2448d95288633cc65d84a30852015c424433380720ec41998427069601fc0e48e1b0e560e5c1a28549099e1504251884710aa56bc6b984531959150667784531931133e03f86eb0aaa510c2b98c6f0b421864ade442780fe07243758333068a155418c830110a6211425191ab19cd0726199803903920ecc18c842683930ccc2678319039213466aa81431a1a331c653824f0fce210c18041c980720ccc2678397068a0d246ba95af10a6211425181c8899f133c1a4834b18e9133e18c872089130c64244819b1aad1226199834b033631da213c6451aad0fe61cb8d6d08420fe4668442180720ecc6c243f9ab5e2144a1343d38dd6384a199c31906660f4c634842707ef211c42a830180720ecc1cf83011aad0f4e1998319007201fc1d9839f1aae351cad78853108a128c9938ce728863552199c333108e1e7442a8837284e066c66e95af284e333c1cbc39f00710cce01c84ef09da0cb4025833306fe4d7a199c4ef09da0cac2af807f0a820df440b4319875a00e218ad2b719310a8e1d88d88839330f4678419b876600e206fc03918e233b46c680ad870230f201cc0ad073600e46808421015a320c151803b09d613a469a80df033605d42678883110e219c41e85a7229a0c641a2839d015a35a402a8d84833702b4151807f19560d94b09839d0392326465d8c5d1e6a0fe465c40df99060a8c056807f01be0c5465c839d197645340cd8836862b) (ReplayFast.packedGroup 6 0x47e817903701060634456842b155901a670389a2804b08241a38e5f1c5e398410c83c1087e01a47fc83471cbe394c72482bd0fde20fc3f487a10602396c3f3884304f226d40418e53023e396401289631ca909e672980411cc215148ae858d1caa186407980831c9e39741cd94711cae0ee447085b121ba0e2c8c88e6309262782034c3471cbe392471785450666396c9848e6304f201a43f588b30752397439990c50732395a21fc55f0aca38fc113921c86670d1c717930d1cbe3924365845d1cc61bf4199940c87830dd41a295211ca50d1e1c0802d06f6394c1a380831ff20aa4731842d165d0aa615489c8868f0d1c09f8291087e0aa42d44347852215540418e5b04d20dec72984231c5e50bc1bd8e53068e395431f9568871b1b9c3a29318866709a472f8e2f267a394c1998e490cc2117437e89b516f90cce20e83a91cb90a5640887f3052a2a0400580d084db020ca89827704da3bf2016d6010fee2f6cb4184e110d64f5c016428d80c20cca016d6012d2616a4016847b05fe1db43fb80b1048a0f9406d828d07960e644f3428d805a02c4b499601029a0a3487092b90b5245d4991885f13a61d5c813402d829a5804b4985a9041211ec17f876d0fee02c4813892b1e4a0f941dc838d005a0114021940f13ce396c3cf87e707820ebc4219015274640a21c6c081000e3e8cab880d5071911eeb4987f72c0245d423d85a901a6409a23dc7f72c020a349eb4477829a001cb428043135911d61ac86a688e70d644a5417d8dd6205c317905d02fa16a2026c04d009e03fa229c0f11016088a225c3ef1c290f6e1ed83de87130d1c1c491e319fd10f61a993bb251211ea213c239040e0f7a03dc07b00fa2602210c5bb2396024ca05822b17e606ba20cc0b105d5104634694a91d850c8e5c0843d16a10c7e1cc8384854f01046d541b9807e00f4a3a4145a176565a051d099028900de01b80a3022a02840548594814706e401b87cd0fa21e6c3f680a325f1041e08394c0800b09a400289ca85030e6480c42538fa61d0c3808574839b075c863896680cf019c0f34195836a23220b8c48722e5047608e8171075a38b20b8c3a9075a05c4754811d1c9a392c20982a7263a3f820b8cea9023a0dd4079832906f61c7c9868fe102e206543f688cd075a393421587330cf23914a86840124ae094a0cac27d007a07320b8c71f075a394208ec37501e60ca41bd871f00de3aa404f930d1fc20ea408e854f073205c47fd8ff102ea375420841719d5209f401b8211276a1fbc3de817113524c7c2158fee82e33aa49da87eb11661f9c421821104fa153c01b809f02ea05c462c8d191eee3fbc2b285b10b161f949d190f1127e190c89a861d032a1f0208ec3a906ea4c347f0809f1d523c544c2842b06ea0c8c291811d013e03cc55692651f29047698e811c839f152c1088410823b04741ba80f306520dec7f083a907323aa40e78ff308560c7a0e7cea9006e027c07e864708320a04108827d21a2073c0ba8c590aca1f947f742819e2a3c5c7778f1103760a0218fc09f134e3c4c108831e823b3aa498e8fe10e3e3fd41d483991ff63fc408e827d1e310cae01b8175065507be877860f03dd105605882271c3d103e10d88ee85db15c417641c9a4b207240cf43f98e821d1419343f788ce4b9a1fac78107ea236439b86cf11da1d8ca2e43f58f02230447592d6829704c416c91430296233a1f9c40124ae44321f7c6390b7e08541f791750bea156414843efa2ea085405887f707de18e412283b30b7e16642fa885f0ab20ebc1ce8aed2c02272c17583e50ea6112c04981af040a05a45518af914a62cdc59d881d16650fbe10a86390b7e02748ba85f487db017c1e391e522fe0fb4a25829118421e5432443ed829206ac1e3910122fe14ac2bd851f23ca39d4348830d0a3e14ac3488773130e2fda1efc1c704310f1e0978d968787241c1f2439797362d2c1608b3a871b0e641e54355892e52921a6c7871b010d066ad8c7e8667016c1e5416182c22f72196c0332a6902f605e8048854f00f4153432b929e1edc98f42a793461fbc31e87e710ce09f41f982a70986436a18cc3c301b90aa6a21838302860f843758555102e4d9c040862f0c0e15bc3b982a90bae099c144431781224ae218ace2904890abe0588a5285470a1c1578d5e84d731047c04265889238320d0c65503421a1c135826502b22312135c15d24be06843438521030a3e0c4bd8d5e834313940d0818c84ab428c97341a1ac0219543478655050e068211ac3b30e8e06320e4d44b0c9e1564b00868e834708aca7041a1a4b2460cab992a3230a1d244cf80430ace017c15d419ba4aa2ffa000c0010efd0656000872c830f00048b4414f800216aa09cc001217d04ce00092fa81ff000493140f180021f82077c0010345037e00087de815b00043b34099800223ca03fc00111a9015e00088a680ab00044514039846a32c201ac3df194100760a78b2a800b0ac440240038ae204e4af8400180020fd400140018002349a001c0011a4e015c0018039000a007402a8d8d054600e41cf803480ab0074002805500fe02646c18d1d1a7632e204cc0f106ca00740028057007213bc1ab854d006a35cc0cd83b31b2900d61ab803509d613b404c840f11ea20dc42088670f6a27e41f740999ada066c210407f803a))) (q (q (ReplayFast.packedGroup 6 0x940a1801d06e202f41b2814105a6466400384f7035e26cc0ac806d018202c41ef8427044e04da012c01d2332001c15a837f08ed0076059801d051202c40598007056a007417f876b004a08e4175916f03063a6c04091991a8a08620c1ce9b03060a44ab98289060319544cf401d800e02cc15a802d027e0bfc3b58239004a007415d82eb987a487410c852909f9007600e80b322ea580434689ca803b02c40598007056a00b422e8065003902ce44f80b302860904a4282cd05a65804b45868d016201940c191d105d23d444028d4d204e058659c816117ba11b450640b385a6030417482cd23a23d440c680b3028211741209485004a580403280b104720bf4272868d043220143bd8d4d05d60c041d48ec8804b0904b4e830f0162071c003802d004a0ad209bc52903c60b3429281368467069c11985c306650e0e0588c9286331a3402289ef206100de04f8036861310241c44215842a1052074c0e906310aa60dd830882b7069c25541038206056a11ac3830551068611a81a0865b0104196445181e6560a223c1a719f1025e0d38096887f069c50a443d8356111a0e7c3e1039d10be32b845083f309a40fc43fb8bbe377a1dfc63f18090e9e1828ec486a3150c9df434184121aba199cdc1035d0bae7138a0684930d044f8423f82860096058823f004a272c14896012d2645d4afa82eb1a9a1c7c1d783b307de3484aad8ba2847f00940a1845d13960bfc3cc95df1dca09042d480b10e3e0ebc11c82911a9a3484180402582861564abb86e70e8600920efc99f051d056e2278a2d2afd02264b580b117a64d2c1fd84a7140a38dc00a922b09161b8200bc089002e2e4c0328ab72cce2ce45be868d28c2044c7614089802e00845c9401782b62c3400b84f9011227ec5cd8ab703be2e5c1f08a670403241495a8199120222420efc0891736005c55b815b08562c320adc01709f202244fd8b9b156e056c5ab8241172e077c11f8a6683bf1c2c0a89209239e027c2e49681225d056e11c8b230412005c27c808913f626744cc823f14ce0ccc1208b96811302c4533808903be2c3438e815b172e26744cc823916461a7c8ef84b72a21077e00b8ab7085e077a0f5d1e924dd077e0ad8b97002e2adc058922314cd022600b8ab703662df42638b5702b62e5c0588a6723be224488f913b0111056e12083e114ce005c55b8b0d01520f445b8926f0f86447c1a88adb171d0226a258b38802f005c5cb81eb2d25005e0588017173613940e487910c3202245868245074e2e3c0c4815b02ba077c11d820118f508ee11582050e320c9a0efc3a7171e022412284e503922c344cd80bf0bd2009c117822703be0c9c1df85ed0402591a00bc089161a174c00b8b230476299c0da843d0492061221ec1b501122c342e9899b013e06a44918b7101b606bc124c15f259e2e3a00bc089161a174c8fb8b57002e02c453340178bfe005cb37809f096e458a044c16d133a082444f8b9b0f0609045cb823f0472299c59185ff0e522e3c25d80892cdd080625c8b7c83d707ac120823d07c2299c16982cd16fa0bc45c784b9040107ae120823d16462c345ab81eb0f2e0b4c1668b391692092421e863111963ebc7c581410ef910f627c8ea48403090411e84f904022e6c0da8b7d05a60b34a5482f1171e1c2475292aa84031e3427285e724aa090411e87c7161a0804b23442f898e2df21a8c5e709b20d42215c1b30992174c258875f1f7910763c8939924ee1d2a1e0c09129e90e866d18dbf042237e2013c3a10f2208d40cf8027230655cc210823687431e4492c952f031a55cc0cd823687171eac1bdcfd908463aa203ac27700e90de605a89ac86c7150c21e436187660ec43a743478c5a10ba199c69f23bd0cbe2e085c509990ca62cb859a86032c6c53b8bed295a2fba001c36100050b9e20e857685a303cc04042cb8c6a1b7a14ac6db0dce2a2a014c029080509e696e84f4839f182c30492dc823f1bacaed411180aa223a034c2ef07de3752022cabf28d900de25b8175146100962ea868c80330dd407980370032011485985232aa64c3409e8143065e438c370805b004a09a414782cb133e4edc22a83a905ce0e641d68a33132654a42304025865e00640a1803701060114aa9930d06f60ea43a8855b165e2014aa4898f0cce4f5c1ee956f004a3ca201bc3a90032011485982d1261a0b5c291808104c6201416b81430ab62cba012d035205a09f40884019808a554c986801907520eb408f40198752020c98689cb05220dec01289d7008a42cc290851f2aa6006401b8111205a3f6c0348f2682231ccc2158bf080d3020c01e930d008a554c859853d004a1aec01b82911396226433a80690fce40741948f7d07e60a547d84037a06e3cb41d48399075a40c480c81811cc500961d6930d06f60a444e58b390106011485985232aa6073c8718329009625840888a53004a086413c83631e5a3edc07d803684f34c341488083008a554c1bd8279206632a47ef4279a61a0dec14889cb1672277c04182791952047213cd30d0522020c1bd8f291fba3dfc4719359203e1f9c1bc83f30fe640444a88fb2839f3fdc6ea86c51ba5044614889cb01062e7c5d189c11c2e2eac73190371e5a04440e78a9f20320e840c641118222132c81b9031206a3cb41d085850b124d5480c85190fc9) (ReplayFast.packedGroup 6 0x1024588405d8efa10147c740398ad2049a006c7950359002e3ea8119007e4df4006842300161fc4044400b80161f5408c842d007e4df40068fb7022a03d420b82010fe208d401c805d046a08fc9a58fe7086a00fca2283130d023c247768f01069212748834039846a03d405d86532696417421e844500723c1ca238fce807312942538143137200e4387851f071902ee11a805d9f92511c781400b8faa0464216803f26fa00347db811501ea002c20b842304021fc43da805d01763f146ed94051f921bac1be856c81771ed43f8803f0faa4df410081190846105c08a800b01ea00342168fb700ba194c9a580891fce111407b80bb023e05f4279800706510226a228f0480bb3f2c6ee8fc70ca64d2c82e8fe7088a3efc1a58f0726d625a47e78f6f023e155437591a10e3614ea006c03f0faa045407a80f3001a1fc408c841700ba02240788fe700161ed407b82b702f903c6a22917681131ed43f887d50232105c01f8115001603d4079805d001a03c47f3808901ef0c4ca22948d050503c6006805d01e600fc3ea811501ea002c08c84170fe21ed4044944505ca0a0a044c0bb0aaa059cb49400d8faa046420b84230fe20034a228f4e801b0174079803f0faa045407a800d02321fc482e84932696108c0449609094a51147a480f1050e0532078cdc70caa0c4c5ce9383089e3d742a49597108620dc46d834504920d1c2aa8a8d0b490226189944513d90186143895680bb03cc01f87d5022a03d4005800d0232108c10087f10f7e041c02e902520ba4d2c32a84a500c203c404489d30d564d0a078d38d249238d2044c9d32a9a15643a385e5058d01869a5804300c2017c228867e80c34d2c04480432c1241742498655038a51147a48ef31eb6159407892af00c256d401587cf137e495a078c4350d5611349a18f3f14263d740a28330811303b4021855506de199c95892af050e25dc359842f17b6024466f89d5257101763f8944501e608d4189823f0d0200fc3ea811501ea041c7f3934b086a002c100805d1e823d842b18349046d01763ea803f022a03d40798107046a417403780f901ee002c41384a701620adc0a1808913720174062935f05c24f940c28a43156606d4078410781e61f5408c841708461fc4791901b046a511c80f40f3807e1f5408a80f50016003408c842d04021fc43df831308ae408c21683e9047e40dc233817121e610b411f9037041a0824a86865f007e03cc18184a7020e39e418b8a2086071004221823f206e0c0c021809b079505c6a8684930802110c32f842d047e40dc1898ae5143e3d1c9ce8f4d2b2e210c41b961d06923d9c0b8847c88cf54341f4842d271a492450f8e3b094e010c18144578fe21f5408c83e9007e105c21687b5062624bc6e68f570802110c7a3856b21fd0fa6211842d288a3d7a1e5c401086a15247388e7d0692158c24e833085c34d2c21a8fe706263c5c78789f305c10ef6076831685cb37141ab8f52850700fc03b8dcb1b8a150c9a58fe7086a0a0c6e142e18a860a0e2b1823786621e7441b961c840310a408c41cfa21a44a492b8ce0832b03342fe819482ab0e7c1e5414b8c7254a205cc1cf119501ce5bd8073156a01945c8814b171a12e40588a65036a580400b87ff08da224c46c80b9173245d4a2582bf059a2cdc7f58b4681732dec0398ab500ca2e440a58b8d01622994b0080170e1202e20a5c073156a02f60af84db031101ce5bd80b114ca26544c881b102962e14b00801708c602f45aa81551722131c3ff8891223e01cc11b8283166d02f60aa9601002e2dec1708b370cde044c0a58b8508c602c453281b117221bec26387ff017a224c44882c110de22ec5a384312cae0f9c1f48b99171a080448642e182962e145bd944b173205545c88a3f171a0ad446b4201a44a1d7c1c38393077a2dba0a5c155016229940d88b7b1722131c1008b9905c22cdc0a5852d002e1bec3ff866f112623643c8965705fe2d1c15f947285c30804141d44b173108065c880b114ca08040a581b1102a22548508b37026205ec58582391642032c072806f2589052e5c88b7b08d611b45b1814b002d08065c8878316f6131c09880b114ca06c4100801708ae22941f38325050611ac5b1914316de033443092b50ebe224445d82e4850720544368d0884032dec3388113098e02c453281b114221ffca8c846d0582224c448870705c22d1c40c911f0d6e0a0c40d817e82f713241004155ac020554b338b3682ab49c40aa8b5504d2005c0588a6503622dec337811300422e64346817b09962e3481895e902d21c9c1cd924082ab005c9388b4702aa00845cc40f181ca428407842eb8bfa1e241de40bb8aaa02ec34182ea839f097c0e78f508813032c1a643df937e4ae21c4c5c513150de657d8afd160e2be45818a2724c101fe385916f23521a54123882b00fd0cf60a8870b030d0cce3ca8efe861f001c2db42eb8dd630842c942d786760cf429595b2856f121420042798dfa2ce20e3c1c7048900a613c8028856b0e6caf3423b819608f457b423789921a8405491fe8307001c15b8605096657cc610852905ae16748a94137896a0f92060c0c10292001c1bc8d7c818301f48a5818500fa1bc40a340bd88ce4b348d28fd08037001c00d40b3847608da036c0652a71009697993d6803b00748cc8eab2566)) (q (ReplayFast.packedGroup 6 0xd944848df727aa404213ac275075a0ea48168e5f0732405c0c08f2884f3021c07e928d26ad09d61d5903284933ca4a9082492691094e14589df04f1092662b82419e52020c514820904ee3f7413e903504d20a8c32a91cb0a423544347414b844e0acc0a5423d875a401c1d8902d047710a44d742378266223a079c9ff269603ca11ac2fd05a60b342e1404584d20112119c2d90fed080e385827484030bec2294187819602640c3880f0536239a0ffce0b29f20d5cb1f41f9804605320f9ca7d14762c2a0f2c02307dd078e1d8875883bf1a7402b41c58816369a0dcc0b12746368487841b7842236ca0d6cbbd010506a685787fa834f18fc6dd419f85220fca0c2cc67197d05f60b08b6082e32c242e98b9482cf191c33941618b12005a0a5c091042623dc4dd82fd064d051615682fd1db5050615692fe826b37543658dd2823f1f4c2ac863a82370b6c0f9405d86be017208cc32f0409045611c8812820f03bc406828482070f4c07c809b029903e631f86ed12ea0b4c93a40f78c7e4a62079c3231d5103c60dc8e84818703f419540bb8592077a05cd5f70127008c8ba40898eaa1d7c312405d88860b5a011c05d0042008a02ec3a305a6017401186391ac6217c2bc8383075e0eac1e78a2b059a08fc240833b139e2f7c04481f903fd0226ab7903480bb008c31c8d631b59008e1c180230c7202c41f2839d059a018a011c3a3016218e417e8245000e0ebc1d5839d026a0f943a980db1c2a18542df8023028206bc04984210712017422486e31a4a0b347064023816218e41d78245075604d41f28e150b7e185406d839d0ea60bf41698089000e02749ff8253129a1bdc02e830f0046024c29586110206213c9eb80052ade41dc5f540b39486298c2648a68811318d474a85b90162001c04480b303ca1dd42bc84cd0e3a14d418a83e481670e0c2d440898af23b642a9953d026a0ed462a405d8bda094c0db819f1a0a02ca012c72b0821004e1ec80130112017430c8639004a3864a9480b9028e3b3c1d883ad04d6591c48d856506a6106c1a840b985b204c409e8a0106b23a02012c639059a0b4c1ec8025002602e402e8241047a0b6406181a50262138c4e983dd27ad004e044805d004a004c1ec823d04820b4c16682d90286050491b80bb018749e47c740bb8c7208f430c8a011236046c135877303c502e605883951abe020490f408985b20094169824107b208f416680b101120e5498a8655025602040a3937324f21c74511408981120f6416c960d1451022602e80250cc20f6411e82d3059a0b6415f80b116722cac5298b2716221a740659509166a022446f84f10da502260588a5300ca2a8c0d880a90f92038a02ec24105a62be4012805d0112090400983d90f2e0b6405880b9199218c4380853308c2135409892f31c4255c422a40b9804a0174169802126e5022611e82d3059a02c41ca8d5f07aa4b7202ec02505a60b6434682d9059a0b4c12083d915f20094044898300ba06ac0a08e9080bb0b6412083d90112260c16682d315f2009411e879700ba35242488cc8811302c416c82cd05a609041ec8af9004a04c405c81470112117404f801716123e4c11d834c8173050c040839519423322044c13101620b6416682d304820f640128013047a051c91b92791f1e18c46a491b30ee648043cb8089064e2f1c3a0818d06f22a7a044c449139e3aba012c2d3048208f43cb82cd05b2001c1ee808901762be440280b9004a030c07985e30e3a176c3158a188187201405c91d105e203c418c40258176090404482d30f2e0b3416c83dd15f2201405c91d1153e08f4012814108ba0afc02e80f701e6030a07bc8050c5614bc7b580c3802e290458440bb804a050404483dd05a60b3416c82bf017618e47fb80f31cd502ee11e824101622ce40a58f8f012616fc20e897c804b02241ee82d304820f6411e8797059a0b6408380bb243e4bcc012862b07a2001416e40bb85b20b34169824107b2004c1ee8107011208f43cb80b1027a438404086e12ae20d040d380bb0c560c440028996804b00944e9408981120f74169824100260f6411e82cd05b202c406183df03ae277486392f30cba201457c899707663862061c0b1000e06a40a386e1034e057436b877d100a2be41d98e192b3a0582044c3dd05a60904009823d059a02c40a08749018602240d384e0811302c43a480c3000e27140d789d50dae1df40af880515f20eccace84bf2c8d004e1ec824105a60b3416c8013002a022409e8043028603dc07c83dd020f2be4650898e81f30054166839501620b64169824107b2004c11e8011011204f402180f702861dcc07c94f3067e26f457c8cc908c2196465040f987aa32846648af881ef050c11e8797068203dc31c927b2a5103de31c80bbaa523fdc37282030466564c0028b390d86374a044c2d9059a0b4c3cb80150112012405882bf048202ec31885c30e7e201205dc049002618e459c823d07520f7457c952913761f1c4be4089876602ec979848108ba04c411e82cd002200541ec879705a60b6405886310b86022440285330ee61c041d88cbd24b21c6c2018e1d08b5022604f808881e71e5c4029399017103c634684e7100a0bc405c40bb87ba090404f823d059a00541ec82d305b202c424893d72296487c618865d1992022659c8b3514a6) (ReplayFast.packedGroup 6 0xeb46f58041076237d40b3801f1bf6022c6d480e7023209a401d80b103ae020c03a8fe704e210a43d48de31be237649b28837019e1254a8087f31086373cacb8293001203420b3c08b075a37ac1d88df5023209a46df803b0162186409a81d7010601d413e82710f52378c6fd8dd9106e1fcc08b4135876204641348dbf010655cc8c1827d04e237ec093cdd90caa15fa08ccdbf07620eb46fa8deb1c9e020a076c3d9068a022c01d8dbf0a8a02c41d68deb284e20dc3f980ed04d201d40418de304fa09c46fd8dd9022e04240eb8df102da0f8a08bc08b00761ddca808dcf0526159420781d881db4d246df408b811603ec1b98deb01f237ec1a28dbf139a020a045c0fb06fa0dcc1b38dbf1bc603b404540fbac025832076cdeb1be6093460b40e79bda0eb418540cf80460e840a58c32815f1514a26836b1b45022e0818dfa810f02c452c8aa916c205ec57f401380265a4a040c5450a7e3caa035c65501620b34a8080811cc9017693c868d22f2081a029c2bf2309011e011823f005900de31c83cf024d005605880150be60ebc11c89f50c7201cc01185c90fee00dc58b8a5916c22d9c2ff966f193a131425d926516ed00de011863900e6577c0b0803a802b008c05883ef004618e43fb814d08ba091403985c91c2a00545d7955b12160eac4928c86802b293c5808c11161100461498c8a801f03b40e092b88007000c1d58f2a8007003c79280191b7e00447918015069e0d641d68f1f007638bc457839907521aec0018f211e4e0ee420393a310ae040c46681671e5900561d480111e46005401b808301fa003c792840d003236fc018855d1e4e50947178ed1022e0e643e6894f1e4100de1d48015001e00dc79240118022020a01bcf2d0b92021c7934011801e3c9400a8047006e3cb421283a9075a3c9c0c68ed1002100de329805d0aba5094717800f1e4a00646df84b7083e05d40c68037159a18341ac85710075011e00a808300d6011c91b8f1f00a600ec0078f250a7e00646df808300621c8c78583a91e4e0d3c00a85c91e5a07843a888fd0e6611d46128efd1de257544ab40878ea20b9a035ce2f1e3e0ea4793800f1e4a00646df834f002a107c0ba818d1599014e00a800f1e4a00646df8f1f069e040c7968083075a38bc029805d87523c9a029c5c9096e1ccc0ba8751031a2b4a00ac3a906ba00646df8f1f00a60c1479383ad1c5e0c840178373001e3c940038083031a3b4401b841f063e250c790914b0b6209e479180111e5a194c17a8183232e0ff2008c5c90cc21ccc3a88ae0801f003c1d68e2e801f0eac79583991e420ea479380191b7e00bc04f80831da2003c0358f230f9a03f42098116801f3cac7908e2f010e00449d19597001e0ee4249803b06ee55ec00a840307fe02c431f820b2c1d00460458e2f1e42021c795802f10b6214c421885510062114458805d01f63bf4200843508863c7c988803b06ee155c1e9957b1e5a00442a380af0c4e067a057cf2b1c5e50f44a08ef904320f840f7408b80a2014c77884ff1e3d017679083070f4606ec0df85171de23bf427f84011e3e10d49879311068a039c01d400f8b62021c183853f005e4e8cacb83b909260174a868f1f1dfa014c2b181bf01f6003c1d387e3086a1902035c5b1010e0c1c017884326ae4e8cacb8f230772124c02e950d1e3e3bf402981bf29fd00de0418e2f1e4e01bc22e806b03f254a410c803680d7020c793841f08ba14c42d68ed1031a38bc017806f0b8a16fc2e38f21076e0c1c057806b1de206ec02882791e46022c10d81fd03f6033c78f835d159a0d6401d88af02320532067c34f1f2e28d2045ce2f005e3c9c0c68ed10b7e171c1db80831e42107c057808b1e3e0d3c56680c387b223ba045c45d0a5201bc1ae808b25e620d2045c521269901ae2df80831c5e00bc20f85c71e4202bc7958529044e4ea4045806b1e3d02be043820903ee02bc06188a10f763c8c13487d12252045c07d8efc81171484294802f00de00dc0c583bf026a585401dc0cf1bee022c04f81931fba008c819952b1e5200ec8168275200e4d4412487f11b5214141cd81b7202d033e04581931fba008c8198f2904ea401c0418143204e108c797403b810612dc0c98fdd004640cc0458275200e00ec2a4809f1f5210a48a688410faa54ac79d8ba48117397c1cf808b075a401a045cf29010608f40458241076240b47278f2881170ec4041902d1f32064c7ee80232066405c69c803f0852238441b883b108622cc99a93210936126462b87fd011615242d893c5289e07c446985fd0e62033c8568139118e22f44199125105248a411292e90c960aa20c9c275200e020c0c9902708460ab20dbc5491082216c45c85dd068a06e20c9c2831cbe064c13a900701063ca4a958277289240b4282839b036e405a141c3b1205a020c13a900708520ab20c9c275200e020c1419027084640cc1d783b31cbe3ea414d800b1082064c794429b84ea401c03a8f28850740cc31c808304ea401c01f82bf016211741d7839d076640b480b8e5f1f520634214828305360a8c1f283b9047e273c15987d50016045c13d80f501fa40d47f3901e8567021c420885b2c625142156c275200e020c4a28f2885470afc3fb429b95a2292431088c7112e4b9c3fb8ace85070ebc041902d04ea401c01f834506fe)))) (q (q (q (ReplayFast.packedGroup 6 0x27201bc09312ee0592006c03904a600343c881630be618e4051803711dd058e19c83c504e904d612a92ba8073024c31c8023007234944fa81968073024c0fd89f50072047c31c848f083100e60fd8039012618e44fa885f2c0224f201cc16303f600e41fe802313ea024c01c8639075e0eac16f8073026a008c06041358dfa2ac41628adf189604d45e092271889058e04985592c021a2201cc02322ea008c01c804702ea053201cc1ff075e18e41ce80391a4a02740c840398c72349401182cb007210644eb9498807318e442f8d25042a058c9a5803883230644a4c41ff93ea07ee0118197805a05d6b00849082cb008c145800d801a028e1e68252801b0ebcb00868d001a007431c82e10b52008c735835b174e3534849400d801a18e40518559052a28f2051c02304a6285c22586390046028c0068ba104a6285c01b8333242d028e0b28253079e028c043416584a60f3c05183ab0c720ebc006802302ea272c0fd8165092105d60518253079e011c1d58639075e0ecc0068ba108ba008c01b8e0f032e28940ff86b504f605d456380fd15822aec92d8ac48147011c1d783b30046028a12fc9f5059507ee0fd8ba284a70b84129825f0126098c31c8d25001a008c10383ef08320df44eb86ad04c1098e31c87d30ab20034a6d84d70d15097e4fa863905c2081a129c253001a142401182fe84a70b74006825313ea024c08f4253801a117431c85c900e6094c245810084a7008c1374101965a0abc6088b34801b003408080231789003608086390b5204042a9863904be008c6a0800c8203097c011810104de094a12fc023005a27d404988e882030b9408082632a02097c31c82d713ea3494178c3af1a09040608082e780460522172c02325010b8601187f685bb18e410342db8a6e23ba16bc023005907ee5f8807315862fb491381fa858b3d645bf90930d8e423215ec4bb2419047e31c811e84b342dc0cc9272810f021c5b3423f873a018a112c0230bc217c41128259047d00de30a80db006d0a9e0018f1c81bf0bec06580de81e311b40a0407580ea3c9c13b8fda80eb3b2c74780751d5102c6153832d01e100460588010800f001c7b44037816200da159c0b10bdd07ce05881f2822b02c408a400d800e0032059c0b1016504de0588136855b02c41ef4029816200a2154c0b123190a8e05883c0853702c4213407b800e01ea0e6c0b103990a0e05883c284ff02c418a4279800e26ca13ac00707f5037605880dc849f001c48841d78162075a126c0b11bc9092605893e8848b001c4d642418162289a11fc0070d6108f605889dc847702c44094225800e185a10ac0070b79082e058956c840f02c41f241fd816224b20fdc0b114ed07e60588a7083ef02c453f41ef816229ca0f2c0b114dd07860588a788057001c01541d98162297a0e7c0b114a1072e0588a54838f02c452141c1816229b20dcc0b1150906de0588a86833f02c452b41938162296a0c5c0b114b1060e0588a4a82cf02c452e414181622a4a09ac0b11521049e0588a82823702c428a4119816229d208bc0b114c503f60588a4481cf02c453440d581622a72068c0b1148d033e0588a4c811702c454d406981622a52030c0b114c1010664685c117fd00e631c87d3073a12b2008c0070212197c06a8038801300ec00f80190106002400880411e16367478e86cb007e0d4c1b18ef10106006478e803f0a860c7441c87a1078e017c00c8f1d0a86079c2af85908083020c008803b0032151402080611fa61b2c13b824f0fda1fa441287a1058a2b9c1498fff0d263de49bd8fad07de24a2030c083007a00ec2a2835308ca108c18e88410fe2018404580690d923eaa045c6390162071c02340698212085402f86390ca601a4134938d04120bbc3e98043078e14e2034c21519010186a17826904da0fbc0e74041a01211947ef401180760064058802301024024795804106a6108c18e8837108220e43f987f10f4200447c085650b1e0af4a178619041209a413882451f6a086ca2a910c8023008c7958019201201843648fb48013020c01d801f003259f404580fd00d2008c04090091e5601041a9831d106e1ff43ce881110ce033c00890130ac60c2421b8fb506620fc414386550282500c00485192852086c08d8f9a819f00ec00c802320120d4c7958f81122a09fc80982711e1a2a5c11a8fb48023008c893869300223ed2034c083003e006401d808b01fa59f403486cb019e3c742a1803f06c63bc41a9831d107a21ec8ad84791e3e10d437f40cf8a8a2742034cfdf1e16020c00f80192cfa3f4c01d89eb19fe21043f8803d26a60ecc03481ca811740848008f23004611947eb401f811637ac00f83ab1bf1007e0458deb073237bc00f8da3019e37d40c08dbe819f022c1d48dea815f16c441b883b108622cc1c8944f09264faa045cdbf003e022c1d081e5175d022e189801f1b46022c01d80af0fe254844d78da9019e37d41d7839b0a0a37e40db8dee819f10a4041401f9b7e007c10483b1075a37d46f5823b0105007e058813503ae0eb46f5808b007636fc2a28041003e0c6c41b87f3023209a4041807504fa09c46f18dfb1bb2004c08b401f9b7e0eb46f58041076637e41cf8def0b620ec46fa811904d2059c00f8dfb019e020cab9918304e2049a067c3b31bf20e7c6f785b11b7e) (ReplayFast.packedGroup 6 0x449402982af12ba258408c872b22ea03f415f8239079a1b5476a81011622160c2c38663126e44e208cc15f167608e408c415f80a62be209dc5af0e121c3487a41198d3a0a4c35d8b35036601cc2639133112222ec02993c3040609345948b1112ba258434f40fd966a11b434e86bb036601cc26391331126236407e866904c21b3207ecb3500e61e2407e9467057e45d459d40fd8d760982029c0732c022ce459a82af00a604ec22e816f06aa0abc59a813b08ba0464029816f026a032407e85d1268a014c157815f02df02a4551415f966a0abc09d845d25ce225485080fd023204d493780c7216a01dc3d787b110861fa49cf953302be38c41cc8e3282bf0eb41cf8f308277014c15780fd2c022ce408c85cd0ba22cd4006816f25ce2254850805706aa04d493790b5018e03244e9815f268a01dc09d934f0f5d057e104821682770e7c8214057813e274a029c2af00ae580459c8b35001a04ec2728e110cc2460c92c805302be11744cb829701d611620afd60116720984ac0405380ae13940c481591c2202d409d8661166a0abc0da960116723a8c003848500a62b6459840fd80ae580459c8b3503f2063407e81b302be0db20c6c11900ae580459c85890412003409d84e50392040c0c6952f18ae1e440cd41f9966a015cb008b3908e216240da815f0321015e02b8b3a823304640b7d60118a1046608c8157879a040208cc119096e2cd400681572c021d44330816f04c207bc3308b39166a56042368bdc82df580459c858908e2188446088d90da6057e15f917482af015c59a81f716ce580459c858908e21b6208cd60102322cd415782612229046659a82af2cde17f405ec3cd1659015e02b872b017a0aba02bc3cd02320f34395815709c205740af805682332cd4215872b023203f42fe8d8b09c222fc0ae815f117607e415985b4817b2cd405e84b7241902f60ab818d017a081c1dc8b35001a027c1d6839f02de12ec599416f8ba61e240da84b1222a41e493990a520b217e40639543282d02f605e815795462cd49138b3a80af2cd402b8be7057a2f9202bc5fd02ae231c02b8d8b17f1055e59a8789036a225c25f850080af03342fe8b350f1206d441788c71b164b6c31289d913b62f542e885cd05ee055c38a92212222015c107864b0ac205bc0ba80ff0a3a1afc21c82a50d490a5e979846881df1c2c0a882f7052e0a7c14c80ef29b90a5e38582f701320b5c418829725d50b6e079801e85af06c419e42cb843607aa0c3d41100a2283a008c5ff01960bec0088186858f17fc17140f381e600e47ef40f381e60e0401d40f39e160d14037811d06fe0e2c1b480f31ee204a47ea40f3841201bc20a80f305dd0b16037837f03fd0a763c281950d9648ba08fc4dd0736047c38c839f079a49f2125c2f3133d05be0b7825282e701cc6178c472ca605020b7c1f717f6594c5f3407996ce174c039404d91b621043da817302de01e402680768383070410f4197832e0a120dec69d294a224c40f81b505820644155824b0b0606f206fc7892c32225446190a1111e20a4892889b02a612f40da85ff0196037c1429139293622dc97e93db009e159429f802e852b0f345b6416182c201ca0d4c5b1289e06a487641fb841207aa009c01303f50a360098d5883e7004c0f94073802601ca09bc013026d00a600980288517004c585428380260a0a13fc01304fd034e00980d284f7004c7d2427580261bea137c01317c10996009956e84c7004c3ab40d980260362130c0131a99097e0098974840f004c103425580262b1a129c01317f909460098af2849f004c5784245a7321e4416688ca847f152487588e081bb03744de422586ae00ea10fc0c901c902ee5f180ba842f0a8c70c41e3873e078a10ac6dd267d07ee2d481fa83e30e6c10f40f3ad260e7c079801f03e24d7c103828d0eda0bfa0f8c0f3003e0dfc0f841ff86f604720f8c1f1003e010c12241f19fb2023c046960110d60c32079c01f008611440f883d707624bdc00f879305a2047418980f303f755bc01d41f18136007a0f5c01311dd04767e9811d003d077e13495008383013c02892d483570b3411c8c5a832f0144017408582461282017c5b3010a00bc03b84a10f5e1ff444e825103e106469ec94970ec633920bac1eb1ae1059634f850082530d2409441638d8611ca074c2f12731025604a80e882771f14ace411f8f8a1f1a083c0930f8d028e10988f6813b18e442f409385c20032023c265064d00e61eb800c806f452423f401585f2077a008c2fb053a0a7c083400d8c720274006855305da027401c8487007200342a98639012602740088ba10bc2093c011894124ae0b1c081803724d10046006809d0126097a006c09d001a0824049811f004600e41998011008e008ca964011801a024c31c8209013a004401c400d813a024c01c8639001a27d4008c483023e1062006c3ab008e18e40518217002a081c01c85e10be2093c10b8047001a18e4011823f044a04ec872857d08b6012400840a3813a00e424387c5153e028c0d981b10381028e04987c5157a18e458585c901462ec45da8bb7177219a40c240a3813a024c08f87c5157a117431c85c901462efc1dd8bcb179a19a41d7909281472c2c0b0951c813b0b5c049863913ea00e4173813b0356008c04e82c70bea0b6c0a6409d93ea)) (q (ReplayFast.packedGroup 6 0x9a41d681fb008e0dfc05883450436024c00586810192246c1358a0106364d2441b87f328223ca2064c2d503f608240078027045208ac048820526e20272063c2fd00e9009e104800b004d02d6104804703d5009e0f584e5004d021e023800b041238548b08f7a80e319f4737406d823e13941b883b6808f019402380a30d76015eb06803a808f01b403c944b00da01e48ba8029031601b403c802116c225cc103800b1c2a01cc03286bb2c1a086c04982bf008e01c402b813506aa067406380c9216a06f41668b3c80e300844e1406d816a021c01480650d7658340368aa9007601c4132406d80ca1aec036408785a6021a05fc2d3005102d605a80bf00ca01cc3c280930016062c06b80210f22081c5b08e1525ce06d40f48893111e537c46c88290ec61b4433086f301d22d7c9108b4c81af02d405f802900ca01cc3c286bb16ce19ac1fa80d3079e2d6496d88c1043a22fa05fc0650d76002c6998e38810f021c01640b5816a021e03286bb2c1a002c0438e152cce081a05ac0932051023ea08821f1f85021e047845d008e0afc05a807300ca1aec10487f722ea01e45b080d3010e547425b9184816b011c15f808f0452019410480b5075a003c8c589cf191a21ac2948a38816b028c0498dd281471aec0b040978126002c1d08d9f030e39ec7784047811e08a403286bb0016011c166962d12f649c48a240478412023c115822900ca1aec049800b012e1e9417e82d3071210fc01488050e02012c023925d040e273c13f828300be1f1c04340978452024c1048dd5001e02ec180816a811f08a44dc81a50412050c00580bb012e149415d4065ac02005a031c01901260a9c72982112011017e00791d0805709dc041400b801600ac049952880970084246868c8057082411381ea8017002c1698209001607ac11680a305fa08bc380805f0216052c1d68103011e02fc349806305b200ac124877303cd00ae01180b51402246c3408065040e0e143d281590056012c9a240bf859a002a02fc2870a35002e104800f22fa028c10480bb0caa017c08183ad0fee0034340800f123630ec0418a01016a236c4208827017e09a4005816d03ae099c14982c2817f003c98a82cf1bfd02ee144826d0051017e104800f0146017c61e960103d645d41bf822d02920f1c7369617051235e205aca01044a246a015c0bf016a00aa051c20903d6003c117822d013b05ac17e8005017600a2047c20911a20e7c1ce952880eb45d4aef816e801f063404e816b001e0f5c04781e3076207ac0ab8249075a0dfc5588075005218dcb008c212456035c0f38d9105fd02760ab800f07ae078c1d8815f15620b4c7a18028801f07ac0c6809d03c6023c00780fb02ae0eb41d883cf010e2ac4770409d81b60c94047800f0492055c1d6809f13c60cfc8b6809d074a01cc0aa80a31572071c55587810ba63812051c0730146057407385d317e9057603981b11bd22dcc40e8b6a82ab01cc54f8f93160206c46f440db811e003c0ab83ad013e036c0aa815d15fd05560aa815d82ba069c4e7415d8fee081a0aac0a31551036e30a80db02a9028e0398b5916ce37840c5408f814605740478ed72295066e0aa82068147028c5c380a3029a0ef4b4682f28147063415681d705a60b34014815f100a1974051823482bf0b4cb00815e832308a40f5418d87624a8a0b7c68d02d7272c148802882bf1a340abc71d0f220d8209dc1a1257d040634d84630e2503f695a88911176223c41484c90e161f5c975915102d600a205ec2c11da9014e1198021057e00a4166805308ba141424584811c261a3405e816100e6005ca5a8ead194a3b0c1d688df0226417c43a8b7523ce2d0205ec23300421a340148b67253e099401d4053836208cc010806f005234041eb84d31d1624e434682330042005ca5a8bb316ce2d6c4328b5e80532cbc02983d7165604040298233167211bc0148589295202f4010868d1546583426580fc8053014c03280530466008412994a90d1a1e6412a84cb0052142c8c480530466384c13090928053014c282802104a608cca54868d0052014c11983d72a2a58341308e7c8053014c11980210a0a094ca54868d0f3207cc11c83d71d16134c1e780292c1a098459f41198d36118ca67410180a6008459d40fda126141430140bd80ca014e597805302be0074551405380a6580459c4053855e2cd403984c701be11b402980bd0b0e19b4ac040df8b0617ec9ef4053966a06cc03984c72266057c4b0895d112222ec0298203165208e434f8b10817b2cd40d98073098e44cc06f896112ba11b435d889511864284447887f10ba014c07e958104c2040408c85d911621e7442180bd03660bac6b8913524de2fa4988813b098104660ab807282032cd403987890bf2040431140fd898e198c362911527be17e487a40df82be0abc0398b3508da06cc0c885870b0603f4395836d0d76131c89988951186224c46c878900a625744b0826101be198485487630d2e188c87a81018b620bac05e40df92c225743c88b3500e6014c00686f31666037c11c8b1081fb2cec0398b350366040407e84c72266223c89293c30d2a1d8c593812f059a0aec0e8823911ce2c42080cb3500e606cc1b680fd03ee07940f78669059a0b1456c911d03c103f60af8073166a06cc263913311262364236869d111e) (ReplayFast.packedGroup 6 0x1cc2ff8209068a032c01784c9256a03f4b37912d116e223c2e580a700a201dc89287af22b2088a017c073019606ec0d987890bfe0d1417d89a516961a740ea81d3010a223c44a91251052015485088c304460224a4d80e525fa161c017408580e60d6c8ef407f836601cc2ff834500fe032c4738809101a449440f88970f9222f497392b52936039448186cb0d7e26944d08b4b0142029c15581c1010901fe03987890bfe0bec07380b303961a7404f888f224a04cc02a8221033e1c240f493c700c101d603980110f1201a42ff801d05f60b3403f96010c6e0bfc00b876b19ae074489594eb00ea06cc05680e70166067c0ec8fd10e161a6c08840ad80e617fc473880d112e4ad41fb8b8880eb01cc2ff807480ff0b340474075838e2abc473920507ed00460348b9500220b34047812f059a01cc3c081170196007455985ff05f618dc17f8b530ed601fc15c81d1048e0a1440392ea8023045c0398b95003a2acc3c081b1019617fc5a2807505a60bfc0088b8b01ae2d4c5a7815101de02b206bc11700e607d412e95e9278e096c0f4800722724474406833710660e1c1c980d6802301cc3c081170362032c2ff870902a60044056c1db01e644745c14075968a045c0398b95003a2acc06585ff005201d4b008017015a1c245c595e903e22a3a056c69d00e62e543c081170bfe0bec00080551016239489c915f03d24f1c558407580522d140398b950f02045c0d88b53169e333407792a70a5a2e0a00ac01d07ae0034034917528960afc1668015156601d45c5871b09b21f1a03ad601002e09d45bc81530926045c0d880cb168a1a744c68989005201cc2ff800d05f619bcaa8811324c22d4c9cc803703d244e41008809101a202c091812511b21f6405686cf02f21c3438885870b061d7200ad175059a0afc1eb960104ea005c3c8806900e617fc00e800d05f600540e381cb03661a7403a809f1126223c46c80550e061d2c0b3866108da42a203ac4b7097a01d204fd13300e500568ba82cd057e580400b872b00e601a406587cb013e00541829229079a25e204fc073037606fc4b282851042547a00ac073036a512c8ba82cd07ae580413a80170f2201a42ff800d002a027c0858de72cde0c3425b81312bee53941c783da802b01cc0da80cb2c02005c2ff80e3026a44b43e4846d096e2d0408387030029042eb008209068a027c08584b7020e1d4438b871b07b649747d3410b819617fc8ef93db116e223c29f8583224a20a407ac1972271037e16680bd8052201488681ac816f0bfc6e8802d000e07d401840af83d64874294838f043202dc0038c3c811f45d41508d2f243a58046bc816a80d301a458f83d700d22c7c1198057162d01a658d80691542073c0da80730f1207ac104895512b2131c2808895112e428405782692c02512c00b8b2508da037c07e8669030a2c54ac085cf0b96186c31b8b13002a1c243828881163a22743fa81690fce023c51b93971de102be0e78073036a1e240348aa1098e140444988d910de13e40f582090052044c12c9601014e028400b846d0cde560405e8433086205842c38b1306260c6c1f38b172cae0f343468b19122e286c05782ea81d30dcc07d40db84722c0a06cc0d30075035e9018b6c80a700ec00f826f00a6062a068d60100ad033e05a805715fd03261458b091f260bac58040c7845e3822055d6670051028e58782391649015e1a280170146015a052c0731f262c245878b030cd25602018c03102d501d6105810680d300740f5403191ba02ea013c09304121214018800f091e009ca948dd505fa07ac16982cd045208ac01487a5000a0e247044027857e009c018848511ae0bfc3b48209001e024c1bf918b05e60dc47d3402780620afc8ba807509f2121401382b509cd010617e82b0806301a42428093001608241bf8345091e512c01480ab020602940f582cd04364c5421d8a2900820fe40d1808304d628040188186808301a4a2580290156040c10480a5059a4c54514848f090a10ec0f5821b0f22024c005837f068a1f1c38b871b24ba02c4063804104d6061c50040c781263e9ca9440ab80d20294a2580290126021a052d17500d1021ea6a8245100901a6039837f090a01d424780c701b20d1422e80c9010e07f406a8069036e0504487869b02a2224c90392d3236e21cc05280ab0052043496281210882077400f408788ba496c05481350332033c04392071635033e27c920702e503260138ab8818f009c22e80730ba6031c0648ac9030647dc0da8b1b2cb2021c56a40c9a55a131406880cf0e1619a41f540c78ba606cc91381ed0ef2049c33481b880eb019403a848b018e01cc1208090818f01cc35d807509161214049845d022e2e0c5ca824101521a6ca258b790052044c33780c72152237c3ec817f02ee12dc0a895f716a5031ea2596571ccd024608b80a912460a5203ac48b1566009e05a8075004e0dfc169882c804f01d40138093041202d4a9481fb045208ac2f5805f013901d606480c7005207ec104800f004e01d406b82290456024410280050b8a085206bc1fb008e0dfc0498a01001609ac1d6891b01620d1410d837d0d020c6c41b9457007503260fd8047068a082400783ad02da024c13482d50192040c07b825f051e05ac5728c8d0592246c0418267262e03d40d68a1c8193))) (q (q (ReplayFast.packedGroup 6 0x14001801905d247441348805059a3d4200cc06d26e5001605f826900060064002801f145e0b3416c914b00360624299915708760fe200fc35d0969001617e82cd0009006626f8002801f002477b8efd1e8a251c7aa400b835a036c0084005828e04ac8a5921f017e09a440280050cba08ac008400380060d140058010800702fc134800f0006006440282fd0dde1a343a082cd0dde1ee424280c6801f02fc13480030032201437780bf04d2000c00c8805090a003a00cc145045a08bc020400f859a10ec29989331fca00dca978bc700cd000e00482cd0036000c884400b8436003c1d680b10015003e10d8d9f0017002401d801f030e3bc2004c00900460122004c00f017600241d6800f05b20b4c02b80291dd200ac2a89521268a002c028802e8013003c16c82d300ae00a4004803901f23a8484b80192a4100e601c82d905a60024014805703d6086c023800b009d002601c80cf07ae00a402b81eb0436003c00480e906e2342c66492f3012e117a027c00f0012367c685802b030e00ba01cc001007100ce8ba8032807300e4024c00f017500e61698039005200f41048047801e247a01cc2d9047200a401580e9007a01cc15f8209001e002403485ff1a161514a26818b002e1fbc15087b312d2070c59e804f0d3a090a018c2370a0500be00780608057002400f4019801e3fdc1088018801f003c1d6802b005e1954007960124b900be015816b004600a400780831226552413e83a91e860604140402b85a6003cb00944b179205aa007c02f001200ac0078031008e009c0a69601059a097c7324031801e00acb00810300ae00a40b586270c024a1c3d5400f85a6003a015c02f001200ac0238027029a0bf416982cd1d0e184c30a8342805700ac01c803100120b34b0080570092580406782cd0caa357c98a84a91cca06448b285ea809300a405e805880630b4c015c02b001f00e41488655005e002491592c5054204ac09682ff00621da400780491b4900e611c802f805e015401c80750206037a03ac055005200bc01c81eb010600ec08982d9003a0044137403983d6082402a80290072040cb00860100ae1eaa01cc02f028a07ac10480230d020344004801f0f5600e202cc7ab0c010156169802e807322147bc402f82d6040c3fb960122ea015c00880d880570024014802b003e3f4c01d83571d1900661398fb4801300641ba805900320dfc01c8011047200241568ea309ca14ca004c02f0052016400c803900ea3ba41bf8cc902060d140378083001209c402a407586fe195416c8011078e01c498a847f0d1900e602c801906fe00e41a2802f005218044029549250e020c3d583c7002209f410680711f39016600c802f005201bc01582da80ab1cf472340018472000200cc01900ed00f616c80568033006401e8055041200bc014805900ae548403a806b1dd101d601786010051016616c803d805e01541048029005600f202ad60102860824017806f00ae548408e80551c7100f6037811d03fe26ba017c2d300ea0dd403a802f0186086c1bf8bdb2d0603041a282692692026c01c868100de0b6c1eb886b06d258041f6801700fe046c79b86cb002a40f47668f8700b200f40c7407faa064e1c799402f805e01d63fb807500ef5804067407580e6512cb008057003a08e45b380d303162d8455482c700d1018e03192fe80e308a422389bc80c30184041406385a60bfc3b591c104ae1da4a74812f012602ba030c2711ed9015611c808e806702d40398b6103162d9c554896f12e64ad407e80331699013611c8068806708e434f8068805f0dfc1e380b6802b05b4104805503ae00bc00a80b5004e003400780332c0203dc12f8c8d07620e7cb238ab122964bcc8b984ae8067015405a8027005e013409b8325009a005405a80a9036201cc019817502f62dca02ac04d005e005405a8027068a02a40058209001a06c40f5814d04360afc4e9849f0742014402a89b11ba601cc01985651f8605ec3fc87f316e6212c4548de902c6164456c910680ab002c006849f00a203a40818ae51ca60d149a2402f805e01361e680b4805f01bc05a83450152002c00681b100e601341b4802f11f6174c49180711c8100be017801517290136039802f00de00540548209036205b400780431dae08f4046804d180e30dc17b8151019a03fc09081ae809b02a407087c9118e002c10481b102da23ec6c580690bee0732019c091172900be0378015015206c407090a1112a580413d816d06b5005600a800d02da4e6401794d5041205ac04e8191055a54a2017c015001a4e6405a802729aa487c04e4015820602d40548209001a05b400a944b005200bc1569174805f00ec040816d04120d1400580ed03d6086c041810f030e338c13582a31ef20ec40268f7c802b040c05a80a9001a002c24f8dd3068a08247308e2f0186086c00a83a10066061a00ac36900c604a472a401183d6000600e820907ae0d140348073002a00443c48075005e071c55c893512622a940da9601002e0004553835b02c9000634e81b50bfe032c3c482fb0e1604cc0008139029e02643e0880b0b0e160c418949b01ea0392017c3d7002a01d400880692c0206cc03987890bfe007417d8017005e039c05981cb0d3a027c4479125026601540cf870900c24f1c0f4924f079a064a017c01d00fe) (ReplayFast.packedGroup 5 0x402280a3002e12140128049007219a4262810102321b040c2801d0c360f340188047005e0e1c00d400180020b2a024c0010149011e00080c8808b00040674043800205c2020c001051500fe0008044806b000401a40198002006201ec0011f2500ee0008b0e80730004582403780022f0a019c001179d00be0008afc805b0004580402980022c22012c001160500760008b06800b174c0024001ac02000400e8025007a0b440268039007605aa00ec057005200f4000801d006500a601e814d004a00dc0b54025ac0200f405d816b0156000402b8073009a00b42ff845d05fe1dac01f81e904260104984813f00520aec01280c50446203444b802f096e52545b0402f801a00bc1db4041800254b201fc2ff0eda00040b580bb0caa003410c803f26be03ac02d819a807f0bfc3b4918b24560a84125403d8046000c00080fa8077077c136403984d2086c04740298436018c014403784d2012a017c21b012900ae1348396804b086c3c5402184d217aa00fc2691cc9006e7588028803309a47214013a89600a2004c0091ec9003e0048f1a801700247ae400780123cb2002c0091e55000e0028003028602fc13482d9000e0084008806b2a723322003c2cd05b214cc00480050006050c05f8269100a44340e28012800b00f400180bf000a001c05a9601003a004413181a11451001e0028003017e09a400382cd05b2007402f8512800f002403c8f2a800b02fc134800500060b64003800b001d004613480868017002439580b5040e0ea41cd83b900160a347498e8503523a22007c009000e000c16c82cd017e09a400280730f8e02e43a8871b262a28a40be826f16be12f47934007800a000c16c80d8800b000c05f823304d2014a001c0bf0006001417e826906fe04f4166801b003a01f4751805f03d609e427282310a66232c402400580120064001837f000a26fc76b823900860aa405f8269027a0b3400d8007035600442998d4919923c74004872b137e3b5c104804305520bf41a2836907620e7c1e6952f24b2020c08a815b007e108c0078efb047d00464028105079a08ea002c003017e0d141348019003e1a1416c801124f200940c88004804b0b6493c85330d0a001c16682fd04720a6c03d871d137a037402e83c902120cd47044011800602fc00c82cd068a09a400f880500e2004200fd52904322a7c16c80091a6e09a458181131d263a1473f80252a0d00661ba8002801700247b28f3903523d2a002c20500f626f2001c005004e02fc134800300320eb400586ef26e6008426e813b145e007400b8b0715fa2c1458488711605002e4028027056e002a00cc0bf04d2)) (q (ReplayFast.packedGroup 4 0xc08180010cd6001a002c093001e005c1eb8093001e000c081800100220024049800f002e009c00181030002263c0098015000a002c00cc093001e005c1eb80190012580400a8013049d0066049800f002e0f5c0008009001e024c00180050206580400a801300222bd2009c00f059a024c001960104be040c00087db23922012007c009001a004c013800100ca1aec0a680f322ea4a04015400d80e60024049800480130024006802307ae005a006c7f70013003400996010032000c08180090036003c4f483670069003e006800f2c0200640018103001200a400d803308da00da00dc98f0001002600680090033003c8ba803a802f03ec001400f801a0004b008013001e005c001810304be0b3400c801f1009006600689490005005e000814d01e60f1c00c400f801a002400996010e56003a009d6010089003e000837f00420a8401f8019001d000605f800080173e3457740098c4e000a000c7f7000202d4013814d070202d4013814d002603cc0379601016a0034039801700161b2c00480430ba60f34073819516e5002e13a8073016a009c006800b0086174c1e680e7245e2dca000c001005258040a6806f008200f4022801701e60a741e6802c8003004c01e80292c02117402081b525ce224c447887311b221fc020878908ba) (q (ReplayFast.packedGroup 1 0x5c01380032c02040c000898f000a0354078808a800b024c007801707ae006400380050012024c00780030206000400a801300220942003c093001e) (ReplayFast.packedGroup 0 0x93001e005c00683d70126003c0018103000200440048093001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29179 : (runProg 6 (evenMask 217) (s29179,get4 s29179 0) p29179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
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
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h74 h76 h82 h84 h88 h94 h96 h102 h104 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s29179 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,(R (R Z7691 u30 30) u94 94),(R u1 Z3 1)⟩,⟨Z1071,Z4568,Z1071,Z1071⟩,⟨(R Z2133 u106 106),(R Z5665 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z2824 63),Z6844,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z190 u84 84),Z3735,Z7833,(R Z190 u84 84)⟩,⟨(R Z1311 u30 30),Z4832,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u76 Z2275 76),Z6052,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3002,(R (R Z7041 u74 74) u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z446 65),Z3902,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1659,(R (R Z5200 u20 20) u84 84),Z1659,Z1659⟩,⟨(R Z2478 u40 40),Z6428,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3123,(R Z7218 u82 82),Z3123,Z3123⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4230 u20 20) u84 84),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u104 Z1863 104),(R (R Z5298 u20 20) u84 84),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2647,Z6660,Z2647,Z2647⟩,⟨(R u63 Z3266 63),(R (R Z7351 u30 30) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3577,(R (R Z7721 u30 30) u94 94),(R u65 Z27 65)⟩,⟨(R Z1151 u24 24),(R Z4664 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2150,Z5784,Z2150,Z2150⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6884 u74 74) u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z249,Z3769,Z249,Z249⟩,⟨Z1355,(R (R Z5058 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2319,(R Z6124 u74 74),Z2319,Z2319⟩,⟨(R u63 Z3036 63),(R Z7097 u74 74),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z512,Z4012,Z512,Z512⟩,⟨(R u102 Z1750 102),(R (R Z5219 u20 20) u84 84),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2526 113),Z6492,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3163 127),(R (R (R Z7240 u30 30) u82 82) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4249 u20 20) u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u102 Z1955 102),Z5332,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2694,(R Z6714 u82 82),Z2694,Z2694⟩,⟨Z3320,Z7449,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,Z7740,(R u1 Z45 1)⟩,⟨(R u96 (R u88 Z1223 88) 96),Z4728,(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨Z2214,(R Z5846 u106 106),Z2214,Z2214⟩,⟨Z2912,Z6930,Z2912,Z2912⟩⟩,⟨⟨(R u102 Z293 102),Z3828,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1398,Z5088,Z1398,Z1398⟩,⟨Z2355,(R Z6188 u82 82),Z2355,Z2355⟩,⟨Z3080,(R (R (R Z7126 u30 30) u74 74) u94 94),Z3080,Z3080⟩⟩,⟨⟨(R u76 Z601 76),Z4160,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1815,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1815,Z1815⟩,⟨(R u49 Z2543 49),(R (R Z6532 u30 30) u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3209,(R Z7261 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4348,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2004 104),(R Z5401 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2739 113),(R Z6754 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3392,Z7602,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,Z7768,(R u65 Z118 65)⟩,⟨Z1283,(R (R Z4779 u20 20) u84 84),Z1283,Z1283⟩,⟨Z2244,(R Z5964 u82 82),Z2244,Z2244⟩,⟨Z2965,(R (R Z6990 u30 30) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3866,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1469 u30 30),(R Z5177 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u102 Z2389 102),(R Z6232 u82 82),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3106,(R Z7162 u74 74),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4199 u20 20) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1847,(R (R Z5273 u20 20) u84 84),Z1847,Z1847⟩,⟨(R u49 Z2596 49),Z6583,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3239 63),(R Z7287 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z964 u84 84),(R Z4444 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5559 u106 106),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u102 Z2789 102),Z6817,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3464,(R (R Z7642 u30 30) u94 94),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3539,(R (R Z7695 u30 30) u94 94),(R u1 Z8 1)⟩,⟨Z1076,Z4580,Z1076,Z1076⟩,⟨Z2138,(R Z5761 u106 106),Z2138,Z2138⟩,⟨(R u127 Z2840 127),Z6851,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3747,Z7839,(R u1 Z211 1)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),Z4879,(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨Z2285,Z6071,Z2285,Z2285⟩,⟨(R Z3012 u106 106),(R (R Z7045 u74 74) u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3946 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5204 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u104 Z2497 104),Z6448,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 Z3127 63),(R Z7224 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u94 94),(R (R Z4237 u20 20) u84 84),(R (R (R Z720 u74 74) u80 80) u94 94),(R (R (R Z720 u74 74) u80 80) u94 94)⟩,⟨Z1887,(R (R Z5302 u20 20) u84 84),Z1887,Z1887⟩,⟨Z2664,Z6675,Z2664,Z2664⟩,⟨(R u63 Z3272 63),Z7385,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R (R Z7725 u30 30) u94 94),(R u65 Z32 65)⟩,⟨(R u88 Z1158 88),Z4680,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2154,(R Z5818 u106 106),Z2154,Z2154⟩,⟨Z2886,(R Z6900 u74 74),Z2886,Z2886⟩⟩,⟨⟨Z261,Z3793,Z261,Z261⟩,⟨Z1364,(R (R Z5063 u20 20) u84 84),Z1364,Z1364⟩,⟨Z2339,(R Z6132 u74 74),Z2339,Z2339⟩,⟨(R u127 Z3049 127),(R (R (R Z7107 u30 30) u74 74) u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4032,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1782,(R (R Z5223 u20 20) u84 84),Z1782,Z1782⟩,⟨(R u113 Z2530 113),(R (R Z6500 u30 30) u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3175,(R (R (R Z7245 u30 30) u82 82) u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z750 79),Z4262,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5337,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z2698 u84 84),Z6728,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3325,Z7485,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3647,Z7755,(R (R Z87 u74 74) u82 82)⟩,⟨Z1236,Z4758,Z1236,Z1236⟩,⟨Z2223,(R Z5850 u106 106),Z2223,Z2223⟩,⟨(R u49 Z2921 49),(R (R Z6971 u30 30) u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3832,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u96 Z1421 96),(R Z5131 u106 106),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2364,(R Z6196 u82 82),Z2364,Z2364⟩,⟨Z3088,(R Z7132 u74 74),Z3088,Z3088⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u80 80),Z4172,(R (R u76 (R Z614 u74 74) 76) u80 80),(R (R u76 (R Z614 u74 74) 76) u80 80)⟩,⟨Z1821,(R (R Z5245 u20 20) u84 84),Z1821,Z1821⟩,⟨(R u49 Z2547 49),Z6540,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3224,(R Z7267 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R Z886 u20 20),Z4364,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u104 Z2013 104),Z5412,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2753,(R Z6760 u82 82),Z2753,Z2753⟩,⟨Z3397,Z7620,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3701,Z7788,(R u65 Z129 65)⟩,⟨Z1288,(R (R Z4783 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2250,Z5991,Z2250,Z2250⟩,⟨Z2977,Z6998,Z2977,Z2977⟩⟩,⟨⟨(R u104 Z386 104),Z3875,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1492,Z5186,Z1492,Z1492⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6256,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3110,(R Z7169 u74 74),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4204 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 Z1851 104),(R (R (R Z5285 u20 20) u84 84) u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2609 49),Z6595,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3248 127),(R Z7292 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z1023,Z4468,Z1023,Z1023⟩,⟨Z2084,(R Z5566 u106 106),Z2084,Z2084⟩,⟨Z2794,Z6826,Z2794,Z2794⟩,⟨Z3489,Z7649,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3553,(R (R Z7702 u30 30) u94 94),(R u65 Z19 65)⟩,⟨Z1095,Z4632,Z1095,Z1095⟩,⟨Z2142,(R Z5769 u106 106),Z2142,Z2142⟩,⟨(R u127 Z2849 127),Z6870,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3759,Z7847,(R u65 Z226 65)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),(R Z4887 u106 106),(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨(R Z2289 u106 106),Z6095,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3016 u106 106),(R (R Z7050 u74 74) u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z477,Z3978,Z477,Z477⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5208 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2511 49),Z6459,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3138 63),(R Z7230 u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4241 u20 20) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1896 u38 38),(R (R Z5307 u20 20) u84 84),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2671 u20 20),Z6688,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7435 u30 30) u94 94),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3596,(R (R Z7729 u30 30) u94 94),(R u1 Z37 1)⟩,⟨(R u88 Z1165 88),Z4696,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2159,Z5824,Z2159,Z2159⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6907 u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z275,Z3810,Z275,Z275⟩,⟨Z1371,(R (R Z5068 u20 20) u84 84),Z1371,Z1371⟩,⟨Z2344,(R Z6148 u74 74),Z2344,Z2344⟩,⟨(R u127 Z3057 127),(R Z7117 u74 74),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4121 u20 20) u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1789,(R (R Z5229 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u113 Z2534 113),(R (R Z6515 u30 30) u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3191,(R Z7249 u82 82),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z760 15),Z4292,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5375 u106 106),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u49 Z2706 49),(R Z6738 u74 74),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3352,(R (R Z7584 u30 30) u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3661,Z7759,(R u1 Z91 1)⟩,⟨Z1254,(R (R Z4769 u20 20) u84 84),Z1254,Z1254⟩,⟨Z2231,Z5864,Z2231,Z2231⟩,⟨(R u113 Z2943 113),Z6980,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3849,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u76 Z1430 76),Z5154,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2372 u38 38),(R Z6211 u82 82),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3094,(R Z7141 u74 74),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4190 u20 20) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1828,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1828,Z1828⟩,⟨(R u49 Z2551 49),Z6552,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R Z3228 u94 94),(R Z7279 u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z917,(R Z4396 u106 106),Z917,Z917⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5466 u106 106),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2766,(R (R Z6782 u30 30) u94 94),Z2766,Z2766⟩,⟨Z3417,Z7631,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3718,Z7795,(R (R Z162 u12 12) u20 20)⟩,⟨Z1296,Z4814,Z1296,Z1296⟩,⟨Z2259,Z6011,Z2259,Z2259⟩,⟨Z2984,Z7008,Z2984,Z2984⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3879,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5190,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6283,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3114,(R (R (R Z7177 u30 30) u82 82) u94 94),Z3114,Z3114⟩⟩,⟨⟨Z682,(R (R Z4214 u20 20) u84 84),Z682,Z682⟩,⟨(R u104 Z1855 104),(R (R Z5290 u20 20) u84 84),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2623 113),Z6612,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3253 127),(R (R Z7332 u30 30) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z1048,Z4492,Z1048,Z1048⟩,⟨Z2107,(R Z5571 u106 106),Z2107,Z2107⟩,⟨(R u102 Z2798 102),(R (R Z6833 u30 30) u94 94),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3496,Z7665,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R (R Z7711 u30 30) u94 94),(R u65 Z23 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z4652 u106 106),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2146,(R Z5773 u106 106),Z2146,Z2146⟩,⟨Z2859,Z6878,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z238 65),Z3763,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1345,Z4898,Z1345,Z1345⟩,⟨Z2303,(R Z6107 u74 74),Z2303,Z2303⟩,⟨(R u63 Z3023 63),(R (R (R Z7057 u30 30) u74 74) u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z482 u12 12),Z3992,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R Z1734 u38 38),(R (R Z5214 u20 20) u84 84),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2518 49),Z6477,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3152 127),(R Z7236 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4245 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5311 u20 20) u84 84),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2681,Z6703,Z2681,Z2681⟩,⟨(R u127 (R u96 Z3300 96) 127),(R (R Z7441 u30 30) u94 94),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,Z7736,(R u1 Z41 1)⟩,⟨(R u96 (R u88 Z1210 88) 96),Z4716,(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨Z2197,(R Z5838 u106 106),Z2197,Z2197⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6915 u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z284,Z3817,Z284,Z284⟩,⟨(R Z1390 u95 95),(R (R Z5072 u20 20) u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2349,(R Z6159 u74 74),Z2349,Z2349⟩,⟨Z3068,(R (R (R Z7122 u30 30) u74 74) u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z556 79),Z4132,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1808,(R (R Z5233 u20 20) u84 84),Z1808,Z1808⟩,⟨(R u113 Z2538 113),(R (R Z6521 u30 30) u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R Z3200 u30 30),(R Z7254 u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4324,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1977,Z5381,Z1977,Z1977⟩,⟨(R u113 Z2727 113),(R Z6745 u74 74),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3375,Z7591,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3668,Z7764,(R u1 Z104 1)⟩,⟨Z1265,(R (R Z4774 u20 20) u84 84),Z1265,Z1265⟩,⟨Z2240,Z5871,Z2240,Z2240⟩,⟨(R u113 Z2953 113),(R (R Z6986 u30 30) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3860,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z5172 u106 106),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u102 Z2382 102),(R Z6219 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3099,(R Z7158 u74 74),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4195 u20 20) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1838,(R (R Z5269 u20 20) u84 84),Z1838,Z1838⟩,⟨(R u113 Z2572 113),Z6564,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3234 63),(R Z7283 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z939 u20 20),Z4417,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5545,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R Z2778 u38 38),(R (R Z6807 u30 30) u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3456,(R (R Z7638 u30 30) u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3726,Z7813,(R (R Z167 u12 12) u20 20)⟩,⟨Z1303,Z4820,Z1303,Z1303⟩,⟨(R Z2266 u12 12),(R Z6031 u74 74),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2990,Z7033,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z411 1),Z3883,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5194 u20 20) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2454,Z6312,Z2454,Z2454⟩,⟨Z3119,(R (R (R Z7191 u30 30) u82 82) u94 94),Z3119,Z3119⟩⟩,⟨⟨Z693,(R (R Z4223 u20 20) u84 84),Z693,Z693⟩,⟨Z1859,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1859,Z1859⟩,⟨(R u113 Z2634 113),Z6628,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3258 127),(R (R Z7343 u30 30) u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z1063,Z4512,Z1063,Z1063⟩,⟨Z2125,Z5580,Z2125,Z2125⟩,⟨(R u63 Z2808 63),(R (R Z6837 u30 30) u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3505,Z7682,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3525,(R (R Z7692 u30 30) u94 94),(R u1 Z4 1)⟩,⟨Z1072,Z4572,Z1072,Z1072⟩,⟨(R Z2134 u106 106),Z5668,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z2826 63),Z6845,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z194,Z3742,Z7834,Z194⟩,⟨(R Z1313 u30 30),(R Z4842 u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2276,(R (R Z6059 u30 30) u94 94),Z2276,Z2276⟩,⟨Z3004,(R (R (R (R Z7042 u30 30) u74 74) u82 82) u94 94),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3906 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5201 u20 20) u84 84) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2479 u40 40),Z6431,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3124,(R Z7221 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z706,(R (R Z4232 u20 20) u84 84),Z706,Z706⟩,⟨Z1864,(R (R Z5299 u20 20) u84 84),Z1864,Z1864⟩,⟨Z2652,Z6663,Z2652,Z2652⟩,⟨(R u63 Z3267 63),Z7357,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3579,(R (R Z7722 u30 30) u94 94),(R u65 Z28 65)⟩,⟨(R Z1153 u24 24),(R Z4668 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2151,Z5785,Z2151,Z2151⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z6890 u30 30) u74 74) u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z250,Z3771,Z250,Z250⟩,⟨Z1356,(R (R Z5059 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2326,(R (R (R Z6127 u30 30) u74 74) u94 94),Z2326,Z2326⟩,⟨(R u63 Z3037 63),(R Z7098 u74 74),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4020,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1762 u106 106),(R (R Z5220 u20 20) u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2527 113),(R (R Z6495 u30 30) u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3164 127),(R (R (R Z7242 u30 30) u82 82) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4250 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1957 102),(R Z5333 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2695 u84 84),(R (R Z6720 u30 30) u94 94),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3321,Z7450,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,Z7743,(R u65 Z62 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R (R Z4751 u20 20) u84 84),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2217,(R Z5847 u106 106),Z2217,Z2217⟩,⟨(R u49 Z2914 49),(R (R Z6935 u30 30) u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z294,Z3829,Z294,Z294⟩,⟨(R (R (R Z1415 u12 12) u20 20) u32 32),(R Z5108 u106 106),(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R (R Z1415 u12 12) u20 20) u32 32)⟩,⟨Z2358,(R (R (R Z6191 u30 30) u82 82) u94 94),Z2358,Z2358⟩,⟨Z3085,(R (R (R Z7127 u30 30) u74 74) u94 94),Z3085,Z3085⟩⟩,⟨⟨(R u76 Z611 76),(R Z4161 u106 106),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1817,(R (R Z5241 u20 20) u84 84),Z1817,Z1817⟩,⟨(R u49 Z2544 49),Z6535,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3214,(R Z7262 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4352,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2007 104),(R Z5402 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2743 113),(R Z6755 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3393,Z7604,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,Z7782,(R u65 Z126 65)⟩,⟨Z1285,(R (R Z4780 u20 20) u84 84),Z1285,Z1285⟩,⟨Z2245,Z5983,Z2245,Z2245⟩,⟨Z2968,(R (R Z6991 u30 30) u94 94),Z2968,Z2968⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3868,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1470 u30 30),Z5179,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2390,(R (R Z6249 u30 30) u94 94),Z2390,Z2390⟩,⟨Z3107,(R Z7163 u74 74),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4200 u20 20) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1848,(R (R Z5274 u20 20) u84 84),Z1848,Z1848⟩,⟨(R u49 Z2597 49),Z6584,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3241 63),(R Z7289 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z965 u84 84),Z4452,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2074 104),Z5560,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2790,(R (R Z6818 u30 30) u94 94),Z2790,Z2790⟩,⟨Z3465,Z7643,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3540,(R (R Z7696 u30 30) u94 94),(R u1 Z9 1)⟩,⟨Z1082,Z4588,Z1082,Z1082⟩,⟨Z2139,Z5762,Z2139,Z2139⟩,⟨(R u127 Z2841 127),Z6852,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3749,Z7841,(R u1 Z213 1)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z4883 u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u76 Z2286 76),Z6080,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3013,(R (R Z7047 u74 74) u82 82),Z3013,Z3013⟩⟩,⟨⟨(R Z455 u74 74),Z3950,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5205 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2503 u80 80),(R (R Z6452 u30 30) u94 94),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨(R u63 Z3128 63),(R (R (R Z7227 u30 30) u82 82) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R (R Z4238 u20 20) u84 84),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R Z1892 u38 38),(R (R Z5303 u20 20) u84 84),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2668,Z6676,Z2668,Z2668⟩,⟨(R u127 Z3291 127),(R (R Z7412 u30 30) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R (R Z7726 u30 30) u94 94),(R u65 Z34 65)⟩,⟨(R u88 Z1159 88),Z4684,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2155,(R Z5819 u106 106),Z2155,Z2155⟩,⟨(R u88 Z2889 88),(R Z6901 u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z264,Z3794,Z264,Z264⟩,⟨Z1366,(R (R Z5065 u20 20) u84 84),Z1366,Z1366⟩,⟨Z2340,(R Z6135 u74 74),Z2340,Z2340⟩,⟨(R u127 Z3050 127),(R Z7108 u74 74),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4036,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1786,(R (R Z5225 u20 20) u84 84),Z1786,Z1786⟩,⟨(R u113 Z2531 113),(R (R Z6503 u30 30) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3177,(R (R (R Z7246 u30 30) u82 82) u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z751 79),Z4274,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5339,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z2699 u84 84),(R (R Z6731 u74 74) u82 82),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3326,(R (R Z7567 u30 30) u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3649,Z7756,Z88⟩,⟨Z1238,(R Z4761 u106 106),Z1238,Z1238⟩,⟨Z2224,(R Z5852 u106 106),Z2224,Z2224⟩,⟨(R u49 Z2927 49),Z6976,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3843,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u76 Z1423 76),Z5149,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2367,(R Z6199 u82 82),Z2367,Z2367⟩,⟨Z3091,(R Z7133 u74 74),Z3091,Z3091⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4176,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1822,(R (R Z5246 u20 20) u84 84),Z1822,Z1822⟩,⟨(R u49 Z2548 49),Z6547,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R Z3225 u94 94),(R Z7269 u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z887 u20 20),Z4368,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2029,Z5413,Z2029,Z2029⟩,⟨Z2755,(R Z6761 u82 82),Z2755,Z2755⟩,⟨Z3399,Z7623,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3703,Z7791,(R u65 Z130 65)⟩,⟨Z1290,Z4785,Z1290,Z1290⟩,⟨Z2253,Z5992,Z2253,Z2253⟩,⟨Z2978,Z7000,Z2978,Z2978⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3876,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1493,Z5187,Z1493,Z1493⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6263,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3111,(R Z7171 u74 74),Z3111,Z3111⟩⟩,⟨⟨Z669,(R (R Z4206 u20 20) u84 84),Z669,Z669⟩,⟨Z1852,(R (R Z5287 u20 20) u84 84),Z1852,Z1852⟩,⟨(R u49 Z2610 49),Z6600,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3249 127),(R (R Z7296 u30 30) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z1025,Z4476,Z1025,Z1025⟩,⟨Z2089,(R Z5567 u106 106),Z2089,Z2089⟩,⟨(R u102 Z2795 102),(R (R Z6829 u30 30) u94 94),(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3491,Z7651,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3559,(R (R Z7703 u30 30) u94 94),(R u65 Z20 65)⟩,⟨(R u88 Z1105 88),Z4636,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2143,(R Z5770 u106 106),Z2143,Z2143⟩,⟨(R u127 Z2850 127),Z6873,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3760,Z7850,(R u65 Z232 65)⟩,⟨Z1341,(R Z4888 u106 106),Z1341,Z1341⟩,⟨Z2295,Z6100,Z2295,Z2295⟩,⟨(R Z3017 u106 106),(R (R Z7051 u74 74) u82 82),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z478,Z3980,Z478,Z478⟩,⟨Z1712,(R (R Z5209 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u49 Z2512 49),Z6463,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3139 63),(R Z7232 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4242 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1899 102),(R (R Z5308 u20 20) u84 84),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2672 u20 20),Z6691,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨(R u127 Z3296 127),(R (R Z7436 u30 30) u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R (R Z7730 u30 30) u94 94),(R u1 Z38 1)⟩,⟨Z1171,Z4700,Z1171,Z1171⟩,⟨Z2162,Z5826,Z2162,Z2162⟩,⟨(R u104 Z2897 104),(R Z6909 u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z281,Z3813,Z281,Z281⟩,⟨Z1376,(R (R Z5069 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2345,(R Z6151 u74 74),Z2345,Z2345⟩,⟨(R u127 Z3061 127),(R (R (R Z7118 u30 30) u74 74) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4122 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1791,(R (R Z5230 u20 20) u84 84),Z1791,Z1791⟩,⟨(R u113 Z2535 113),(R (R Z6516 u30 30) u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3194,(R Z7251 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z762 15),Z4296,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5376,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u49 Z2707 49),(R Z6739 u74 74),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3357,(R (R Z7585 u30 30) u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3663,Z7760,(R u1 Z92 1)⟩,⟨Z1259,(R (R Z4770 u20 20) u84 84),Z1259,Z1259⟩,⟨Z2236,Z5865,Z2236,Z2236⟩,⟨(R u113 Z2946 113),(R (R Z6982 u30 30) u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3854,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u96 (R u76 Z1432 76) 96),Z5156,(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨(R u102 Z2376 102),(R Z6212 u82 82),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3095,(R Z7142 u74 74),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4192 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1832,(R (R Z5254 u20 20) u84 84),Z1832,Z1832⟩,⟨(R u113 Z2568 113),Z6555,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R Z3229 u94 94),(R Z7280 u82 82),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z934,Z4400,Z934,Z934⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5514 u106 106),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2768,Z6783,Z2768,Z2768⟩,⟨Z3418,(R (R Z7633 u30 30) u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3719,Z7796,(R Z163 u12 12)⟩,⟨Z1297,Z4816,Z1297,Z1297⟩,⟨Z2263,Z6015,Z2263,Z2263⟩,⟨Z2986,Z7023,Z2986,Z2986⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3880,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5191,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6287,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3115,(R Z7183 u82 82),Z3115,Z3115⟩⟩,⟨⟨Z684,(R (R Z4215 u20 20) u84 84),Z684,Z684⟩,⟨(R u104 Z1856 104),(R (R Z5291 u20 20) u84 84),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2624 113),Z6615,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3254 127),Z7335,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z1049,Z4496,Z1049,Z1049⟩,⟨Z2108,Z5573,Z2108,Z2108⟩,⟨(R u102 Z2799 102),(R (R Z6834 u30 30) u94 94),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3498,Z7674,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R (R Z7718 u30 30) u94 94),(R u65 Z24 65)⟩,⟨Z1129,(R Z4656 u106 106),Z1129,Z1129⟩,⟨Z2147,Z5775,Z2147,Z2147⟩,⟨Z2860,Z6880,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z239 65),Z3764,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1349,Z4900,Z1349,Z1349⟩,⟨Z2304,(R Z6119 u74 74),Z2304,Z2304⟩,⟨(R u63 Z3024 63),(R Z7065 u74 74),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z483 u12 12),Z4000,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1735 u38 38),(R (R (R Z5215 u20 20) u84 84) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2519 49),Z6479,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3153 127),(R Z7237 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4246 u20 20) u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5312 u20 20) u84 84),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2685,Z6705,Z2685,Z2685⟩,⟨Z3317,(R (R Z7442 u30 30) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,Z7737,(R u1 Z42 1)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4720,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2209,(R Z5839 u106 106),Z2209,Z2209⟩,⟨(R u104 Z2902 104),(R Z6916 u82 82),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u102 Z288 102),Z3823,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1392 u95 95),Z5074,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2351,(R Z6163 u74 74),Z2351,Z2351⟩,⟨Z3071,(R (R (R Z7123 u30 30) u74 74) u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z557 79),Z4140,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1812,(R (R Z5234 u20 20) u84 84),Z1812,Z1812⟩,⟨(R u113 Z2540 113),(R (R Z6524 u30 30) u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R Z3201 u30 30),(R Z7255 u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4332,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1989,Z5393,Z1989,Z1989⟩,⟨(R u113 Z2731 113),(R Z6747 u74 74),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3376,Z7594,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3670,Z7765,(R u65 Z115 65)⟩,⟨Z1267,(R (R Z4776 u20 20) u84 84),Z1267,Z1267⟩,⟨Z2241,Z5872,Z2241,Z2241⟩,⟨(R u113 Z2955 113),(R (R Z6987 u30 30) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3861,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1447,(R Z5173 u106 106),Z1447,Z1447⟩,⟨(R u102 Z2383 102),(R Z6223 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3100,(R Z7159 u74 74),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4196 u20 20) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1843 u40 40),(R (R (R Z5270 u20 20) u84 84) u106 106),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2573 113),Z6568,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3235 63),(R Z7284 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z940 u20 20),Z4419,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5546,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨Z2781,Z6812,Z2781,Z2781⟩,⟨Z3458,(R (R Z7639 u30 30) u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3729,Z7814,(R u76 Z176 76)⟩,⟨Z1304,Z4822,Z1304,Z1304⟩,⟨(R Z2267 u12 12),(R Z6032 u74 74),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2991,Z7034,Z2991,Z2991⟩⟩,⟨⟨(R u1 Z414 1),Z3884,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5195 u20 20) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2475 u40 40),(R (R Z6408 u30 30) u94 94),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3120,(R Z7194 u82 82),Z3120,Z3120⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4224 u20 20) u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1860,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1860,Z1860⟩,⟨(R u113 Z2635 113),Z6655,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3260 127),(R (R Z7345 u30 30) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z1064,Z4558,Z1064,Z1064⟩,⟨Z2128,Z5583,Z2128,Z2128⟩,⟨(R u63 Z2811 63),(R (R Z6838 u30 30) u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3506,Z7683,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,(R (R Z7693 u30 30) u94 94),(R u1 Z5 1)⟩,⟨Z1074,Z4574,Z1074,Z1074⟩,⟨Z2135,(R Z5691 u106 106),Z2135,Z2135⟩,⟨(R u127 Z2834 127),Z6846,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3745,Z7836,(R u1 Z200 1)⟩,⟨(R Z1314 u30 30),Z4847,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u76 Z2277 76),Z6063,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3006,(R (R Z7043 u74 74) u82 82),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z3907 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5202 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u104 Z2491 104),Z6432,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u63 Z3125 63),(R Z7222 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R (R Z718 u74 74) u80 80) u94 94),(R (R Z4234 u20 20) u84 84),(R (R (R Z718 u74 74) u80 80) u94 94),(R (R (R Z718 u74 74) u80 80) u94 94)⟩,⟨Z1868,(R (R Z5300 u20 20) u84 84),Z1868,Z1868⟩,⟨Z2655,Z6667,Z2655,Z2655⟩,⟨(R u63 Z3269 63),Z7358,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3585,(R (R Z7723 u30 30) u94 94),(R u65 Z29 65)⟩,⟨(R Z1154 u24 24),(R Z4672 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2152,Z5788,Z2152,Z2152⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6891 u74 74),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z255,Z3773,Z255,Z255⟩,⟨Z1357,(R (R Z5060 u20 20) u84 84),Z1357,Z1357⟩,⟨Z2327,(R (R (R Z6128 u30 30) u74 74) u94 94),Z2327,Z2327⟩,⟨Z3042,(R Z7102 u74 74),Z3042,Z3042⟩⟩,⟨⟨(R u15 Z529 15),(R Z4024 u106 106),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1765,(R (R Z5221 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u113 Z2528 113),(R (R Z6496 u30 30) u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3165 127),(R (R (R Z7243 u30 30) u82 82) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4251 u20 20) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1959 102),Z5334,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2696 u84 84),Z6721,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3323,Z7458,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,Z7744,(R u65 Z65 65)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z4754,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2218,(R Z5848 u106 106),Z2218,Z2218⟩,⟨(R u49 Z2917 49),Z6959,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z300,Z3830,Z300,Z300⟩,⟨(R (R Z1418 u12 12) u20 20),Z5111,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2360,(R (R (R Z6192 u30 30) u82 82) u94 94),Z2360,Z2360⟩,⟨Z3086,(R Z7128 u74 74),Z3086,Z3086⟩⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u80 80),(R Z4164 u106 106),(R (R u76 (R Z612 u74 74) 76) u80 80),(R (R u76 (R Z612 u74 74) 76) u80 80)⟩,⟨Z1818,(R (R Z5243 u20 20) u84 84),Z1818,Z1818⟩,⟨(R u49 Z2545 49),Z6536,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3215,(R Z7263 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4356,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2009 104),Z5404,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2744 113),(R Z6758 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3394,Z7618,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3688,Z7783,(R u65 Z127 65)⟩,⟨Z1286,(R (R Z4781 u20 20) u84 84),Z1286,Z1286⟩,⟨Z2247,(R (R Z5987 u30 30) u94 94),Z2247,Z2247⟩,⟨Z2971,Z6992,Z2971,Z2971⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3873,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1471 u30 30),Z5183,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u102 Z2394 102),(R (R Z6252 u30 30) u94 94),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3108,(R Z7166 u74 74),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4201 u20 20) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 Z1849 104),(R (R Z5275 u20 20) u84 84),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2598 49),Z6587,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3244 63),(R Z7290 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z966 u84 84),Z4456,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2081 104),Z5561,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u102 Z2791 102),Z6819,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3467,Z7646,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3542,(R (R Z7699 u30 30) u94 94),(R u1 Z12 1)⟩,⟨Z1083,(R Z4624 u106 106),Z1083,Z1083⟩,⟨Z2140,Z5763,Z2140,Z2140⟩,⟨(R u127 Z2846 127),Z6854,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,Z7843,(R u65 Z221 65)⟩,⟨(R (R Z1338 u74 74) u82 82),(R Z4884 u106 106),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨(R u76 Z2287 76),Z6084,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R Z3014 u106 106),(R (R Z7048 u74 74) u82 82),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z466,Z3954,Z466,Z466⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5206 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2509 49),Z6455,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3136 63),(R Z7228 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u94 94),(R (R Z4239 u20 20) u84 84),(R (R (R Z723 u74 74) u80 80) u94 94),(R (R (R Z723 u74 74) u80 80) u94 94)⟩,⟨(R Z1893 u38 38),(R (R Z5304 u20 20) u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2669 u20 20),Z6679,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨(R u127 Z3292 127),(R (R Z7423 u30 30) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z35,Z3593,(R (R Z7727 u30 30) u94 94),Z35⟩,⟨(R u88 Z1161 88),Z4688,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2156,(R Z5821 u106 106),Z2156,Z2156⟩,⟨(R u104 Z2891 104),(R Z6905 u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R Z270 u38 38),Z3799,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1369,(R (R (R Z5066 u20 20) u84 84) u106 106),Z1369,Z1369⟩,⟨Z2342,(R Z6139 u74 74),Z2342,Z2342⟩,⟨(R u127 Z3051 127),(R Z7114 u74 74),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4045,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1787,(R (R Z5227 u20 20) u84 84),Z1787,Z1787⟩,⟨(R u113 Z2532 113),(R (R Z6511 u30 30) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3182,(R (R (R Z7247 u30 30) u82 82) u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z753 79),Z4276,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5342,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2700,(R Z6735 u74 74),Z2700,Z2700⟩,⟨Z3328,(R (R Z7578 u30 30) u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3651,Z7757,(R u1 Z89 1)⟩,⟨Z1239,Z4766,Z1239,Z1239⟩,⟨Z2229,Z5853,Z2229,Z2229⟩,⟨(R u49 Z2932 49),Z6978,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3847,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z5150 u106 106),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R Z2369 u38 38),(R Z6200 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3092,(R Z7134 u74 74),Z3092,Z3092⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u80 80),Z4180,(R (R u76 (R Z617 u74 74) 76) u80 80),(R (R u76 (R Z617 u74 74) 76) u80 80)⟩,⟨Z1826,(R (R Z5248 u20 20) u84 84),Z1826,Z1826⟩,⟨(R u49 Z2549 49),Z6548,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R Z3226 u94 94),(R Z7271 u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z888 u20 20),Z4372,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5414,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z2757,(R Z6763 u82 82),Z2757,Z2757⟩,⟨Z3412,Z7626,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z139,Z3708,Z7793,Z139⟩,⟨Z1291,Z4795,Z1291,Z1291⟩,⟨Z2254,Z5995,Z2254,Z2254⟩,⟨Z2979,Z7006,Z2979,Z2979⟩⟩,⟨⟨(R u88 Z391 88),Z3877,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R Z1494 u94 94) u95 95),Z5188,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6275,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3112,(R Z7175 u82 82),Z3112,Z3112⟩⟩,⟨⟨Z671,(R (R Z4208 u20 20) u84 84),Z671,Z671⟩,⟨Z1853,(R (R Z5288 u20 20) u84 84),Z1853,Z1853⟩,⟨(R u113 Z2621 113),Z6607,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3250 127),(R (R Z7321 u30 30) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z1038,Z4484,Z1038,Z1038⟩,⟨Z2104,(R Z5568 u106 106),Z2104,Z2104⟩,⟨(R u102 Z2796 102),(R (R Z6830 u30 30) u94 94),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3493,Z7657,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3560,(R (R Z7707 u30 30) u94 94),(R u65 Z21 65)⟩,⟨(R u88 Z1106 88),Z4640,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2144,(R Z5771 u106 106),Z2144,Z2144⟩,⟨(R u127 Z2852 127),Z6875,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3761,Z7852,(R u65 Z233 65)⟩,⟨Z1343,Z4893,Z1343,Z1343⟩,⟨Z2300,(R (R Z6103 u74 74) u82 82),Z2300,Z2300⟩,⟨Z3018,(R (R Z7052 u74 74) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z3982 u20 20) u84 84),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1726,(R (R Z5210 u20 20) u84 84),Z1726,Z1726⟩,⟨(R u49 Z2514 49),Z6471,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3140 63),(R Z7234 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4243 u20 20) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1906 102),(R (R Z5309 u20 20) u84 84),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2673 u20 20),Z6695,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7439 u30 30) u94 94),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R (R Z7731 u30 30) u94 94),(R u1 Z39 1)⟩,⟨Z1174,Z4708,Z1174,Z1174⟩,⟨Z2189,Z5828,Z2189,Z2189⟩,⟨(R u88 Z2898 88),(R Z6912 u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u102 Z282 102),Z3814,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1388 u95 95),(R (R Z5070 u20 20) u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2347,(R Z6152 u74 74),Z2347,Z2347⟩,⟨(R u127 Z3062 127),(R (R (R Z7119 u30 30) u74 74) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4123 u20 20) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1796,(R (R Z5231 u20 20) u84 84),Z1796,Z1796⟩,⟨(R u113 Z2536 113),(R (R Z6519 u30 30) u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3198,(R Z7252 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z767 15),Z4316,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1967 102),Z5378,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2717 49),(R Z6742 u74 74),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3359,(R (R Z7586 u30 30) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3665,Z7762,(R u1 Z101 1)⟩,⟨Z1262,(R (R Z4771 u20 20) u84 84),Z1262,Z1262⟩,⟨Z2237,Z5868,Z2237,Z2237⟩,⟨(R u113 Z2947 113),(R (R Z6983 u30 30) u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3855,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u96 Z1433 96),(R Z5165 u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2377,(R Z6215 u82 82),Z2377,Z2377⟩,⟨Z3096,(R Z7144 u74 74),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4193 u20 20) u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1833,(R (R Z5255 u20 20) u84 84),Z1833,Z1833⟩,⟨(R u113 Z2569 113),Z6559,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3232 63),(R Z7281 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z935,Z4404,Z935,Z935⟩,⟨(R u104 Z2064 104),Z5531,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2774 u38 38),Z6784,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3420,(R (R Z7634 u30 30) u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3722,Z7804,(R Z164 u20 20)⟩,⟨Z1298,Z4818,Z1298,Z1298⟩,⟨(R Z2264 u12 12),Z6019,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2988,Z7026,Z2988,Z2988⟩⟩,⟨⟨Z406,Z3881,Z406,Z406⟩,⟨(R Z1499 u95 95),Z5192,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6292,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3117,(R Z7184 u82 82),Z3117,Z3117⟩⟩,⟨⟨Z689,(R (R Z4216 u20 20) u84 84),Z689,Z689⟩,⟨(R u104 Z1857 104),(R (R (R Z5292 u20 20) u84 84) u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2632 113),Z6619,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3255 127),Z7337,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z1057,Z4500,Z1057,Z1057⟩,⟨Z2109,Z5574,Z2109,Z2109⟩,⟨Z2801,(R (R Z6835 u30 30) u94 94),Z2801,Z2801⟩,⟨Z3500,Z7676,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R (R Z7719 u30 30) u94 94),(R u65 Z25 65)⟩,⟨Z1141,(R Z4660 u106 106),Z1141,Z1141⟩,⟨Z2148,Z5779,Z2148,Z2148⟩,⟨Z2870,Z6881,Z2870,Z2870⟩⟩,⟨⟨Z244,Z3765,Z244,Z244⟩,⟨Z1350,Z4903,Z1350,Z1350⟩,⟨Z2317,(R Z6120 u74 74),Z2317,Z2317⟩,⟨(R u63 Z3025 63),(R (R (R Z7071 u30 30) u74 74) u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z484,Z4004,Z484,Z484⟩,⟨Z1736,(R (R Z5217 u20 20) u84 84),Z1736,Z1736⟩,⟨(R u49 Z2524 49),Z6483,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3154 127),(R (R (R Z7238 u30 30) u82 82) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4247 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5327,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2687,Z6712,Z2687,Z2687⟩,⟨Z3318,(R (R Z7443 u30 30) u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3637,Z7738,(R u1 Z43 1)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4722,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2210,(R Z5841 u106 106),Z2210,Z2210⟩,⟨(R u88 Z2903 88),Z6920,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z290,Z3826,Z290,Z290⟩,⟨(R Z1393 u95 95),Z5084,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2352,(R Z6168 u74 74),Z2352,Z2352⟩,⟨Z3073,(R (R (R Z7124 u30 30) u74 74) u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u76 Z599 76),Z4144,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1813,(R (R Z5237 u20 20) u84 84),Z1813,Z1813⟩,⟨Z2541,(R (R Z6527 u30 30) u94 94),Z2541,Z2541⟩,⟨(R Z3203 u30 30),(R Z7256 u82 82),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4340,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2001 u40 40),(R Z5397 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2732 113),(R Z6751 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3378,Z7596,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,Z7766,(R u65 Z116 65)⟩,⟨Z1268,(R (R (R Z4777 u20 20) u84 84) u106 106),Z1268,Z1268⟩,⟨Z2242,(R Z5959 u74 74),Z2242,Z2242⟩,⟨(R u113 Z2956 113),(R (R Z6988 u30 30) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z349,Z3862,Z349,Z349⟩,⟨Z1464,(R Z5174 u106 106),Z1464,Z1464⟩,⟨Z2384,(R Z6227 u82 82),Z2384,Z2384⟩,⟨Z3101,(R Z7160 u74 74),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4197 u20 20) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 Z1845 104),(R (R Z5271 u20 20) u84 84),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2575 113),Z6571,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3237 63),(R Z7285 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z941 u20 20),Z4424,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5547,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u102 Z2782 102),Z6814,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3460,(R (R Z7640 u30 30) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3732,Z7816,(R u76 Z182 76)⟩,⟨Z1308,Z4823,Z1308,Z1308⟩,⟨(R Z2268 u12 12),(R Z6035 u82 82),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z2992,Z7035,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z415 1),Z3885,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z5196 u20 20) u84 84),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R Z2476 u40 40),Z6411,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3121,(R (R (R Z7216 u30 30) u82 82) u94 94),Z3121,Z3121⟩⟩,⟨⟨(R Z695 u30 30),(R (R (R Z4226 u20 20) u84 84) u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u104 Z1861 104),(R (R (R Z5296 u20 20) u84 84) u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2636 113),Z6656,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7349 u30 30) u94 94),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z1065,Z4560,Z1065,Z1065⟩,⟨(R Z2130 u106 106),Z5585,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z2814 63),Z6842,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3517,Z7684,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3538,(R (R Z7694 u30 30) u94 94),(R u1 Z7 1)⟩,⟨Z1075,Z4576,Z1075,Z1075⟩,⟨Z2137,Z5704,Z2137,Z2137⟩,⟨(R u127 Z2837 127),Z6847,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3746,Z7837,(R u1 Z201 1)⟩,⟨Z1318,Z4848,Z1318,Z1318⟩,⟨(R u76 Z2278 76),Z6064,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3009,(R (R Z7044 u74 74) u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z450 65),Z3926,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5203 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u104 Z2494 104),Z6439,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3126 63),(R Z7223 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R (R Z4236 u20 20) u84 84),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1871,(R (R Z5301 u20 20) u84 84),Z1871,Z1871⟩,⟨Z2658,Z6672,Z2658,Z2658⟩,⟨(R u63 Z3270 63),Z7359,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3587,(R (R Z7724 u30 30) u94 94),(R u65 Z30 65)⟩,⟨(R u88 Z1156 88),Z4676,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2153,(R Z5817 u106 106),Z2153,Z2153⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6895 u74 74),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z258,Z3774,Z258,Z258⟩,⟨Z1363,(R (R Z5061 u20 20) u84 84),Z1363,Z1363⟩,⟨Z2328,(R Z6131 u74 74),Z2328,Z2328⟩,⟨(R u127 Z3045 127),(R Z7104 u74 74),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4028,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1770,(R (R Z5222 u20 20) u84 84),Z1770,Z1770⟩,⟨(R u113 Z2529 113),(R (R Z6499 u30 30) u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3166 127),(R (R (R Z7244 u30 30) u82 82) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4252 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1960 102),Z5336,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2697 u84 84),Z6722,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3324,Z7475,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3645,Z7754,(R u65 Z68 65)⟩,⟨Z1235,Z4756,Z1235,Z1235⟩,⟨Z2219,(R Z5849 u106 106),Z2219,Z2219⟩,⟨(R u49 Z2920 49),(R (R Z6960 u30 30) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3831,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u32 32),Z5112,(R (R (R Z1420 u12 12) u20 20) u32 32),(R (R (R Z1420 u12 12) u20 20) u32 32)⟩,⟨Z2361,(R Z6195 u82 82),Z2361,Z2361⟩,⟨Z3087,(R Z7131 u74 74),Z3087,Z3087⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u80 80),Z4168,(R (R u76 (R Z613 u74 74) 76) u80 80),(R (R u76 (R Z613 u74 74) 76) u80 80)⟩,⟨Z1820,(R (R Z5244 u20 20) u84 84),Z1820,Z1820⟩,⟨(R u49 Z2546 49),Z6539,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3220,(R Z7264 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R Z885 u20 20),Z4360,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u104 Z2010 104),Z5406,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2745 113),(R Z6759 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3395,Z7619,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3697,Z7784,(R u65 Z128 65)⟩,⟨Z1287,(R (R Z4782 u20 20) u84 84),Z1287,Z1287⟩,⟨Z2248,(R (R Z5988 u30 30) u94 94),Z2248,Z2248⟩,⟨Z2976,Z6995,Z2976,Z2976⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3874,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1490,Z5185,Z1490,Z1490⟩,⟨(R Z2397 u106 106),Z6255,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3109,(R Z7167 u74 74),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4202 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 Z1850 104),(R (R Z5276 u20 20) u84 84),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2608 49),Z6591,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u63 Z3247 63),(R Z7291 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z967 u84 84),Z4466,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2083,Z5565,Z2083,Z2083⟩,⟨(R u102 Z2793 102),Z6820,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3488,Z7648,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3543,(R (R Z7700 u30 30) u94 94),(R u1 Z18 1)⟩,⟨Z1086,Z4628,Z1086,Z1086⟩,⟨Z2141,Z5764,Z2141,Z2141⟩,⟨(R u127 Z2847 127),Z6855,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3758,Z7845,(R u65 Z225 65)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),(R Z4885 u106 106),(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨(R u76 Z2288 76),Z6087,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R Z3015 u106 106),(R (R Z7049 u74 74) u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z476,Z3958,Z476,Z476⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5207 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2510 49),Z6456,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3137 63),(R Z7229 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4240 u20 20) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1894 u38 38),(R (R Z5305 u20 20) u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2670 u20 20),Z6683,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨(R u127 Z3293 127),(R (R Z7434 u30 30) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,(R (R Z7728 u30 30) u94 94),(R u1 Z36 1)⟩,⟨(R u88 Z1162 88),Z4692,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2157,(R Z5822 u106 106),Z2157,Z2157⟩,⟨(R u88 Z2892 88),(R (R (R Z6906 u30 30) u82 82) u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z272 u38 38),Z3800,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1370,(R (R Z5067 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2343,(R Z6147 u74 74),Z2343,Z2343⟩,⟨(R u127 Z3056 127),(R Z7115 u74 74),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4048,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1788,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1788,Z1788⟩,⟨(R u113 Z2533 113),(R (R Z6512 u30 30) u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3185,(R Z7248 u82 82),Z3185,Z3185⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z4288 u106 106),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5353,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u49 Z2705 49),(R (R (R Z6737 u30 30) u74 74) u94 94),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3351,(R (R Z7583 u30 30) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3654,Z7758,(R u1 Z90 1)⟩,⟨Z1248,(R (R Z4768 u20 20) u84 84),Z1248,Z1248⟩,⟨Z2230,Z5863,Z2230,Z2230⟩,⟨(R u113 Z2940 113),Z6979,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3848,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u96 Z1427 96),Z5153,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2370 u38 38),(R Z6203 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3093,(R Z7136 u74 74),Z3093,Z3093⟩⟩,⟨⟨Z618,Z4188,Z618,Z618⟩,⟨Z1827,(R (R Z5250 u20 20) u84 84),Z1827,Z1827⟩,⟨(R u49 Z2550 49),Z6551,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R Z3227 u94 94),(R Z7278 u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z889,Z4392,Z889,Z889⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5417,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z2764,(R (R Z6768 u30 30) u94 94),Z2764,Z2764⟩,⟨Z3415,Z7627,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z141,Z3710,Z7794,Z141⟩,⟨Z1292,Z4813,Z1292,Z1292⟩,⟨Z2256,Z5999,Z2256,Z2256⟩,⟨Z2981,Z7007,Z2981,Z2981⟩⟩,⟨⟨(R u104 Z392 104),Z3878,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5189,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6279,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3113,(R Z7176 u82 82),Z3113,Z3113⟩⟩,⟨⟨Z678,(R (R Z4213 u20 20) u84 84),Z678,Z678⟩,⟨Z1854,(R (R Z5289 u20 20) u84 84),Z1854,Z1854⟩,⟨(R u113 Z2622 113),Z6611,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3251 127),Z7328,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z1046,(R Z4488 u106 106),Z1046,Z1046⟩,⟨Z2105,(R Z5569 u106 106),Z2105,Z2105⟩,⟨Z2797,(R (R Z6831 u30 30) u94 94),Z2797,Z2797⟩,⟨Z3495,Z7663,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R (R Z7709 u30 30) u94 94),(R u65 Z22 65)⟩,⟨(R u88 Z1118 88),Z4648,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2145,(R Z5772 u106 106),Z2145,Z2145⟩,⟨Z2855,Z6877,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z237 65),Z3762,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1344,Z4897,Z1344,Z1344⟩,⟨Z2302,(R (R Z6104 u74 74) u82 82),Z2302,Z2302⟩,⟨(R u63 Z3019 63),(R Z7056 u74 74),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z3984 u20 20) u84 84),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1733 u38 38),(R (R Z5212 u20 20) u84 84),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2517 49),Z6475,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3151 127),(R Z7235 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4244 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1923,(R (R Z5310 u20 20) u84 84),Z1923,Z1923⟩,⟨Z2679,Z6700,Z2679,Z2679⟩,⟨(R u127 (R u96 Z3299 96) 127),(R (R Z7440 u30 30) u94 94),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,(R (R Z7732 u30 30) u94 94),(R u1 Z40 1)⟩,⟨(R Z1181 u95 95),Z4712,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2191,Z5834,Z2191,Z2191⟩,⟨(R u88 Z2900 88),(R Z6914 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u102 Z283 102),Z3816,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1389 u95 95),(R (R Z5071 u20 20) u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2348,(R Z6155 u74 74),Z2348,Z2348⟩,⟨(R u127 Z3063 127),(R (R (R Z7120 u30 30) u74 74) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4124 u20 20) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1799,(R (R Z5232 u20 20) u84 84),Z1799,Z1799⟩,⟨(R u113 Z2537 113),(R (R Z6520 u30 30) u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R Z3199 u30 30),(R Z7253 u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z811,Z4320,Z811,Z811⟩,⟨(R u102 Z1975 102),Z5380,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2719 49),(R Z6744 u74 74),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3372,(R (R Z7587 u30 30) u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3666,Z7763,(R u1 Z103 1)⟩,⟨Z1264,(R (R Z4772 u20 20) u84 84),Z1264,Z1264⟩,⟨Z2238,Z5870,Z2238,Z2238⟩,⟨(R u113 Z2952 113),(R (R Z6984 u30 30) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3858,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u76 Z1436 76),Z5168,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2378,(R Z6216 u82 82),Z2378,Z2378⟩,⟨Z3097,(R Z7147 u74 74),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4194 u20 20) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1834,(R (R Z5256 u20 20) u84 84),Z1834,Z1834⟩,⟨(R u113 Z2570 113),Z6563,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3233 63),(R Z7282 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z937,Z4408,Z937,Z937⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z5544 u106 106),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R Z2776 u38 38),Z6790,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3452,(R (R Z7637 u30 30) u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3725,Z7809,(R (R Z165 u12 12) u20 20)⟩,⟨Z1302,(R Z4819 u106 106),Z1302,Z1302⟩,⟨(R Z2265 u12 12),Z6023,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2989,Z7031,Z2989,Z2989⟩⟩,⟨⟨(R u1 Z408 1),Z3882,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5193 u20 20) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6311,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3118,(R Z7186 u82 82),Z3118,Z3118⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4222 u20 20) u84 84),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1858,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1858,Z1858⟩,⟨(R u113 Z2633 113),Z6623,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3257 127),Z7339,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z1058,Z4504,Z1058,Z1058⟩,⟨Z2122,Z5577,Z2122,Z2122⟩,⟨Z2806,(R (R Z6836 u30 30) u94 94),Z2806,Z2806⟩,⟨Z3501,Z7678,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R (R Z7720 u30 30) u94 94),(R u65 Z26 65)⟩,⟨Z1142,(R Z4662 u106 106),Z1142,Z1142⟩,⟨Z2149,Z5783,Z2149,Z2149⟩,⟨(R Z2880 u40 40),Z6882,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z247,Z3767,Z247,Z247⟩,⟨Z1351,(R (R Z5057 u20 20) u84 84),Z1351,Z1351⟩,⟨Z2318,(R Z6123 u74 74),Z2318,Z2318⟩,⟨(R u63 Z3031 63),(R (R (R Z7096 u30 30) u74 74) u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z485 u12 12),Z4010,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R Z1737 u38 38),(R (R Z5218 u20 20) u84 84),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2525 113),Z6487,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3162 127),(R (R (R Z7239 u30 30) u82 82) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4248 u20 20) u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5330,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2690,(R Z6713 u74 74),Z2690,Z2690⟩,⟨Z3319,Z7444,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,Z7739,(R u1 Z44 1)⟩,⟨(R u96 (R u88 Z1222 88) 96),Z4724,(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨Z2212,(R Z5843 u106 106),Z2212,Z2212⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z6921 u30 30) u94 94),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u102 Z291 102),Z3827,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1394,Z5087,Z1394,Z1394⟩,⟨Z2354,(R Z6184 u82 82),Z2354,Z2354⟩,⟨Z3079,(R (R (R Z7125 u30 30) u74 74) u94 94),Z3079,Z3079⟩⟩,⟨⟨(R u76 Z600 76),Z4152,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1814,(R (R Z5239 u20 20) u84 84),Z1814,Z1814⟩,⟨(R u49 Z2542 49),(R (R Z6531 u30 30) u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3208,(R Z7260 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4344 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2002 u40 40),(R Z5399 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2733 113),(R (R (R Z6753 u30 30) u82 82) u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3380,Z7601,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,Z7767,(R u65 Z117 65)⟩,⟨Z1282,(R (R Z4778 u20 20) u84 84),Z1282,Z1282⟩,⟨Z2243,(R Z5963 u82 82),Z2243,Z2243⟩,⟨(R u113 Z2958 113),(R (R Z6989 u30 30) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z353,Z3863,Z353,Z353⟩,⟨Z1465,(R Z5176 u106 106),Z1465,Z1465⟩,⟨(R u102 Z2388 102),(R Z6228 u82 82),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3105,(R Z7161 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4198 u20 20) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1846,(R (R Z5272 u20 20) u84 84),Z1846,Z1846⟩,⟨Z2594,Z6580,Z2594,Z2594⟩,⟨(R u63 Z3238 63),(R Z7286 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z962,Z4440,Z962,Z962⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5550,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u102 Z2787 102),Z6815,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3463,(R (R Z7641 u30 30) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3733,Z7817,(R u76 Z185 76)⟩,⟨(R Z1310 u30 30),Z4825,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2274,(R Z6036 u82 82),Z2274,Z2274⟩,⟨Z2995,(R (R Z7038 u74 74) u82 82),Z2995,Z2995⟩⟩,⟨⟨(R u1 Z426 1),Z3886,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96),(R (R Z5198 u20 20) u84 84),(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96),(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96)⟩,⟨Z2477,Z6412,Z2477,Z2477⟩,⟨Z3122,(R Z7217 u82 82),Z3122,Z3122⟩⟩,⟨⟨(R Z696 u30 30),(R (R (R Z4228 u20 20) u84 84) u106 106),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u104 Z1862 104),(R (R (R Z5297 u20 20) u84 84) u106 106),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2645,Z6659,Z2645,Z2645⟩,⟨(R u63 Z3265 63),(R (R Z7350 u30 30) u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z1070,(R Z4564 u106 106),Z1070,Z1070⟩,⟨(R Z2131 u106 106),Z5613,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z2815 63),Z6843,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3521,(R (R Z7688 u30 30) u94 94),Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29179 ok29179)
