import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s29129 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326259) (lf 8707754992490189996044) (lf 57349)) (node (lf 6778331173) (lf 963877535123947578) (lf 1062960569982451786) (lf 6778331173)) (node (lf 114912455614661) (lf 8265006128515753967656) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912794663) (lf 1004413778987139114) (lf 6912794663) (lf 6912794663))) (node (node (lf 40133852274697) (lf 3195229) (lf 846766893926055972) (lf 40133852274697)) (node (lf 7315267621) (lf 1008923977362178134) (lf 7315267621) (lf 7315267621)) (node (lf 8781650092016033906830) (lf 9150485886046581620800) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 13288333382) (lf 16443662515) (lf 16443662515))) (node (node (lf 82208726765350394861289480) (lf 102265520603152) (lf 11408900138) (lf 82208726765350394861289480)) (node (lf 1098981675118133396) (lf 105558217064464) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1098995421161226388) (lf 8265105228598277226574) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846250171) (lf 6936714436824497684488) (lf 16846250171) (lf 16846250171))) (node (node (lf 15944730714125) (lf 136350381572124) (lf 7453367414664683094076) (lf 15944730714125)) (node (lf 1564859) (lf 981877083783626780) (lf 1564859) (lf 1564859)) (node (lf 138553499295956) (lf 882810539720867852) (lf 138553499295956) (lf 138553499295956)) (node (lf 17249050849) (lf 8117234002149041668108) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335435) (lf 3473729) (lf 9396092940) (lf 1335435)) (node (lf 96218610196615) (lf 1008911880586788928) (lf 1099008059235991656) (lf 96218610196615)) (node (lf 99740291233316286277107722) (lf 8265096200508301541416) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7315742795) (lf 122609640030256) (lf 7315742795) (lf 7315742795))) (node (node (lf 1138699) (lf 3211625) (lf 8707709969688055742500) (lf 1138699)) (node (lf 91277957943849737030778894) (lf 900803493189845008) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396644407632502259728) (lf 8265105220901695832128) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16443662549) (lf 14093639762) (lf 16443662549) (lf 16443662549))) (node (node (lf 14161436819) (lf 123158389325840) (lf 936842187961401386) (lf 14161436819)) (node (lf 1581225) (lf 116553870311440) (lf 1581225) (lf 1581225)) (node (lf 1794139) (lf 9298167937122211463254) (lf 1794139) (lf 1794139)) (node (lf 139105067180253) (lf 8707628889501600137224) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 270351) (lf 92369916100648) (lf 120958896275516) (lf 270351)) (node (lf 1614019) (lf 927851479636181020) (lf 1614019) (lf 1614019)) (node (lf 123709890896033) (lf 1098983321835044876) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211529) (lf 6936723446222775697420) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3457353) (lf 990873288056373268) (lf 9463472261)) (node (lf 57727649128485) (lf 113260637044812) (lf 57727649128485) (lf 57727649128485)) (node (lf 59929625469003) (lf 8043645202929371578414) (lf 59929625469003) (lf 59929625469003)) (node (lf 8389501005) (lf 882810542942093372) (lf 8389501005) (lf 8389501005))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 8707800041680603316260) (lf 7453250302387237781643)) (node (lf 4362477585) (lf 819747494782369808) (lf 4362477585) (lf 4362477585)) (node (lf 120410819158163) (lf 7896161336625625464904) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130803) (lf 15839518828) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893319) (lf 927831143637172248) (lf 103361072824368) (lf 10268893319)) (node (lf 103916399648939) (lf 1008926169741606928) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956382669815962) (lf 860268901815189512) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 7305793433487435923464) (lf 1056879) (lf 1056879))) (node (node (lf 1826971) (lf 900815593925050414) (lf 9002920942854914785348) (lf 1826971)) (node (lf 1026930679425286276) (lf 1117005965339246620) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925351) (lf 122606552743972) (lf 1925351) (lf 1925351)) (node (lf 3522841) (lf 801717702841729036) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617368583) (lf 3342673) (lf 9003001981259928535060) (lf 2617368583)) (node (lf 1053944579064422562) (lf 981897979403911246) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 61028331806795) (lf 900819986133090358) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040960209) (lf 1004413780731969604) (lf 16040960209) (lf 16040960209))) (node (node (lf 5301739535) (lf 105564055560256) (lf 91266444820518) (lf 5301739535)) (node (lf 1466533) (lf 927837185984806928) (lf 1466533) (lf 1466533)) (node (lf 51132995510293) (lf 963886874261880908) (lf 51132995510293) (lf 51132995510293)) (node (lf 17249018101) (lf 7453115184498247565320) (lf 17249018101) (lf 17249018101))) (node (node (lf 10805780629) (lf 107214866432028) (lf 111057654333488) (lf 10805780629)) (node (lf 68723570860061) (lf 7896107267041817853976) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555702301) (lf 990896930509520904) (lf 53332555702301) (lf 53332555702301)) (node (lf 2056383) (lf 8117513223126915891208) (lf 2056383) (lf 2056383))) (node (node (lf 6510092321) (lf 864791194952532022) (lf 936857581124190278) (lf 6510092321)) (node (lf 7896134315035445444742) (lf 7600842277067709333544) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852630117) (lf 1099000915631702052) (lf 7852630117) (lf 7852630117)) (node (lf 3309861) (lf 7748479264659274694668) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155655) (lf 3506487) (lf 111060070252556) (lf 155655)) (node (lf 1026913085091496068) (lf 1135009371618508858) (lf 134154378182736) (lf 1026913085091496068)) (node (lf 114362699792580) (lf 7600959370658021179432) (lf 114362699792580) (lf 114362699792580)) (node (lf 16577781927) (lf 11409285162) (lf 16577781927) (lf 16577781927))) (node (node (lf 79791760605869319544422404) (lf 3375457) (lf 11006246948) (lf 79791760605869319544422404)) (node (lf 4093943821) (lf 1008926176385433690) (lf 4093943821) (lf 4093943821)) (node (lf 44535523155985) (lf 963875879145537600) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846315699) (lf 1098987173548294214) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907429036952849072136) (lf 109962102112272) (lf 6936777505910978658346) (lf 82209907429036952849072136)) (node (lf 11437512784544503578646) (lf 981890277923356688) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12617996332616565440534) (lf 9298140911126400680014) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727732084845) (lf 8707601867903835865096) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 33537050976269) (lf 783718705078321192) (lf 8707746011679214305340) (lf 33537050976269)) (node (lf 11806208975238779502624) (lf 954858784151683100) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 778327) (lf 909832137485139980) (lf 778327) (lf 778327)) (node (lf 2105569) (lf 738667307924226060) (lf 2105569) (lf 2105569)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 8707854071681992327180) (lf 7158066364012550996100)) (node (lf 8486322024707362447522) (lf 1135014321366990912) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1053962173398212802) (lf 9298167911833444024360) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846266603) (lf 120952655151152) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885804043) (lf 3285391) (lf 882795693897973796) (lf 2885804043)) (node (lf 1071961176664260774) (lf 1008889885857349648) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101206735) (lf 9298167925027583557696) (lf 15101206735) (lf 15101206735)) (node (lf 16712114405) (lf 115461539561554) (lf 16712114405) (lf 16712114405))) (node (node (lf 46731190542357) (lf 89620398440472) (lf 129753781469226) (lf 46731190542357)) (node (lf 2039977) (lf 136347495530512) (lf 2039977) (lf 2039977)) (node (lf 104576584825607806998102042) (lf 9298276025712291807322) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304224719069) (lf 936823494652854280) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 778267) (lf 963862690173468712) (lf 990895279094595644) (lf 778267)) (node (lf 1613893) (lf 1008916274136809500) (lf 1613893) (lf 1613893)) (node (lf 1153045214564941984) (lf 882786897200971796) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3408145) (lf 765688905688498188) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000375941) (lf 3260747) (lf 9002857866071852417044) (lf 10000375941)) (node (lf 92919941079177) (lf 117660831105100) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162629) (lf 8043681231726390607918) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 1004418178241675324) (lf 1957999) (lf 1957999))) (node (node (lf 42333143965709) (lf 3441021) (lf 129753378816036) (lf 42333143965709)) (node (lf 32439284424723) (lf 92364077334544) (lf 32439284424723) (lf 32439284424723)) (node (lf 8043744303020015894674) (lf 8043744296414825070664) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880279) (lf 1062970465587028060) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159239) (lf 963877532842246168) (lf 936856480001851440) (lf 12282159239)) (node (lf 138001260109995) (lf 963853888912588824) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057755) (lf 860280996443275272) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007711) (lf 107761266884616) (lf 1007711) (lf 1007711))) (node (node (lf 1826959) (lf 927837191689322542) (lf 8707800059272789360708) (lf 1826959)) (node (lf 47834058006599) (lf 981902372551442460) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990891) (lf 882810541331480612) (lf 1990891) (lf 1990891)) (node (lf 3473693) (lf 909804095509233676) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9597689991) (lf 3277139) (lf 6936723459416915230756) (lf 9597689991)) (node (lf 3288686629) (lf 1117005970372755534) (lf 3288686629) (lf 3288686629)) (node (lf 100949364644900102929465358) (lf 7822284280641524072506) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15973843152) (lf 14966882372) (lf 15973843152) (lf 15973843152))) (node (node (lf 5301723143) (lf 107212584452112) (lf 107763280150566) (lf 5301723143)) (node (lf 12685041813) (lf 1008901980485435408) (lf 12685041813) (lf 12685041813)) (node (lf 134705007206611) (lf 1135023662652096588) (lf 134705007206611) (lf 134705007206611)) (node (lf 8389615707) (lf 630578721601978376) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269787) (lf 109964249595932) (lf 1098992666072973360) (lf 1269787)) (node (lf 8389107741) (lf 1008889885857775640) (lf 8389107741) (lf 8389107741)) (node (lf 68725718556701) (lf 1099000913752653832) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958111) (lf 129751499767816) (lf 1958111) (lf 1958111))) (node (node (lf 123158188531864) (lf 954870335600754742) (lf 134153707094086) (lf 123158188531864)) (node (lf 1646665) (lf 9297942731852075089960) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 14966636582) (lf 6778560549) (lf 6778560549)) (node (lf 3309863) (lf 8707709956493916209164) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 7748569336651822268428) (lf 1204357)) (node (lf 30239321546759) (lf 105564055633984) (lf 134154512400466) (lf 30239321546759)) (node (lf 114362699792520) (lf 927833887450169384) (lf 114362699792520) (lf 114362699792520)) (node (lf 66527500509225) (lf 1098983323848310826) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 110512261111941) (lf 3490145) (lf 1098968476816900132) (lf 110512261111941)) (node (lf 11068532865974057385996) (lf 1117015865977405536) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 53331750395977) (lf 7896134310629814681664) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727597867109) (lf 1004423676739420234) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5570207763) (lf 113260637044752) (lf 8117414162626811232298) (lf 5570207763)) (node (lf 12282290327) (lf 109956263641104) (lf 12282290327) (lf 12282290327)) (node (lf 118211661586583) (lf 8265123246295321624660) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366077) (lf 6567788562548890320904) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85835946946058649289785356) (lf 837761900606865448) (lf 111063291478076) (lf 85835946946058649289785356)) (node (lf 12953559201) (lf 954865381221548060) (lf 12953559201) (lf 12953559201)) (node (lf 1827031) (lf 1004418175020449804) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 7453223273088327909388) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 90169885884436) (lf 2483101701)) (node (lf 1384489) (lf 954873085252239432) (lf 1384489) (lf 1384489)) (node (lf 8634058124478159274122) (lf 7084387489496965791790) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 134153237332016) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403029131) (lf 3309941) (lf 108862657576996) (lf 10403029131)) (node (lf 3288719401) (lf 105557411463184) (lf 3288719401) (lf 3288719401)) (node (lf 50033618231379) (lf 981894675969966152) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980549845) (lf 14765514844) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268876933) (lf 878297595049787416) (lf 936846584397054000) (lf 10268876933)) (node (lf 16711491737) (lf 1008919572671741968) (lf 16711491737) (lf 16711491737)) (node (lf 138003542139083) (lf 122606552866852) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104664527037) (lf 1098953083654111240) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1319067) (lf 1116985077504344104) (lf 108864805060676) (lf 1319067)) (node (lf 97926681079912863791333380) (lf 117653516156956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942183) (lf 945837291984273428) (lf 942183) (lf 942183)) (node (lf 3178773) (lf 7305676342096147333132) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221666949) (lf 3359055) (lf 8117477200926966628372) (lf 13221666949)) (node (lf 1400875) (lf 123158389325900) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 8265123225404600696878) (lf 59928820162573) (lf 59928820162573)) (node (lf 1958119) (lf 990895278490615868) (lf 1958119) (lf 1958119))) (node (node (lf 9463480452) (lf 3383707) (lf 765703199339659302) (lf 9463480452)) (node (lf 11289920815357025861650) (lf 1008898681950502928) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1744981) (lf 9298140907827865796680) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 1099008064269221996) (lf 16577650871) (lf 16577650871))) (node (node (lf 1253401) (lf 1134996726496591896) (lf 1062957271447273520) (lf 1253401)) (node (lf 9224227824150619963546) (lf 756688305382555672) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398294557) (lf 846751503112175624) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105595) (lf 7674737322161552801800) (lf 2105595) (lf 2105595))) (node (node (lf 2214830097) (lf 981891932828155950) (lf 13154189380) (lf 2214830097)) (node (lf 118211393167559) (lf 1135026961187029020) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990819) (lf 945846088077295652) (lf 1990819) (lf 1990819)) (node (lf 3408159) (lf 76972793659404) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3408215) (lf 6936741473815424745508) (lf 11208351879)) (node (lf 4093992997) (lf 963886881576763476) (lf 4093992997) (lf 4093992997)) (node (lf 131405532717255) (lf 9298113878533520130106) (lf 131405532717255) (lf 131405532717255)) (node (lf 1990771) (lf 1062957271447494724) (lf 1990771) (lf 1990771))) (node (node (lf 11745222791) (lf 92369915805712) (lf 11140923430) (lf 11745222791)) (node (lf 1548437) (lf 864791188308672528) (lf 1548437) (lf 1548437)) (node (lf 134704470319253) (lf 1008926169741606988) (lf 134704470319253) (lf 134704470319253)) (node (lf 8255135803) (lf 6936642379230459625480) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 113262784528412) (lf 14764703792) (lf 6107144219)) (node (lf 16980123837) (lf 9150548914451132366872) (lf 16980123837) (lf 16980123837)) (node (lf 139103322218715) (lf 738667311078342668) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067577) (lf 1098953083654569992) (lf 8658067577) (lf 8658067577))) (node (node (lf 352291) (lf 864793393975787578) (lf 115462277578826) (lf 352291)) (node (lf 57729796874311) (lf 7822257249148155150376) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547845) (lf 1004400584847409194) (lf 16443547845) (lf 16443547845)) (node (lf 3359023) (lf 7674728317161321299980) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 8707800028486463782924) (lf 1204359)) (node (lf 56628540137479) (lf 954870336271843392) (lf 134155183489116) (lf 56628540137479)) (node (lf 58829979623499) (lf 1116985074618302504) (lf 58829979623499) (lf 58829979623499)) (node (lf 13282196222757367775272) (lf 107764957872176) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 900812293645844612) (lf 3260771) (lf 97867541135396) (lf 900812293645844612)) (node (lf 61026184060971) (lf 83564762955792) (lf 61026184060971) (lf 61026184060971)) (node (lf 12396644407632502292552) (lf 8265096213702441074752) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 139104933028083) (lf 1098989372571549770) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013707411) (lf 117660831105040) (lf 7674728333653995716650) (lf 12013707411)) (node (lf 1581239) (lf 1008916274136809488) (lf 1581239) (lf 1581239)) (node (lf 999917328870719638) (lf 8265123247394833252438) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 114852675792889672121417788) (lf 7231889363602151653384) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663780156267462668) (lf 864783491928686632) (lf 9002920938456868274236) (lf 85837127663780156267462668)) (node (lf 565315) (lf 954868679756480540) (lf 565315) (lf 565315)) (node (lf 12986944728738600452128) (lf 990868890211549196) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3285391) (lf 738667311682322444) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 3227975) (lf 846758097833033748) (lf 4630618117)) (node (lf 26940786663433) (lf 1008916280780783688) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921869) (lf 864786791067549742) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 12819251250) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 3449251) (lf 8707773020082839044132) (lf 13624270987)) (node (lf 26941189333009) (lf 117653515763728) (lf 26941189333009) (lf 26941189333009)) (node (lf 120410953392339) (lf 7822347338732888768584) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147479) (lf 852063) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691192343) (lf 900809545872900120) (lf 936852081955274800) (lf 3691192343)) (node (lf 32439015923739) (lf 981902372551442448) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675210) (lf 120959097626716) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345131196) (lf 103363220307976) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1826977) (lf 837765199141748782) (lf 7674755369545411149892) (lf 1826977)) (node (lf 125907571875973) (lf 138546787221532) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925349) (lf 990873288258060308) (lf 1925349) (lf 1925349)) (node (lf 3375385) (lf 8117333081340843999244) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1006706695) (lf 3178833) (lf 120956211920916) (lf 1006706695)) (node (lf 7181131819) (lf 954876381639639118) (lf 7181131819) (lf 7181131819)) (node (lf 100344827939109294114947084) (lf 7600923349557583544374) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943791) (lf 1099000917242314812) (lf 16040943791) (lf 16040943791))) (node (node (lf 9463480452) (lf 10939293712) (lf 882796790993518630) (lf 9463480452)) (node (lf 133603213631667) (lf 837765192095219728) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135158341) (lf 981897974504865868) (lf 64327135158341) (lf 64327135158341)) (node (lf 70926621122665) (lf 630578717843881992) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1261025489527685128) (lf 107214061027356) (lf 108858631045168) (lf 1261025489527685128)) (node (lf 35738222026781) (lf 7896071238244798824472) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555767885) (lf 1004418174752014344) (lf 53332555767885) (lf 53332555767885)) (node (lf 2105535) (lf 8707773004689676255240) (lf 2105535) (lf 2105535))) (node (node (lf 4362346521) (lf 1116999921649516590) (lf 9003002007648207601732) (lf 4362346521)) (node (lf 118210990497927) (lf 6862972514117985091624) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315726437) (lf 14966620196) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 7231970430594467725324) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 8117333094534983532580) (lf 13356032135)) (node (lf 7315365931) (lf 1117009268907638868) (lf 7315365931) (lf 7315365931)) (node (lf 8781650092566125297862) (lf 7822320312737077985344) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7718199347) (lf 909835982755938374) (lf 7718199347) (lf 7718199347))) (node (node (lf 26939175837705) (lf 107214061027344) (lf 846770192460939306) (lf 26939175837705)) (node (lf 2007189) (lf 864793387331960848) (lf 2007189) (lf 2007189)) (node (lf 134704470204565) (lf 1135030259721961548) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980598971) (lf 8117233999950018412552) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627467) (lf 119857706909724) (lf 120953259130928) (lf 12550627467)) (node (lf 516155) (lf 864783491727163420) (lf 516155) (lf 516155)) (node (lf 123160135155924) (lf 76972189679628) (lf 123160135155924) (lf 123160135155924)) (node (lf 8658034753) (lf 666609713886167052) (lf 8658034753) (lf 8658034753))) (node (node (lf 1400995) (lf 107214866579514) (lf 120959835799626) (lf 1400995)) (node (lf 44535120437257) (lf 7600923341861002149928) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 882810541734133802) (lf 7449944167) (lf 7449944167)) (node (lf 3326257) (lf 882782499758440460) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 9002902897670079692812) (lf 90117)) (node (lf 10773348921001831055364) (lf 981886984287633466) (lf 9003074068540780544074) (lf 10773348921001831055364)) (node (lf 110514274869385) (lf 9150449844055423057960) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 936842187357421610) (lf 16040911047) (lf 16040911047))) (node (node (lf 40134926016521) (lf 3244381) (lf 882795691481890852) (lf 40134926016521)) (node (lf 4094042125) (lf 1135024764781297750) (lf 4094042125) (lf 4094042125)) (node (lf 1712209) (lf 9298059838636526469184) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 14966898758) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907356971112272592904) (lf 102259078152208) (lf 93465468076074) (lf 82209907356971112272592904)) (node (lf 1499191) (lf 927847081589604368) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 9150548944137946316878) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846119099) (lf 7231862342004387381256) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237069837) (lf 136352529055772) (lf 7674728343549600366652) (lf 51129237069837)) (node (lf 1564855) (lf 1008898681950502940) (lf 1564855) (lf 1564855)) (node (lf 1826911) (lf 882782499154460684) (lf 1826911) (lf 1826911)) (node (lf 17249050817) (lf 8707529812508821061644) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1597579) (lf 3506497) (lf 129751768203276) (lf 1597579)) (node (lf 127005338443943) (lf 1008913531800387648) (lf 127005338443943) (lf 127005338443943)) (node (lf 99740291233317385788735498) (lf 9298113868637915480104) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742763) (lf 1564720) (lf 7315742763) (lf 7315742763))) (node (node (lf 1006739467) (lf 3309929) (lf 7453367401470543560740) (lf 1006739467)) (node (lf 96218744414351) (lf 83567984181264) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396644407632368042000) (lf 9150548936441364922432) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 139104933028069) (lf 14966997074) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7748434236364146507923) (lf 136352529055760) (lf 8707800044979138199594) (lf 7748434236364146507923)) (node (lf 1581209) (lf 117653516156944) (lf 1581209) (lf 1581209)) (node (lf 51133398278219) (lf 9298276023513268551766) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067180221) (lf 801715503818473480) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 778273) (lf 107213658619944) (lf 12617318460) (lf 778273)) (node (lf 1630403) (lf 954873077803057180) (lf 1630403) (lf 1630403)) (node (lf 141302345474209) (lf 1099000914021089292) (lf 141302345474209) (lf 141302345474209)) (node (lf 3293449) (lf 91268860657676) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000343173) (lf 3162443) (lf 81370840170516) (lf 10000343173)) (node (lf 57727112224777) (lf 113262784528460) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132458688525) (lf 8265006131814288850990) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980484331) (lf 1004410481660166204) (lf 16980484331) (lf 16980484331))) (node (node (lf 1155085) (lf 3375485) (lf 115459727441956) (lf 1155085)) (node (lf 35737416572945) (lf 837761893560287248) (lf 35737416572945) (lf 35737416572945)) (node (lf 133605361377491) (lf 8043735289215570313288) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130791) (lf 16376127604) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429659287) (lf 927848735823216664) (lf 1062952873400696880) (lf 14429659287)) (node (lf 103916399583387) (lf 1117015860944044048) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810525) (lf 1004384089891045384) (lf 1810525) (lf 1810525)) (node (lf 1056863) (lf 7453367386077380771848) (lf 1056863) (lf 1056863))) (node (node (lf 1237135) (lf 900827139535339566) (lf 114362363281476) (lf 1237135)) (node (lf 8412670170696942895236) (lf 981901273039798300) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990887) (lf 1004400584444756004) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 846753699786522636) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764852231) (lf 3162451) (lf 1062930883168501780) (lf 4764852231)) (node (lf 1053937981793255562) (lf 981897981551394894) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 43435743043599) (lf 8265069186607118663734) (lf 43435743043599) (lf 43435743043599)) (node (lf 17248919761) (lf 1004418178778546244) (lf 17248919761) (lf 17248919761))) (node (node (lf 3154239499) (lf 119857706909763) (lf 1098969576328527910) (lf 3154239499)) (node (lf 1466517) (lf 954858784151683088) (lf 1466517) (lf 1466517)) (node (lf 64327672045589) (lf 981901273039798348) (lf 64327672045589) (lf 64327672045589)) (node (lf 140754200477940) (lf 7674476113383164837896) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10268876937) (lf 105564055535644) (lf 1098989367538040880) (lf 10268876937)) (node (lf 4362575901) (lf 927825091357147160) (lf 4362575901) (lf 4362575901)) (node (lf 68725987057693) (lf 1062954524547579912) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023663) (lf 8707809033486695284744) (lf 2023663) (lf 2023663))) (node (node (lf 12953329817) (lf 878307492667850806) (lf 115462009143366) (lf 12953329817)) (node (lf 8486430125394151096454) (lf 7822203205952626606120) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693637) (lf 882796792805621798) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 103363488743436) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 8117477196528920117260) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1135014320964337722) (lf 1062963868517335120) (lf 1368103)) (node (lf 936859236700815496) (lf 8043681228427855724584) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15503777959) (lf 14966669354) (lf 15503777959) (lf 15503777959))) (node (node (lf 110511187370119) (lf 3408225) (lf 990882084149395492) (lf 110511187370119)) (node (lf 7315365925) (lf 1117012567442522202) (lf 7315365925) (lf 7315365925)) (node (lf 53331750412361) (lf 981890277923455040) (lf 53331750412361) (lf 53331750412361)) (node (lf 16309182643) (lf 1004418179181199434) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907429036952849055752) (lf 109964249595920) (lf 7231970447087142141994) (lf 82209907429036952849055752)) (node (lf 11437512784544503480342) (lf 1008911876090232848) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12618104422856248672278) (lf 9150593980134220103758) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926889558125) (lf 9002749773083725561864) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 51129237020685) (lf 878297596123529256) (lf 9002893916859104002108) (lf 51129237020685)) (node (lf 11806492703664705601568) (lf 954863182198259740) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 778319) (lf 909804096918732812) (lf 778319) (lf 778319)) (node (lf 2105537) (lf 6936714439023520940044) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1089541) (lf 3195205) (lf 9003001976861882023948) (lf 1089541)) (node (lf 8486285992611741450374) (lf 109962102145096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 981897982089117834) (lf 7084369475098456277038) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906726091) (lf 6979838000) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033287691) (lf 3482023) (lf 8707745998485074772004) (lf 5033287691)) (node (lf 1071961176664260750) (lf 92361661317136) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101206729) (lf 927851479636213832) (lf 15101206729) (lf 15101206729)) (node (lf 16712114389) (lf 1062964968028889170) (lf 16712114389) (lf 16712114389))) (node (node (lf 10182981044251920580612) (lf 107212584484888) (lf 134151828045866) (lf 10182981044251920580612)) (node (lf 2039961) (lf 138546787221520) (lf 2039961) (lf 2039961)) (node (lf 121510733439179) (lf 9298276029010826690656) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224653533) (lf 9127198728) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 188431) (lf 963877533915988008) (lf 1062952873401057340) (lf 188431)) (node (lf 46734412161093) (lf 1135017065582231580) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005126304) (lf 1004410478975811604) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3440913) (lf 6567806579146423091212) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11074117765) (lf 3375437) (lf 107762072190996) (lf 11074117765)) (node (lf 11342766217) (lf 119857706909772) (lf 11342766217) (lf 11342766217)) (node (lf 44535388872717) (lf 927837185985052718) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449731119) (lf 12819333180) (lf 7449731119) (lf 7449731119))) (node (node (lf 5167521805) (lf 3506557) (lf 134151425392676) (lf 5167521805)) (node (lf 63225878470707) (lf 927833887449874448) (lf 63225878470707) (lf 63225878470707)) (node (lf 8929188018558074372242) (lf 8265105225299742343240) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880247) (lf 1062972122370768988) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642887) (lf 981891931351760920) (lf 13153894448) (lf 14429642887)) (node (lf 7010609527555859234970) (lf 1008889885857382424) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555816989) (lf 74773166424072) (lf 53332555816989) (lf 53332555816989)) (node (lf 974943) (lf 8117450172732132589576) (lf 974943) (lf 974943))) (node (node (lf 8191210140627507527822) (lf 927848737299611694) (lf 9002947964452679057476) (lf 8191210140627507527822)) (node (lf 98531217821735768226848834) (lf 1008923970718318620) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925315) (lf 1004410480049553444) (lf 1925315) (lf 1925315)) (node (lf 3490077) (lf 936825693676109836) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134560903) (lf 3293523) (lf 91270471270436) (lf 10134560903)) (node (lf 4094042155) (lf 1135020366734786638) (lf 4094042155) (lf 4094042155)) (node (lf 100949364644900102929432590) (lf 9298023806540972556346) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753462198480) (lf 990899676537126980) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 5301985295) (lf 10938974224) (lf 9002893904764476096550) (lf 5301985295)) (node (lf 12013838485) (lf 1116988373152940048) (lf 12013838485) (lf 12013838485)) (node (lf 121510330785941) (lf 981902372551442508) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615675) (lf 8707493781512778776584) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946378259) (lf 10939367452) (lf 14093533232) (lf 1946378259)) (node (lf 12953559227) (lf 7896134288639582126104) (lf 12953559227) (lf 12953559227)) (node (lf 68725718491165) (lf 860268902083624972) (lf 68725718491165) (lf 68725718491165)) (node (lf 1958079) (lf 134149546344456) (lf 1958079) (lf 1958079))) (node (node (lf 1335331) (lf 981884785264377910) (lf 114362765934666) (lf 1335331)) (node (lf 44535120453701) (lf 7084387486198430908456) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 105014769352746) (lf 16443613413) (lf 16443613413)) (node (lf 3375405) (lf 9002857861673805905932) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 114358605185036) (lf 1335429)) (node (lf 56628540153895) (lf 107215269232704) (lf 9003002015344788996178) (lf 56628540153895)) (node (lf 114362699776136) (lf 954855485617045544) (lf 114362699776136) (lf 114362699776136)) (node (lf 13282196222757368004680) (lf 1099000916034355242) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 110512261243017) (lf 3514795) (lf 7305712384087305895972) (lf 110512261243017)) (node (lf 11068532865973654683660) (lf 1135030262339436640) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 44535388905489) (lf 8043708263219759530048) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727597867093) (lf 1062960575552520266) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5570453523) (lf 113262784528400) (lf 846770195413827626) (lf 5570453523)) (node (lf 16577388711) (lf 927851479636181008) (lf 16577388711) (lf 16577388711)) (node (lf 135804116164759) (lf 9150566961834990714964) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329235005) (lf 747672311913824264) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127537679366701088780) (lf 878304193193394216) (lf 8117477222917199183932) (lf 85837127537679366701088780)) (node (lf 17248559293) (lf 1135009369000722460) (lf 17248559293) (lf 17248559293)) (node (lf 1827023) (lf 12818939916) (lf 1827023) (lf 1827023)) (node (lf 3195139) (lf 7674584201973245181964) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 747678905225494548) (lf 4630585349)) (node (lf 26940786663461) (lf 963880284506996808) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921925) (lf 7822257252446690033710) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846250187) (lf 134155384815664) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476770955) (lf 3342709) (lf 8707755005684329529380) (lf 11476770955)) (node (lf 4362477615) (lf 109955994845200) (lf 4362477615) (lf 4362477615)) (node (lf 102158438020456222141603906) (lf 1008916274136842312) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443547861) (lf 14764728412) (lf 16443547861) (lf 16443547861))) (node (node (lf 14295441557) (lf 837759151089598488) (lf 11945787440) (lf 14295441557)) (node (lf 1116998272919339160) (lf 963886874261880848) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 138003542139035) (lf 14965792816) (lf 138003542139035) (lf 138003542139035)) (node (lf 139104664395965) (lf 97865662087176) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1319063) (lf 1134999476013858856) (lf 8117459212916736180292) (lf 1319063)) (node (lf 97926681115941660810297348) (lf 119852807847964) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942115) (lf 12819005460) (lf 942115) (lf 942115)) (node (lf 3277077) (lf 7453250294686092181516) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3408207) (lf 8707773011286746021908) (lf 13221798021)) (node (lf 3959808043) (lf 136352529055820) (lf 3959808043) (lf 3959808043)) (node (lf 59929625468997) (lf 9298167915131978907694) (lf 59929625468997) (lf 59929625468997)) (node (lf 1958095) (lf 1004423675799896124) (lf 1958095) (lf 1958095))) (node (node (lf 9463480452) (lf 3408255) (lf 6936741474914936373286) (lf 9463480452)) (node (lf 12550856883) (lf 1116985074618007568) (lf 12550856883) (lf 12550856883)) (node (lf 51132995625029) (lf 9298167929425630068808) (lf 51132995625029) (lf 51132995625029)) (node (lf 9150697582724241866934) (lf 5460866824533992112136) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13745439023113) (lf 1135014318682636312) (lf 1098986069003108400) (lf 13745439023113)) (node (lf 9224227823600260169882) (lf 7084333434206809341976) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605901) (lf 882810539452432392) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105591) (lf 108860778528776) (lf 2105591) (lf 2105591))) (node (node (lf 4362346525) (lf 1008901984982138926) (lf 129755526299716) (lf 4362346525)) (node (lf 127007486189767) (lf 1117015860944044060) (lf 127007486189767) (lf 127007486189767)) (node (lf 1597603) (lf 1004418176631062564) (lf 1597603) (lf 1597603)) (node (lf 3440927) (lf 1062926485121531916) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 7305676355290286866468) (lf 13355835527)) (node (lf 2885984269) (lf 981901280086278228) (lf 2885984269) (lf 2885984269)) (node (lf 113813078204559) (lf 8265105217603160948794) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679251) (lf 1062972120760156228) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706439) (lf 92363473354768) (lf 129753513033766) (lf 13892706439)) (node (lf 2007229) (lf 900819985864507408) (lf 2007229) (lf 2007229)) (node (lf 134705007206597) (lf 1117012562409111628) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980599027) (lf 7231790284410349322248) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107389979) (lf 116561319460892) (lf 852016) (lf 6107389979)) (node (lf 138551351550138) (lf 8265123213309972791320) (lf 138551351550138) (lf 138551351550138)) (node (lf 139103053766869) (lf 860280996711710732) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067553) (lf 9003074032256896827400) (lf 8658067553) (lf 8658067553))) (node (node (lf 417827) (lf 878307492936286266) (lf 8117513259410799607882) (lf 417827)) (node (lf 44535120453641) (lf 9297996775047603634216) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547813) (lf 846770192662364202) (lf 16443547813) (lf 16443547813)) (node (lf 3408175) (lf 7748515293456293724172) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 9002947933666353479692) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 963877535526600768) (lf 15838576744) (lf 88859811084653856798556166)) (node (lf 99740291233317385855918146) (lf 1134999473396219944) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13282196222757233557544) (lf 107758515421232) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 7379454317793297612932) (lf 3309923) (lf 7674692301558441803812) (lf 7379454317793297612932)) (node (lf 61026049777679) (lf 756688302966505488) (lf 61026049777679) (lf 61026049777679)) (node (lf 101553310987325458780586000) (lf 9150539929242110165056) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712114419) (lf 1099000918181838922) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161191059) (lf 119857706909712) (lf 107763548586026) (lf 14161191059)) (node (lf 1499305) (lf 1117002666804314128) (lf 1499305) (lf 1499305)) (node (lf 1108007568553951382) (lf 9150566962934502342742) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852565098911132447113276) (lf 7453250292487068925960) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85837127663781805736230924) (lf 878307491728326696) (lf 8117504244514963456060) (lf 85837127663781805736230924)) (node (lf 581699) (lf 1008911876090232860) (lf 581699) (lf 581699)) (node (lf 12987084341976450695200) (lf 105012756545548) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293443) (lf 8707601870102859120652) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3260743) (lf 882786895388868628) (lf 2483200005)) (node (lf 57727649128487) (lf 1117002671837872200) (lf 57727649128487) (lf 57727649128487)) (node (lf 51132458688581) (lf 7600923345159537033262) (lf 51132458688581) (lf 51132458688581)) (node (lf 68726792478797) (lf 11946156082) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11476885643) (lf 3506553) (lf 114360215797796) (lf 11476885643)) (node (lf 35737416622097) (lf 123151744991248) (lf 35737416622097) (lf 35737416622097)) (node (lf 133605092925651) (lf 8043708267617806041160) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147447) (lf 1826920) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838675991) (lf 900827138058944536) (lf 945859281344233520) (lf 5838675991)) (node (lf 67623924949035) (lf 1008923970718318608) (lf 67623924949035) (lf 67623924949035)) (node (lf 8191345281055680184474) (lf 12818645087) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345000124) (lf 8117414143935113560072) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269911) (lf 878304193596047406) (lf 111063828348996) (lf 1269911)) (node (lf 125908377182341) (lf 963883575726948380) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990885) (lf 1062930883168428052) (lf 1990885) (lf 1990885)) (node (lf 3408153) (lf 765688909446594572) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1543577607) (lf 3211601) (lf 9932963860) (lf 1543577607)) (node (lf 102816082649227) (lf 954876383787122766) (lf 102816082649227) (lf 102816082649227)) (node (lf 100344827939109294114897932) (lf 7822284278442500816950) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911055) (lf 891820491177246788) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155204) (lf 10939293724) (lf 891803990382477350) (lf 1155204)) (node (lf 133603213598867) (lf 864786790262095888) (lf 133603213598867) (lf 133603213598867)) (node (lf 46734814781461) (lf 1008919572671742028) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693423836756623476) (lf 6936606350433440595976) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1261025489527668744) (lf 100066497314844) (lf 945866977925742640) (lf 1261025489527668744)) (node (lf 68723839311931) (lf 8265006119719660945432) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057749) (lf 12818907144) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056439) (lf 114358336749576) (lf 2056439) (lf 2056439))) (node (node (lf 6509830169) (lf 1135002774548742190) (lf 1062957271447568452) (lf 6509830169)) (node (lf 127008023109831) (lf 7084333443002902364200) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852597349) (lf 990882084351082532) (lf 7852597349) (lf 7852597349)) (node (lf 3178789) (lf 7305757406889440149516) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122313) (lf 3440987) (lf 765702103586127908) (lf 1122313)) (node (lf 7315218445) (lf 1135023667417153620) (lf 7315218445) (lf 7315218445)) (node (lf 8191291231262545068174) (lf 7896107289032050409536) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577896691) (lf 945864786217418822) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361882121) (lf 100066497314832) (lf 882798990016774186) (lf 44531361882121)) (node (lf 12684927125) (lf 900822184887795728) (lf 12684927125) (lf 12684927125)) (node (lf 1098999269653364932) (lf 1135043453861691468) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16846315739) (lf 6125057697579801018376) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111115) (lf 119859854393372) (lf 1098999263142838320) (lf 14698111115)) (node (lf 516151) (lf 900812289282998300) (lf 516151) (lf 516151)) (node (lf 1135030266232520916) (lf 860285394758287372) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8657838145) (lf 6936642381429482881036) (lf 8657838145) (lf 8657838145))) (node (node (lf 1466531) (lf 927843788759089210) (lf 129755928952906) (lf 1466531)) (node (lf 57729259970569) (lf 7822284270745919422504) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 882798991828877354) (lf 7047274567) (lf 7047274567)) (node (lf 3162419) (lf 8707745985290935238668) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 286725) (lf 3408183) (lf 7674755338759085572108) (lf 286725)) (node (lf 11342749829) (lf 1008908582051905594) (lf 9002956978249003581520) (lf 11342749829)) (node (lf 114912455614601) (lf 9298023796645367906344) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911015) (lf 1004418177033715754) (lf 16040911015) (lf 16040911015))) (node (node (lf 40134926082057) (lf 3277149) (lf 891802890870849572) (lf 40134926082057)) (node (lf 7315365937) (lf 1135024766928781398) (lf 7315365937) (lf 7315365937)) (node (lf 44535523156041) (lf 927847081589702720) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880243) (lf 990900782491205702) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907429028706310520840) (lf 105564055535632) (lf 1062942977795948586) (lf 82209907429028706310520840)) (node (lf 30239992635415) (lf 954868679756480528) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653250196) (lf 9298122896727891165262) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9298289549712696230074) (lf 90169080578056) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 33537319477269) (lf 138549404860444) (lf 107764756545596) (lf 33537319477269)) (node (lf 1564847) (lf 1134999473395925020) (lf 1564847) (lf 1564847)) (node (lf 794719) (lf 891817738975625228) (lf 794719) (lf 794719)) (node (lf 2105593) (lf 6125057699778824273932) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1335443) (lf 3522881) (lf 134149814779916) (lf 1335443)) (node (lf 127005875364007) (lf 1116999922857476160) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314800843) (lf 8265123222106065813544) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 778288) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885787659) (lf 3342697) (lf 7674728330355460833316) (lf 2885787659)) (node (lf 131403384938639) (lf 954846689523597328) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085573321) (lf 8265123235300205346880) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104933028053) (lf 990907373118521426) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1220629) (lf 138549404860432) (lf 120957688315946) (lf 1220629)) (node (lf 2040001) (lf 119852807847952) (lf 2040001) (lf 2040001)) (node (lf 104576584825608357357961242) (lf 9150593986731289870426) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067049149) (lf 846751500763267080) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 221207) (lf 927833893154439208) (lf 129754989428796) (lf 221207)) (node (lf 1663171) (lf 963880277192015900) (lf 1663171) (lf 1663171)) (node (lf 1153045214564942032) (lf 105013292957716) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326221) (lf 747674510937079820) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074084997) (lf 3195211) (lf 1098959680723877908) (lf 11074084997)) (node (lf 57727649128457) (lf 116561319460940) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928551710733) (lf 9150449847353957941294) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980484325) (lf 891817742196850748) (lf 16980484325) (lf 16980484325))) (node (node (lf 42333143932939) (lf 3391869) (lf 120957285662756) (lf 42333143932939)) (node (lf 11215908654132681310224) (lf 864783491727163408) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 120410953375891) (lf 8265096218100487585864) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130775) (lf 16375513183) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159251) (lf 954870333587488792) (lf 891820483057057840) (lf 12282159251)) (node (lf 138001394393259) (lf 864774695634042904) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555817045) (lf 860277697908342792) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007735) (lf 7674728314962298044424) (lf 1007735) (lf 1007735))) (node (node (lf 1564823) (lf 95668450983982) (lf 8117504248913009967172) (lf 1564823)) (node (lf 1026937276495052932) (lf 1008922871206674460) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892547) (lf 860290893927120932) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 882782497342357516) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764917767) (lf 3195219) (lf 6272640672762163413028) (lf 4764917767)) (node (lf 1053944578863022218) (lf 1008919577168183374) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 61028197556239) (lf 8265123229802647207990) (lf 61028197556239) (lf 61028197556239)) (node (lf 140753462198480) (lf 13154902084) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 5301723147) (lf 138549404860483) (lf 103365233573926) (lf 5301723147)) (node (lf 2007219) (lf 963865983540641808) (lf 2007219) (lf 2007219)) (node (lf 64327135043605) (lf 1008922871206674508) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 76974940848136) (lf 2056315) (lf 2056315))) (node (node (lf 10805780617) (lf 107215269134364) (lf 13959299120) (lf 10805780617)) (node (lf 8389140541) (lf 963853888912982040) (lf 8389140541) (lf 8389140541)) (node (lf 68725718556749) (lf 1062924286098661384) (lf 68725718556749) (lf 68725718556749)) (node (lf 2023647) (lf 120955406614536) (lf 2023647) (lf 2023647))) (node (node (lf 15100813465) (lf 900827140072210486) (lf 13288407110) (lf 15100813465)) (node (lf 8486466154191170060422) (lf 8264925063722461151272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564549) (lf 12819152934) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 8117414146134136815628) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 8707773006888699510796) (lf 1106053)) (node (lf 30239724216359) (lf 900825489529700416) (lf 120960372670546) (lf 30239724216359)) (node (lf 936859236700815496) (lf 8265042157312772997160) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1108016365720617126) (lf 990885382885965866) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 110512261111943) (lf 3440993) (lf 90166933192740) (lf 110512261111943)) (node (lf 7315169293) (lf 1135026963804553306) (lf 7315169293) (lf 7315169293)) (node (lf 44535523123217) (lf 1008911876090331200) (lf 44535523123217) (lf 44535523123217)) (node (lf 9224480056519836713138) (lf 13556768842) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1204243) (lf 10939367440) (lf 7674692304856976687146) (lf 1204243)) (node (lf 12282388647) (lf 1116998268757737488) (lf 12282388647) (lf 12282388647)) (node (lf 12618104422856248573974) (lf 9298167932724164952142) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70926889558077) (lf 6272640657369000624136) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 51131384569877) (lf 819747502097350696) (lf 108864268189756) (lf 51131384569877)) (node (lf 96718788228421268288176160) (lf 864793387331960860) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1843423) (lf 936825694683004940) (lf 1843423) (lf 1843423)) (node (lf 17248821441) (lf 7231862344203410636812) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 872488965) (lf 3227973) (lf 1062926485121990668) (lf 872488965)) (node (lf 8486322021408760414342) (lf 109964249628744) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053955576127045770) (lf 7822239238048180518958) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906726059) (lf 12818645040) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033517067) (lf 3178869) (lf 9002893903664964468772) (lf 5033517067)) (node (lf 1071961176664227982) (lf 95660598853648) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123159329751240) (lf 954873077803089992) (lf 123159329751240) (lf 123159329751240)) (node (lf 139104664461525) (lf 1062972121699680338) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10182981046450943836164) (lf 756694357796782104) (lf 1062942977796407338) (lf 10182981046450943836164)) (node (lf 12953395353) (lf 954876376337989648) (lf 12953395353) (lf 12953395353)) (node (lf 138003542139091) (lf 105012756471820) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224653501) (lf 74773770403848) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 778263) (lf 981877088682983464) (lf 7453376426261984362564) (lf 778263)) (node (lf 97926681115943860034904130) (lf 113254932774940) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1153045214564843680) (lf 891817739512496148) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3457297) (lf 6936741460621285212172) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221601413) (lf 3391821) (lf 108861583835156) (lf 13221601413)) (node (lf 11342749833) (lf 119859854393420) (lf 11342749833) (lf 11342749833)) (node (lf 59929625501773) (lf 1008901980485681198) (lf 59929625501773) (lf 59929625501773)) (node (lf 13503516619794991923246) (lf 12617244732) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5167620109) (lf 3539325) (lf 1062939679261524004) (lf 5167620109)) (node (lf 11289920815357227327522) (lf 954855485616750608) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8929206032956583854226) (lf 9298122893429356281928) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577781975) (lf 1099000919389798492) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 1008913529116033048) (lf 990899676335603760) (lf 14429905047)) (node (lf 9224227824150620029098) (lf 6420223625954293252120) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398294605) (lf 860285394489851912) (lf 51133398294605) (lf 51133398294605)) (node (lf 909407) (lf 882780300735184904) (lf 909407) (lf 909407))) (node (node (lf 1318945) (lf 954870335063883822) (lf 115461874925636) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 1117010363385823260) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925283) (lf 909817291058266148) (lf 1925283) (lf 1925283)) (node (lf 3522845) (lf 9395634188) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208302727) (lf 3342675) (lf 747687705076613156) (lf 11208302727)) (node (lf 3288686605) (lf 1135020368882270286) (lf 3288686605) (lf 3288686605)) (node (lf 114912858300615) (lf 1008908577555447866) (lf 114912858300615) (lf 114912858300615)) (node (lf 17181819088) (lf 1004423676336767044) (lf 17181819088) (lf 17181819088))) (node (node (lf 11745222795) (lf 13086457872) (lf 114360350015526) (lf 11745222795)) (node (lf 16443138197) (lf 1135002771930857488) (lf 16443138197) (lf 16443138197)) (node (lf 134704470319301) (lf 1008923970718318668) (lf 134704470319301) (lf 134704470319301)) (node (lf 8255332411) (lf 6051198663690790535176) (lf 8255332411) (lf 8255332411))) (node (node (lf 1946378251) (lf 13086851100) (lf 990907372917112880) (lf 1946378251)) (node (lf 139101174472891) (lf 8265069170114444247064) (lf 139101174472891) (lf 139101174472891)) (node (lf 105181121531399715726983244) (lf 666609717040283660) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 9445859000902036996286) (lf 8707854069482969071624) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 303139) (lf 1008913531129298998) (lf 8117504252211544850506) (lf 303139)) (node (lf 57729259987013) (lf 7379535391378320605224) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 122606955397162) (lf 15906676933) (lf 15906676933)) (node (lf 3391789) (lf 7305793435686459179020) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 8117504218126684389388) (lf 1597573)) (node (lf 30239724199943) (lf 927847087293972544) (lf 14764802140) (lf 30239724199943)) (node (lf 1663051) (lf 981877083783921704) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 105015306240048) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 756688309476966532) (lf 3539297) (lf 7453286336677250744356) (lf 756688309476966532)) (node (lf 1433647) (lf 1135030264486920288) (lf 1433647) (lf 1433647)) (node (lf 53331750395921) (lf 8265069192104676802624) (lf 53331750395921) (lf 53331750395921)) (node (lf 13724918087124272316500) (lf 1062960569982378058) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10134659219) (lf 116559171977232) (lf 8707709972986590625834) (lf 10134659219)) (node (lf 100617327796375) (lf 954873077803057168) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 9298167936022699835476) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672658419804) (lf 765686706665242632) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663781805736280084) (lf 864783491727163427) (lf 909830485801779260) (lf 85837127663781805736280084)) (node (lf 1153027620231151776) (lf 900825483422728220) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1843297) (lf 9396019212) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 90169349013516) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 91269397528596) (lf 1409392645)) (node (lf 22542605918217) (lf 981894683016511560) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132727140427) (lf 8264979110216524578862) (lf 51132727140427) (lf 51132727140427)) (node (lf 16846250155) (lf 1004406082942500914) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624254603) (lf 3252619) (lf 111061680865316) (lf 13624254603)) (node (lf 3288719377) (lf 5100503056) (lf 3288719377) (lf 3288719377)) (node (lf 102158438002440724053245970) (lf 1117002666804346952) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9298276040563618513108) (lf 14967079004) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 954846693886673028) (lf 878304192119652376) (lf 97863514603568) (lf 954846693886673028)) (node (lf 1531963) (lf 981901273039798288) (lf 1531963) (lf 1531963)) (node (lf 138003407855819) (lf 107764958093380) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104127525053) (lf 7231970428395444469768) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1319055) (lf 819750800632234030) (lf 891820485338775620) (lf 1319055)) (node (lf 97926681115943859833552900) (lf 123151745384476) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 9932890132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293461) (lf 7674611223571009454092) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7231862348606289805445) (lf 3457359) (lf 9002920916466635718676) (lf 7231862348606289805445)) (node (lf 7181033515) (lf 138549404860492) (lf 7181033515) (lf 7181033515)) (node (lf 51132458639373) (lf 7822257256844736544822) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958063) (lf 105015977771068) (lf 1958063) (lf 1958063))) (node (node (lf 9463480452) (lf 3441023) (lf 801731996492890150) (lf 9463480452)) (node (lf 12550824083) (lf 1134999473395925008) (lf 12550824083) (lf 12550824083)) (node (lf 64327672045651) (lf 954876376337989708) (lf 64327672045651) (lf 64327672045651)) (node (lf 2039929) (lf 6051162634893771505672) (lf 2039929) (lf 2039929))) (node (node (lf 10330320810210796666888) (lf 92369915805724) (lf 936857579513495600) (lf 10330320810210796666888)) (node (lf 1548349) (lf 7379535382582227583000) (lf 1548349) (lf 1548349)) (node (lf 51133398229021) (lf 1004410478170505224) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105583) (lf 891787499989942280) (lf 2105583) (lf 2105583))) (node (node (lf 6509830173) (lf 1008913530592428078) (lf 134153572876356) (lf 6509830173)) (node (lf 113812943986823) (lf 1135030259721961500) (lf 113812943986823) (lf 113812943986823)) (node (lf 8929278100447367282850) (lf 12819136548) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 1098955282677366796) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208417415) (lf 3490135) (lf 7674611236765148987428) (lf 11208417415)) (node (lf 7315218469) (lf 1008922875703066708) (lf 7315218469) (lf 7315218469)) (node (lf 131405532717199) (lf 900825483691229248) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679219) (lf 1098986074036666436) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892968591) (lf 107213658325008) (lf 134151559610406) (lf 13892968591)) (node (lf 1351829) (lf 100060658843664) (lf 1351829) (lf 1351829)) (node (lf 121510330671253) (lf 1135026961187029068) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980599019) (lf 7748299118475156291592) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627475) (lf 117658683621404) (lf 15838576688) (lf 12550627475)) (node (lf 1564735) (lf 783718697226534940) (lf 1564735) (lf 1564735)) (node (lf 139103322218709) (lf 765688908842614796) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658067521) (lf 6051198665889813790732) (lf 8658067521) (lf 8658067521))) (node (node (lf 1351843) (lf 900827140340645946) (lf 8707809069770579001418) (lf 1351843)) (node (lf 57729259986953) (lf 7379562412976084877352) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 846770194809847850) (lf 15369543845) (lf 15369543845)) (node (lf 3457327) (lf 107761535320076) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 115458116829196) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 981890282822516800) (lf 16375513192) (lf 88859811120682653817520134)) (node (lf 99739700883462732043010058) (lf 8265069178910537269288) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1925227) (lf 122608700391472) (lf 1925227) (lf 1925227))) (node (node (lf 900812294652502150) (lf 3342691) (lf 103365099356196) (lf 900812294652502150)) (node (lf 91277957943850287122169870) (lf 783709901133381648) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396576851988690042896) (lf 9298113881832055013440) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 139104664576213) (lf 14966980688) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161207443) (lf 119859854393360) (lf 7674737340853250474026) (lf 14161207443)) (node (lf 1499289) (lf 1135017065582231568) (lf 1499289) (lf 1499289)) (node (lf 1108007568553853078) (lf 9298140915524447191126) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792886373586534460) (lf 93467615510536) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270363) (lf 900812295390167080) (lf 115461338054716) (lf 270363)) (node (lf 614467) (lf 1135012667535654940) (lf 614467) (lf 614467)) (node (lf 106390194929471084095471648) (lf 1062954524816015372) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326211) (lf 6272640659568023879692) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3293511) (lf 936830091722620948) (lf 4630683653)) (node (lf 57727112241161) (lf 1135017068199903304) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710789) (lf 7822284274044454305838) (lf 59928551710789) (lf 59928551710789)) (node (lf 8389501035) (lf 14966734898) (lf 8389501035) (lf 8389501035))) (node (node (lf 13624369291) (lf 3539321) (lf 8117504231320823922724) (lf 13624369291)) (node (lf 4362477609) (lf 138546786828304) (lf 4362477609) (lf 4362477609)) (node (lf 118211795902611) (lf 8265069196502723313736) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986798647) (lf 15839256684) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838921751) (lf 89620398833688) (lf 12616958000) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 1117010363385823248) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675162) (lf 129755190755423) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872510601273245884) (lf 8707709954294892953608) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1269903) (lf 864786796906020910) (lf 8117477227315245695044) (lf 1269903)) (node (lf 1026937276696404162) (lf 981897974504865820) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1876163) (lf 1099000914557960212) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 8707628891700623392780) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617319431) (lf 3244369) (lf 129752305074196) (lf 2617319431)) (node (lf 129205167055019) (lf 963883580894396494) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 8265006136212335362102) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 891820484734795844) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 95668450910254) (lf 11140464678) (lf 1171471)) (node (lf 8929061901273685835922) (lf 900815587817930768) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135158293) (lf 1117005965339246668) (lf 64327135158293) (lf 64327135158293)) (node (lf 1693423836756623464) (lf 7231754255613330292744) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 10268893333) (lf 107214597963804) (lf 13556596784) (lf 10268893333)) (node (lf 4094124061) (lf 900803493458673688) (lf 4094124061) (lf 4094124061)) (node (lf 53332555767837) (lf 9127583752) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056431) (lf 936823496263729160) (lf 2056431) (lf 2056431))) (node (node (lf 4362346513) (lf 837769597188259894) (lf 1098986069003403332) (lf 4362346513)) (node (lf 118211393151111) (lf 7379481348182792060968) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047258181) (lf 1004423674189283364) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 7453331359479384997900) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13745036271623) (lf 3490139) (lf 8707628904894762926116) (lf 13745036271623)) (node (lf 4094042149) (lf 981902379597906006) (lf 4094042149) (lf 4094042149)) (node (lf 8781650092566125297806) (lf 8043681241621995257920) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846332147) (lf 945864779774967878) (lf 16846332147) (lf 16846332147))) (node (node (lf 44533509398541) (lf 107214597963792) (lf 909820588183650346) (lf 44533509398541)) (node (lf 16443220117) (lf 927843783054671888) (lf 16443220117) (lf 16443220117)) (node (lf 990909030104334484) (lf 7896161339924160348238) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846315707) (lf 6272631650169745866760) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698373275) (lf 123156241842204) (lf 134148204068912) (lf 14698373275)) (node (lf 516143) (lf 92364077334556) (lf 516143) (lf 516143)) (node (lf 138553499295962) (lf 860290892316508172) (lf 138553499295962) (lf 138553499295962)) (node (lf 17249050873) (lf 7231790286609372577804) (lf 17249050873) (lf 17249050873))) (node (node (lf 1351717) (lf 927848738104918074) (lf 134153975529546) (lf 1351717)) (node (lf 57729796874249) (lf 7896071247040891846696) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 1004410480452206634) (lf 7047274535) (lf 7047274535)) (node (lf 3195187) (lf 9002893890470824935436) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 7748542315054057996300) (lf 90119)) (node (lf 15369314469) (lf 1008913531397734458) (lf 13959495760) (lf 15369314469)) (node (lf 114912455598217) (lf 900812289551695912) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781959) (lf 12819185706) (lf 16577781959) (lf 16577781959))) (node (node (lf 79791760605864921497911300) (lf 3318163) (lf 936838887815643172) (lf 79791760605864921497911300)) (node (lf 7315267597) (lf 1008926174237950042) (lf 7315267597) (lf 7315267597)) (node (lf 53331750412365) (lf 954868679756578880) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846315731) (lf 990900776048754758) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849072140) (lf 107215269134352) (lf 1098971775351783466) (lf 82209907429036952849072140)) (node (lf 65424633258023) (lf 963875879145439248) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 8265123242996786741326) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 738665112659066888) (lf 2072701) (lf 2072701))) (node (node (lf 51129505521677) (lf 138551552344092) (lf 8117450201319434911804) (lf 51129505521677)) (node (lf 1581121) (lf 864786790262095900) (lf 1581121) (lf 1581121)) (node (lf 778331) (lf 891789698409218060) (lf 778331) (lf 778331)) (node (lf 17249018081) (lf 6272631652368769122316) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597587) (lf 3547567) (lf 990868890815528972) (lf 1597587)) (node (lf 6715398561535624495238) (lf 1135012670153392192) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129207314768011) (lf 9150593959243499175976) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040960235) (lf 1826864) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033271307) (lf 3211631) (lf 107763145932836) (lf 5033271307)) (node (lf 855780147877691534) (lf 963853888912556048) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027448521) (lf 9150593972437638709312) (lf 14027448521) (lf 14027448521)) (node (lf 16980582645) (lf 1004423677276291154) (lf 16980582645) (lf 16980582645))) (node (node (lf 46730922074131) (lf 138551552344080) (lf 11409358890) (lf 46730922074131)) (node (lf 1384601) (lf 123151745384464) (lf 1384601) (lf 1384601)) (node (lf 104576584825608357357895706) (lf 9298167939321234718810) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719085) (lf 882780298319101960) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 221199) (lf 954870334661230632) (lf 134153036005436) (lf 221199)) (node (lf 1728707) (lf 981894675969933340) (lf 1728707) (lf 1728707)) (node (lf 1013431976714698912) (lf 882810540257738772) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375377) (lf 8707610877302113878028) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221568645) (lf 3244363) (lf 103364025614356) (lf 13221568645)) (node (lf 11342766245) (lf 117658683621452) (lf 11342766245) (lf 11342766245)) (node (lf 51132727140421) (lf 9298023799943902789678) (lf 51132727140421) (lf 51132727140421)) (node (lf 138554371817700) (lf 1004413780195098684) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1946296333) (lf 3416479) (lf 11006705700) (lf 1946296333)) (node (lf 1466419) (lf 900812289282998288) (lf 1466419) (lf 1466419)) (node (lf 8929206034056162730178) (lf 9298113886230101524552) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130743) (lf 16376389748) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642899) (lf 963859940656201752) (lf 909834881834975280) (lf 14429642899)) (node (lf 102816351084699) (lf 927825091356753944) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555817037) (lf 738665112055087112) (lf 53332555817037) (lf 53332555817037)) (node (lf 1007727) (lf 7748515291257270468616) (lf 1007727) (lf 1007727))) (node (node (lf 1564815) (lf 107214061273134) (lf 936856481612562500) (lf 1564815)) (node (lf 1630279) (lf 1135023662652096540) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 1004406082002976804) (lf 1892515) (lf 1892515)) (node (lf 3440925) (lf 891789696731316236) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4765048839) (lf 3227987) (lf 747687701318516772) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 1008919579315667022) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 61028197523471) (lf 7379562422871689527354) (lf 61028197523471) (lf 61028197523471)) (node (lf 17181819116) (lf 13154115652) (lf 17181819116) (lf 17181819116))) (node (node (lf 3154239495) (lf 89620398407696) (lf 8707709970787567370278) (lf 3154239495)) (node (lf 12685041829) (lf 981880382318559248) (lf 12685041829) (lf 12685041829)) (node (lf 121510330785989) (lf 1117009263874179148) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389615723) (lf 8117197971152999383048) (lf 8389615723) (lf 8389615723))) (node (node (lf 720660063086346376) (lf 109962102112284) (lf 114356189265968) (lf 720660063086346376)) (node (lf 68723839311901) (lf 981868287690899480) (lf 68723839311901) (lf 68723839311901)) (node (lf 51132995575837) (lf 1098983321566609416) (lf 51132995575837) (lf 51132995575837)) (node (lf 2023615) (lf 9127657480) (lf 2023615) (lf 2023615))) (node (node (lf 15101075617) (lf 107214598144054) (lf 129755660517446) (lf 15101075617)) (node (lf 8486466157489704943750) (lf 9150368779262130241576) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852564517) (lf 11140849702) (lf 7852564517) (lf 7852564517)) (node (lf 3211559) (lf 846753702739410956) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 9002920912068589207564) (lf 1138821)) (node (lf 56628003282983) (lf 900827140743299136) (lf 14093713490) (lf 56628003282983)) (node (lf 110514207752328) (lf 9298059825442386935848) (lf 110514207752328) (lf 110514207752328)) (node (lf 66527500754985) (lf 1004423674591936554) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 110511187370117) (lf 3473761) (lf 1062939679261065252) (lf 110511187370117)) (node (lf 7315365901) (lf 1135026965952036954) (lf 7315365901) (lf 7315365901)) (node (lf 53331750412305) (lf 1116998268757835840) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007157) (lf 14966931530) (lf 2007157) (lf 2007157))) (node (node (lf 3422724115) (lf 13086851088) (lf 103365502009386) (lf 3422724115)) (node (lf 16577388723) (lf 1135012667535654928) (lf 16577388723) (lf 16577388723)) (node (lf 135804116164807) (lf 8265105231896812109908) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366109) (lf 747672308155727880) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51131384569869) (lf 878301994170105896) (lf 7748542341442337062972) (lf 51131384569869)) (node (lf 11806492703664705503264) (lf 900822184887795740) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1827035) (lf 945832893937762316) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 7305649320498383061004) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 9003074034455920082956) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 927851487487967304) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173196812426) (lf 8264961095818015064110) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943819) (lf 6980100144) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 3277173) (lf 7674737337554715590692) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 102258473926672) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 963880277192048712) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 1099000918718709842) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268876947) (lf 783715955561054232) (lf 846774590507466800) (lf 10268876947)) (node (lf 16711688345) (lf 981897974504865808) (lf 16711688345) (lf 16711688345)) (node (lf 121510733439131) (lf 105013293342740) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104664527069) (lf 1062924286098276360) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 86441664369572614215221262) (lf 1008898686447255592) (lf 7674737355146901635140) (lf 86441664369572614215221262)) (node (lf 97926090784102505085681668) (lf 116553870311452) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 909808494965243924) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 7231889365801174908940) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074183301) (lf 3457357) (lf 111060607123476) (lf 11074183301)) (node (lf 92919873962120) (lf 123156241842252) (lf 92919873962120) (lf 92919873962120)) (node (lf 51132727140365) (lf 8265069182209072152622) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958123) (lf 14966816828) (lf 1958123) (lf 1958123))) (node (node (lf 81000833945388945089052676) (lf 3359103) (lf 1098968476817358884) (lf 81000833945388945089052676)) (node (lf 11289920813158002606098) (lf 981877083783626768) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8929206034056095482002) (lf 8265123239698251857992) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 134153237332072) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026202252887867526) (lf 1116999920173121560) (lf 107759119401008) (lf 7896026202252887867526)) (node (lf 9224227824150620029082) (lf 7084306412609045069848) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605909) (lf 846751500964691976) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138689183988937637950) (lf 8707745983091911983112) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 2214830105) (lf 963877534318641198) (lf 120959433146436) (lf 2214830105)) (node (lf 98531217821732469624815622) (lf 1008926169741606940) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990851) (lf 1004413778584485924) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 990868890009862156) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355786375) (lf 3359063) (lf 765702099828031524) (lf 13355786375)) (node (lf 7315267627) (lf 963886879429279828) (lf 7315267627) (lf 7315267627)) (node (lf 131405666967751) (lf 8265069188806141919290) (lf 131405666967751) (lf 131405666967751)) (node (lf 17181802704) (lf 107764958167108) (lf 17181802704) (lf 17181802704))) (node (node (lf 13892706443) (lf 92361661374480) (lf 120957419880486) (lf 13892706443)) (node (lf 1548453) (lf 837769590141796368) (lf 1548453) (lf 1548453)) (node (lf 117112149942421) (lf 1135024762163740748) (lf 117112149942421) (lf 117112149942421)) (node (lf 8255266875) (lf 666607514862911496) (lf 8255266875) (lf 8255266875))) (node (node (lf 3959660571) (lf 113260637044764) (lf 1098993765584617520) (lf 3959660571)) (node (lf 16980091067) (lf 8265105198911463276568) (lf 16980091067) (lf 16980091067)) (node (lf 123709890978005) (lf 860277698176778252) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105473) (lf 9003001974662858768392) (lf 2105473) (lf 2105473))) (node (node (lf 319523) (lf 1135007172595253302) (lf 8707800062571324244042) (lf 319523)) (node (lf 40136939708425) (lf 837761894768394280) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 860285396771553322) (lf 15906676901) (lf 15906676901)) (node (lf 3457325) (lf 7453367388276404027404) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 936825695286984716) (lf 1138823)) (node (lf 56628540203047) (lf 927848738507571264) (lf 129757136912476) (lf 56628540203047)) (node (lf 50033081294923) (lf 1008898681950797864) (lf 50033081294923) (lf 50033081294923)) (node (lf 108807751456828358694338600) (lf 122608163455024) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 900803497552822404) (lf 3162467) (lf 7674647265562168016932) (lf 900803497552822404)) (node (lf 26941189349415) (lf 1135043458626453624) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750363153) (lf 8043735284817523802176) (lf 53331750363153) (lf 53331750363153)) (node (lf 13724936101522781798484) (lf 1062972121162809418) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10403094675) (lf 116561319460880) (lf 9002857878166480322602) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 981894675969933328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951430) (lf 9298276022413756923988) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792889672658288700) (lf 6936741458422261956616) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280076) (lf 864783498371137576) (lf 8707773033276978577468) (lf 85837127663781805736280076)) (node (lf 1597507) (lf 105558217064476) (lf 1597507) (lf 1597507)) (node (lf 12987084341976450695248) (lf 14966423564) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3260675) (lf 8117306059743079727116) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 6936741465019331723284) (lf 2483134469)) (node (lf 57727112241189) (lf 1008916278633300040) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162635) (lf 7379562416274619760686) (lf 59928820162635) (lf 59928820162635)) (node (lf 15772246187) (lf 1004410480989077554) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476787339) (lf 3424633) (lf 8117477209723059650596) (lf 11476787339)) (node (lf 35737416622121) (lf 116553869918224) (lf 35737416622121) (lf 35737416622121)) (node (lf 102158438020455122562727954) (lf 1135017065582264392) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023543) (lf 1564776) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 878307490654584856) (lf 882808885621522480) (lf 1237015)) (node (lf 33539064487979) (lf 1008922871206674448) (lf 33539064487979) (lf 33539064487979)) (node (lf 120410684874907) (lf 1826879) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513900345131228) (lf 7453331357280361742344) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1564833) (lf 878301994572759086) (lf 9002902928456405270596) (lf 1564833)) (node (lf 117111478853765) (lf 136347495530524) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 14966489108) (lf 1892581) (lf 1892581)) (node (lf 3326229) (lf 93467883945996) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3490127) (lf 115458653700116) (lf 1105927)) (node (lf 3959775243) (lf 138551552344140) (lf 3959775243) (lf 3959775243)) (node (lf 59928551661581) (lf 7379562420672666271798) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943823) (lf 1062952873400983612) (lf 16040943823) (lf 16040943823))) (node (node (lf 1155210) (lf 3506559) (lf 846767993437683750) (lf 1155210)) (node (lf 16308986035) (lf 819750793317302288) (lf 16308986035) (lf 16308986035)) (node (lf 51132995624981) (lf 963883575726948428) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528440393833) (lf 6272523563778688778248) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1261025489527685140) (lf 95668450738204) (lf 13288128560) (lf 1261025489527685140)) (node (lf 4362575931) (lf 7379562404179991855128) (lf 4362575931) (lf 4362575931)) (node (lf 68725718605853) (lf 891817738707189768) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 111059801817096) (lf 2105567) (lf 2105567))) (node (node (lf 2214797329) (lf 1116988376039227438) (lf 8707854102468317904964) (lf 2214797329)) (node (lf 127008023060679) (lf 6715398561528040243240) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 11006631972) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 6936777489418304241676) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 93469494558756) (lf 13355901063)) (node (lf 4093992973) (lf 1008922877850550356) (lf 4093992973) (lf 4093992973)) (node (lf 131405532684431) (lf 7600959383852160712768) (lf 131405532684431) (lf 131405532684431)) (node (lf 8255332403) (lf 1099000917779185732) (lf 8255332403) (lf 8255332403))) (node (node (lf 927837190347636870) (lf 95668450738192) (lf 801734195516145706) (lf 927837190347636870)) (node (lf 2007205) (lf 1008906378532012048) (lf 2007205) (lf 2007205)) (node (lf 134705007206549) (lf 1117015860944044108) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980599003) (lf 81372987424776) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111123) (lf 117660831105052) (lf 16375513136) (lf 14698111123)) (node (lf 532543) (lf 837761893560287260) (lf 532543) (lf 532543)) (node (lf 1135030266232520916) (lf 105012756086796) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8658034785) (lf 6272559594774731063308) (lf 8658034785) (lf 8658034785))) (node (node (lf 1368227) (lf 102265520750650) (lf 9002956974950468698186) (lf 1368227)) (node (lf 57729796874309) (lf 864783492532666408) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 1004406082405629994) (lf 1892455) (lf 1892455)) (node (lf 3506479) (lf 8117450174931155845132) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 120955675049996) (lf 1204363)) (node (lf 100617059377319) (lf 981891934036115520) (lf 134156257230956) (lf 100617059377319)) (node (lf 99740291179273090748661770) (lf 8043735271623384268840) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449976939) (lf 122609103093808) (lf 7449976939) (lf 7449976939))) (node (node (lf 900812294652502148) (lf 3178857) (lf 8117414159328276348964) (lf 900812294652502148)) (node (lf 91277957943850287122137102) (lf 864774695634010128) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12396644407632502292496) (lf 8043744292016778559552) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16980549875) (lf 14094426194) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161240211) (lf 123156241842192) (lf 8117477213021594533930) (lf 14161240211)) (node (lf 2039991) (lf 113254932774928) (lf 2039991) (lf 2039991)) (node (lf 9076798001593970114710) (lf 9150593984532266614870) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245805) (lf 8117333079141820743688) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270359) (lf 900827139132686376) (lf 9002956967253887303740) (lf 270359)) (node (lf 680003) (lf 109956263641116) (lf 680003) (lf 680003)) (node (lf 12987084341976450596896) (lf 1062926485121916940) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3178761) (lf 747674507178983436) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3342663) (lf 9932505108) (lf 4630814725)) (node (lf 26940786647049) (lf 1135017070347386952) (lf 26940786647049) (lf 26940786647049)) (node (lf 42336231399437) (lf 7896071250339426730030) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 1062972119552196658) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624500363) (lf 3187075) (lf 936838889426518052) (lf 13624500363)) (node (lf 3288670225) (lf 783718697226534928) (lf 3288670225) (lf 3288670225)) (node (lf 133605361361107) (lf 9298086864632337252424) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986667575) (lf 15838576735) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893331) (lf 107212584878104) (lf 990895278289027120) (lf 10268893331)) (node (lf 94905178124558541550600218) (lf 1135024762163740688) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029609626) (lf 860264503768612872) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056891) (lf 9002857859474782650376) (lf 1056891) (lf 1056891))) (node (node (lf 1564827) (lf 878307492130979886) (lf 8707773037675025088580) (lf 1564827)) (node (lf 954873085387358340) (lf 1008919572671741980) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1876131) (lf 105014366699556) (lf 1876131) (lf 1876131)) (node (lf 3490073) (lf 9002776796880513089548) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764803079) (lf 3260753) (lf 134150351650836) (lf 4764803079)) (node (lf 837765199679471754) (lf 963883583041880142) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535523139655) (lf 9298023804341949300790) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040714415) (lf 909834883244310596) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154255887) (lf 102265520676922) (lf 990883183661023270) (lf 3154255887)) (node (lf 1548467) (lf 95662612267024) (lf 1548467) (lf 1548467)) (node (lf 64327672045637) (lf 1135020364117164108) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130805) (lf 7305541231908302716936) (lf 16712130805) (lf 16712130805))) (node (node (lf 10268893321) (lf 102265520603164) (lf 990902974870536240) (lf 10268893321)) (node (lf 8389107771) (lf 7600959361861928157208) (lf 8389107771) (lf 8389107771)) (node (lf 68725987057741) (lf 14966390792) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056415) (lf 115457848393736) (lf 2056415) (lf 2056415))) (node (node (lf 6509830161) (lf 878304194132918326) (lf 9003074065242245660740) (lf 6509830161)) (node (lf 8486466157489772093634) (lf 783718699239850024) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047258149) (lf 105014367158308) (lf 7047258149) (lf 7047258149)) (node (lf 3260709) (lf 7674692288364302270476) (lf 3260709) (lf 3260709)))) (node (node (node (lf 22541666230281) (lf 3539291) (lf 801730896981262372) (lf 22541666230281)) (node (lf 3288637453) (lf 1008923975214694486) (lf 3288637453) (lf 3288637453)) (node (lf 8781650092566125265038) (lf 8265042170506912530496) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662547) (lf 13289119814) (lf 16443662547) (lf 16443662547))) (node (node (lf 44533509398537) (lf 102258473984016) (lf 936842186350526506) (lf 44533509398537)) (node (lf 16443023509) (lf 900825483422728208) (lf 16443023509) (lf 16443023509)) (node (lf 1098999269653364884) (lf 8265096221399022469198) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846250203) (lf 738665108900970504) (lf 16846250203) (lf 16846250203))) (node (node (lf 981886983751221386) (lf 123158389325852) (lf 1062947375842918450) (lf 981886983751221386)) (node (lf 1581247) (lf 954855485616750620) (lf 1581247) (lf 1581247)) (node (lf 138553297944788) (lf 846753702135431180) (lf 138553297944788) (lf 138553297944788)) (node (lf 2105597) (lf 7453151215494289850380) (lf 2105597) (lf 2105597))) (node (node (lf 2751766533) (lf 954870335869190202) (lf 9003002010946742485066) (lf 2751766533)) (node (lf 12101532530700077023240) (lf 8043645199630836695080) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7449927719) (lf 891817740988891178) (lf 7449927719) (lf 7449927719)) (node (lf 3309875) (lf 108861046964236) (lf 3309875) (lf 3309875)))))))
set_option maxRecDepth 524288 in
private def p29129 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14f62c7853c8a77163c29d453f8b1e14fa2d3c58d0b4d16962c685a48b5716342d5532787464c9a97bc5ef25454b8e1d392e2a5a707e496945d38ba64bda936c59124d949160289244a69b1954336534b80e208aa9a4c157268f22343dec8b90f794d16129906e8557089c116860505554d0e8f7840e8fa31f440d75341807a0eca99fc12d25760eca43ac89310e9201e45c8806a67b01c40e5533b8caa199a99cc69507664cde41888b0a66b043c8cf533383c60e52998c7b511614cbe2f683c4a65b190c32285d4a65705ec92b532980da01e420742a58eda0a940e5532780f2182c1f3532581e203b401443b387320eca991c0150b7a036a990c5c5003a08aa98fc5850ef6166a98ec5750b514c6e820913f03123f3a98cd31909ba13648255319a0ae13948e644cb874e132a81ad0e909ca40d298bc1431ced4c560fa804525ca4c4e2db80daa623074c1ac816f032921c63bb8589261a12c443b887911a2231c44488710b36067c285530f8eee157477881d5112a06543e6c8270f994c360b986f109621492985c6f90699167e2c2859ea613011c1e15307a3a2416c2709214a60b194432785d49e77223445bc8b9116d3bc62c281d50aba166a769cef11e7606340c78ed29e773be40c48ee69de33bc476d818b1e754c0e03693018086025297fc43d08ae403a95cc5f525714bf63fd8828a0c341848ec84db2425467e1cc803d02564aec1d944cb8d16132a8c5c3a70742140273bc5910d9a0f5c28e4dbd9b7a3abc26d8e76a09341248cf84db231545be8a9904509b645ba265c12109954bee3bf92d925c2175297cc3a50c6e175297bc5c5003a08b297ac58d03ca1e042d4434f87020d3a979c04500da0252978c1e50b514bbe02983c4a5db046c26652eb802a007404a52e9a5c24b92973d0c309a6429a972c06d04594b8e2c78591098d4b8630486050ed90b3e0f982cea5bf0a141478f88a5bb0e9c08d84caa5b71be41a752d98efe4a2a96bc3a70995472e2f780da8f47228c44387a2a007400c807845f203546de8db91c108be472a1a8c38106a14b561c086f906a14b4e31b80bf04c90ab61c282aca5a34b447de8fad04de3fa27ded22704d63ef2968cfa91f8609e47e9511585064452967c5dd0c2d4b2e154865d8cba19642ea43af87320eba2d6c4ab0f1216b2964cb11018e2e7a8f2d1e523a20fd48d851e587f60fbc8f25029a5924b2c7fb843d20514b2e96492cb08763fea966c3fb0bba0eca965c4412593403480584531fdd4b1e227844b087246f2962c1430a35475e221843f23ad4b0e01c92bea58306c40dd8166a57f178c1da4831910e20c23dac8870f694af61cc8455031649c494392bb90661ede40c87b6a573014c06d51ef8c1647ba95bc78d03ce0e521c6c77306ee07841b2838ca56b1dd41c552b3873211242f183b0a5631fec3d852af8746164c2c883e6a55b1e3495647fb917e1fea956c58d03ce16b2955c121099d0c261bd8308a5531e84415528f86ee4a3a953c03307614a961d1807301ea0f9a951c04b01b54a8605a842aa53f206c3f8c8d10fe14a762c2859d03264a6644587c5918e1f12104c6f50de6175206dc1f50411035e06b800f01b508ae0fb822aa47f02d421651ef83ee48fa8e4d1ef23924a648dc51efa3de10fc21e9018a3df47bc22b9004a53705c42935299888a10f47f852538b2603d49295297816a10ba23ec3a3055a11f403c83e6a52b1bec25f853ca52716140f0928f0b3a4a46411889191262242947c1e1071d4a36378817306794a2e327876ca51301441e0528789ca043c09642038bbe080a1e7c60100ce0f3a942c0870fba1e8646087a0a507010406952818092036a93fc1ed0fb6080a93ec6f90ed949ee0f6820290df21bc46887b88f671c3c27186968f3320bc3cc87b3025949e62df85b904c549de3888696a4eb012406952738f3222bc34b52718bca00f427283b4a4df1374088812ca4db1b440a6851aa4d707540d7859b0f9e23444445269825a499e3ef926591521eca931c04d0781498609d86b902b21b7492fc7bf112622ea92ec6530cd5496e31685d50046099292cc6550559495e37b853ca4ab4954140827f1dd5495676a82871e11027e05980d0813b027c006809ca49716342d6466f874a492a334c6690eaa19ba925c637017e10b208bc7010699045608b811503951f9692587e4a4a7197c23e5251870a0aaa927c5930cbe1202421c59308f920f6443883c906b22fc42147918f2220d2002c005000217f410d524d906a492e45f889e8e7b1dfc39e484f9156213a922c3a12489492641b8844a48f050c0e548698f3221a2450c5fb07991e563ca88a0906f1e5441b47e791821f9a922c5f109f20f12153c385054d490e45f87e4a483223c3d6c8ab0f5905260a3814b005105160a48145005104fe0a0813f00510e561bf839488b3032c22c523f80f208b291ec80d11a2230a91dc377071904060638100a47348dc7d4828d220948de140827f04d23ef291acf89211e09ec8375233a19242241438f94a22b0a1c13691149ea70fb41fd8f52a46329342588a48a45f12442498485166148b60388075039548ae02683c49ddb48a4776802d00623dd2776d2291dda00dc7695229805e00d401d8ed4a44f0a3c14282791f514896912902308aa485a912c45708a6407a911c1e10715) (ReplayFast.packedGroup 6 0xf5423f53f187a210229f7c12903254fb691d81970f96208a9f5c0e1020d4fa69d083b2a7cf1e2492553e58c9e098a342c6850da54ede0b793b6a7c7050c28e53b786c24eda9f0c13902b14f7e1ab93a88fab1eb43ea485390f2214a0adc59f268e056a9eec77506ca4ea29edcfcf1f8a10ec7e453d990a211a29ebc25321f14f56364876ca7a7105c9e8c64b08d14f3e37e834f279b1a143b653cb8f160e529e4c64b05394f1e30b87950fb94f1641188910b3d4f0e9e184550886451a9e1d14d087e457a9e0c70106a14efe0b78359032d4ef606f82bb020d4eee2b187730b394ee60b793b78dd60cfa9dac62d04c14ece13f8fb4a48f164492353b18eea4eb29d7c78b0cd94eb691d8719275722a440e53a983ba0b0406593929083210444753a784a60cfa9d2c1df01024e8e2cf934702b1196615382ad0cb209929d0c7e310654e7e3f887a6a73b1bc420b85268f7f0e2c3df8158a737120c2d253998e0615029cbc5410a7e12e42c053959f263ed41348fcaa72748ec9b7810685b71bf40ba82db06a54e460708102a71f21dc3e1538d8f8a1f429c5c71927131f344665387851a3ed29c2c1730de20cfa9c1c1b50386059a9c0c06d04554dfe3b9855f0c824bee97d859ca6fb17b41de537b8c160f929bcc17d0e0614fa9bbc12903294dd61e8847f26e71d8c28e47c18f8221fa9b8c33f04a249429b7c7af10454db63bd923aa6d74a640cb53698ef648ec9b3d2910b394d960b78196904f1dec413536380824d8605a80d8a6bf065c94c859ca6bb1cfc91d47bf8f7e208a9adc64726754d660b886e9096214929abc65524a14d5632f9250853f192c14f516fa63245ba99cc7ad0f914c76434882e8f2f229c3cb530d90e6142a97dc71925d322a444552df8276055a96cc79d11114b36034806b03951f5e3cd87d6a59706bc44e52c381a24afe00b8094a57b179499c52b5914e16d2953c3d10a394a763748892a537194c33652938ac64d4a943c655055149ae40b8894a4b707dc97d447d870a11f2152c3850549488e2c2926a855707dc15548718d7221c28ebc38525953ef60fb92e891af075494e48d585063ef22cdc7770b35234e0fc925a8f6717843d948d186ee4a4a080c1d10201233e2c6931c918f161c98648c5888a475a460c457258522fe01992cc8deb1bd496c43c5874a0f1245cc28b25bd22d61bb92b4915f0e6495f48ab87324a9a450c03d2579224e2c3929a910f0e6c450420383da080a43ec03d250d0e3e1bb838e853b0df414e4423873a108a2cec5850b390f2e1cd83ca86170dec185421d83de087210dc1ef04350a7e1be829e883f0e7420f42a186fa0a82168c1f305a10b360f982cc904f0ddc911438b86ee0e2a1c4c37707110ec61cc83b0875b0e641d643b587320ed225ac39f09690f361cd83cc89670e7c25945278b0e149a234c58b08d11f4e41387d2904b209c4124817904e205a405c82710151f0641387c0835f224c0d747cb91261f2a42bc89310ad2066449887c8f5f224c3d747bf91261efa005c81900151fe640c87f88fc720643f147a590321e92400c81910011e6e443879a90d7221c435485591562152420c8ab10811fd645587f48fdf22ac3f74873917221ca454c8c7118921e64638878909b231c426480f918e203a3f6c8c70fd9226646888988f3b23443ce487791a221da428c8d110a12036468880c9007234440148a7915222ba442c8a91109220e45a888290bb22d442e4847916a211a326c8c10c99216e460885a912f22fc44b478f917e1e3a431c8bf10c51d3e469874e913b235c3a7489b91aa1d3a44cc8cf0e9d1936453864c8b6b22642da4897912e16d23ecc89d0b691f5e44d85b4835f1f5c0d747d58faa06ba3e9c7d9035d1f3e3e981ae8f3b1f3c0d7400b8f3a002a3cdc79b00151e5e3cb800a8f271e4c005478f8f1e002a27ac05109ea4d3a19ec37906790cfe1bc833e8a53161c29445258b0e1492285c5890a1514262c485088a1b1624286446b8b1611aa20ec39d083910861ce842088370e7420d44b7873e12da9a9c5850b35165e2c285968b3316142cc532f87424cba995c58f26554c7e0f0931ea62b092498a530b87024c2a984c3a12611495e2c792568b5b16342d652f384924bca978c58d25e14b960fb92e4a4570e8491552ef87424bba962c59125894be60fc92f8a5b70e0496d52ed874e4bb2947c77b251d4a861d292a0a5571a2c9555297874a4a5a938c39924e14a361bc928ca47f0e9491f43cf87360f3a944c3a12511498e1d09262a52b163c94a5259870a496208bc381022d0aa61c282a8855f0e1415744818b26120212fc1f904bd098e0fc826284c307e41305351874a48aa1e1c3a107850f061d083c08a73163c29c43bf87420efa9a7c3a107890ef61d083bc88630e94218442b874a10aa214c3a5085111ee2c9847a88f3164c23c447f8b2611fa18bc383062d131e1d384c686a70e041a9434d87020d321a5c381069508b60fb822c845307dc114422f83ee08ba132c1f904c9133e1d384ce89930e9c264422783ee089a1f2c3a307c9147e2c8851e8a3b164428e451b8b22146a16ec1fb05b9099e0fc826687cf0e8c1f343e387460f8a1efc3a307bd0f861d183e0885b0e94216442f874a10ba266c3a70999145e2c885168a33164428c45a98b1a16a22a0c58f0a81)) (q (ReplayFast.packedGroup 6 0x34fa6a0cde500ae3504732949f1cfd35066f28dd51d260e0c1c28d4109a2353401f83b310661f8c93d8231048608a4a3785b70b82359c35886469a9b015c6f28e750bd61ac46a68231048651bc6a94d4d9bca527c02b8e5b0bf636241c1838524f600c46a9864700da35ba6a0cde500ae37547498d411bfe22943f1927b007e00ec73a8da728fa0bf46fc82711c8135061c1838506fe08c4121822928de52c46b385b70b86354c6a682f906661ad46a081510e5e043c6b084e1233d37fe6ff8e4580ae39926ffcde51baa3a4ca4f803f24f61f8441883b3298a3a24a3e8dff1cf636b417e82711c8939ee2f584db09c239ec742867f297553162fd8614a9870e041c1811905b9530692f8156a97f18ac91f54bd8bd652ee39786b4a66b139499a54b7807e52dc93d408980be0222a5cc67f023613c496b54af848600c4a5754b78fba51de3ca9476a7d34fa493d54b187020e0c1c2822704520064a584d859b0a20aaa57cd89040552b62fd8d88a94b02cc1334e7f87da39fa443c45d110d3a4e3b587590ccd35be2e0822e9ac718dc05f826680af3794a4f8d6f0bae17d42f885ed070a0e0c2db8229046208bc03683810b72005c13385bb00320b746b180571d6e39fc1c0838504ce381c6ea83f500623b0c0f885fb0736529410187db0f22225c44386250c4611742168e92a94b19d471c4d639ac6351413a8d488c2f185c45287e3294d35be6b794a4a953189420f54a58ed61d646ad80470782101c3364d6f9bca35bc03d94a5295a091ca548dd4a95b0e0c1c2822724ce00349a754a99d6e52a46d983e90486177ca4f8e7f0bf652b4a5754a99d6e01eca528051248a13d49a78ec31d62134427785db1d3e19cc17a92671baa08c417894a8a96b00449a74d6f80f6527c1c08383070a4a2493183c1001a003c008802b00a6089c11782310b82170c13382dd1ade3adc73f8dd51b66381c71c839b00be07b42ef80a5021e1e3c93f54b38ed61d6433654b18b860b72a52c1c5036e059c02894a5269d52be4528614a95b00bc11887e3048e080c6ea54ab90d220ea9e3c5df278e080aa54ce4b0062080c38992730fbd529e0188202a94b07140db813302cd499e3ac83830ece0dfc93354a38b1603ac0d7526786661aac3714d9b821e499a6c4c7dd1b0b1e5430a4d6f87020e141338d9b1b0a34fc6b78d8907ea017c216820308ba1f6c3c88886a94321ac3f04d899b3635ac6c28d7b1b1234fc6b78d73073607cc087805f015a080c3cd87e096272c4c9178cbd09122c623b0c761037e13b4279853ca93f0e0c1c2949d8c1601e4117549b849651baa4cc5c1002e08baa4bc62b252d52562019308a927025ca48c01701a5523e236866e879717ec1e5548d8a564a5aa45c06f07c9522639a8372a90f1c1c1b954858be213cc915548387020e0c090868b05b9520602383c0a8ff0acc1608aeaa8f70e041c2947aa8fb0e041c293b4a8f702cc12f52678256499c1015479807604ac933927aa8ef0fb42fd92cea8eb011c9a754738cea1a52a38c67f25d951be1c1838500da089a9f3c4a927cd51b6401881aa8d707e40fb82a8a79b12c420b854d23e51a2634493cca8d31bac38c5467819207440cb54658be2498aa31c1e5028616a43a9851ca8c306ec2a053d181d64f42a2fc14302cd51763a987630ccd516e35c813b0a1950860ef80e12842167aa2cc17d0e0614f2974c77325d11e360f3878ca8af151c20b848723d94fae0ef848f27d551561b482532771514e2b181968a1704ec35c850aa8a3049446b538b86c24e2a97dc6eb25f5513e2cf880ba052202c44a544785aa0d3a9b5c1d502e2152c912d36b26a540a609c86bb06152316462828d050e4232462cfd105023e6243ad029118a48948dd419f8d72511c45d889110ea167c0cf850aa89b4b4c0fc8541017605dc13285cb005148ce919944d051a0a047e6544da2ea09fc811544b829a147aa24c6e925f5511e35c86da823f04e49d1411d823e04740e55445898215f2a21c6eb26fd47ee8fd9023087e474a5e8c55f0ac2151c5e854418972145a1dfc407077d50fe2af85610ab22f1a9d1c77703b64e8a1eac0f30ca60f52a1ec7510cd94db60f0881b26d950ee32f80f508fd50e61398dbea86f42047e1827321f150d6201824e8d7f04f435f538586ae094c9c25433816650c63168262a53f4a7c14e47ef83c24db23f5c25306ae0a443f587ef0fe2208414e874124752c4e243849509222c4aa17c2bf018e3e22a16c0e103a2123ca15d3bb2482041a3eac7d5020d50a625c851aa84f161409d92d90b3d505e32f9416a84b070c18b54238c6a09925e9c6e90e312ede5db8bd30ad633da5dbc5630abe2edaa10c46910ab2154447541f8ab6076c974541d829a1472974d35325d21c5a97dc77325f5506e99282aca8330e9c1d2853aa82f03d415646bf8d7e0c22a0ad25325a64d523e7c7cf02b11e363c685aaa8271d443aa94118a7e503e0de8842a81b4e240cb540b8f9620529c5c16f0dd64e2c0cb47cf8f7a1f3a85ed01504fe42f2a04c05d0bfa1f5aa03d3890e2d50160b88524a80706f429f535581ea4d52a00c79510554ffe05f8262a7fb013499753cf87024f3a9fdd1a7208e13948c252cda59a02529fcd2e926a50efe02383bea7ef181c1f253f58f8a065a9b4c1e126d14fce06e879c87ab) (ReplayFast.packedGroup 6 0x134023805300a217c42f683b9077603141cf84dd204a0e7c26e84b5219516d61229090896b0e7c14684dd243d117612194a6818b2314062839f873e3e0c7ba82811ef10e7e82e828d206103162dc85d70b6e00ac007800d0fce0314782867302220e7c0f683071dd6117425a84b70a0e14841f2842f1dbe3b842fd86210a4616d477388a70d2e183e383857e88bb07b4436886910c61f8c45682030d2e1a54307863d0b690c1e1468f68818b19cc08885d71ade35ec062824324f61f6c3f087df10c61ed445384b724de1a5c290818b0e0e15fc1469216818b19cc08885b90bae16dc1cf90c9060e07cc31d87b510d649bc6d083f500be32b4062879a860f35ac2dc85b7212e1b5c4328867106e211c1838445212a10b4236845d2126107e2fd83f500be0f32183cd6b212e16dc65683f521260f8c183845d212a029c310841e8daf12d425b85070a420f9421790931afa425231dc63b0f62218c6ce463b916219cc34a86d721921a5c3848d6102220e7c937812b0302054c6c4886921321ffc0f982cf05a2201430786110b6a18ec6564805866a1fa440285fd00ba086c2da82950c46099c83b480586162014407827b067d354e2fd83f51aa535866b0818911621ed49374da1896a141c1f290b09af716dc2eb8d7b0b72367443687b724de062416f909c9b3b19cc0888d89896a12dc283852107ca10bc86490b5216235f622283f5195935ee3398111048649ec3ed87e110c61ed414684b524de141c06683e5195a0fd48f34d6f8ce604447ca824324f61f6c3f087df10c61ed445384b724de1a5c29087070aae35ba6b9c30d045935be2bf901e8fcf40946b7921e8f271f9c3c94d6f851a432a6b5c45107fa32b2462c8c52435359e3db812a8d5f1abc39c4d5b8da2512a183c5b90b6e11b41f18017085908561ef83e700de104a109c52b25d902ae6ea80ab060e39941098301042a35cc6be42159c9600fc2f48ddf0fc21ed43ed87e31c7236cc1cc84d1021e04b40c68eb10d621fec1c2837f09d23a7c33c82d1059e0cdc1b083591c0e085462347d7914e0b4443e83610d2d084e6ea830709a202ac6ad8d7b1ad6084c33a80571b121f5a6adcdd5060e356c179850507020dfca444d5b9d7a51ec6ad4307860e3992616c5e70cea49ec16787fb0fb51f5e01d85e7185a49ea183cd9d1baa02ac1838d9284270bcc6d0421183de084410987d698ab1e7440d4307860e31542708db298ab0c1c6d98eb109ca3b0c1c0837f0e660dca619c1d327d90c1e183947b1bde17a401f805705e6384433a8c2d24f608cc6f54c2d87020dfc3ef88a7290e1a5a183ce3905e617a401f839900ae07bc62a810f060e08dc2fe8d9b24f605443ed87e10fbe1fec3da8831114e04b41d983b5117e073c1f48c2d0cea1a5c34a889705a215ac3b88623271530b66b78d66860f31541aa830705e609a47184307821e17a401f839900ae07bc1c083850cea0c1c93d8c2d0422084c1068c3304ae09643eb43078cea043c3ed87e10fbe1fec3da8831114e0b3c168887d02560ed434b8695060e0ce40e7856b0ee2065c36e88b70f8d31561348da4985b0e041c1838518aa094c6164de5822619e425b4d9d9c9637946c9421580ae07bc1c08385042e08543ec878f0c3a02841334d7384e20a2c6b9947d1b3937966f28dd49bf318ac3234de584e251ec7034ddf80ae49ec119827128f637aa6e4c6db071e209445e4dad85a220043ec406183de02a4030800a9b4f148c25b40ab81560b846ea441984d6388a174d47f188902ae05585e91cc902ae73282e9083202aa6c4c2331aed02aea4180571b663aa46c480ab046638b2055cd3b007e02aa6c4c2e51d9d35be02094928a4f15042be43758e6a191a055d27b0ce61374088839f00ae07bc1ba87db0fc21f7c43187b5114e12d425b926f02561a5434b86b902761ba42ab8171039e1dc436e92611176017440c81af0f1e02ac2934d6189ba19cc93b42e99b260ba4a6185c91ac2381c1388e4a9ac30e041c294a488330b8c20c47c189b21a5220ccdb31ac200fc1cc80570bfa08dca4181ef04061f6c3f087df0f6a20c44538d6f09ca49c445f8e9f10c60444339926f0256225c25a84b70d2e073c09d84190dd2155444987c102b135be6b782e51b4135be6b7947b07020e0c70886811b1135be01f8057046e080ca418e9f00ae17f41c083830222136c6b78d8985ba3606008801f01a535be33886810732015c0f787db10c6225c25b86230c4a148476894971d3135866c08e931ac237e41348e189ac30e041c2862d2949108629184209aa7017c6a94d5b850209d46f54d57810e1e8c30a4d5388be0f326a6d249083d352693d93a10761351601f80331a89350600694909a7f00cc1d992a9010d015e6f28057048e0e0c1c28227001a0e0c1c293130451185e2e086468bef0984a4c825e80af015c2fb86170bbe17746e446179cde17a46ef45f79d6e37546a08de500ae1b54a4f8383070a526c19482290bee34fc72d8d5304860fd430b4d3fa93e00fc69f927b296e1f746ab879507f64b3a6a0cde51baa35047228399007e34fc93d87e10fba20c43ca8d4907f622fc26884e50c2a527c1c183850bee17ec114822f1b5a0c9c006801902693526a4d8d5a9a7f0e0c1c282310486089c114946f001a005c2e08381070a099c6a4827301b2))) (q (q (ReplayFast.packedGroup 6 0x16ec97185f11da239b2044c7690112134498484070eae011c9978664811313446c485910b1e398c716922b011252d426440898112356426e82ed1ad102260928eed09a239ec6ec805f07ea0e6c2ef8243014e02243d087dd1cb1029e12185df03da049c93d87db0f1e3a3c0538d969cdb39b476684dd1d4d39b627184d71d5d38b62688e6d1c5a3ad42718ec69cdb3ad426b8ea29cc713449774d7b8ff607cc44b82d10c3a35ea72cc24324f5394e01e83b310521fec08782cf2052467a724c24b25c91e7e921879e9c8f17242dd86469c8700fc9f44e3f8166098a71ac5910b26377a3efc4d308761f7a719c2f91b6d38862f692629c2f177c12086149c1f1ce42be4e0587da39a2700c89f0f220f3a6fbc2f51b6d34a62a38d289bdb1da43ab866c9bcb13a47164dc78bfa17ec6c448d3a8020ec2027c04f09ef37fc175404f809e09fc71342eb8ed21d5c33341878bea4bba027cde51d8213dc34781871b6e1b642c6858f009e37041418dc70e6a15f2027c75f03821d9402782fb0bde036c175834f0d1a234c6fb828304ee37b26fbce1704da37da469c769039218b413088d304460ab2292c45f0a4937c61b082d089ef36dc0c387690eae199c75b8e33050637c427b82ff1b8d37c66f082fb1cb137963b487570c72199a210c4211055368e383857a99e717f402e823d043521262ee884889ef16342c784f71cfd2d9e316826490930ec41fb8e9c8db313ac6d1441f8c4a225a1f0c1e10ef60e3c948931e85db13cc76841879b6e0bb475a841f1d1e061c74c87570eca1b8c221858f1d46148c67941879d6a0bb420f8e8f08863a6475d85910b1e3b1c36c8ea30a4621240c383e119d62d9c2cf43e18b1e164c66c845f09163a0c1f08cb096cf163c0c3888d112a1ef44128de525be2d9a6f2c58f030e058c5d98d5f031e393c1c58c8b065a0bec60a82431bb1061e0c38bb287c3163c1f084011abe3a7407d8b24909316342c78cf0883f39a41768eb51d76177401c88491cde20a441987910fc6107c17a8dd9046e080a20fcebb0b22164c6f49327083e103c0b1824b2605107e6c48de91d1e026c6af841f08be377674e858d0b2612b26c4c5910b2637a49938e828137010c0b1824b00da026a424c4df1d8d1f86028932e85db0bb46db92451d6a21243af8d890fc2372a309c58d0b1e15443094dcb9c5a3a8a3f0c4d30fc136262218e2d0ebe16342c78e630a461f84678855d176521267168e8b1d22398422a84d30b1a163c6718ce50a962eba309c55d19e10bb61768db688431e5430942ed9d6a3aec26884f909e236241768e8f0c4a108473185231091108631284430bba00e41da8829106a108417f8dd304d23882176cdfd1c02381470785dd0072148c754882910c637941768df09b1313c427c84d11b12372c6ee8e631cc239b429186211093108442488691bca0bb471b4ddd9c6a0a3417f8ddc9c6b0e644608829106a3a3c3108421051a0bfc6e94dcb9d763a5c7658ead1ce610fc29185dd00720ed441488631bca0bb471f4d8989e213e42688ebb1b120bfc6e58ddd1ba6373c2ee80391cde148c41488631bca0bb46e14d899d76134427c84f1006e177c1448d891c86394c7248e470a4639bc41488631bca0bb471a4d898bd61cc436b47998f320eba43dc58f0b264a82292c0670c020f32030c6750f6e17941cc887d021e1a5c34a81cf02e2362416882cf0aae14941b0813910f621fc40388170fa640a403093b89da316342c785789d9f13b471643e18b22164c1f04ec3a4e620ba30bc5b70c2d0f86037840307c13ade397858d0b1e13dc2bb4eb18bda13d2754c43f07693a7e20394809d3313bc6d14e898b22163c2c9842b0852007c2e484ce9acf359c4194e858b1e164c05f8637086139fe399857a9cf7163c2c9842b0852003c2dc934e81d31d042ce40e581ca03a43c74e758b22163c7084e6f88aa0ed272dd3310d2d391607593c89c8303ac325929e9c734eac38b43df87f60fd47348e8307c20f7c70cc00d0b6e0f026d1c5910b1e38626c8c4d109ca136c6d18d911c5b19fc9714e19823613223ebc675021e0ecc4148833105e1fec3db87d69c230e9c9554dff8b1e164c6f7c62b0851377e03783e09b671dcc38e4da58e0605f41a84da18eea1ba49d64d9da7864f6a6c4c6770dd60b426bec07926f535be253847e9ad716142ad86930b363cec36d483786de4b6a1ddc77f24f90e7e95882d0860f091430a40c5877609cc0628289106e011c0078f1d04ca0d0479c40c59ad60e7c2f38307106e19cc0628047001e0a341398d6e9af70cd41324d6f89a23ccc78e8265066a0b443fd88ad0d2e1c1c3238f689ad7014402381111ded20de1dd828d008e09cc13f8f2f008e18b478a4421814e110c210480584e63c82183c30710091f8625785430fc1201602380511ded183e39a86d6860f0c1c1cf860f07751f9e37b85388fc314e4291844319c51f7e2918ce28c1f13743398111018a011c01585e70c1e1f7c93787b10f6a218c45884b70d2e09cc38386470c5a18ac78f85231e351f7e307804703163d9236bc62d0c8d18f6316836f04c9183e2f384dd022200ac307926f019a031c590460f8ce61ec43da8863116212dc34b85210c1d18ee36685d4896b18ac2164307808e0c1c1ddc04700a63c121dcc637085d0e7e0238f6a818b) (ReplayFast.packedGroup 6 0x2b2c5648ad3155615ac3b88369039e03349c58ac306d64adc7ef848715a1519615a8b4d17c22f7c5f38b7503ae1224065856b0ee20da49c58fdf06d62f62a10c59528ca2a6c5658ac915865084a36c4872885519615a81df18222f64a218bdea8a72fa415a8ad49823165424a8c10a89f4e0494f840c9b674fe46d95299a5324d92a25c1630825512609c87bd116e056412286dca87b01fc08f542780f6093aa10c1db03ae2b42a0fd29926a550763b9855b26a542fe13e82831f2939ee73d90bea80321bc0ac53ed8ac60d9c91753e98aea1412972c42925c94f6e1d58ff4a23b0eac2b38ff6a14b39ec134911d07da446273dce7b2149143609d850ca7a70b4c41b4f4da15208fc7a653c98ac24d929e1c1bb062d4efe09c8e98a6cb07541ae9364a6cf14fc29c817725ad209e3bd9367104d49ce3bb93bca19b49cc13490cc8a1b0f2435c850ca77b076ca2752b5a56a1a5a8f2c5710a7d3d4e8f28f52a75722d49d58bd2a777017c04394c4822b04540a753b9868e072a7acc5650e393d5e7ab8f59087e3baa7abc43d1ead4eb621e88aea74b05f40ba84cca4bf056492f86da9f633b5c7d883f51f754e8601f927aa73b006404b5001a05a3bac1fa9000a727125c3bb9240a6f7075c7de524183be167c0ced2410205066e0b8940d17a506660cc819d03354dc6241924a8d5f1d743aa86aea6df06940ca536b8ac63b4494c819aa5df0f8c07882a68f7f1de43df50cda3ca3c72679d2ef19e53ab685d8ead218d42ae05880d09f3742ac7cd843f21713e3685988c507da43341438f8ca6b3076c7de50b39f1e0a1c859533d87ea3e3a998c17d06a54a7e03c822a9e0f3bec11d8f0680eb01d494f531f81ae48ca984d0c904de41da83ed30924c209bc83d83f520e533ce83e826d1f3502ce06a80ed01651f962fe8cf30fca1852989ce3f26133c241378efca5df0a1c1378f86a4d31de40ec9268a43f1d743aa921ea5cb105c8044f539ece3d4c7a452df81fa3e52965c6bb02724b2a967d0c7047641aa035c06d00d60c5a958c77703b6167a955d32904594aa62439248a19b433485983ed21551fa63f4883d079d4a7e188822c88df11bc93ec07907c549de0f2924aa4c343349308f08a3c3003c8f052739e0a429c1f790b0a4d340a4a36838a908321042cf47bf83b21efa930c3f5216549260ec87a2a48b129492540b381660a9a921c1e10f4548be98f9291104d1e8e3bd93c5104d021e3d18086a43f15d439b521b823a133a90bc7550ec61b8a36ec6bb0db9480e0198087255222aa8f3cfdd087a3f62851d1e7214611147c651e788ae10f47c851e1802e025a8dad1df240610fc817479f80660fec02e8cf30f3e021a44fc06f07c500162fe83f70c2a227c4519243106200141d851af8cea043c16850af9b0a0ec2850d0a1050a0a0c7cd50a19f160a1c8505099980a0da45bc5097821e1e6a23ed2a508f9056e0ed815a8fd70acc3f550958eba50f2849c1db284d41760ee93929ad71dc46b54d618bc235827dec5492891366e01d8d9a9f07123ca104f758bba52da7aec1d528a53d563b9941e9ea3125c9d24f45a8de3ef2754c2b51d5125260ea89489c0b152c70245b38bba16ca1ddc38107753d061be94a29e7703ac9e94f3382e64e7278fc1dd27793bde2a893588b3716142cd4ecd8bd23b32309c5670c2535be3298d6e9da307549dd48c18732230245fc399117d13c6278947087ab129c1ea4ecf86420dca766c03f07613b2e13e826922193ade24480e103ba22d49b781029d5b0fc48584ea9856223c2753c04d26c13046608848f182d1966295842e84bf196412f4e9f8da2507274cc6bb06113a5e05980af24a121562ce885508d53a2e3b1875d0d1a4c1273fc60307c539ce03981ca891b48bc7398b27091a336a739c49709162c7a737ce6f1ce603ec07f8fcc9ce73b9407e8f2a9cdf45947ad80f9202539b673f8e6d1ce60fd47374e6d9cfe39b47a283f11e9939fe73f8e8a9d23093404e4e7f9ce639fc7374e8b9cda3d0273fce7307fa46ba737ce6f238d39ce1fc8e729cf70fb41fb90ae9ab3043c6ac4e7387f60fbc8f04e6f87fa0fcc8da4e6d9cda3d741f68f509cdb0fdc1f58f5482834b84116814126792a660fb83a30c1608224a4c54b26a5251e4a389490ba9220e0e981dd03b22a62433c88310cd347e2c285891a3d398e328822e9cb3195c2ea4e338eba210a468c77b11a11df63be86e29c5b05a40de93709c0b05c46d3c1d5032d35a60e993be90f73a6c7428e128f3719d416745b387da4d02053c58f1ad23b3c0538d971d46013c1768eb5031616cc7478e851bfe382c13d8ec08b67148c2218bb2814f35a402685f1269e029c2ef830785ee3762053cd690be23624a428eb510f63a3c7678ea30a46029c74e8e9f1abe51941f485b31146371c1838e26814f163c2c980a68b6735a47678ea309f236dc08884d1290a3ad443d8e8f0a4617c46c4858f0b2621ac6d385b30f363a74053c45f014d1e6e026839b1d3e357c02f802f0f36028406a4da78222369a6b4cd691c65372e9508e8e9ad339a40448d891c0a177401e83b310561e546e3861505ee37641208e269ab300ec934927a8f43177c30a41ed8eee4daa093c2490131029e21a8cd8811302240538e6909ca3b1a053c0a709a2372a053c08909b639a2044c08909a2)) (q (ReplayFast.packedGroup 6 0xafc5ba41938eee064a318c63104c14b3e31893fe8327076c2ae930f02523bc49678283111606943e28192a9d30d8c09485671d31539e06b9022a9cb0dc495b54e38ee2073c094869329115386025809ea22b44549684da783aa1674446888b100e1f1418581a51b4d4c3e96781a5261d1a3634f868ca61f04a49874215842a1022a6fc325289d21562af8854a9bb1cbc32354db89861a32a6cc1df091e167aa6bc1710f3953562558668a9a706cc2d654cf8cc216929b7c36f26dd21e62c58f330de221e274cc1cf1d320e2a9b7c64f0eba0b5ca674e99903e208c3de87cb26dd1b9e35d813906fa1dc40e788030f3a22648148e9902d61b9aa44c1390d765222946c1b30a3521be20b81730de24a3429484af058e3a2a285c86f0a1553462b99294a99f531c1a694cd82f2098aa24c563289222349a944bb8976146aa65c75506d6531ca64c1b10729531e327875d069e0d440fd82d704c6008c98254c383b635aaa60c1292911487e358921ea977073c9a9888d11161ef43e2936fa6de055a461c8c30e2d21e643c874ea96f0f449c44e598cb63962a58c2d7069d52663b886930db5519600a802301b1514e25d814b8a36145c0a583e2a8430e9c1d18516a69307ec1d3868b0ba90b6616c834ea59f076c09493491de143c69678241046643c29fcc4bb25894e2625d8516a6cb175425d926ca62707942d65309986e0ad457f52e587560f248d8527da94a0ad46214be781923fd21dfc3bf0caa2f9c15f94649ad303346b443bf97ce0efc32a832728a549861ad86eb0d261c5a92acc3705822b725f3c323077d2bae5f382bf05622baa5f3cbe7056a2b4a91bc1d50b32222c06687c51c09482605b826290a73ccc4298f3aa24315040dd851e9cf739ec9845119911603343e29364a1674e240ca50a5a8aa05bc40787d0a0fb0d9492148b586ca22d2836c5eb0dc540069fc94689f1b3c4c15e82b1186d3c4e5ee82b317e939ee1348281225136b612082331e251b9e37382171b59313611f90c6988b05bc96547a382de04e4911446f848a08e411f906c877f0efc32a8c45284211bc159832915d511be1df8c45284231341948b0c877f3114a1087a30caa39ec23782b315da1914334949909560efc56e446f9cf63114a1087a3189a2c3c3228669293212ac57f83bf840e1e8ca1086690956120c32986550b7216dc800828108de41f444f91e1077e4a0c7c6507da6264952237c6690caa16e42db807b049e11bc83e8e3f118a0fd48594e7b8caa3134622949b0f46194c9048e7b05662b8456f8add0c82121406b8aad019a404c33090229cf7508462687a3188a1954a4d92090ca62c0c5808aff0c82121473d82072003508432a85b9200242948f08263250633ca852d2551e1238fc1348f209cf750846268c451602194c5818aff090a19542dc85b70bde17b43309119113e478473d826304d2429489051199cda49f4127500180f619a432a85b90b6e093c237926104d209fc88c8e3f200148263b886550eaa12ac334863924120764159836515be0e2c40e88a91eb22b8c55685a50ad615bc5e98ae69eb31dc43498f58a41312ac33485ed0bd6194c2dc875516062c0490480d715621694066856f25ca2c22904cb01160a1a4c25591d52412035c2259024988b50843d18c4d0caa16e416082b516a6081c1948c452962311c32286af06de035c1308cf3a46e33caa58c6551872032c3298c3b091203840eb86490ec61904a588c370102040c3d587a70f5221cc428884d0a1a11ac2348c3f078e105c62094b5288230f2a5ac5650756116aa58c4ab01ae404a75bc0c906ce3adaa4cc6ad243d1e8e62686552932529432a8c4d2932526c32981db29620acc56f94930f460d541b28aed0c8a1abaa58cc4d293250843298b01294e081c98f8c4d0ca62c0c32a8adb01d61924a4d81db28420ca458694711112214423583c71116213410385b90c7217b43228661161e157c2048aff1cf639b4134827f23c2116c13183ed22413d560ed8d6b0d261d147aa54a79606121c58054a59616528e1598ae8a9372a741598a9ea9333134a1086530caa0b0415a8b53188630ec0eb80e1091e081c1948c450eee51c444787ad1872032c081807b049e0c6c10593bd1855524e570848715d15226a6086daa90f0d041304c4d86425082625cc4b189a12246274c4b891e125462554718eee167aa10c6552842513ea27945328cb0af41588adaa8a7513c55f82b31589513e15f82c1056a2f6aa10c655289e02741929487291250841588a9d155a2bac042861115be035c0668ee8a8431954a4383250ca62aac5698a9b039e2b2406b80cd28ca51c4a109453256e19042b5877106d64e2c5615465864a194c32a86390c8a1984a32548995ba0ac45635487a89e027432a82b5057e2d345ee8b750102031c06b8ee4a23344a42f6866122420fec88c547f829a0c5aa27c6530caa513c33484ab28e2035ca10d421057e0ac454e8adf15d22ab4576855f0c82076c3b98369019a3fa49c5836b15b15086a29947f15922aac568864106d20334a10547f856a2f7c5f28b75019619041b494219fd20daca10547186e21abaa27c6530caa16dc31c85ef0bda1914330944f064a035ca3282bf05622a7456f8aed15d62ab42b5877106d2073c066938b15b20dac7c582331f415196a2994651536) (ReplayFast.packedGroup 6 0x45ca357c75d0eaa1ce4357869f2609487e01281fb261605fa784ced704ea3b52402ceeb100a3c228c8c05d0061461e13a9238a2873cac1fc914a806300c4942927a97b300f427292bc8d171a2c5ec4c67a2ae452c1f69172971f2e3c5ca835d18cd426e8a1909b229e0fac8ac5143a29245541f69166a20b43e413d9142969709dc91391048ddf2d2c37751258eba1d5439c86af0d3e3962890c2531f5d338e2a58ce2971f0d8c1ab8b8ea23307d410280289583204c3fa8e448ddf2b0437750b39f9a422413991008d1b1d743b1868c985b043c61647dfa2e2452c8ae87df22d5426e1f883f7228940069e2928e9ebb07847adc77b0b3e4a443f74dc98ef21aec6e44f59a616533496d4f519ea2111c21a91809ea3464c21991869e830e8c1d0840e96972b040ecc1d903a62d2a765c1210a0134ae375816f1a5342cc38c4cfb85ba0c02645ced124d64eda629d4290af92b660bb8ad8989f15f42824c4583ca4912621c4bf0b0130fe0ef8c3e98831a4c2ad92e8987f03242b0935e987703249c54c37882e401210ec067043930d62b4937698631dc49494aaf955e2ac41b08af8842f085c9db4c2f8d3e0c02574c77915d1304625585a4955f0d6c1b38aae97d31d743aa857515c92f860ef947097bf06742ce4bd9824213325ebcb13091a2c425dbc1b10b552dd63bb8081092e3d440d5924083331f2c0cc4b538ec652dc72c4b4d823613ea5a2c0130042034a479c53902fd23be47788f3145e12445214afd8eba1d8c8904ae98ee232a2420c56320010ffe42083fe95cf2b9c5744aef807e00ec8254aed8ef20e2a575c54b19152ba65db8d2a95cf2edc67d8bb71a512b96358873a95c33f8c8c8843f23092b6e30183e695b3150429f84c10b012b060f081d503b62d12556d125052e43ba54ed1a3230a0fec79c4a1d9eb6470c1fd920692070c6c73146ef96b6073c5cd46818d021bba47fc1d526d523ce2458487145923be5288a67090a28e2437c56b0aae33c2058c62f085902be05880af03951cde608886f1595064e32a8737032622ee191944e916b0144277934e90df121c564407380e60f8a3d5c56118251e8e06394508e6f0c9c0c946efa6921402376c64f0c8d1b9e1fd8ee48cef3b2c84d826b20e918c60de83528a1b07e40fd8a1d266227c2235c561245d0ac609485690ee652ea0c9c46b03260ad41588a9b0caa0c8417d446b8caa064c54e82fb057e0c845a642fba9360ad41608b528543535c3dc4217a47a51a20c9c65503260bec10b82a085f70efc17d82b50566193c587864715622c0432080cd29cd0bee32786510ca60ba41df876305f623e456d88f715da4c142358ae915b6076457688b5103a22a440f887306ca2b843238adf29aa190492a8f590a1a2b8ca298ae488d74fb455642fb8c9e194432982e9077e1d8c16089bd137e4c1417d8c431876038462381d71872191c24486410196535461b808102061eac3d48873109a1434a5a8c3f28a630f217dc2e90c92194c1608c3b091e0384623877129b22224428846b111e1eb4445884d03ae0f1c32982c11876123c0708c471872157c32080cb08b6040c1d483ef00f6103c92a41938caa0efc0c9865305d20bec31882c1187626f44df93050cee49f43bb94d911161f149b78c311872032c9e48b868cef194c61d80e103ae30e424480cb170e26f44df930526de30c41bc869f1872194c61d858b0eba19241ae816f01ae19dc61e812903221f0c406885110ee1e7443784690276310420a8c3f0ae2130c29c467798721d542ba921f0cc216ac80a81b10aaa4a54620463185f619540c982e90ca60efc57088f915b623dc9828631294a4dbc56c835725522b7a318c77903b223dc47c93050ca62b843ae87550d3e4dbc56c8adf06ae0e2c411881b103220344378ae70ae2533c39b42fb8caa064c17483bf056a0acc4828907260a19dc585936f15f218c41298ab1077e2414483930516021d541ae80d7019a3eb417d8b050aea487c7dc86610aaa16ac58481b125290bee06681290ace3ddc7dc82fb0e6a33ca33bc3bf05660ad44828907260a4dbc57c8ab103b6194c58094a70ac2033494c947085d30ba415a82b31619064e32a819305430c845754193a9ca064a10bc6550326193c95b83bf29960bbc31886471cf5064e3d182b5056223fc33b87a30caa0ad415886e706321ddc0ed85850ca61c1c15a82b1077e19240c994cb06422b2c47788f315822b0c129816f02721aec1be80eb1e821fdc45d889d05421b7436d86ed0dde085c2ed92b48cef1e8c33b82b5056223fe1908ad08cef1e8c15a82b10cee1b9e1908aaa8d23121c9bf46778f4619541df94cb0ca60ad41588649063219dc1908ad48cef1ddc0ed858506fa158c9a9888d1112201c45b880d28aa23fc4818aef15fa1aec9df80eb11321b6c33b86910dcd2b5e2a5817124451e8e32a83bf0eaa1e8c1b88395064207340d88b75298e2f649ff875d0eaa1ddc0c98bd70d621cec2a18ad722324d4a5eccbd9057e2b625ebcae3057e2f8a56bcadf057e2f7a3d1c6550f460c845ba47a386320efc32481cf0ca6532c3d18ae918a6313c6178c350ee21bac2c580e106f631123d1c3210f452afe2b1941f1eb91e8e3bb81cf0f462afc576944915ad1e8e15f8be917c22f5c5ec856301c20dec3d153ff95d20afc5f24b75955a)))) (q (q (q (ReplayFast.packedGroup 6 0x3b142ed82130906000c2258447086619c474685db0b060e943159497247e191c329877f26c2004c015804b00924c7405592970c7621aca4694fd1bb617543038d6490d716242c28ea51b6215c42b984e51a1d19c62c18d8b1a5a366431586470efe1c1c39a87211afe5484a8f86710eda19549678d7904d635d2338c6710d06363c26c84b30d2e21ac45855218efe34b42c185890b0a19443b686070d9a548423f80b9085e19642b885731b1e136468755218b1616242c284290ae23402a8fc3a525f217546ba81f504e235c2001cec50b16161424c85db0b16161c42c885b106a20ac1d8802b000600e420e8e8d26c23652250c58b0b0a03f425044238b16161c0568625084518ee32386530efe1bdc3b686c90c75547610983e907ee0ff4733951ba9023572430c58b0b0a12644308eab8fc6117220dc58b0b0a10dc20d8499108b216c42242139d56084aa72c78529c94d8e3c394e49d5717b424186689c1b11446ca4cab8b1616146554d47995e12e465842139cce3b14a8b85d70426351c759844709be38341d64e2990c612ca706c82b10b63afc6d7c58b0b0a54726a3cd47088e3aca6b2d43b286638341348e289a8f545c2f78bd71bad20b607e8e248427545c2eb858b0b0a084c2258039105a0ec2109cdaf1d8a545c2eb8d950426136498e84b3006621a441783ad089210cc6a385ef1aca4d8c74a4d479a8e4d8c6e642139b5e084c2f78dd684273b14a8b8d950a8616e4109844908663aaa109c58b0b0a546c2eb858b0b0a084c41683ac8427162c2c284990b7616e42eb858b0b0e216442d883510560ec4001841d042536bea8f95208427084c6d7552181ae3652a8fd51708962f5aa8ec449093136be6d7948d1b614bb627592ec8427134426f8eb31d42084c746551b905a49c2a89c5870b0a544aa8cc44917ad4c7626c83b3263a12ca755cec91b3e3a54a468eaa8967161c2c486730965545e733886787ee3ae22b6c5870b1219cc26a856d10ce12ca2b6c5870b0a1c3c26a856caa2b02d401455138e1e15b2a88c4491d7d543e31586588c4317d41e0441b8b16161c310841a8797162c2c483caaa1b1e242d24cab995632cc3c4925c9d9b162c2c2886510b612625ebc58b0b0a3b32167c679059d209e0f08826824f0114036812696272f5c5898cb3091e32aa363c3830d8e1db21dcc0bf07714f2603c93c8aa1706d423f5509877e19b2916d22d045d541e2e585bd0c8d54167fa8fff07da40829e4c60b07c543c687893c8aa031e2c32a933b256e0c64190837106d6185ca7f8b672a01540e366851c897b0e9c25e9324a8470d14a1154f38caa4964a7982a8a71f3ccc9c79466a81705bc9db940b28cd2d5603f8b54aa030aa492880f1045953fe00b80ed045a4962a7ec6870d061db2a7dc6c90eda1a1c28f54f98bda0f02a7bc4b50cde03b492854f589ce4df2a79c0ed04c93b36766882d8932217441654f18cfa19ec3b654ef83a20da40638196a9db0774160835724750a7e075829ea9d71b0c36085d4a9cf15d42d254e58d8a1b8aa6bc3d1254e070c23f54cf8952194c3c4866c8efb0f4420846a58d4a1df2a66c021085d4a5e3bf86f50eda1bdc94b54cb8d321df2a63c6c50a3952ee2f2887d0cea396aa5bcf2b22e60fec8a544318c5610c2a5ac6070ed952a6a358029264a01b415654a78b8601ca8a6d045229a45ec2729040a0c30264034806f08fd153e2a7869320c152960378098a2db45348b684db208118ce3198428a9371d443ad86e2a003078480053d786ae4f5a053c0a71d7551a60f293f98f0e492a81cc7850cd917ee02f85d9048a17ec1fa8d5696ef06d492c418f86b62dda0c5c18b031e40e260fcb79180a0d845f54b819702308c2a48c1e970315745c05161a29e3f4421f91609ac300d46b048718a8a21c2574c77715d112ee36484baa3cb1bdc8f253898d924e22467c1e5119d4a7e36493f8a3f3182c94f46058c0a19549c051c9a392448ea34844908a210dc7f7501fa39e407c21f91f8a18301148e5501981d603343f5427584ea448c80c8273218151c611b8d488c5f18bc2145469a8d210e422591bea8d33fec219900ca1cb468c11d90e4a8a7470ca28c455202551260378e7ea83f057c0e553ffa346439411b909ca79342248b9823721b94f1e2f69480a6ef1d743b1851f037614f2802c43b20092e2e2aa85611a212e265c5820d171135262f4803f1a9141967c2827720c9454e9bb9140a08b454c82284df2075454e27184e122a54dde840823721ad44a69bb9128a24709d489153c585c20c5a9c3c605045149165df835918dd11be2379244a6df139c0c34275a6de09d49c3536f9f2609ec83a52358bbe0fd402f80309d3304a474c5187a30e48d2784d36f1e114dde8c3907704f63e529b7c27b051a3bf2894d129204609cc864536b85ca0be49608836a6bf3b7476f83ed1dd14cae05694a8a5d30a241388f9c9e0f3f8c84e8273221d36b699584b4970315145c0479f852e1e7a237c46f1b5a3c1a95ac5e5219d4a661868300a52b181411552938bfa4a1611b93c68f3f08f43cf5191846a464293dd10104ea45d2935d14b22ee139481f52558ce61a5a922cf2b21ba08d484443efa2ae452c1f78f2aa483455c79583f522e548f67959173047a43728a1d1431e52459c1fd9148a4733cac913d0890486) (ReplayFast.packedGroup 6 0x194c241847f07a2219c26883bd07ba112442e43dd890611fc1ee83db07a2210c21283a50006160c2c28c89145617545eb8c9f8cf6071428d4a2b8b0a004c5278a2b27ce079404b8afc99130e9433f852b0baa1694527485d88fe0f44268885c90cf000c2f88e67000617ac75f84830892219c6554c7d800617ac2f88bb7976e3a542198e709893245c48a85c717ae1d8c72c84c30a352f5e24d876d10861b2421285d497931d240d4874306ce519c3e588cb0e3218e492e4bb7886e112472f4bb18eaa1d4ca6b45c78b86171c1ed8b22974f120c94d4b5399fa15bca864b3f8ca611e259ec17700512cce25c9389288214643ad86cd037605242ea84270a810fce58394811d020fcc6ae414b89861b240a54b239cb211e423f84250386540c2ea4b079cce0fac7404afd9cce0fe46ae4ab98376070c7198540948f518428d48b5aa22399a455c1bd08e61502442c5190a2e070c3b1847e910316242c38d1d0f12161c2c4848310ca2ce4664886d892633aa435d3f90d8a4a32434d4cd0ba9219695685890b0e327c3a487430b4a150c59c8bc906ce21943e588cb0e3218e4a6a48658b0e16240d4946719d521863c094e68007000c75c485f8b16161c0d48743197631f46688cb1174e2c5c32983670192210c61983b905764d54624483b9076333a42ec3bd1ccd21662c385850b16194c68348478b0a161c41d483f86e20e5241dcb411073124c678482d88f211ec3b1877d8386147a37fc1bd0a811bee37b85408ce311e423d875d280518ee29c853b0eba503a2b6c17d273113d651b891f0926293a259c7810ae22edc8f244a195fa11e224dc6fb0dfe1752211c6531085106e2c4858519da332c2498b3a879733042498b32878b160c3038d3b0ed9084e3b184710a3d03162268451269e01346cc40039d8a000c24d82130b16161424180c509ea106c25984231d660f141e5883910ba126422884a11ccd0f1672e8e7909ce0f141de80470821108e27a858b0b0a113424c88590f22108c74044b3818a13d476280030936399c2b684b31d6513d61f88e80818b3b14001849b018a399c27a8eb30adb11342b68ea089eb031410984b307d20ff4a8d44b38006084c762858b0b0a106c7508e8d09ea36d426e84b310ca216c24c84511d4e3652062cec50006126c1098e67018a11342288eb3094319c46ca40c589423b14001849b1cce084c0628d950c763acc338c4e7245518ee76280030936399c02682130b16161431d888110b6126424fc3e9078103162508ec50006126c73382130b1616140628d5d292a13442738eb32a26220442d882d093d031676280030936399c10983fd10c2031420d8dd710be3a3402988850c763acc27383c48c7732bca8944a19d8a000c24d8e67042622d224dc5db07ee11246d78bd70836216442d87911056108c93883ad256622ac26c802b0072365474683a5016a375c7408db51aba3a840fa811b00de00a2211c3f1079503162c5858507fa18ea001d51d00063afc062842327fa3652211cec50426108c27a84e709a219c42ed8d951b6a3a84931867309660444201886d10c635743db88010fc622b4017845d1bae0bbc1708e4d1c7649bc6f89254884713441d082131d8a120c24d80472902100c7598d951d020f2c41d883910d2211c2598ea10efa50eca198e09084612823bec4830efa10d4a5f8e8c8efb162c2c38a4719b1126e1d082131d8a120c7598d951aba01349318411093613bc41f843509434d84746449b89a213fc75084b310da1f8c17a845d1bad0316a8e80031d7e084c762858b0b0a120c43580c500a6061c1e084d1082212847598d5d089e1df407d84ef09363a8471488588943061c2688ec509ce3a84259886510b61284712486b8742084c762804729024d3c20184d110d62ae475984e70ce33a043388ea09573084c2c585870b1216142418543089e13fc5238a4b19b233ac6788b532a16169a523c58b0b12161425f84b9148e33b466b85a71cb2542a435c213008e4d3c2688ec509ea21aa062d51d00063afc1098ec5018a13d43f084d110d713bc759844f1d9a12cc75040c5aa3a000c75f80c51d8a1df455c84d11aba3acc6eb84e708ba21ac7504ab9aa3a000c75f80c50efa084c762934f26fa003c591843915722c1c07d8d5c960f162458383d116652ae621c800f0906357407d8ab9160f12d47464ab99d6616242c283d11676161c2c492ad160e2ce42c4857115722cfc3a481a903461d0c2c48693167a51a41b38aa7025234a2591cec50e92161c0d185890b0a120c6a38ced19d64ab47598b23191215c407e8bb119de352e1b393b09a8f162c2c3858507a2336c66a8cd91d6615c466f869326c633723bec3a104263b142c585890906150c227883f26fa32bc670877d19a932be2718db4907f162c2c385890b0a13fc41f8caf148e33b466b8ceb0b4a0f4c25f94131a5b18ac2ea4caf8b16161c1e884b919b120fe2c385891a8d03161098ec50b0e1624241841107820ef4944800f09a2031441f8543089e351c27f40c5818a12cc4368eab1bad20fe06185870b12161441f8caf196632c425c856f1d4920fe6968d65079609fc41f87e308ba352a6b2cd711ba2376c21c950f1b9934b67438d871cfa10e4a878e7890d752842594671879652ac259463b81f6126a024c44f1b3d000ea8e8e671d7e)) (q (ReplayFast.packedGroup 6 0xf6c66282130a3a210a109c0030cae0f0ca8b41bf878a0f2c02480030b0616140df81bd038e11d423994f10a3a1d6c366853d097229d465d8ce4837f10941e283cb000616142418a0d037e1d6c3ae867d0dee11fc1e88213002616fc52783c10c8e14c2109c3a5000616142ea83dd0be214c423b41bf89060f1450683a50796012400185830b0a06fc10983d108fe4ddc25c853714ea339464f88648427160c00183c5037e120c5068425074a0f2c02485850d5a084c2ea85f1083628f46724213879601242c280130b7e084a356c58300060f140df8483141a0f2c02485850bd60f74009821394ea0f0420d41bf8cfe14f40dd81bf042653c220dc3c50796000c2c18585090612e429e81bb037e084ca78847f07a2106c2f58a3d08ef545c659441b878a120c23f83d1141a10941d283cb0b0a13d42ea43c58796012400185870b0616242c284831a322a0453f8d0f08ee217c690869d0dee1ab472c9411084a175420d847f07a6181c1e28ccb0eda0fdc3b08d34883716142c483cb150229fc0248d0f0006217c69086ad0d3a161c68c848308ee1bdc72c9411037a11cc29e841b09da102242fc3cb0b0a162442f8bca90cb126c2ea84250a7d217e23b83cb0a6b16242c28ced0ad6033406b8d9888ef01241e585850b12343c2c38d19000615cc6908bcb08ee0d541b08c7302fa1c0c172834e88ef000c1e580490b0a162468785871a3215cc5e58ced1a42150c347874903521d0c38b88cb0f96519c59d43cb89064e6c23b83cb0ade218444043cb8906000c3298589009211dc6708a6f0b060f2c29a897529e114d632985350b5a06d492e8b7310860f4c1ee4477a736150c241924b255a06cc0da886526ea11dc2b7886110bd11de241924b036606d49ba8865255a11dc9cd85430092161c5d18cc318f215c46568bc9198d21969cd800307d22194434951690cb000c279951688ef4e6c0018587090611dc27484f30ade22141e89517162d11de9cd80490006161c2c18483249606cc0da81b7166a312459085f118fa545c2958b1507a22212157c12910c9012624180490b4a0abc00184830e5e4972157c00309a211dc36a82af0d6a19ec33e80490906194c2c1876d12eb06dc9254967919222dca4c485d88a2112c73842af8006120c2f5925c809311dc36a82af000616242c28483009221745e585890b0a348426885830ad234e432994f10a6a1ad242ec04908ee1b54268800312ce52f42e485eb0c8d01262c28589055e120c00184d1009221743978a7f15024494241866490cb000c6dd8451089235b4a428da890bb161c2c285891a321bdc268885d19da2f2c2b38e5110ca5164639835919420c8c5b782f9025236d2432ce510b0e16142c48d190dee1344a5c84cb0a6e36e41a7812918e62dbc1ac8323194101262c385850b12346437b800309061ccc398885d19da28f42f89351018a0124764485da6ce19fc31d483982fa1c0c1a74477855e11dc68f80030b121614347874903461d0c35383251a42328441c8ced0aca38e41c548398b1216141b28d2088ef0abc001868f0e92161c0d481a30e8616242418477188a492c95685a5036a06dc41c885d10ca1a9c68e485d8a86311415780030d1e1d240d487430b1215c4541885d16ca2d245ac8aa706ce501ca33485d855e000c3a481a903461d0c2c4848310ba25d43298d6f0d362ce2541c0030b0616242418a830ca635bca788b3990860f4c436c3dd0cc92176347884786d22f5a41ccd1b16e2328c5e6857109e2348a23bc2af09a2000c23b88690906000c34787490352068c3a1858924964ab42d281e50ae2545c63d8ba516c23334278c36717ad11de15785870b12332459c82af0b0e162443642af89060abc0da81c308ee13c492585870b0a2d0469288471072333a423c6c5254d13c624185850b0e000c15784771912211c66783d101ea31445a081c7036a06f42c1885d262e221474f922d18ca13c46f3945f041a024c6124b73881251d4208485d80061a3c3a58587034606b43a1858516e632bc632925f00fe03fc6128dc910b932be347831b24be01fc612484788ee211c644c2af036a4dc223bc2af036a120c925847690cf112c6cf4477855e071c2c1800308ee53c42c284830a3a32ac23c83a5191213d44338b2299130abc23b851d195e120c65584790a56109436680030b0a330464485f1081133062688cb099770e940018483193e2c8a658c0031d66111c2278e671b2a17c49a84caf88ee120c157851d110a32ae3ad850f115514760e381c30b06120c3b6851d07460f6c1e880030b0a120c27a849b0a6b17ac332451d8a3e14d423c4477855e070c3b184770a39327e1ee85f1147b28f464f45318b0628f461a876d0a62327e73584491d9130d669a84491a792f5e2b49407186928f6223844d1ce10f0e2f883c300261752506c65b07b611fa42ec32119490abe32982af0006160c241884308fe28ac1ed885d138318e44b3c48324b921a62f883bc90bb0e940018ebf0bd618ac43443dd874a17ac69642af89a2000c2c185850906194c421847f074a10941e883db10ce0ef41ee885d1d7e28ac2ea92f903ee0abc4b38dfb1bc627044e982971c3527062d2852b10d652f24b3c7490346161424183ab088e28dc95685a50ae22704506890912ce28f415d8d4a945753c433f8c9e90bb) (ReplayFast.packedGroup 6 0x14f43a885a4828f15c492b40c5a496169c9fc87290ade1ad205ac003016a1aac05a80030d36162c2c2804919fe0fcc2c48d01016a1b140f183d7177e06fc5338a6500061a3c3a485830352068c3a185d5018a2db409482f91a5e211c37a8d0c818b0cac05ac1e30b1216142c580491a020fcc1ec8bbf14ce29942c38d070006051c05a81b102ee03145b6808f0262517a062c58b0b0a33fc685868f0e96068c0d68743298102d60df80490b16161c2c28d0714ce29942c48d0103c60fcc1eb849b018a150429e80b5001e051c0018581096a1ca421240c5816a162c2c28049028e33fc0df85871a0e299c53285891a02078c1f983d7177e000c33f817b0786336c2b38a3d018a3b220bdc003028e19fc2c2858b00920fcc2c38d070a5652f466d817b009a0f4a0bdc4830826010489140b58b161614024814719fe06fc2c38d0714ce29942c48d0103c60fcc1eb849b07b22efc0018483269e02d433f84c50baa00a42098cdb084e05ec29f8b6d026a52f415740b5800601242c585870b0a341c2c48d0114ca299c0df81e307e60f5c24d8147269e14f42a08cdb0b021cbc3948425016a106e20d88671ce110960248483016219920bdc1bf0092162c2c385851a0e299c53285891a02078c1f983d709360f640018583080605ec33f84c50a1e1ad42ea8029084e336c29f94bd0e521ccc61a86af0ed905ee1f981e3080616242c2858b009234040df85871a0e299c53283d70936000c29e8541258a19ec2ea94bd084e3afc66d80d30835051e0df80490b16161c2c28d0714ce29942c48d0103c60fcc1eb849b07b2000c24184b902f6104c0a38b6d253e4b1404787530ec605dc212417b89e60edc29e817782f62cf20a3c5890b0a162c0248d0107e6161c68384b903c60f645df8a6714ca068c3a184830826051c0bd817d02ee31bc0148043008213f459885430ae6336c686841b1875051e2c485850b16012468083f30b0e341c685814728521d8c3a984bb097206fc5338a6503c60f5c24d8003090610964368540828f16142c580490b1234041f985871a0e12e49368c63037e299c53281e307ae126c1ec8bbf00061a3c3a48743090606ec0a3853d0a82150c27985730826336c3378d0d084a106c38a88c9100e4efc16383530d420bcc63783dd06c2395a212c0412a290fce2c280490b16123465e41e3837e162c2c2804903c60fcc65e41e38b0a01242c585891a02000c0f1867f0cf6145a0f1c5850092162c0df8a6714ca162468085871a0e000c241842508ea11cc0a194c70d6a4d3c2c485850b1634040a18bbf00a2011c0268cdb02ce078c64a8b3126d60bcc06492451afd11ce2c585850b0e341c2c48d0114ca299c23a8cff177e1a3c3a581a3035a1d0c5b684732982342a23ac3b7166511ce2c2858b0b1234042c38d070d8a51045b944258906102220dc4510892360a1e9ce0d1d7d0f1639886468787126c1ee853e837f0f0c0df83e9000617ac2f985f10b7201242c58585247e0f1466d80030bd617c442e43c59b3e35c4a8c8d82878701242c5858518fa336a109d40d0e2d06fe00185f10b6e01242c58585197a2c1c44f8afc8093000c24180490bd619a2024c48300921d4c1e994210426171c5d883c3037e1d543a880030b0a0f6c25c9429078a06ec212853d0baa13cca8b8a3687a7106c0df804900060f4c1edc7850efe1ad21e9c0490efe0f6c20d85890786161453f8a81042606fc02487550ea2000c24184f309d20f1421285d507a6545c66543d389060f4c204441b878616242c280030bd617c445a8cec87b716141e18589179614d46904213878601242c3858504261dfc69342138426106c45e88250786161c0d1858508e632941ed8aec88e71e2c024441b80061a3c3a587430db50f6e1b38bce842701243c480490b0e16143c28d24837f01243c481be838f0f6c38b41bf8b0a071c2c3848300921d4c3aa80030cfe162468c8213037d071e001867f00921d543a88483078a071c20d8cb108e601243a880030cfe071c29e81bb0ea616242c2851b19d911ce02484830ea2000c33f81c708e314f40d885a688371a8400141c780061a840e343db919a0f2e4128aec878b11e4455884287871e2402441c780921e2400187290b0106fe3be847e8093000c24183cb078a012433f867b037e071c55c851a838f000c2c18859145506fe00180490cfe0f142c18483145611c44424049878a0f2c00185850906071c2f88473009231f49f88cb28093120c00181c708e60f0c0df83c5079601242c2852b110a0f443598cc4838f120c1e283c307b60f2c02485830b0a071c53a84b9110a0f4427a43db874e0e941d184a0838f39642e38b23093617542128843038e32ac3b643c3837e0f141e580490006161c2c284831a2213a41098884837f0f141e580030b0e160c2c28483037e2a1c1e1841b07b611c451583dd24b911ce00185f12a2d106e1e280030906106c33f88848837120c2c383cb0b0a06fc5448a87078a0124688841b1cb211fc0e183c300062214a8184ed07ba28f4678441b8006161c2c284830be22c1c2048cce87870f2c2c28587037e2a1c54483c50006120c20d83c3105a11e433f8e588837161c2c28c7d19e10f0e2c281bf0796161c1e2821387a220ea0dfc3c5079601240018585090606fc31d8671074e19fc25c850f07a2))) (q (q (ReplayFast.packedGroup 6 0x427413f8fe290bb101433446a3a82e02c43514859a8460e4c3b647d78be6048493646a38cde0aa234cc6990d46175223bce9725050ec622580390761112623b902d08ee112480b467d8cfa481a224c47708923fe22f1d0f110b2100c1f4885d10be178c43291db05ea0bdc17782e120c648848d5917f007a1f5a432c2ef050a43922f1c8670bc617844324867a3b60bdc213485f90b20bbc11d90e5050a43ca42ec85f10ce2174434486790be219c434c2f52069219e11d91d090bf217c432c86504760bdc8ee486585ee43aa42fc85d05ee43d242ec23b05ea217417b921c90bb139482d48598462430487848478f0a02d241dc83b05720adc582483b987a0b0c57147d58b0215f429585008fa751142c0479395b215f2338c62d0ce11e1e2448c948efb179499a476184763e623a5c3a307ae4d923a4c1b505591d0e2448c1c8e53312ca4947159d2e035237ac0390bba17f485746b38cd2064c32386ab8efe19b2350c6ab0d411ab622394508787481c1e190ec8d5710cc21f90128d4347ac22590088cfb03f4810467b8ea61d8c336467196ce098405b82ac8ccb17a472146598f164d3232bc13b2802516a31dc65315b518861aa92d111aa2d2a2fdc3550bf609f485045fb9172423c1448fd28be71b44a3f43f387e64c9a2f8c5f301b5171e0e581650139078e01681e28b4f11b49e4442b87724d54215421b852e086a2d1c16f06c2065a0cdc557033510662d18e4b0b4e51ec20c8e068b4f168c7258d930506388a2d1c2ef1baa171c6c985a70b8e364c17785a28b8f51ec70382ef1baa09a471145a79d7a51f41398e068b470a346ea42198ff607bc33a810f112e1e3c10c879a8a7b16449ea45378d120b7229ac1c30a31068628286590a01042e28a83e6820b04140d0810a8a630dec09c87d28a3b431427190ca836f06dc0e281668a2f1dd40b8855718650cf63a2833c89eb0ad406f810689e71bf4a5844f1892a30fa25dc64903260a7225cc2c3251d12de5098a110051128649f893d00510b3e08982ce88ef11dc2258457241511de8ed8451238d11d6315842e822b04540e544738b9a16fc323447183f244a2213c5e30bba179491044258bba4ad20d4c1a92361106e25883c923c50fce93691ee87b30e143c486550ed90f4e982866684371e4c10d43c38bfa18520c5c18b1ef206347e142a1975e33a42b18ce483e3014c31040a583e202943c741e381f217ea0e3c7690eae53e433341bf8e5e1cc47f241ad8ee636ca0d4d1e909b2478a0d1c11109ba19cc25b417b8f16199a0abd1f901ea4f220a5c5512809051e06f87d4818b0a840ab40b5a60a19b2024c1d52449000e05a80030906051c0a58049055e17c42d385a503621e1c0bd867f09da1ad2024c483016a052c1578003255a01243a4858b0352068c3a185890ade031464883d91775031600181470be202d40a5856f269e003c0248483035a492c06287530ea2172433f842d148d06b60a380030be202d40a5856f269e004c0078869290a120c15783a1255a012434787490b16160c0d481a30e8606c40d981b703ca168c73b81ad07a60f0a0d6c49b096a150433f94bd0baa1b14313876c8297000c0a380490b16161c0a5948519b206b439783d2835b000c0a584830e86068c0d485870b161d2402480b5255a324c34781ac828f120c05a92ad0092000c34787490b16161c0d481a30e86051c649814b037e06b60d68d08837f0124001858b0b0e1cbc66c8bb72542106a0d6cbbd165e150c1b38213019233620a5c4832a1a02d20a3c483016a4ab402480030d1e1d242c581a903461d0c15781470bd6052c0e381b103ca06b40bd8a3d037e12e40f141ad816a0124001868f0e92162c0d481a30e8615bc0d681e2838f052c0018147090602d415792ad00921a3c3a4858b03461d0c2d393f90a8606b46428cdf19ba0d9c0e341ad800617ac2dc804918fa48fc20d414b816a545c024858b174216b400184830092162c05a95171742104c03d858917761a3c3a581a3035a1d0c0f28b47029621ac92f8bc0829701242c58147029614ac63e8bac8297000c0a380490b1617ac51e8bac828f120c05a95170092000c3a4858b0352068c3a185890296170c0628147036607941f98bbb1cee2e821f9c483016a0abc956804900061a3c3a4858b0352068c3a181bf097239dc65c8cbf18ee13c45af41bf890602d415792ad0092000c34787490b1606a40d187430b1232446828b6b09e22d4a0a5c483016a0abc956804900061d242c581a903461d0c2c481bf0cfa19fc0a58c9117760f642b7847087b3341467e868f0ad213c41b38b6b28d2071c681414b800619ec33f80b50092146ca69814a8787078c5d641bf890602d415792ad0092000c34787490b1606a40d187430b1203140f28147037e2974535896f1282285425c84f114b106fe24185890e86068c0d4858b0e92000c02480b5028e0e9c06281b1055e126c2ea81bf0ade12e41e18a3d19ad0abe3c085710b4906fe24185890e86068c0d4858b0e92000c02480b5028e03140f281b7255a1a3c2c186b50f0e169429581bf03c62edc313876d0d8a33f46488d0509e22daa0f1cc8519be2d8c2788cd4837f02d43c381b70092162c2c1858917761b149454147818a07940d892ad0d1e051c0bd856f0d6a21ac67e8c911a0a2dac2788bba82f7) (ReplayFast.packedGroup 6 0x4940948167126d11a636386c513c6286c09e92d90b31116642888890b3103a646a8543120e077c4668a17142612240708417112618e422c884b109e214444780e908d1224e4668a171426105c46a8543120e077c24480e1127a1674444885110ee11a43a3889312c924f63b7933a91ab241c5098023002a034c4668a1709120e9446a8a1f0a8e105c065900a91ab0e941d3856d283214e44f98965037a1bdc9ab8a2904a2322a469ca13120e008c00a83a5096625940698a1f019230da466c65f07460e9407a848091930e841d388ba918b1b14a1048c387460e943298480917748348e784d9243122e61d183a70286146245ac3a1074e48348e784db20b121b6129868690d724ac1f4801d07420054476809710d50f264b98027003a0e8400a83a311da21a44b483c912ee518c04b892b026a21ae040886b10da3d2c26d8ef890db135c2698ef2879321a44b4878900460e8400a83a3074a21b40f285ab095225b4069897107560f247f691b3088646b2436c86912d223b43c48027003a005404b892b026a020443584b112f650640d885a890d70e841d38ef51ec213847a348698f12304242cc907056a26fa3b0c3a1074a21d45224687a7d64e7c72242c387460e9406f80e1058519f62a38a448b4f0e8c1d3813902760f6a245c0f5249d0f6e4f48d5b14e10b0e52d924f139906b63748ef70ee21a4c43b88c281371a1c2634005800a026c195809c813700143b081ad013a059404d41ad8c0e19f444f814da3de505a04dc0050ec2026c16194168137026c0028e350ec20e140d6814d00de0264007885907b601ec1f193c90b6e170443494f301ba0eec2d3886b05822b2c5638ad115aa122c83e486b97ea3004562939310bb032c5fb474b8e962b421edc3db15a5216642c93ca8b4f1e249ad42c3a3de0c7404e409b800a026c42e82c303fa090446243ff857e0af458042c3800a1d840d6886b2792217404d806f00f60f1c334933b02f6026409384830b4e12a43b78785008e21b445a82c307fd21b68518f9a90d7026c00287610b8f505c334933b02af1e24256414da50e055c928409b800a1d840d68e3501361704303860b29e60eec30b409b800a1d8443683851c6a227ca0b80f526aa47bc316814d10d6099404d83430b8d217602094a481371d84002889f282e47bc33e886d01ea06b4a35814d21820e8c04d851b10ba4a621ffcb2916222c043bc81e107fd0b0e16181df18ea0ffc64748b5964e0b0c64648818ad22ed2436cd7d282e377a435c00f294921a6a0b8e7f05591cae39587210ed9219e629858090bb19fc42ac5eb085511b623684b48ec30014356c8bb01391a669f3889e8cfb181c368948a8c231c8c30b404982de15841ae80cd00910ffe30883fe8cef151c2b08559178518c69cb857c8bc7178c11987608bc73e941208f8488fb157c2ac8c22835b194ca24400590ba00143c284050cda1d8c37185eb0c4e0e8c0d685e305ee191c32986510c4e1e1434c872f0e6207e44d089a50b4a19dc24389ae8787189c314876c81671ab4a29844f1fe9001605981ad0bc6101420183e908fa023c02281930cda4ebc3c4944f052a505c0028ad115362b1456590bf25522b22002c74b0cfa18c42ef83c301fa12547fa80051f450f0e80980cb0cfa404c8e185dd0072234c1e144bd8c96215223ec06f012a4c4c0d685e310ba101403d83a32182064c33693af0ede1d4c3bf944f0c2e11cca0b925928364a94a7b80dd258a131425e857708fa10c4433886d1801219e0ef8737170242ec13f8bde88fb2b44565847d15911d2e1608c00816701040d6840503264ebc059944e8e9319fc18046598e920e5223ed457159d0c5632a86aa835b21ac8fc84050cb201bc04a804125e611f48fc885d080a1954336877f0e960c540d682bf0582307a0d6c2bf23f247bc936851107a2195433687890ea61dfc31c81ad28520b045fc8bff169e3014600848f26f510c61608bf6862b47bc3a5926d0a220f448fc8655080a19b43c487530f0a1dfc037809500824c0c979847d10d2217431c8403062a50a42188373253213a4455886711022b22455caaf161e22161b18abc91030af45858a9f16122c3c5808b03090e4d620d6d1f90caa19b43c4878503591d2e8fc840508fa50549934631a5be42ea23ed1ef06320c7c189860b00ea01bc169886b26064bcc43492af23f2217420284030caa42541ec81e9062a11f4318925088fb182ca4f81f70c5a0a8c0e581a1068611f494c85eb0e9521ae18e91ee90d301bc8f7800f0d3b0c7404a442b8cba17543169250834318ac0d085eb07ba1a7432341ada3f219640c9866d0efe18e40d6886907b70afc1608c02835b0f6c15f90bf058230046028bfb0ab6077c34981ac87b742fc1ed8b0b153e2c3c7aa8b0487b70af45668ad115363d5456a431580de4c0c8fc860b255e217420283db282a47e4202885d00de182c9579303012a003c1ed935524a603d432a866d0ea219640f491ef293e0c54215834300ea072a434cb0d057a2b4a18ac315277110ae1a7817d08550f6e8fc86550cda0fcc1ed93270a2247bc3a8865903d21dfca4f929910d221ac2e485bb0d6521b65c18c1d1d6e30a2435c373274a072c151835290d30b4c1b943db8bd619fc1ed48679ea2466c8c184551fbd219638f87210a09147628e903090bf)) (q (ReplayFast.packedGroup 6 0xbc48ce84d9234d019e1d083a318ce0e9c33c8066883f00c40b1832b137d0b3e1d0914a80170e9c140867903e600c401185cb072e0e842e283a3074a22cc00591b1237647348ea81130bce1a5445687fb059e0b4418183351c920994874911b0c02107a005c3a3074e17a401f800b04624e842d187dd23c651dc90748b38062009c00a84d110b2058c09a400b874e19e40f980310046172c1cb83a10b8a0e8c1d289af236246ec8e691d502261a5445688b30ff60b3c1688303066a392413290e90016446a4d7c3a70cf226bc033c3b3105220cc3fd80668cf319e433a921080cf07cc01880230b960e5c2e283a3074a0e9c95e91fd242247a408982cf05a20c0c19a8e4904ca43d4895800b80ce02b4005428185e60a022d1c023074200541d185a307660354a8245a3938600c42e2882910661fec3f182cf13c60c0c72490f08503270c1409089138642742de85cb050a537486442818b7a172c140827d051653748ba42818b7a172c89e828129ba4692291c3a1074a0e9c82584fd209e415c82c852309a6168a4f1c5e927411f062f28675059e200445987c0938700c41269322937f21648c58a78875b3b0c1d649af87d2267e018801d002a02624cdca4912eb22e409a496982c6025a2d1c3a5074e29cc3f394190a7229ec0d887510b52168a0cec49503be06742cc493f87420e9449f91d492cb0e841d28ae087df47ec1f791bb088a3fd221dd01f087646ec2218ff48d1f1dcc56b43ef887a0fba1bac5bd0b960dd4919443b8876115480440318ba63d04018890b056a0b0407489c287df115c80440319e823cac1d083a307de00c4844868f05ee45da4a0c43f1f991a3e011894104620e8c8ab805f074e45ac1d0914b0d1e179426c8d3f1462462c93a8969018e3f32018c3a1229617a47a08f2b07460fbc4a0823122ae017c1d3916b06520c6c19083270062199451d89e5020624ec26c84db0ef20774a444941933e489c1d083a705ee0bd48bb93190a0228c249fd025087e47f249ec9c7119a290a483c5430abe151c54b87e715150876300821c90b30e841d387c9a632475482f84db24211bee31c91868b3b0dec1be89b68207009c00e8023002a12dc07489bf120e037c42c85430206288c0ef87c90b32223c3d689650192167209ec3a5074e1bea081c859020628a4392813d142d2166a3280e907420e9442c8d9c88b3116479d47c98906123c2348a168b3b2164083446987460e9459f410392ca1c1ca838103144607543b98a130ad61c1c01183a1002a0e941d3890701a6125443a859d0afa222c2b687c508d227ca081ca1300460e8400a83a50206034c8e441038e4a285c5098023074200541d284ab120e034c50780c910ea040c20b8a1f0ade4f6c50c472587460e9432984a908f11bfe2b887e68ba70e841d18f5283730c4c11640e981d206e42e945fb874a0e9c4fa856d1469174e3c585bd0b964d6a0dcc0e9037217ea152d3391c0906e619087830046172c1d283a703720e541b6872504ca0a9437f9356837319541c281b503721f2492c876d0626174a2c5c1d114ce281c4a68a770b1603841bc816f127a4e349f7493d87460e9c09c813b13da356c5404937949214c46ad89e691fb105c52d48d5836a4f2a469c2ef2251202e47e8d5b123117ee07485fb063223f4469832512461f9c476891d06e2540449087770f164f2c99981b511d24964105880b1291234e47e832512465404490878b124e234c9e5933311da07340da88e918624964446820b100e40a2469c36b0b960c842e994f2919f0e841d39215241e134c8e84893874a29b45478a9528ae295a2fdc0e90046005406985fa90d725746ad8976909f1d441ca47c98046172c3ae86f904ca49422fdc5fb0642541c3f38783003a17143e482a506da1b1c9e58d7316ed0a96013801d0046172c2e294f304ca05fc1169357036a07240e1831305491f2601185cb0df21c8c13287c927951f9e1d283a70fcd212e24a848914cd17ee1d083a510ea0c844b683a1074a21d44668a432a0229444d193230bf60afc063942d1f860dc452b47c9836a4d5a363c78306da532496d45a38b4615a42b18a768b4725cc2ad897e8a3f21ac4b44167a0563dbc07c917a81d319544668a17120e0e941d38a1301d227cc2b68a1f082e51940658103874a4022074c0e91446241c4668a171426122408181671452234c4b284ab141e1e245098907003a008c1d0801507460324069911d1432233c49b809701024d7a0b3c103120e233450b8a13004600541d286eb12ca034c0e880c90ad60d84234900b0f86105c4068e2d2832287a081c0e91446241c4668a17142604f4514810303a2259209ec9071426122401183a1002a0e9446985710aea12ac4b280d3143e286450780c9082e0eac7f741038a860de44668a17091203842c583a3074a0e9c3758965019205bc1b0940b08d209443e187c9101a21dc3ce87ad1e6604dc0818a1f1c5a0aa42a0875b0a3e286c09e813b13c624dc10f93131336020c50740e9920e233450b8a1309120e941d381df11aa150c0748a1f0ada27cc0b38a290ee6167444587c512ca11a606485a282cf0e9c1d280e9143e15b44f983790b1e23542a1890703be233450b8a13091203842c583850efe1bdc2b989650eda150450c80c902de06c40dd8469144a1ddc5ef88d700f6) (ReplayFast.packedGroup 6 0x3ccc43f87cd06ee27344298489122d0dde6b480e8833b045401883a3074e0672133d1c9037f1cd495b41099fe20424808414b86b21bc41d083a70f962064988814b024a137482441a9806229cc0338335022a008c2e583a1002a09940d484ab123a035451a8a4d01960eac7d7825313a23f1416080e883531c9453183a107460e944bd816f06ba2934a328567019a47240df900303520dc40818779050224720d4c3a1074e3f6426c8fe080cf04540338a89149a1ddc48e849503be107c2cf89d1112a03a441294ec80cf06a408a80310eee0ddc074810307b621c4011801501aa0dc4033932304cd019e0188027002a0cb42bc813500cd099e9908023066a172c13383a3074e12e44e38a491346094c6ad846713cd12e69908023066a172c13384b9139e22cc47c898b092a50f445c89308973094c20f88f51016119e10690d308b34ba4832441f892a077c5f080cb111e1eb427a43db948a01244b9437780620ddc2a2867c86ef0d5c91741a9806206a45288377090604543bc89210b464f7a1bbc1150ef200c453b854d08d2299c799887f104a53b449041a994a229dc2a680e913aa06a42348a6710a6212c49041a981d2275401183350b96099c528854d07420054241885314ce129c4908a39075603540659120833b1ae435d83da822b248c08a8a9114a612540188a790ab2077c2cc888f0f5a032c27a89d9119a03a453482c127d505561d283a70b0214e208aca53006229e408a84ab14760eac4918023074200544c180d317cd045608a872514d2248c2448023074200544c180d301923fc208ac03114f20eac2708a3a8213136480d40dd874a0e9c9e64031835200c408a803114a600c4491810914d2123c06e80e913b2135c4a781d7035226ec545890708b10426018892301ba03a44ec80df09ae253c2348a53094e241c51d80810196067206ec0dd006206a40848115822a2a42084c031021229a4921848308d10426018892306ee2a44247924281bb00c41b18982806303741bb850302aa22e423380310cf2246403d809303be2f844d5888f112a0afc3d68825021212e406f841e88cf055445c80dd06ee140c519859b123206a44dd8a7d0eee25dc0b8854b0d62119a2cdc497123105560aa859b09060ddc2818027003a008c00a860111d2223c0ef87ad0ba6129c0188943094201ec2ce45d3803a005404b85d31275166e1d183a108121a520aac59b07460e9c28c813706ee140c0d486b102a91a561bb83a30b360e941d3882d035223bc6ad85030eee26ec00e83a1002a025c3008e6d111a222449d890b146a27945178a2d116e214435d943d277a1b7408f8f3b0db6195e2ed87e48c034ac45f088e88b370ddc28180dd035226ec53e83a5006218042348a4914be121c2cd46018b9617142de85cf128e076c24192b1111e1eb44c9848300f6129c48c8a5f1492167606593908a0703740d48a81117225341d183a71ab627b409c89bb151224840eb85030f7222d40ac45038b0e140a2cdc41723d516261d083a510ea294206ec0dd09af135c0d440dd835203741bb894d1256009c00e8023002a23a42cd8589092a12822cdc027003a008c00a80c90941162647489bb129624ac163888f0f5a07540f684f506c61a52233c7a323150dde08a81a8858f1ddc4a440dd835226ec06e86b1027604540aa8a88822b1ac41d083a70aea13ea06ec1a90d6204ec35c858907460e942cd88b5136e04541bb87790f7e056432b83550f721ef440185030f0215d45f4873b0dca1be444d82c70f3a0374233848113fa0d644b842c782e20b1a08ac9b7027604543dc8158822b040c1b8878306fe03a44db86b10276162428389bb004e007401183a1074e200c08a850392fe180449081710b461e7208ac58d0aea079c281873b06321be42ce817f119e04540b993f28b3706a4358813b02ab076c1d083a70062462c27d807b024a150c0aa93470b35257607080df12e223344ac42c782d205cc4b0883727a60b1c9df895c937715cc3f349b7839e075c47641a98b7a008c2e580151386191c0d449af8646040a425c48308d2212a4d3c0970061168e07080df0b45264e018801d002a025a49ec3870225233e1c380e913760c6419089df13260834814480b87460e9c40548b580f600c2459c3a3074e26dc6ad89ce8f830e8c1d386b90d7621aa089c5bd0046172c07482630c8e270c089469581d224c233cc48308d224642478a5e89af04cc26b460186ee0df407489d48b47299c46689d48a47038406f893c89c30e841d184ab0811135e358918a883f03a44e74397882e4a72167c23504663c8a140c2c1018e30ca0d4c0d92465044e73d927b211100de01b8fb704fe440201bc26904e63f32005c00b006e270c01883a10b8a0e9c08982f905e613f453c832506520c7c3538103134e392453d836527fd044e17c806787420e9c29188b509ae13848e640378016270c01883a107460e9c27d803703522164464816325ce0bc4089827d0062270c1d083a725ce019c975411387420e9c8ce84d32309019e1d08231119e3dd48a540378062107c53c832925d5002e0f989c30062008c1cb83a10b8a0e8c1d283a7050219e400590a7216a430c85890cb022617943e084d90d2a0c0c4568e4920d6180444b8d7b0c4a41da005c281074e002c144827f006e0b3c2f4806710b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe9c0b9856d140e1ddc2cb888b0f8a036409e896102d207540bf843f27de235c49a84db09ca22e40cf8a0082ff0e9c1d2856d009225840ea813d02d21bdc08a87770b2e222c42687c5074e0e942b68961003a0e8400a944d28ca03347d7845b04f2065a06cc0670062173c2de86b501b105ce0188023074200541d280d50af210ea0aac3a5074e47dc2199204828f0e9c1d291f082270e841d2843a82130e841d38108820705542b2898681d315642a68a8880cf0454033877900620e9c1d2804913fe15b4539897302e215541b18281122d019e018806714f601244ff811501d2040c4e6836d122e107c95b8a7680cf00c44b98067006201244ff8707074e0e942b68a730aa6008c00a857f028d019e018804913fe04543b88641074e0e942b68a730aa61ba42c3819d074629dc14c82c71112222c43b88a9072e2f4c52d835506ce233408189cd06fa226432488d5090101260188067009225ca06ed1b525fe47042228ffc81b31604464404981ba036408a8067009215943b887c1127a040c4b3926081bb019c4b640d980ce01244c340678b9e16f401880490d6a045401383a1002a0e9c0aa80670afe03641b080dd149a29142a781ad1335037606c83610dd6012401880670afe05542e785bd0d6a04540118015022629cc06e8147828e034c1d2900b0e4a23f20a3c0c9122d037606c8361022a1dc4375816f006229dc0ea8841157e18e406180dc82271dc41d083a5074e1a4c8ff921323b21c5c21f84db0332232a06cc0490062019c2bf81550b9e16f401886b5119229ea033c04901b21bac52b80490226051c03383a5074e03643728541036205cc018804914f6055408a826712a622e454283a107461c949898a6d25ca28fa0aac1550ad6159c53d415594ae15a452240d982aa019e0118015074a0e9c3a8853901b2019a0aac1552832173c2de803100921ad408a8023002a034c0bf8195122e249c349893e832b03244e18fcd217e0dd44b2417f8a8605bc0188049022a295c522890f0ee20d8434981d1018e084a0aac147036216a4011801501a614cc0334147809200c401183a1002a0e942c0815528321b943a881b102e6051ca8380d910e905ce1aa8359072a040a0a3c1150062294452b8a4503aa310206ec0310092160408a83a1074a16243b0887503aa295c1b08c4080cf0cd400e8015074e270c1ba835d289a3c1a024c0670fce150c09e81690dfe0de408a804912fe25b4476877703be4d4c24a889512ba03742c283a3074e424c298886a81bb012403388ed0dfe25fc0ef81150eee1f9c2a19353112a2094495877702fd01260118067002a04f40de81690dfe0de408a8027003a03740248a51121e1ddc0ea8ef10a462254412814702e612840bfc32329da040a0b9c58507460e9c8498936828f0e8c1d28483091e11ec521404980ce1f9c2a1813d037a1bfc19a81150062051c0248777118605ca024c067027a06c402481030f0620fa0b9c9210192162a0a3c115028e1de44d741478646040c024c35900ce1f9c2a1813d02d21bfc14080491241037603387e70a8604f40de81690dfe0de408a803114ee291448b82c30eee13c491183590b4e040c191894480cf019c0d480dd028e05cc01884ab148a0e8c1d38a2d132622e420d8a4882e7051c03387251485051e0118335004e06fc0bf81a90aaa037424181730b0e019c2c68379003a1c940ca837f2a02079c07b81cb026e051c799885310fe23e43e6835d28cd051e48989cb03a2032415a8146832b008c00a80d309561c942aa803107420e9c081835906ee06541e58913145e297c06483ab09623fca1e5c5551e6621fc3e68d6886ef15540b98a5b271e245a0dfc1a9006206fc2a68972837f037424181a900ce0a640df80e912b2214c3928970853300c44b941bf822a1de406e81a900ce00c40df88b912ee231c43f882529da23b20dfc335004e008c2e58015026a06fc4e1885906ae1ccc13280d51e0d06fe0a5841712e2129428f414b87420e941d391bd23e6136c82840dd8352019c3c08031004600541d183a502961e342d58103036a0794069847b037e03744b9897111da153420b848923d903763c680310aaa037448b8a5b0192122480a40dd82060d642aa81150b9e16f42e585c5032a099c4a380dd1285099e3bc8e98837f04543bc8031004e00740118015148a25b4250855106b23a620a5c067035205cc3788781022a150c1bb814b12da1c945218267138e192c0758299020606fc1ae8253067e204c3fa84bb0cd50a660b986f10b0e0de4013801d004600541d183a70ef2074c1ac82991492356c45c89e725961282133c96d01d21de41ac8281121d052e08a826701d21de446683770a8606a401885cf00460e8400a83a501a6472439a94bd029625c4476848901c24f7a0a5c11501d2074c1ac814b10462bb2133c54300ce06a413389590e4a272c799887f0f9a0f6c6b4810284cf150c03381a906f204541d083a507961f0439289710c9621e43bc826702050f2e1bb854300ce06a408a83db0206074c1ac8725032a0a6452f8f33079621fa14cc77902e61bc42c383790d72231c43f8819104a205c44e923b05320cfa0cac10306b2074c08a877902e622e41c588230f9620640ca8f330252250a1edc3a1074a099ea32826686ef150c03381a9006229144b9872514b6) (ReplayFast.packedGroup 6 0x7740aa80df05660df40fd802103ee07e400980c906960844546816913de03444c2858706c6031c7d08fd7060a31541c442b78f1249da14bc15503ea07dc0fc908120e20a5c83442999046215c9e8428b8912295213ec55514a908ce15b81d3276108460fd81f703f20d341a5875b278507fe190819503fe055400d801304220c8c04a831904fa0a2c106823313650a2e4f7835f13b909f60fa81f703f23bec1388f0c842305540fd81f5004207dc0fc8013069a0d2c068875b0376116418b8211136608344f7421182aa08cc1b4820d12b507fe108892503fe0da447541ff83fe23c2108d2b70422055413e83251362107c4d0427d80fe07fc13e832312a107fe3c581551d5207fa13ec369064624a2133c323126509660d688f084af257c063890080932d14239804882e7006c009817284670da44aa4213921201fc49c4211952606541b4897c83ff006c0fa81f700264ccc84090d7012a08d479241ad83ea07dc23741a98ac6209a042c35706c6257a024c1f503f20122041c083010a239a0cfc0c703330da428b415582aa05f60fb81f9250d05560be8155137a067c0d488f703ba06647ad89d28333271447b80cb03522d140cf8199035a06fc39a8fcb0042173400984ab095253e42168d9c837f2d140ce41ad91ee2d140cf89c502aa26f40fa81f913b611cc9ee827501c212a44e441a982aa06a44de419f968a067a0d4c2c111ed067e4e2819d033e274c24a88f6833f066423987350efe4e6a0cec1f508e106660be8195968a062e0fa81f9031606547c5826d20e10656134827f1f59062e0fa81f9286d05f60aa89bd06ae0d944dc814b13b505ce04a9313013105560be832504620c8c4978195003607d4009817302aa062c47b415582e606540fb81f902aa434c11990f882ab07fc10088dd02aa26e40ca8319136a05cc12c825704d206640ce82cb059208420cec1fb225d06660ca81f721ad05ce191892f032a0dc44ed817312ad06560aa89b906ba255a0c5c09500fe3c020bfc33d061105ce0b9856b138905ce0b9817d864226220b9c173063226d20b9c1551372275c3b881cf02fa05cc9f0417d8dd605bc3dc87bb101a1f1445493b7032e09ec38c417380fe23da0aac1fb03f20dac1a581b1109e0d32064c17d0191052e0fd81f906de4c2a0a3c71d0e7e1c6a09ec6610cc653c208ac5e90bba4232089c2371b350416361860c81b3062c98d40d383aa074c0e88b0a819307ec0fc870306a5009e0e981d11209008e0ea8561092a03245ef401d8a8214ec37b8580802b17941d9400b80160ca4013400b8016007406c85c5045a270c878400b933e036445a898f11ea009c36a8023074200541d183a501a626ac4e1800b08121afc06a880913461ebc241843b01960dd47ca810504fa3f8a084c7850dc5040e410838881d31dec80040d9863e009a069c8c5004d0316063806784a63ea2024cf09100900c63ae873a804f019c013801d0046005406988b909420e8c1d380d31ab6019c0188a450092279c48789b712da161c1bd81390a4604a406240d381a6019c01880d91489034e033896d00ce243c0118015074e034c063901c8093019c02483a5074e27e42b68a4c81b3036491840dd8d76530a06cc06700920e941d3856d13f1019e02481150062173c01385bd074200541d183a5074e019c06c848308d2037435a80e9020614842b68a0b13fa1a4c24291b70bf610cc0aa931309b604d482a410380ce03642e785bd0062037435a81030afe008c1d08015074a4b1c0a3843301a63fda074c03100ce037408185cf0b7a1ad406c848308d2012408a83a1074a0e9c084856d0aee224c0a386930866476206ec0d9090611a40248031074a0e9c06e80e9021215b42bc4109940e121c4fe40e981ba036403380310b9e0e841d283a701d2042422594652246401ca5e84d9201d04261d283a1237603a606c84830dfe037423480670062173c01383a1002a0e8c1d283a7086610e4a3291231fda3fcca5e845f1ffa298c26e84b11efa25d452f40dd81ba036401183a1002a0e9496380d3201610cc7fb40dd80ce150c2ac854d027a1f9c54440d980ce00c408480e90212036403380310b9e16f406e86b50b02051a06ec04900ce0364089814707420e9406e94651fde03340a5918106de25820a5c3a1074a0a0c8a340dd874a0e9c06e9465200e115c8fa873522b60a0c8c740dd87420e9426c9465201e037439a9163050646620a3c3a1074a0e9c8de91f309b247fa089c0d900ce0e94089814b05fe0bf485b919304fa457a089c0d907420e943978733022646fc8c083a1074a0a148a341138e5e03641d283a7022647d41d283a701b2115ca3290068227019c39780d9074a136c089905308ae51947bf41138e661cbc06c83a505fe044c8cb90b905125194806411381b20e9422b94651f220a2c7ee410981b20e948f583a1074a051c8dd84ab00ce0eac02485fb003a00542588a331172269a06cc023002a036408486ff01a616f42e5864702e5042602480d900ce00c42e783a10746044ca32817302fe52f420b897b019a042425595050bf505fe392897100ce00c42e783a1074605cca5e80cd021212aca828a2e82e70e841d283ee8227008c00a80d3022504f603380310a86159c1e440d980ce00c406c80e98a8603a43f3810281b3019c0248115074a)) (q (ReplayFast.packedGroup 6 0x25c010801302e6052c068802512de28544fd81d1018e094c3f580210b9a07e42168a41086e3eca012c021002604a404b8025003612244fb84b702aa04a415a8097091e120c0ee808506aa055407582530e7e39143f9880f274e4e140b78979055e25f20b9c129012e05cc4b7848912d505ce094809702e60a2c5354173826a04a404b8085004a006c010801302e6122425b837302aa0aec064819f149505ce0948155142a0aec0428373019225bc5358a15033e298209ac08506e211ca094c08502aa244409a8925025223ac1b5890128aa094c40987f51c8a0c841ca412991d6009c482817311d604d449287751222025c042835500421734216890d090e121448f89092626239c09489150ade246c1cb887f104a0e2a094cb45121a150c47589250b7e004c2688129269e15fc89180c90c720cf448041739222025c241890d090e543448f41359222025c2418135122a218448f8487121904d648880970906021401285bf0042173400984d1085a24349a78487090a247c48484b3262623ac5a281351236239c09485672246105c39a905081d702141aa81550422094c720923a81c304e409d821c812f05540b980df01d6025c0428355037e03840d689630ef64ea44b541ad83be02141aa8155035a0ad406384f50f5a223c4108ed10fde289c4f886f90a190386042835514ca281451080c9150e038452741bf82e603ac04b808502aa06fc502897d018e03241b681d109ea2a1c54987a902e207fc3e294ee837f008400980d102aa05cc075808506aa07d40fc81df037e257c15a80c906da25e44c286fb1f7906fe0ef808502aa06b406384f50f5a223c76881bf06e228220dfc08501920db454641ad83be02141aa8155018e0a9427a417381d6025c04288eb123e2404064891b0a960dac042835504224da448240eb81d60e541908210820f0ad40aa40eb8042004c068809702aa06b40758173020e25f41298ac128a9041e0aa825302aa391408387f6835b025c042835502aa23ac488891f03aa05bc1298e450fee1fcc448880f274e1cfc2cf40eb812e05540758a6512fa094c0e880c71c8a4e7c27a40eb82aa037c010801301a202141aa80eb035a25bc50a877b0a8d06b6042835502aa094c3438e45018e1fc49b6896281d702140aa837102e603ac4c2417382aa07e4062896e820f1dcc44894d881d7031c436409788e607e40fa80970042004c0688275012e008400980d10f1202140aa81fb004a006c2e681f90c721c8c39a842d0b561e3425981cd03620d4c0838a41121a25ac25b89f701d6031c3f5410782aa041c4758911120240644824107810a0d540aa81f901963ed412989fb13e203845014097820e06fc2558789010a006c0fa81f700261cd412792f1012d041e1ca815504b2037c0b98085035a25544d281d1018e041c3d387f11c8a094c1b7899084b305cc12c4559864e025a239c021002603440cec4730339153e03b8e728a8f031c160905c8a77465422091a884c71e0c35883710e7502fe05f863704c5038607082c103ba032c9d48417020e1d049ec87a68a6703cc014452386c64da228fc1df1881145e1a981cb05464d2a281c2c1158d13863ba864106ca4eaa26ec04d01a904ae0008009025508763f4821c89af186c2d786188977180ca5a400b8016211a215c00b085512e600588548963002ca0d449b8016126a1e9c00b07a505de0058176816b002c05a44a5801652a2250c00b29d5123600586ae88e3002c88c446980163a2a233c00b0cb91166005932c884b002c982441f8016496a20dc00b23ad08260058208828b002c0a2413f801604fa0a4c00b029100a6005802887df002c2ea417f903e206c403880d02fd0f6e1ed826927650f6e83a826d1f250f6684b92fd0b650f2e0fb81f9220608dc86843ab810a0d540aa825313ba0f2c064836b12b627ac1d589e0879702144ee836f13dd0f2646d88e10332238a1d5c1d30aae066413d8da0862f075418b43098b760c220b4c1dd02d10e5e2a98396874f1234589410b8c0e042a1d2c5e9084907660f081d8874716341ec43a18d82532a1cacea902a90e3e0018e0286ef000c6c6437580160a540aa932480c3161c030434b86f64b2a19ec3611a550c5e3b988408613170c34042ff8a8e48da163c777261d0b0e2b38b8a83cf090c91a419583f607dc09c813b131a17cc4d4418b9f5209c47c4416985760e3a042c19503f607e40b4930b058e062c042896283170b1c47581fb03f205a4985895f031605540fb837f03ce0c64191832105fe256c49482c312a90bfe0b4818b0f0216340aa8295003600840fc80130132025497a8c4502be15c407b921f03950b1e163819485fb07942d542c786ba07ec0fc816926160b1c04289f0858f4adc0c542c3841a01fc16183371e210b0e0aa81f703f2083403f8f0c852f27c40b7896283170a5c0c581f50042004c0ca827104ee03447c44297831609ac13482968317062c0fd81f902d24c2c0aa8021002603444808257056a3ea20c5c1550042004c06882c30316258c4be88eb064a260420f896a83170d740c542c383f607e40b4930b02aa0acc04290f88423055415982b5120907fe108856303fd08464bc854912f907fe2ab8a8682d32d140c5816903fe0d941b4896282d324940aa81ff144e0acc0fc816927ae28220b4c1ff144e) (ReplayFast.packedGroup 6 0x3e402e85dd07f61e7c901843f10f506b60d6803d0066350a0d6cdab005e35520cfc03d0f31052e33986751ba639d46e1413ba4e200f46b340e3847608dc6e0403b80764a12068c5910b1e043408884c91d5d032606885430ebe16340e0858f01c633c40d684af1cea03240df8355029620dc131819f18da2ed464681d30b1a163c67886f106f2074467b858d0b1e33c42c98cdb0b2233b42c1832b06522da460b813b057a07341c441d183a616342c78cf10de20de42c98cdb0b2233b42c186b90ef22bb4411881b10322264294846108ca151c59341cd903e208c4398819035e14242318528837f03242a1814b0ebe1d5c57241ad8a861d7c3ab814b035a1cec35880c8835b0bc40a5854301921ac427f419f82e22ed2071c58f01a2052c06480e30a861d7c3ab82630d621cec1aa819d2486123c59280e30ebe052c3ab854301921ac439d83550b1e0344131819d2486123c2a58ab4833b2bac5cb41958ed21d5c2c68593095a19b20c8c041292202620bfc617045905ce60d85491829054e00b8098829703442c6858f025233e46788557176904a60838bb90a922eca083c54b0ac633d2064c0d10b1e0324081c1030aba338a081cbb30a8a2eba071c0d10b1a163c2c98cd919b6152c5d6405f80ba017c6c440d181c6164c2c780d108523a3a073c04d013e039a080ce83080239a2073ce271c1609a46ec40d181a218ac74780e38886037e06b8d9681a31d5c2dc85cd0b920f4a064c58d0b1e03245e28bb50a9a2f3a064c58d0b1e184c1618ce4818b157c4684083a4d204e410594270f7d01fe0078017017602540b2941e80cf010496640498abe209a013c6a90d360fba012d1f91d3d00862f284df08a61c3c76188ae803713bc3f0401385ba0b7c6d2400380ce0214024800300260dac13340038006055401382b903ea07e41e5906e8027009400980c30339004e009815504aa019c00180270572009403f80c501060082009c00302aa009c15c823103f6006c0fa81f70026435483f820d059e1a741d540218006055401382b9010a008400980d105e23de2062c00302aa009c15c80850042004c06882f31fa9020e087800302aa009c15c81f5004207ac0fb80130cea0b4440080d11f123e7c100820f0fb101fe46f88e501920f22024c003004e0094118801b0026054403f80950091019e0018155004e0ae4118801b03ee07e4009808300ce094c8688f15041a025418e832313c1020e0aa82b903ea07e404182352689020e0aa81f703f2094c8684067804a021419a838706e5009e0138025124a000c1188395010a0d540aa81f5004207e40098253120203241b5891b11d6034448286e90aae1bec1194027800608c41ca801b03ea07dc0fc8013018900960018231072a0094001823102aa006c0fa81f703f2004c0a5895f04a64344837820d046a020c4ad4025800608c4042835506e2052c1ca8027004a05bc14b890100ce1eb40814025800608c40aa801b03ea07dc0fc801302960e54012890104a60316868906f025208d4041c31d012a3c52012c08506e2052c01287af0042004c068800304620e540aa81f9018a019e0aa80df0042004c068800304620e540fa81f704ae50bc08082351f3d00960018231072a02141aa81551046009406f819f071227c2012c823102a000c1188395010a0d540aa890500ce2402001c08506aa05540b98003124a0dc40a58905120223ac0e9816f0422009440a882300cf4d749d340258f96055401280e301ce06ac001808502e624941b8821111d6052c480816f04a624140e980210026034446c808306aa07d40f581f905e60c6c1c488fb103a05fc3f682c90596019c7c3819703223efc148803b0f2e1eca033c00311d603344864025800602140b9892506e20844475814b120205bc0aa8253120a074c041835506fa067c193831b0712239c47d881b02721fc40d7874d0539000e0aa80df0106009404283550042004c0ca8371029603440d681cd0006257c033877f12d6032c9d489c10fd5019e3bc83291301000e0418085032a0dc40a58021002603440e681ad020e05540638067037e208c3d780031e3e05c42418a0313ee12541578a048007031c0aa80df010a0d541be87cb0f5e06440808f1f000606bc0a983271265019e063802100260344083815503f2019a0e6c1ad020e055406f837d03f607dc0fc829712c627c40638253033e35d47d58f9d035e0c1418d89e0835b07740e88962832b05cc0ca81d1130906560b98107010a065450480c906d62a344c28171018e289c0428355037e208c3e581ac837f02141aa8388835b09f40cb419582e6041c0418025032a05bc4c2419582aa094c06f81f9033e06542c2838f09522a4a0cac15506fa06bc0ca831b13dd067e0aa8253010a0d543fb8815053a1d1c9d3419582720c9c4a841738e0e11ca09ac0c72855020e00d8013032a04d404a8173010601220b9c135032a26cc0b984a7004904d64aa819513660e5447880c7064604d20cac39511e2055401081f90026052c4c880d1018a25520b9c92d12aa23c40eb8195072a055406f837d010a008400980c701a20ddc09a836b214a264209ac707010a265c1b98199019226b2094c15511e2083447d40838252020c109412991e22674040892c81d7194c253866c812f12542af9368804b04d40aa812901be))) (q (q (ReplayFast.packedGroup 6 0x198c003910c860f0b0415f885c860b3f9c76d8fd91ef63fac7eb84e50efa19d445f8151257a20a436a87fb06660c0c84b418d84d60a0c159817102222d9c7bb8fbf1f5e3eac7dc818d037d06e630481b8856b0a1c07c8f3c8493031c5cb41d383a60922157c0850efe12343334217a86218b413080170176191c10b86432862098400b80bb02224f4c304822e83d7092414282832045074e0e982c1056a311c1b48b8683a70abc0e9417582ea07aa176c24704250bae15a8c2a85b306541f7425984b20b0415a8c3885a3443c1368fe2859f0a1c8f342499fc60a1c8d241c784264c541818249008a472c95c8005038e0bd417091a5050e3f9c7f58fdb1fb23dec7eb84e507b10b2e12382c98632089a12ec329032507ae12e8085040e07aa162cb11058231d215cc0190949021e15c808717290ae61b283631755013602686550e290ace06782bd057e074a157c3651109074e5588369161d060e32a847682030fd49dd40cfa1320d8c1b28b8480b704ac0808300800f177401680f9048a112c1d89203106620ac003805b00b21e943fc879510b6033c16284d70946074c576922f1046060c0d742a5862a191a145c28b057a0afc57f429d8bd6086c323421381ae084a14bc4311591086e322877f027a1c7c10d42918bda191a145c50317e909f6393812a84eb092c9c04267847e1042043c3691905017602e85fd048a00cc2ee808684c70acc581425996020acc56f4257864208d212ac8a50fc6278a129cac7056a2f72043c7e50c2a0ad4043423f8636527211dc05d0bfa355a11ad30905820acc56e4233a12a0d4210ec0c9045d035605780d4843703241f74217810a1d741df842505b2398a109d0bf10bd08463258f82841f4e5406183db210e09cc87f420d893614fa100d379099d07fe071802883f705e40f7c1750051077628a93f683af426ca24914283ab081c32341d1a5624a4494741ad825e04c41ba40a58bda10aa031c1fd035a08fc1208f708073179401c86750736043c27292710efa06fc414882f039e4af40c087fb114e425c168869702721bac3b88719042e22a405280630fa1072e2fa8053093d07261a38064838f01142f841c18bca4d020dfc4e510fa4aec00a41ada12245f41218f308013002428b40678012019a0cfc009097501fe004807e827b002409e419580120f0a0b8c0090e550566004853682970024a7d40af801202ba0a0c00929f904ae00494f082530024916411d80120502088c00907750406004868881c7002408e40df80124f3a068c009083d032600492e0814f00247a2408980121db2032c0090395018600494fd2435017e004854f07c5013e5e881288013013c27b82eb019208c402f8101218204ac75d80c901c634c4030848301a200f475d8111109220ac42d882f114e20a441a87910bba371c06f8d89014e022422f8de1079a052c003800900ca018c34b841d033e1a3c24c412b80c2120c068803d1d760444424882b0f2a20cc3db8829106a1e446e380c901be385c11b8d890112117c1e6800700120194031812b083a067c0e7817100be01ec2c18d330f9d0406064823103ae373c75d80610906034401e8111109220ac3ca8dc701be385c70f40c98202037c068803d02220ebc93884db01923ad47638de51d450446068806108960442080c82b0f2a037c0688ebb1b8e177430a40e7849a472a06fc0d100c2017c2c8859307d20fac6ef8e8280c301841f48ddc80c3034402f8ddd1d3a10147418ebb00c23a8c02784db01ce029c06f830681cf039c763404f9b6e013c9408d9681cf034426c85dd0b6620bc453810080c3377402f8e9d1d7610147418d3701a201ec0648eb50b1a16442c784af1bca1b6473a8ec71b6e38f401e84e50b66039c33a8829106620bc5ec87fb0f6e229c030909710fa047c09c81cf1a32142c0ac410181a2139409283a901923ad42c6858f095e49542808da281cf03440648eb51bca39d4763877d1c79037e06882370cc903467348ded00be011c20381c680bf065408081ad1cd23a740688d5f00be37640738d9701be3a3c7428dff2251037e07d80df01923ad42c982ed163e3b1c22f85e723223622073c195020206b4734805f01cd037e06f858f0b26114421c8ec11bde3a3a0d6ce9d01a2357c02f8dd9075217a420583c71b1208d48c88d4901f604460888d96820306540688d5f00be37640808ebb0bd2371ca57410182023aec121845d0bbe52b2088c58f0b2610cc6e540d19abe16442c983e907be3aea02fc2f703aa08c46fb82471bd204447138ebb0bba00f41d48dc703921da415682f5035a357c02f81d109ca03446de81bf25c6364474485c91c7e3a6c0ee8e12835b07541238de90222389c75d85dd1b8e13440e88d5e822306b471380530bea075412381f501923ad43b4875703821d940888e0b0cda199c0e384010c5a183c306867103d713cc1f741119abe07541238de900a63aec6e38df70462032475a858f0b2600bc02f82eb1bde4cbc2738e8f1d4604440ee41ad83aa3aec6e382471bd237dc11882f50ed21d7c0e0858f0b2606b46aa8e1d00be0bbc1708e37069e043c1758def1cc207743388dfc83bb0e740f780ad043507560ea81d7a5ee0bbc6cb8e4f0506389a0eac2ef05ee032475a875f0eae16342c78e0e83a308ec1fd8d85117d073600f8264837f) (ReplayFast.packedGroup 6 0x1840528007067a18b419383210442087c32a838503d2042c0f5c663052214f41b781ea821701842f6862d01c70ca43594061800e0cf406b815705e60bc412782a3044219541c280550216038c3c483a30cda1414280856f0b420184289806481c70bcc193832105e20a540aa838503d21414280873501c63b3c12d802884272aa45a1808315ed042e00380d7067a0c9c1948321049e0a8c110821f0caa042c16387890cda12a4a7b93c904260dcc39a8f5308760b12109c00706de084c1bbc37705822d5c5ca8c7918ae3204a718c8286ef2a845598b1b162a2bcca718b1c858f001c1aa821306ee0b045ab8b9518f231fc1638c8086ef2a845598b1b162a0b1c58c410b8caa042c1a3c789095619b2085c1570caa0e140f48065081e104c25386630216022219ec723068a3b3a192c04f245d080e28e930715de177c10187dd0f2a53148f4828720990c166898c9b19ce2b9c2708d1685b70b6c1a9870107dd0b26a11808885670e140cf92a4855f126ca6d428789ca138c8e74285833e0f8a141c2ef000d09ae36786cb07dd095e36f86e10111094e756827f20423ffc1f890128473541413f90c7214e0fb4858421787d24d549e490cc8427017413f8f05218e0fec853417587d202243628174840f19c415442058c5a0fba0f5c3850546055c5b38065003e053a0eed0a7218e1bd483541c7a0f609b47cc41a9806e3e541369076831b19947fa4157868602ec5b341278e461cb40444007831a07ac003818d0426055c95183bf02f6513a039d2b91ea5001e0c6821302ae4ae400380850352049ca0b81dd267649643c5828b1ea601cc2db92a30409049e0d4818d0426055c95c8007024e4cec3c581c7055e0a1c14541c7842619540e341a9831a001c0d485c683bb011406d83bf0962006404c41a9800e084c093818d26761e2c32a821302ae4ae40d481dd038f012c38a41a982ae001c145418d8426055c8e5800f21824bdc95c818d035250c41c3826b05060df20d4c21302ae472c007800d0352071c9e582e1063206d4116935716ce1b1c30b41a9831a084c0ab90c125722a74109815705c219540d482a924b219c40de8837056506a61098157239600340dc82b30caa0e1410981572396003c86092f70bde001c3bf811101122d9c54c8304831b084c0ab91cb001e430497b92b9000e081ca188f8d031a094c0d4834704720b22103c21302ae17bc32a83852396003c00680070516071c3c593cb037206d40ca808926ae099437c8646840b0a1c15741dd850a0a0c7fd8eeb07f640b203bc07703b903de05b80f682af084c12680d702ae001c1098205064208d419e8007064a08d2102c0d702ae095c1028207000e084c164837707f607c41bc420584ae035c0ab8213040a001c1358283042e081ea1880bb040d085e76b8fbb07f653e47d7420782ae084c10380850c5a09842798425042d095e0ab800704ad0cf619e82ae864b084c14282831dd60c94816438785920ddc1fd837886fb3b5c7d783fb1f750de67ec826d22150dde7f3826d2225085e10382170ce218b432382e1106d0bb672d812c859f3c7489383fb2235097632386f307dd055e003825d059e0bb4a0b866902ae199a19ec1f1050f0cf41438fe707f63f6219ed1ab07f64622192c3fb03e23fea167c2ed010a084c103825d055a0aa40de8671040a12c416a862d059d0c1613582831f622e3a165c0cd01962aca0cec0c7172905d66be8f5280bb40843738ff4800f0b2c06b821302ea4ae4a278007033a011406d83bf02f5001e16580d7042605d495c800707d2472c860800f00b9071e170832503260ab41548659037a071c33842cb8426001c0ba928724b219540de80b70596011486084a501b64cec2dc8751288e53ca165c00702ea084c06b928724b202dc0de92b9010a06742f78b670c5a13cc1f782e105950176a18805c856b1cec3ad860d0411074e0ca81710c8d01760d483470592074c136911300ba442a0cec00707d20674157830503a60a1c8d5805d231105d61908174855f3cf41438eda83a73f9c02e8fd8835309ac1418f9d1f763b5c02e8fae833b0a141418eeb205a3e9c02e8ffa82eb05d4109820504620ca417b824d0326535415780d703a619a425380d7222a19bc33387510906001c1f48085052a12c419e8ad90f260c140ce91a5050e0dda0cec0d703520b0415a8c8d033a3f920d4cb01156a2c9c0d48b2a86ef18fc29d87e51db50cf61428283205a40bc7d386571dd50c167d0828721cd0b46985811703a905d61098007040e0b84194819302ea0c1419e80d705a10d1e869826d1f410cf6135828301ae3eda182c62d286219c405d82cf906e191a0bac205010a4a1c92c84b10ce206f40ba82cb906e185a164cf1704da3b6a0e3c751069d001e06b821305da001ca27818d222a05ec165801727c906368e5800d0591001e1768213000e19549e5817b036a17bc8e59251001e18b41708b670d8e191a003c2ed04264ae406b8007222a4cec334877f094e0acc33781c7031a3f9c7f48edb048a0b3c14b418d84264ae4143830723123cf48d59197048a10fc564400784260bd41768655052a4ae406b820b00ae0fa42f791cb21820034007802b05ee0b840dc818d060a09b4003864702e204445b391172212442c81b88a12221001e316819522163c5c6f991131bea)) (q (ReplayFast.packedGroup 6 0xc7400441558caa0a540aa83850103190c3bf86450e4601d61358088801318e40119357038606d40de80d1250e089432a834726aa01841c2807d0cda1d4403a82d3001101f60b58081000e0d54241814700fa0b4c37783530dca4dfa040c74b057a0afc585407d800e0d5403e808081a3001c030802326ae4a1c038822d0b6e0bbc30485c3070a035c67980d100c2008c943935700e205fa0b6c38505524944038826881a31c8c06840dd802e0372011c00705de008a0b5c223057a0afc587402380464c7a0a3c3ff052d042e013921680bf0a540aa838501120ab413586090459008e003862d00c2008c1b7872d0e462d9c00b829502aa0e1432a8645040653ca011c061000e185c011836b16ce0c64a7f40238046054431686470bde175c32a80070426185c0ab863904a201841c2835506e6035c1a2810b0906198c04486b700be051c15e82bf161e2ac45808b0b019a158c3b985e304160c746d38af0828f088c0a3874a80bf01841c284ab03ca12a402f828a828f001c1aa814705820b9a0a3c773000e0d545fb8ac516f215ac27883071da205ac47f888b0fda2134454829308b6051c27294788217035c011862d0c8e17bc2eb865504260184336876f0f0a1e2418e810b057a0afc5588b01019a178c8f781ec82170544111874b02160b049f68aaa8217035c003835517ee2b145bc8c03092a13c4183816b1f2623fc19e94788103088c00383550e96020416081d91592510c561408197ee2b145f5855f03be4bea03ac65500c2001c1aa866d282a1e2403a807d857a0afc0854075800e0d54111874b0e6e01d41609249153501d65fb8ac517d60b1c5fc40238c5a191c2f78655000e055c31c8061070a0dcc06b825b068a0ac4241866301121adc01180dd013a0d1c253866f037201d415e82bf0bc62ac40668b0080eb1bbc003835504461d2c7de82db0349008e0038373068a19541c282b10cc6022431686470bde084c30b815700c2008c23782a300ea0c4c032833306f205d414540238562120c003837301ae18b432385ef0bae084c30b81570c720944030838506aa088c011874b095612a4145866f00fa0b04441877515562b24066819b159e4de42d0805f80be08e203ec28b01ae2b145a7830701023b92011c0d7000e0d543b982db17ee2b144cc899516f22d3c27883071da2069c0b5816d11fe222c01192290fda01f43c7927f05250b9e0248ac8834b088c3a58773000e0dcc1aa8bf7158a2de45ff84f11da215b49cb81a5111a12bc9868bfc8563001c06b862d0c8e17bc32a821302ae018433687850f120ac400281ec856301841c282b108de0a8c0c642b184461d2c16d8ac5169e300c158830716e90b6e003835505822aac2358ac88563035c003835517ee2b145bc8b4f092a0c1c1588f930cca3fc215ccb85180a30a42358c1a84d303241164223980a0b0456a420381120324135822c83db102411c828a831b07a4199831100c90186190806081ff3e3c136907280c30184943824701fe018473d40ff80c24a1c111935700e203b40e181bd0caa0a540aa8385000e0b7c07f877f08b2035c0a082f1024611c40d441839f6209a40e3933d1da9042e5878b0b15f21bac08540ff800e060c1b940fd81fa03fc76a82691dad060e0309357037a060c99d875106a60b7c00340838eb641b4041418380c24a1c111935700e203b40de829502aa001c0c1806101ae06a20c1c5ef05ce0b6c23840e385be0d4a041c6290dfa0fba030c29502aa020c3bf933b0c8a18b432a8385000e1c8c044826b00c2038c0c694f281c7001c1b7808281bb003415c409f8a7a1b341f7408386420184126808300c2060c9194083864e0ca404f8061063603740c694170caa11dc26886170426227c11c8231000e0d540718082831b088c72440dd864e0ca404f80610426185c18d83770caa11dc1259417113e08e204fc0dd00c2024404f923281c7038c0c68f9483bb2c3c5848b0b0dd2042a071c27f0196077206ec00700c202441be81570caa0d1c14a815504960b7c17992590962070c09180dd0982084c62740dd800e055c1be82df00c2092c92c81c3052a055404886550962048c338834501da0bcc194809f063618b41a380dd0c8e1a8c56c85bb098d037614a815501221954258834701260fa411884c50af603742418405080e080c17f40dd8caa0d1c3779417000e0d54336876f01ba038c18282c11732325c64c80c703d90376003835501ba0b041928aa9157653a459340dd8af603741c7804f071242f21c7cb5b19522e6c62e94e3194d0e2e1eb860c871312541c3c48f19090df6178800685ff001c1aa837d05822e646438c9705fe32621becab7166a2cdc17f8b2086f30d1c0f4433d83be147c3a28d6a858f077ca3642c596522a8c580926915e9018600382ef00c108862078413094e4c9a0f5c1eb043f2c2c5788b0d24e62a7a109c5ed0dad020e5508aff1636020c57940dd96162c145788b0d153e0374587410b8216076c54f41eba486084a085cb0316162c043488b0e81c72a945828b3716424aa45964061a63e001c179832706420bc412782a30446195414a8155070a0184052810b26fa038c0f487890cda05042d084fe81c7088c14a8155054602942f68007067a18b41938221043e19541c281eb01c5042e32a8347049e088c14a81550546) (ReplayFast.packedGroup 6 0x19a48608325013a4c0c30283470cda1dfc723861704ea063419ed357037a019c0ba42a396020e1c646418d86660e0c0018b67054612e40c6834325310cc6a0b81e8865f1cdc60b403b8bfa00ea056d157220245948ae80ad21b90cb67e691650872457209fc333064a000c02292f3027e4f12174c27705d22f12192c00f257d02de02092c280ff02dc03f42bb90762fec56682bb17c5054e0078152862f31347b3423981a247b480a843f2389034611c80d0860f005c115420d8a82139c106430585d22f542b28bc485ff2e2486f42fb8ac632da175c14327c61d9c0a5418f831e307c1b3835917e5063e5c2818f16f10ba62b3856b1a290b9e16b834c85b70d241804235846a18c428242778b2a50fc13b42c78b0214b4280410b8f0a042a13bc2a10ab615745dc410b8216199a068c277258e0342160ce470169027e04f808884cf092c13342bf86c20c5a15ec3a1028d0ac625086a4852f19549c34295848a090478240b3816645c2149c5ed0c8e0f0437b800f08e90a2e00691ca8217193c328810a850f09ac3064283841608a4064c0570191009601285f283b7176c0ed427f98d20d745cc4277a38a4b1c7fb42719f2e09dc83c426d851209c47dc41fb8abe07ea013c6df004d098e2f586b484c344447f28273213d05ae0b58277051241da12cc01f0969094e81990d917b2438a005ce470f0a002a11dc2130251009e0ca80268473113c21a84471fdd08d628285010a5e15f2005c67b20da002a112cc871eba3392111c10319e233942a88bb4820719dc081421f8aba1eaa095c12b0d69085e00b943083f715ac5c1414b8296540c1f741ed8d9a0e2a0f5c3a5075907760ee916483d350c409441dda2ba10d48b84145800e3f14841827321f5036e006801724f2036a09fc145027e0cca0edc23d047507660fd83728337117c24e8845265502b631280ac81270dcc16f8092815b02b422f8d4d0a49064e0c9819b171a0d7c5ce4039914200e20e8c2291c32089a0e3cb51182e30640e88bf683571884003910525a106a699d93e4834b4224795917303ce455a0cdc35706ca2e4a0c9c36306d20d74635418b800e3f4413b91028307001c89e417f800e37ac1388dbe82eb001c783816b051209dc837416b800e062a0add17307ee452a03ac6430c8a082403a41558e4618a432340778c8a01da0a7c6a12295051e3bf8645016904ee0038deb287235da09bc20b00ae08bc308821c8253001c859412599ca2344643411f96ce03b61b786d681c7509492c40e189ca04ea03ec50f0111019e07183728047310c2be40098256050428040078046001c03380090d59001e06b800680ef128437140738efe01f404440078046001c1269232800f106403380230012001c07081a9017e01cca18815723c202dc19682350662064c03b82531086377c0b2924680ef0024033832d046a008c33193c7011208e403b816500c90386126802281a310cc80540738c6a01ca049c7032661019e0118009000e024c06880e1289e3a4c19782ef0722019c91940e1865203460c9809301a21dfc33340d18326024c334817b068e120c25380e08127002400380d10126513c1b693b501ae04a401140938126001c06887310006191432184a10211024e0118093000e03441b880ec81ff106403a40ed8326001c06887230e621cd43968003004601ec004835505d20bec3228643068e19b40768483080e1ddc958811f2492056c20c888d024a022445b85050d6e09ac36d828718b503f6a18862d241201fa068c0ff0f0a008c004800701a2185c3308329289e43049c080fc825343040d44067808242ac03340ff801204a430b802304ea001c17784a70906064c1a380e101fb0dac06b80fc81c30fa4011807b0012001c1aa944f05d203b412c823101260c6c57482fb01fe076c924811f2746316462f8c2b0356038425e4129804600240c993af289e001c04982fb011a02441a380ed05d219b43ac909500f60c6c16f825900063b3c09481e906aa02fc0ab94310c5a482400f8065108604dc0a793a30f7e4e5c24a81dc825307ec1a940ff81da0ba4003835505f6492493982eb043d008e141931f01fe0024003802306e2513a07fc0090046537c01181930012513c00382ef0c2e0dac18c80d7045203f633881a880fb067c1f286c908b1008e190802280e70d14130406182824b5a011c00705de001c011820b00ae035c001800906360c9c194819300fa1dfc1b787350e460324044807308b208bc3418235002e00641ea8379096a23cc030407d8012001c011831b293a035c07e807d046903f6004832905d2064c19382fb0636001c011820b06aa0d1c07680fd090607ac924927305d503f6004832903260d1c076800700460c6ca4e80d7081a096430b8213045e0f6c1ea80fd2926121c13140eda4fa0b04a5140d18cda5424376407d80fa084c7a940738012093ca4e85f700f90186064812880470bbc127400980c20024011935701da01cc8609283035101ce011935701da0024003928305de33ca004c00900464d54030865500e60a2ca8084ad275d01ce011935500124a1c9e4806100e6008c943935500124f2410b804d00fb060c13f826d038e03fc1fa8efc8013034418c80d1063a018432a83470046002499d877f02d619a40a3864126ae06f4068935500f90026068800702aa)))) (q (q (q (ReplayFast.packedGroup 6 0xe0c1878194838b0f540e2948302910fd681f917709c645c2091c01f0246130421740f3a4a647e407943f1a2ee40fc8448c2d22650efe0c791a08777010c4b443a580224e720ffc3bf074a42b42ed90a881ef000c03f80f703fd0a9e001802900fe0a9a124c329077503be077847e82ef05dc12443ed8c0e1a121a9c3530fae09121f5c50f07c50d0e1a1949c87c313ec1f084ce86874d541a193c90b6e4bba1f2ccf90aaa349a0d6c1ad05590f8e20c8194824b367409243e1969a1412031c063219e16d478543dfa68611ba1edd34324790a9e1ba82a681f303e482043d9845611ba1eac0b7013d0506718877d1c2901f60a0807c835b06b49c14245a54a0ab2120c24504823c0a07ccef901f23e021e9c2e310710ba69aa83b9091508fe841914f04863c9a009c0130af9088e11f91f88207040c174822281e711ec23c80f325290d0e9aa93c90686529c15343cd9dde3c9c79181bf1e610e866ce83a08797020c10f43c986ea494205cc0b90969095e89e903f22663f348bb8257229503be0778532878f01c423f40318eaa00c2184c2e30611071e23781c6875b36b46f74259898e4b5c12c936682930ec428d407da5da14b403e83ac818303040a4420984121cea1e1c6f701350efe1d285e70bbe477205bc75d016d0eb60a092dc85870b0c2b4856718350b0e5c2856516f904fe45d813f09be0eb209fc13f23a9088e08182c30445050e0a1851b0ea60efa174c2230a9a159c5e742a185d20a821cacc13184211f41ca43bf8eb61d8c04f43bb8656002a1d8c75b0ec61d9c04f43af863a002a1d6c4d523990d2634587490999073621f84572401056631a8349039a0562124c49b0a81077e0ef88d104910d6656480e9092e305a0efcb27018e2ed209ac1df026906760ce936906b10e2613b888119f10d861658b8f1f85037e06f8360815f02bc93a42cb85964b2215fc0f91e950a6602b8e5525263712124c249160106760ce8afe84230e245be80c7159105a65688aab15aa0afc56140e98926124456840c581d203145688c2717ca30746008ae9053205a2062c0c50ee62b145ed821117f10eae60b8c1b16fa0afc5f7427d84fa1c7c0cf8274831b17740c640e995aa30a4602849501d10ea65c1836918510e565fd83e118410cbe1ca832e869b1404288834c843f2dfc5fd8c21043e23421d0cc1717ee2df460a854b11a10a8e5ae8c6118ea49a465a419998162dec5fa8c0f1e26066211cc23905450e6e32a8352872f15e4030801c872b1cdc3a18ad0872317b4944438f832a0e3636883e68717035c0ba4389819a032c5554387980e0df6563849518190d9e50e83671ece0fdc7a4436787fa0fe48e84361a7820fba1accb19018e2ea21a6c5010a0a143c433432d8112067c36942c9800e454489b828f1f89096e8fc841083df0d341a7825b03dd01b6164806d193a0d8463442c980da0d9c1ac8c70847308e424a8487160508e63c38b0a81a3034411c832d05910dde6258ade85870b0c5e2435b83b2019a04bcacd18462fec04b8c2086831c9c38f80fe865b115480241dd82ee1502056c1dd015907b601e933e816f07b4104400b816e002a192d259289d0b6e2fe90da85933fc422191b885730cb4056411982323b2a011c0230a01052e9b9814a83f707ec15c428d846e09a2132c5611755095e0c48344829b0534a1d4253a6aa4b4c245415b82b6459211bc63528460b6c13241a9a3de10220bdc3b91072358a09fc4d32421042e04a8bfb2486308204acbf117f60d6c6114083a2ee452c26f917080db2e445e3835b173101ae86f9179046e422a013c6e1004d00e601c913880773f448468289228100e67e5903d031245248989169037e40f2015c00721123f34144913c8017002c0158003021500ae005828d064a00ac3c581a902f500ae005945d027e48ca005c28d001619843318639013a129c203840507d20c9400190c1286251f45b380dd012a00ac021806b063e01b4082808304ae1b543378039000e49ac01d91608073001c935803b229e42347e88d490512454c1a0926b007645648be914f226a410c7178e2b00723f4201dc25306ee4364841803b2075094e2d885fd04a501ae146947d064a50c4316800b0cc2198c00182c9053a0bcc035865906650b260058661064a0a34a1880dd012a010c5b3947d2182198c164833306d61964180834904d10b260058661064a0a34a1880dd012a010ca3e90c10cc601ac18982c925310dde2ee8421076501b63c2800328de01b413481b90c520a74371428d851a430417781aa851b44a4192809d07d2002c20384a706ee12d4003837c80d7027400584a7080e0fa4192828d008a430404a945d05c201aa146c00706fa42247e684b5051a45d21bec0e306f345744a0914a86ef4bcc09440a582fa02921b6c3630a8d0d96989869886bf05f421540d189060342149c62b052506fe01e81be820f15840834353a8d612c21a2c4e529750c262e48308868705f420d42e78dfa0b9a15ec407278d0a06003838c84eb1914321800307dd032610580c8847b0d8c140418d847a1f92005c32525060c9400593af0caa4f9433490c10251038e8b99089229651c486e400b81c6000c33482bd01c6000c005866881c719a4860832501c619549f2812881c70634199867b0cd2430419281e901c60b4c103418da12a) (ReplayFast.packedGroup 6 0xb6200ec0090825004e8138ee704863e5a004c0090906000c25584a70cc6198400986430c8a007401187310e5e1c7c1a082f705f20b9434f86b104ea4c5c0648259075a14e402a808b00be513c081916d00d6087a02ac40f036e09f2011c01d00261914330866309560024241802300aa058c28290c102ca0c74032836f02aa0474053944f010643c410f40658a0a1cec37b810303f50156011801d0026002402a82f5081e198c25384ab09060bc418e8131025e1cec8f783df0736035c37b8633289e0e8202ac01d2706008c282840f09560024241831d23de0c9404183db043d008e00e80130c8a190c3308663094e12ac00187350e42008c0b1808b011e1014860803b05d60c0402a84cb0af20774337817480ab14042b983090232133a011c0030cc2198c00986430c8a1c8407f8735003a129c20791ef035a008c17a82e305d20e2a011c0ff036e022404f819f07da0f9c1458300803b004c32286430cc2198c25380090006002c199840f07060d0403a826b01fe182c2e183d7022205c437b8633040e0f8404d944f0fbd004e33086630956000c30b8e47002617ac1ee86470d6a07e417b82f305f218a400e831d004613f402a803b02e90156314840f036e0654287832c8047000c27480230116023c0bb4023a582149a00ec0131c8e0b9430b85eb03f20bcc323811705ee1ad43308663094e12ac004848307d2002c1999267081e065402a83130da213a410383e7289e350406280e28027185c33084ab0012120c00e80130046058c17a831d02664aac1ef81ad289e0f2a011c1330b01004e00e831d0026141400e8617094e12ac00484830006008c177809502ca057c045808f007607641b9838100ca02e49bc804f000e020c0924095a55614149c183df064a0f2a011c61725561984011808f218200ec180807d07360b54103407da182009607e81748047185c95585050cc212ac2419383035a0c9404180d70542087c06c82fe8027007418e84ab094e00740118e470c2e1984331800925560094045808f0076004c2c081650a02025407e813b00f902563e9839a80fb140407b80930af9004e18080130b0100ee0b280c30156102a009c08f01160594280811929060a9c07b8012804b103c0db80970b01008e30b90c12396103c00683e7069a160200ece470c2e198433184a709560024241863907d2002c199840f0706008c00e82f105c6015403e811b004a53dc06b843b000e00ea012c3330016088c012846f099e20e40b34055801649b41f9824507ce513c00b8d41096a071a00ec4a70cc60024199800b081e008c30b86610956120c1f4801d05be0154282809508de17cc122944f01060e5204ac483001212ac1f484a70cc61984005840f003a0d5402a8505012a185c994822b29ee035c21d4095800e020c112405580120fa424184ab094e198c330800b081e007416f833300460c0c30b80d700aa3bb404a846f06a6513c1f8409586220c4c4338220803b0ccc011800b003a141494c830108de0fdc16994f30ce20634085944f2089008e1c18617239617bc006838f0c8d00761c18e470c2e007494c830108de0c3c1fb82d3011253cc382852d289e1f242808094803b0e0c8e585ef001a0e340e9400980120bcc19184ab0012035c1b582f106e20c64005839305de0dfc1f486610c2e103c0a2802301f100261bf86630cc20c8c06b800b081e00242f5827d0c8e18b417b817480130c8c005840f01ae4f2c0d886610cc64adc1bf831923de196400482f500550026005840f23de035c3308663094e0fa400181570c8619141ea80090056472c170800f00220ba42368061072e063400e810280130024432832c82af47bc00580d71c8e185c04b858102e6472c2f7800d001e191c0fc83e708da18a49cb804f0319025e1a68505012e1402095c5eb025504761c2816d040e055c08e405f870a09a420f805e828b0bc41b5831900aa081c116801700322d9c1e440c59b3a105425a80c5002e0f6207cc6170c7208a49da846f02d2001c0a2821101f2105a0b9c617045211bc003817504224ed405f8fc31f9e4de46ce81730751048e2c081230f25008e2be85810faa008c1068235065905de0bb857c82cf059c1df42618442093a0c6d171242a43bc8e78f65155a06320fdc00722e1063e8b990dd0bfa1e82083d44b080d013e083804f176a2f542a98bce80db1f2428082bb054201b42c0913e8047008c2c040f9858603e20b3c3ab031e07ea07cd14d02ce03e427282be812f15f4296832c812b304c04a80968183030428c4075870601d20ebc64303ad04d60038134820f041c1f2421b83ca0d92102c31b075d07e60fc8204841b1bdc16341f783ee0a720f5c49b041901d63bf807481fb51f407e41d783ee086a0e1c3e903ad051e0a38668837709b41388260818306ec0e180c0807707ac1bc828900750d5e1ab8b90883f081c0de92da857f0afc7fb428984863b641448f24883b421c6a4914886f3001c0f58d49226e0a247e241eba102420c848908b20fe1c4c26f867503d5071e1bc81c685d318b47ac93b484a70ba441c82528837002c20944178cca3e220acc15901111036111824e8817057c04780d484db09b4130437586ea119c92843b18ea60ec2203c409082601bc980407d89d601f21ffc2bd049d0f9643783e480a300440288cfa87ef)) (q (ReplayFast.packedGroup 6 0x9c08a866329f207c40e8800d001e0a349ab402780da00749c18327064605441928027000a17b495c802b05be00ec39a83f5005900ee0aa86d70101009e00e8323064e01b49c19259064a4b0400180c5296e49ac01d82ef05c203c401340c5a7064964330866325820c740a885ed29f207c49be800f00221344a188051014b0b7c0164081a582019a028c30100b60b7406f92d50c2d00eea5b846f007500b686e80c522e5009e54e8f8d22790076028801d05de198433185ed02aa0224013802d0d861b0403ac1f9025100b61778003005a0dc411d402d8cc20ccc040823a804f198c028801d00da0bbc16f8027090608c418d8321049e01d42008007034a00b47e6917722e640fc899908909c6031c2ed8d5880eb17b40aa94f9095a0034007821d023e4d5200ec051003a0c8495c802a803b014401386610cc601b4052807505c24ae4123800708024ae40018053003a0b442f68109056a064c89e401d8c5a19c408082910df20072084d2b90462120c2a1802c820318b41748290805b3f34795917722e6455c01681df0bb6032c080407580a2029420085ed0cc2198c036800300b6044c03a833302121b0c00f407586021984331929907ee01d414841138cc2198c02d83010bda0c6c1ff817501db07e43048158814b01440f8802a80a3001408a4027804e540495b82ef06d64ed409440278cc20d1c254866300da014417782df022e17b4a7c8155001a022414280a50372009ca2782a901da081a013c661068e53e400681b908de17b408986c30d82009c0fc928701264904165819882273bb4199830307e102962f6815501124df4177831b0652093c10e80c9022616a427f81b50d060292089c7351c8e044a08bc661068e045600394b702170b2c7e640518cc20d1c254866300da000c08594f9022a1984254834729f2003c25a866303e2016c008937d022e16a427f81b502320ccc02894e504010466180929905a6097c0ba41178cc20d1c9be81f10aea041c1484115801e12d40f8805b060200349be85ed06360ca412780512792044c2d484ff26f206c40d98e11029618b49e041138bda53d40e9875b0c120874369853506bd04463ad81b9055a081c0de834e821719841a3806d000e52dc935913d021631e41b18ba282174fa4043406d81ae01b2083c62d02e901e67c48ed904863f42036c2f500d901ce25686430c8a198400182e9020a505c03c8a9900e50416256810504a64822082c4ad0902094c0bd4103a2ce421c79481e722a903fe273934e805b00b401a8eee81f31d543ae873880133d5c00440ab815608fa05ec0bd085902de05b8f2e81ef109c07b91dd0bc2476a07bc5d90bb6477a068c11701a103c65c792db010d038e2f28ec281b348e414a831681a30b9c1f740c5a11244cc089903e8187452c86e8fcd0dea45ca05cc8d3035502de78a82791e4902ae1208f4c80133d3c7a184451db900160028009049a001c125823107d2026e844914b04aa063a04bc1152106177c8a740958136025c4f187db0fba1e443ca809522b20f3c8704097812e423204dd14521b20f3c41e88a3298a453a04bd08520ce3804a6240958c2a531416d40758c8a190c1438074811f0ba40ba406b81ae00aa02ad26b007500260028329000a000c004877f0c86191407584130cc201ac02a824f05ea000c17b82ef0a0a1cec05b86f7078637bc03bc0070fbd0156207877f15320152035c005000600243bf86430c8a104c330872100aa093c17a840f01d60b84035841907a901ae39a87210e5e1c1c20c819f07ce3504003825680ab103c110949f013d007615680f100a9002600284130cc2198c255840f04620fa400e80770012093c130949f0112143c2c0812b027e01aa004c077003a001418d84130cc2198c255840f03aa18ac00484190112143c00385810a721f7a03bc01d000a104c2558e470c2e08c41f480030c5207541f785eb0b02001c041803a80db0bc4015401d800a104c3308663081e08c41f484d1003a01ae003803ba2961994844401d86360bdc17a81d50a0218a41f580099c8e10641964005800a0024353801c804f19840828274803b001412480050012000c17b82f30d3617ac36a83e90c2e009c0fc8e651a8a05fc14c4009800a0cac20d80050f0a000c004864300ed0026002831f0016129c33094e50f0a185c20792ab29360f9c004800d002e35048e581e880130acc15640058012000c00285eb003a1d8c3298651084a19fc209800b258a085200ec0090d560074005803b000901560f7820680770bcc17c82f70bd6185c723803b003f07e40ba4005800a1914321877f0012000c2048413020e1acc86082050352007c39a80d70b4a1414005805507ae0f441d892c504ea130c081842901a249ac0358c1280ab01bc032401f8012104c10281a92182041c20480050c8a190c3bf80030602007c1eb81c526921dac0a1800a803f0024209840900de00143bf8064800b007400482050352007c16f80550016017c001808f011607640af931306e60e0484a80670c5a01fc07e80290d4610240918ad9000a013c8b840658c7619b200fc01d003e017e0b1800a803f0074102805506660024047808b2626430418082050352185c723805f003e53fc16e80fd02f208ca02fc00300520b540908b67250e01b202ac01d0646002a011c05b0da6) (ReplayFast.packedGroup 6 0x20544078807116e06bc3a78e530dba03942fc861f05361932034c7fb235d014629888bd0db901162f085e5231100a60c48035021e19d419b839f0259002e126800b0646093495c8205262a011401483e901325294034832518cd00a60b2815f02a2006417b824d257203dc02280af05de0b8417a81f5000e01bc93580d501720b24028807f233e022c086802880f7474c13c911a80df05047324051808a093404c806f000e4ae400c82ef05ee002c05c832318ce036c89e808701f2029a00cc0c305ee01ec95c8247003208c402880af05de0b840038f311e2a3c947918f0f1e5a0cdc2fe85db235e1ff43ca81cb0c2901ee03d80050057035c015407b85de4bdc02880af00f6001c76c81891e4901ee00f805105c20bdc17a800722860f3202acac709123022028c051000a035c044807b05de015406b85ef05c207d406382cb000e3f0c7d480c51f8101ee00f805100f60d9a00ac0e3002902260288073800a00aa028c0d725720c84028825105de0b8417a801f00a601ec2f781f5265e07c406380731cde22ac0c14051a5720144057802f05ee091c00c80a1003e001c7d4910721a243fc1fe80888143006412380510bde02bc17082f71d4e4ff401784dd0142006c323861d000e43dc87e910721a207cc0878675073a176ca04405181a20064003910280330bbc17080510032007c05d93b5212a0d3a068c25105de001c8a080d7031502fe2ed80be818b0cdc06240c7a616185c06840c595f62e3c5f6832316a902fe38984df017d030e02280e68183178434b9337118102fe34b9337117d02be17a8007207d02b679a82791e31029e06e80988103174404040a582fa0dd204fc419015d02062e18080807300e4336409b8ca6193c1d382910009015602a91ca812b17b46fc408fa4a6023c06b8128811f196c2e080bf2412210a02bc0570ad6157c5d4405784ca334a015c01f296600aa00dc01b00ae007c3bf866d0ca6001c2d2806080af006c04781f10c8a520412783c1001a1c8410580570efe0c6c00f83150439023e00d80d70efe00ac00f876b0cd900c633686530385006e002801f00e60bd475886430006191400d84f901ae1aac32a84690062521c0944073876e1914321877f00061ac4158801f0d66023c07f80eb016a42543368315097e1cec317826706de0bbca1a93b500e5023e32180030c8a0ac435880d709fe15cc3218645003e1acc1f4877f000603ac05a866d062a37bc346826705c20b5ca1a93b50571022607d81da81031b24157407d807a04b495d83b480ef179434b4075962a32b424a8cc480e70fa4056406d8c520972030c3a722c9016e27281c080ab003c028c0192861010629583b880772c8424b8ce48073007c333402d8cea043c17640198c5a17bc1c28019054900ae016802b0462007c003914300760bd417b82ef05c2091c01c83a70ca619b43bf81d50c56053c061403b8056007c016800722860c6c1188003049e00ec329866d0efe185c723804126aa505492983b907ba015417883d2808352741e3822e8077450c1d393c91f9610740658102805b00ac190832906360c9c00f90950cf61e241d18089032a001c32981c3005a0bbc17081d51eb20d82016c24f0416087400b9431096a053c0b582a28057092c1938e910462007c0158007013500ae003815a803f106400cc019057a0014015803b005a0bdc17282f300320af4002801f040a0104193805126aa505c32f862d23de0412028c019057a001401682f305ee0142020c09d0082092ca0b405180820c9c0124041a3c20102016c019057a0144002801f095a081402d815106460c9c0b190c100c20b7c391872d014e505ca27926b0059018600c82bd003e0014256805b064e43040a9815f02c60594180806126aa03d40e48b6680c30af400284ad00b60c9c03e405b800a027474891e104960cc2028c019057a014419390c10646058c0a8803b040a185c724941701fa513c93580a502e9014600c82bd000a478401d809d0496505ca188e9102510106a1881748077007c00c82bd000a12b200fc019057a001400f802b808235042ac8190803f006415e80050cc61984254801f03ca16a4001803b0c8a190c0b883b11bbe00aa01dc617043600ae0038c670215007e2548019057a00148f084b51d220e9433086630006007c2f5813d00561ac4397871f0c86027c9b3806100ed00ae2f580238c2e01d200fc005013a092c748801f0046081c1b7802a803f001474881ff23c2027412582310492081430b8e47113e008c15480dd077608dc04486d30a0e001c00f4023800a3a448f081e8803f319c04a401981ae00642f582f905ee0bcc001801f06360ca401d8005080219841278663027a075c0fb86b50c2e18b431583b709da0304011401f803217ac17b82e505e6007c35887270e3e00ec0028661269e02240068111011d00ee00c801f00760bdc17282f300e605d201dc01905ee0bcc01d824f020e07da01dc01905e64adc2f580030cc6198400f86a70c861cbc1a085a903ca0cca00fc019027a0bcc2f582f70c2e007a00cc0d70031009e18d8136803b44d4791824320fd00660368003003a0c7419393832582009c3318661007600142f692b9003202040aa93570192084ca7f863c80330c0402d80ed05560064028408184521844141403b80da007418e83272706))) (q (q (ReplayFast.packedGroup 6 0xa401a8079296e17b400486d700da00f40338351032500f606580cd15622aec0248abc806b185c06b80010006084402e85ed077a025436b806d03d6019c2be80508053021c01e8035005223445ca406f803e01bc15b816102ba027c17a82cb064e001c03c805b22c901a6113807100e9019600f9164807f0214104402784ee0c140134033806600fc77f405b870e01941ac404780120012013c3890541002600f80090bda009ca4092631cdd009e06b8026806f08ac03d40278bda009c2088b73000204a436b8315003603f2013c009080639ba011cfc91db23f447e38fd500f2176ca62924d1aa5003e079800a8013000403485ed00120ef4931801b00b6008a004c00100d208c42f6800f0efe0c5400d8009269e48ac006804702ea009c127400f8bda01a41f4800722ca025436b8037220245740cd800e80d34ae403f8b2b0bda02543238e470c4e18b45648003000e459400580b5275e082c079878904722c7c1d38b2703c20a04411881b11221fc4a0e829f164201a41db80a51b0204a203fcac9000e17b403f94811622002c18a8223248101fe3bf909500160c5406491f927021042007c5ed0462003c00483150dad003e0fe85ed001e4d3c915804702ea093c1aa820b06520c9c190831b0589003e001800703fa17b402d8425001e455c8598e970806103201bc00700024222007c4dd006d00262f694310c5a003c0048ac880fb19543288653060e02c2022c62b0c8e1cb4022407b80160cba03bc483167e0e9a03ad1f9270e11fa037c39106cd01a6394837680a3013c0dd4017a8624ed400b86f900a2002a032c0e906f90086010827e802300142f68003068e21a42d684ab0f12193c75881b300d21cd42ba857116e64d3c0c3800d002201941a4814880d31e2400184ab0582535202dc01b1c8d016614b83330f1600e202bc575074d014e8409137208e3c9489d913909b60fe43324051819208aa01dc075007612442498b368097001c8b240458c56000c32287350e6219b400386530ca2109421480b1017a48fc1d6934901025344007801700ca4d3c05981c3269e2dcc0418cac808317ac1e2402f89061aaa014c0d3005e00a46418aff1da204d444581a727e900f602b8cb300ae0bec02b8b9e806b334c58c8ba918fe1dd41b681a7047900be003819c805b0adc3c48661007100a6003852280430d8c1ab40198832049a00ac4190405002e00090f080134d3c00d8646800300b40578001002a01bc33a800900421c44005803500520064a70807a801700b4004801500421c44014806f0cea002c057802f013209e4a7082ce805f00b4003914e8053006401e80af001601bc0008009002a00b417b80f723a600bc0c4810f09ca07b403e80291ea60fec22481cd291e44b2017c675005e043c8168ffb09ca0fec05f81ed076600d40c288290e1a4e2c034403d805a01bc00a86750012002c0578711051e017404c8ff4806b0fec04c402d815e01bc00a80210bc2061c2688001005e0024388802d0cea1a5c45687fb06ba46ba010c019000e45d200ac2f7000e45da004c2ef05ee469c01082ef002a0022010c01905de469200ac01905de46942fa80530782005400082ef00b210048d1918d03c644f200ac2ef003246941778fe329c20bbc887826f2279002617b82f527f601bc057800100160bbc0048a9d1c9a178433a802f002a016c5ec870b0e1220a4028882a80130bbc8c24001815e01bc005801905de0bdc00081f1001200d479f8d511a9e011479a802104a200f4a708eda807b139401e83990cea043c22b80c11182038403e870b0e1220a441781cf03021fec4539097235e51cc09c93b70d76204440a880f100e06bc3a7830b0146187c10c4021801600040f882ef006a3cd400482f71e7e02bc01e806f0cea00842728399003201146a78d51021e07cc78b8623008249c4070807d105220bc0e787fb112e229c84b91af0d2e04e419d83390e16012c13d819680971af43e387c3100e22642ff830a808300241778035001600040f88f3508ae10f476d8f3700964d8201ac00b05ee0bbc057806f000200240208f6b03e219d42f08711015a00f42728279006a01dc76b88b1009620c49d693611e35010600582f71ed6002400081f100de002c05786750bc21c4402088ad0d2e13947a44041801200040f8806f001602bc3fd91af29c20284388835d0689002600081f100de002c00c80af05de0bdc7b98f3d1e9e0224790807f068a21f438987b124ca3db4431882f24e2538400483b9008214840d18f6281130bdc00c800b1ee602bc00081f11e9e1394037867505de3cf419b91af0ffe1fec3da88ad10fa0da403b407f8312538477540018032002c7b4800b05de3ce41f4806f0016006405782ef05ee0bd403f80890cea1c4404c808b000202861478edc80031c442f0867507d2061c9b784d10e7a3b4c13c8697006a00b45dc88ad1dae3b9c000844d08821e447718ee1080219bc77488871dbd026601e84e50029022e005801905de538400380b68113002c17b8f6a80ff002c05782f71ed63d7c6b082791dca538478e4035806a0624016406f85c2001c8994059803219a2028c1bf0efa073c3fd91af02de425c33a810f03e6139401e839900de0cfc311889700b201442fc834a80b30164054878e80df1aec1bd8139021e07cc01e83991022) (ReplayFast.packedGroup 4 0x1149d780190dae024c027857d1f9e10e48af401d81ae00540008027004a0072013c6530ca200dc10b8174803b035c241801d000e4ebc336800b0efe08440678fc2803b002400a848304b50056004800509060c540268009000a17b436b8026801f10e4227911f04e642da004c05b074e120c00a80291c8e185c01684d1001202743298001000e000c0059039012e056c05580f300b200cc1ee8303061a0ecc031801d105219d43fd82cd0f360cd4086941523f208ac00680ee8013194c00380030012054c83080430342003a016c0291c8e005402d8001000e00ec016878504c600bc004805f24d500be04e80d8805b2e9c1d34029874e194c0174015874e194c02d80010906000c2f693c707820034014877f0c8600b400a846e805b17b40368293011d00a602d83a7090602540074027800204a2010cc0700aa012a009c007003e008494d87890025008615b806080270c9c8b2805b00160c740a68068801300243bf801f00261cd417e929b00c1004e004831d003e0c9c000806f0646190c322877f0006051c8b2866d0b861a7c6178653052e00fc16b93490016015c9be916f0042014a004c06f005a4b0430b8e4701ae0c9c000806f0646000c9c180090906016c1d38423012a0f741b387d50596141401380128013185c06b80010006)) (q (ReplayFast.packedGroup 3 0xe0038321003e0014004800101ae17b400390950016093c04680910dae0004001835b02e9002e003831b000e092c0028009212a000406b85ed0dae104419e949c8013001400085ed000e006c3bf934f001a0244127801f0cda4d344814007800e00243c48011299e003c005801f0cf600841f180310bda4df44308646801f004400980110012533c9e4801505de1e2404e8039000e193c007807d0082490406b82cb00450056000806a80230044004400f8cc24592004c00700ca0054004801d000a17b4241804505e6011c06b800700020fa400c87550ca6026c19787350016005c8fc8605001e008a00cc4830cf6) (q (ReplayFast.packedGroup 1 0x491980070006001400d937d0055001600f80d7000e01cc33d80050f120f8c1484005800e0c6c04a8001000638842f693c70dae093c1a18077041d) (ReplayFast.packedGroup 0 0x1ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29129 : (runProg 6 (evenMask 217) (s29129,get4 s29129 0) p29129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6305 := (m.poolC false [20, 29] [30] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h72 h78 h86 h88 h90 h92 h102 h108 h116 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29129 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3561,Z7007,(R u1 Z3 1)⟩,⟨(R u22 Z877 22),Z4492,(R Z7815 u116 116),(R u22 Z877 22)⟩,⟨Z1845,Z5264,Z1845,Z1845⟩,⟨(R u49 Z2610 49),Z6320,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z159,Z3743,(R Z7204 u88 88),Z159⟩,⟨(R u22 Z1089 22),Z4680,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2029,Z5715,Z2029,Z2029⟩,⟨(R u113 Z2947 113),(R (R Z6583 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z374,(R Z4002 u72 72),(R (R (R Z7406 u44 44) u88 88) u108 108),Z374⟩,⟨(R u90 Z1339 90),(R (R Z4850 u72 72) u102 102),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R Z2186 u108 108),Z5824,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3165 127),Z6753,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z676,(R Z4182 u78 78),Z7689,Z676⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5068 u78 78),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2400 u78 78) u102 102),Z6062,(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨(R u127 Z3293 127),Z6897,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3617,(R (R (R Z7028 u44 44) u108 108) u116 116),(R u65 Z29 65)⟩,⟨Z949,Z4538,(R Z7852 u116 116),Z949⟩,⟨Z1896,Z5294,Z1896,Z1896⟩,⟨(R u49 Z2706 49),(R Z6380 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z194,Z3794,Z7246,Z194⟩,⟨Z1155,(R Z4741 u72 72),Z1155,Z1155⟩,⟨(R Z2055 u56 56),Z5739,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u90 Z3001 90),(R (R Z6655 u44 44) u108 108),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4036 u72 72),(R Z7471 u116 116),(R u65 Z452 65)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R (R Z4869 u72 72) u102 102),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨Z2295,Z5859,Z2295,Z2295⟩,⟨Z3211,Z6791,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z728 15),(R Z4218 u102 102),(R (R Z7723 u44 44) u108 108),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5149 u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2495,Z6098,Z2495,Z2495⟩,⟨Z3352,Z6921,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,(R Z7091 u88 88),(R u65 Z62 65)⟩,⟨Z983,(R Z4590 u102 102),Z983,Z983⟩,⟨Z1932,Z5459,Z1932,Z1932⟩,⟨(R u22 Z2773 22),Z6494,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z244,Z3868,Z7276,Z244⟩,⟨(R u22 Z1196 22),(R Z4771 u72 72),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2116,Z5768,Z2116,Z2116⟩,⟨(R u127 Z3045 127),(R (R Z6684 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4090,(R (R Z7519 u88 88) u116 116),(R u79 Z543 79)⟩,⟨Z1478,(R Z4894 u72 72),Z1478,Z1478⟩,⟨Z2347,Z5958,Z2347,Z2347⟩,⟨(R u63 Z3234 63),Z6839,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4330,Z7747,(R u79 Z750 79)⟩,⟨(R Z1761 u102 102),(R Z5170 u78 78),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2530 113),(R Z6180 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3439,(R Z6946 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3696,Z7169,(R u1 Z100 1)⟩,⟨(R Z1071 u86 86),Z4630,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1980,(R Z5608 u102 102),Z1980,Z1980⟩,⟨(R u120 Z2888 120),Z6540,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u15 Z309 15),Z3931,(R (R Z7317 u88 88) u116 116),(R u15 Z309 15)⟩,⟨(R u92 (R u90 Z1316 90) 92),(R Z4805 u72 72),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨Z2154,(R Z5796 u102 102),Z2154,Z2154⟩,⟨(R u92 Z3110 92),Z6723,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u92 Z603 92),(R Z4144 u78 78),(R (R Z7543 u88 88) u116 116),(R u92 Z603 92)⟩,⟨Z1510,Z5015,Z1510,Z1510⟩,⟨Z2363,Z6014,Z2363,Z2363⟩,⟨(R u127 Z3256 127),Z6870,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4426,(R Z7779 u116 116),(R u15 Z768 15)⟩,⟨Z1813,Z5214,Z1813,Z1813⟩,⟨(R u49 Z2546 49),Z6232,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3495,Z6986,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3578,(R (R Z7011 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R Z913 u86 86),Z4510,(R (R Z7826 u44 44) u108 108),(R Z913 u86 86)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5269,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u113 Z2635 113),(R (R Z6331 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z165,Z3758,(R (R (R Z7210 u44 44) u88 88) u108 108),Z165⟩,⟨(R u22 Z1093 22),Z4696,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2034,(R Z5719 u102 102),Z2034,Z2034⟩,⟨(R u113 Z2956 113),Z6598,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z378,(R Z4010 u72 72),Z7412,Z378⟩,⟨(R Z1364 u28 28),(R Z4854 u72 72),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2211 u44 44),Z5831,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3182,Z6762,Z3182,Z3182⟩⟩,⟨⟨Z688,Z4194,Z7695,Z688⟩,⟨(R Z1627 u28 28),(R Z5095 u78 78),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6070,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u120 Z3298 120) 127),(R Z6903 u88 88),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z7032,(R u65 Z34 65)⟩,⟨Z965,Z4552,Z965,Z965⟩,⟨(R Z1918 u102 102),Z5309,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2731 113),(R Z6387 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3823,(R Z7254 u116 116),(R u1 Z206 1)⟩,⟨(R Z1177 u88 88),(R Z4747 u72 72),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u120 Z2064 120),Z5749,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u90 Z3006 90),(R Z6662 u116 116),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z472,(R Z4050 u78 78),(R (R Z7481 u44 44) u108 108),Z472⟩,⟨(R u92 (R u90 Z1435 90) 92),(R (R Z4874 u72 72) u102 102),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨Z2321,Z5868,Z2321,Z2321⟩,⟨Z3215,(R Z6799 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z734 15),Z4230,(R Z7727 u116 116),(R u15 Z734 15)⟩,⟨Z1712,(R Z5153 u78 78),Z1712,Z1712⟩,⟨(R Z2503 u108 108),Z6131,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3393,(R Z6932 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3666,Z7127,(R u65 Z66 65)⟩,⟨Z999,(R Z4600 u102 102),Z999,Z999⟩,⟨Z1936,Z5468,Z1936,Z1936⟩,⟨Z2806,Z6512,Z2806,Z2806⟩⟩,⟨⟨Z262,Z3876,(R (R Z7285 u44 44) u108 108),Z262⟩,⟨Z1247,(R (R Z4775 u72 72) u102 102),Z1247,Z1247⟩,⟨Z2131,Z5774,Z2131,Z2131⟩,⟨(R u127 Z3056 127),Z6695,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4100,(R Z7524 u88 88),(R u79 Z555 79)⟩,⟨Z1491,(R Z4915 u78 78),Z1491,Z1491⟩,⟨Z2351,Z5970,Z2351,Z2351⟩,⟨(R u63 Z3239 63),(R (R Z6843 u44 44) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4338,Z7752,(R u79 Z755 79)⟩,⟨Z1770,(R Z5178 u78 78),Z1770,Z1770⟩,⟨(R u113 Z2534 113),Z6194,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3455,(R Z6951 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3703,Z7177,(R u65 Z115 65)⟩,⟨(R u22 Z1077 22),Z4644,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2001,Z5656,Z2001,Z2001⟩,⟨(R u120 (R (R Z2908 u88 88) u116 116) 120),(R (R Z6552 u44 44) u108 108),(R u120 (R (R Z2908 u88 88) u116 116) 120),(R u120 (R (R Z2908 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u15 Z318 15),(R Z3976 u72 72),(R (R Z7357 u44 44) u108 108),(R u15 Z318 15)⟩,⟨(R u90 Z1320 90),(R Z4809 u72 72),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2168,(R Z5801 u102 102),Z2168,Z2168⟩,⟨(R u63 Z3127 63),(R Z6728 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z618,(R Z4152 u78 78),(R Z7551 u88 88),Z618⟩,⟨(R u22 Z1520 22),(R Z5025 u102 102),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2367,Z6028,Z2367,Z2367⟩,⟨(R u127 Z3260 127),(R (R Z6876 u44 44) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z810 u72 72) u78 78),Z4444,(R (R Z7790 u44 44) u108 108),(R (R Z810 u72 72) u78 78)⟩,⟨Z1818,Z5221,Z1818,Z1818⟩,⟨(R u49 Z2551 49),(R (R Z6276 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3505,Z6990,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,Z7016,(R u65 Z21 65)⟩,⟨Z925,(R Z4518 u102 102),(R (R Z7836 u44 44) u108 108),Z925⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5277 u102 102),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2667,Z6346,Z2667,Z2667⟩⟩,⟨⟨Z183,Z3762,(R Z7214 u88 88),Z183⟩,⟨(R u22 Z1100 22),Z4716,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2041,Z5726,Z2041,Z2041⟩,⟨Z2976,Z6616,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z415 1),(R Z4018 u72 72),Z7440,(R u1 Z415 1)⟩,⟨(R u92 Z1375 92),(R (R Z4859 u72 72) u102 102),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2230,Z5843,Z2230,Z2230⟩,⟨Z3195,Z6766,Z3195,Z3195⟩⟩,⟨⟨Z692,Z4206,(R (R Z7707 u44 44) u108 108),Z692⟩,⟨(R u92 Z1644 92),(R Z5131 u78 78),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6080,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3318,Z6909,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R (R Z7048 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z970,Z4564,Z970,Z970⟩,⟨Z1923,Z5443,Z1923,Z1923⟩,⟨(R u113 Z2739 113),(R Z6398 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3848,(R (R Z7260 u44 44) u108 108),(R u65 Z225 65)⟩,⟨(R u22 Z1183 22),(R (R Z4757 u72 72) u78 78),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2084,(R Z5756 u102 102),Z2084,Z2084⟩,⟨(R u90 Z3010 90),(R (R Z6674 u44 44) u108 108),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u90 Z499 90),Z4064,(R Z7494 u88 88),(R u90 Z499 90)⟩,⟨(R u92 Z1440 92),(R Z4879 u72 72),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2329,Z5886,Z2329,Z2329⟩,⟨Z3221,(R Z6805 u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z742 79),Z4246,(R (R Z7736 u44 44) u108 108),(R u79 Z742 79)⟩,⟨Z1735,(R (R Z5159 u78 78) u102 102),Z1735,Z1735⟩,⟨(R u49 Z2515 49),Z6147,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3412,Z6937,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,Z7148,(R u65 Z70 65)⟩,⟨Z1023,(R Z4608 u102 102),Z1023,Z1023⟩,⟨Z1940,Z5499,Z1940,Z1940⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6519,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z3881,(R Z7293 u88 88),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R Z1260 u26 26),(R Z4780 u72 72),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2136,Z5782,Z2136,Z2136⟩,⟨(R u127 Z3063 127),Z6710,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z565,Z4118,(R Z7529 u88 88),Z565⟩,⟨Z1497,(R Z4928 u102 102),Z1497,Z1497⟩,⟨Z2355,Z5987,Z2355,Z2355⟩,⟨(R u127 Z3248 127),Z6849,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4352,(R (R (R Z7760 u44 44) u108 108) u116 116),(R u15 Z760 15)⟩,⟨Z1796,(R Z5186 u78 78),Z1796,Z1796⟩,⟨(R u113 Z2538 113),Z6211,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3462,(R (R Z6956 u88 88) u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,Z7191,(R u65 Z126 65)⟩,⟨(R u22 Z1081 22),Z4652,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2015,Z5692,Z2015,Z2015⟩,⟨Z2912,Z6563,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z343 79),(R Z3982 u72 72),(R (R (R Z7389 u44 44) u108 108) u116 116),(R u79 Z343 79)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z4827 u72 72),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2172,(R Z5807 u102 102),Z2172,Z2172⟩,⟨(R u63 Z3140 63),Z6737,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4160 u78 78),(R (R (R Z7557 u44 44) u88 88) u108 108),(R u15 Z622 15)⟩,⟨(R u90 Z1539 90),Z5045,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2377,Z6035,Z2377,Z2377⟩,⟨(R u63 Z3265 63),(R Z6882 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4470,(R (R Z7803 u44 44) u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1824,Z5251,Z1824,Z1824⟩,⟨(R u113 Z2575 113),Z6300,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3536,Z6994,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,Z7020,(R u65 Z25 65)⟩,⟨Z937,Z4528,(R (R Z7845 u44 44) u108 108),Z937⟩,⟨Z1879,(R Z5283 u102 102),Z1879,Z1879⟩,⟨(R Z2672 u56 56),(R Z6362 u88 88),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R Z190 u72 72),Z3771,(R (R Z7222 u44 44) u108 108),(R Z190 u72 72)⟩,⟨Z1133,(R (R Z4733 u72 72) u78 78),Z1133,Z1133⟩,⟨(R Z2051 u56 56),Z5734,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z2992,Z6626,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z440 65),(R Z4028 u72 72),Z7446,(R u65 Z440 65)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z4864 u72 72),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R Z2237 u108 108),Z5853,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3201,Z6783,Z3201,Z3201⟩⟩,⟨⟨Z696,Z4211,Z7711,Z696⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5141 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2476 u44 44),Z6087,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3324,(R Z6914 u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,(R Z7084 u88 88),(R u1 Z42 1)⟩,⟨Z976,Z4576,Z976,Z976⟩,⟨Z1928,(R Z5455 u102 102),Z1928,Z1928⟩,⟨Z2753,(R (R Z6430 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z233 65),Z3861,Z7270,(R u65 Z233 65)⟩,⟨Z1188,(R (R Z4762 u72 72) u78 78),Z1188,Z1188⟩,⟨Z2110,Z5761,Z2110,Z2110⟩,⟨(R u63 Z3024 63),(R (R (R Z6679 u44 44) u108 108) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4082,(R Z7515 u88 88),(R u15 Z518 15)⟩,⟨Z1464,(R Z4889 u72 72),Z1464,Z1464⟩,⟨Z2342,Z5939,Z2342,Z2342⟩,⟨Z3225,(R (R Z6834 u44 44) u108 108),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z746 79),Z4322,Z7741,(R u79 Z746 79)⟩,⟨Z1754,(R (R Z5164 u78 78) u102 102),Z1754,Z1754⟩,⟨(R u113 Z2526 113),Z6155,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3432,Z6942,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3689,(R (R Z7163 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R u22 Z1032 22),Z4622,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1948,Z5600,Z1948,Z1948⟩,⟨(R u127 Z2847 127),Z6532,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R Z3895 u72 72),(R Z7310 u88 88),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1274,(R Z4801 u72 72),Z1274,Z1274⟩,⟨Z2144,(R Z5791 u102 102),Z2144,Z2144⟩,⟨Z3082,(R Z6717 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4132 u78 78),(R (R Z7536 u88 88) u116 116),(R (R Z590 u28 28) u44 44)⟩,⟨Z1503,Z5006,Z1503,Z1503⟩,⟨Z2359,Z6008,Z2359,Z2359⟩,⟨(R u127 Z3252 127),Z6861,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4364,Z7765,(R u15 Z764 15)⟩,⟨Z1800,Z5210,Z1800,Z1800⟩,⟨(R u49 Z2542 49),(R (R Z6216 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3467,Z6982,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,Z7198,(R u65 Z130 65)⟩,⟨(R u22 Z1085 22),Z4668,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2024,Z5710,Z2024,Z2024⟩,⟨(R u49 Z2932 49),Z6571,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z365,(R Z3992 u72 72),(R Z7400 u88 88),Z365⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z4838 u72 72),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2182,(R Z5813 u102 102),Z2182,Z2182⟩,⟨(R u127 Z3154 127),Z6744,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4170 u78 78),(R (R Z7561 u88 88) u116 116),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5062 u78 78),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z6047 u88 88),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u63 Z3271 63),(R Z6887 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4480 u102 102),(R (R Z7808 u44 44) u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1831,Z5260,Z1831,Z1831⟩,⟨(R u49 Z2595 49),Z6310,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3551,(R Z6998 u116 116),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,Z7008,(R u1 Z4 1)⟩,⟨(R Z888 u26 26),Z4494,Z7817,(R Z888 u26 26)⟩,⟨Z1848,Z5266,Z1848,Z1848⟩,⟨(R u113 Z2632 113),Z6323,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z160,Z3745,(R Z7205 u88 88),Z160⟩,⟨(R u22 Z1090 22),Z4690,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2030,Z5716,Z2030,Z2030⟩,⟨(R u113 Z2952 113),(R (R Z6584 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z375,(R Z4003 u72 72),(R (R Z7408 u88 88) u116 116),Z375⟩,⟨Z1341,(R Z4851 u72 72),Z1341,Z1341⟩,⟨Z2187,Z5826,Z2187,Z2187⟩,⟨(R u127 Z3166 127),Z6754,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z680,(R Z4184 u78 78),Z7690,Z680⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5069 u78 78),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2401,Z6063,Z2401,Z2401⟩,⟨(R u127 Z3294 127),Z6899,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3618,(R (R Z7029 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z950,Z4540,Z950,Z950⟩,⟨Z1897,Z5297,Z1897,Z1897⟩,⟨(R u49 Z2707 49),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3799,Z7249,(R u1 Z195 1)⟩,⟨Z1167,(R (R Z4742 u72 72) u102 102),Z1167,Z1167⟩,⟨(R Z2056 u56 56),Z5741,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3002,(R (R Z6656 u44 44) u108 108),Z3002,Z3002⟩⟩,⟨⟨Z455,(R Z4044 u72 72),Z7472,Z455⟩,⟨(R u92 (R u90 Z1432 90) 92),(R (R Z4870 u72 72) u102 102),(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨Z2300,Z5862,Z2300,Z2300⟩,⟨Z3212,(R Z6793 u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z730 15),(R Z4220 u102 102),(R (R (R Z7724 u44 44) u108 108) u116 116),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5150 u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2496,Z6100,Z2496,Z2496⟩,⟨Z3357,(R (R Z6927 u44 44) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,(R (R Z7092 u88 88) u116 116),(R u65 Z63 65)⟩,⟨Z986,(R Z4592 u102 102),Z986,Z986⟩,⟨Z1933,Z5460,Z1933,Z1933⟩,⟨(R u120 Z2781 120),Z6496,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z247,Z3873,(R (R Z7278 u44 44) u108 108),Z247⟩,⟨Z1199,(R Z4772 u72 72),Z1199,Z1199⟩,⟨Z2121,Z5769,Z2121,Z2121⟩,⟨(R u127 Z3049 127),(R (R Z6686 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4092,(R Z7520 u88 88),(R u79 Z545 79)⟩,⟨Z1481,(R Z4899 u72 72),Z1481,Z1481⟩,⟨Z2348,Z5960,Z2348,Z2348⟩,⟨(R u63 Z3235 63),Z6840,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4332,(R (R Z7749 u44 44) u108 108),(R u79 Z751 79)⟩,⟨Z1762,(R Z5173 u78 78),Z1762,Z1762⟩,⟨(R u113 Z2531 113),Z6184,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3451,(R Z6948 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3697,(R Z7170 u116 116),(R u1 Z101 1)⟩,⟨(R Z1072 u86 86),Z4632,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1990,Z5628,Z1990,Z1990⟩,⟨(R u120 Z2899 120),Z6548,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u15 Z314 15),Z3955,(R Z7319 u88 88),(R u15 Z314 15)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z4806 u72 72),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2155,(R Z5797 u102 102),Z2155,Z2155⟩,⟨(R (R Z3118 u108 108) u116 116),Z6724,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u92 Z605 92),(R Z4146 u78 78),(R Z7545 u88 88),(R u92 Z605 92)⟩,⟨(R u22 Z1514 22),(R Z5021 u102 102),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2364,Z6022,Z2364,Z2364⟩,⟨(R u127 Z3257 127),Z6872,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z790 79),Z4428,(R (R Z7782 u44 44) u108 108),(R u79 Z790 79)⟩,⟨Z1814,Z5215,Z1814,Z1814⟩,⟨(R u49 Z2547 49),Z6255,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3496,(R (R Z6987 u44 44) u108 108),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,Z7012,(R u1 Z18 1)⟩,⟨Z917,Z4512,(R Z7830 u116 116),Z917⟩,⟨(R Z1866 u108 108),Z5272,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2636 113),(R (R Z6332 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z176,Z3759,(R Z7211 u88 88),Z176⟩,⟨(R u22 Z1094 22),Z4704,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2035,(R Z5720 u102 102),Z2035,Z2035⟩,⟨(R u113 Z2958 113),Z6608,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z379,(R Z4012 u72 72),Z7434,Z379⟩,⟨(R Z1366 u28 28),(R Z4855 u72 72),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2212 u44 44),Z5833,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3188,Z6763,Z3188,Z3188⟩⟩,⟨⟨Z689,Z4196,Z7696,Z689⟩,⟨(R Z1629 u28 28),(R Z5120 u78 78),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6071,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R u120 Z3299 120) 127),Z6906,(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z7033,Z35⟩,⟨Z966,(R Z4554 u102 102),Z966,Z966⟩,⟨(R Z1919 u102 102),Z5432,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2732 113),(R (R Z6389 u88 88) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3830,Z7255,(R u1 Z207 1)⟩,⟨(R Z1179 u88 88),(R (R Z4751 u72 72) u78 78),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u120 Z2073 120),(R Z5753 u102 102),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u90 Z3007 90),Z6667,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4052 u78 78),(R (R Z7482 u44 44) u108 108),(R Z483 u26 26)⟩,⟨(R u92 (R u90 Z1436 90) 92),(R (R Z4875 u72 72) u102 102),(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨Z2326,Z5871,Z2326,Z2326⟩,⟨Z3217,(R (R (R Z6801 u44 44) u88 88) u108 108),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z735 15),Z4232,(R Z7730 u116 116),(R u15 Z735 15)⟩,⟨Z1723,(R Z5156 u78 78),Z1723,Z1723⟩,⟨Z2504,Z6132,Z2504,Z2504⟩,⟨Z3394,Z6933,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3671,(R (R Z7132 u44 44) u108 108),(R u65 Z67 65)⟩,⟨(R u92 Z1004 92),(R Z4602 u102 102),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z1937,(R Z5473 u102 102),Z1937,Z1937⟩,⟨(R u63 Z2826 63),(R (R Z6514 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u22 Z263 22),Z3878,(R (R Z7286 u44 44) u108 108),(R u22 Z263 22)⟩,⟨Z1248,(R Z4776 u72 72),Z1248,Z1248⟩,⟨Z2133,Z5775,Z2133,Z2133⟩,⟨(R u127 Z3057 127),Z6696,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4104,(R (R (R Z7526 u44 44) u88 88) u108 108),(R u79 Z556 79)⟩,⟨Z1494,(R Z4917 u78 78),Z1494,Z1494⟩,⟨Z2352,(R Z5975 u88 88),Z2352,Z2352⟩,⟨(R u63 Z3242 63),Z6844,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4340,Z7753,(R u79 Z757 79)⟩,⟨Z1786,(R Z5179 u78 78),Z1786,Z1786⟩,⟨(R u113 Z2535 113),Z6196,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3456,(R Z6952 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3704,(R (R Z7183 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u22 Z1078 22),Z4646,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2002,Z5662,Z2002,Z2002⟩,⟨(R u120 (R Z2909 u88 88) 120),Z6555,(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z3978 u72 72) u78 78),Z7361,(R u15 Z320 15)⟩,⟨(R u90 Z1322 90),(R Z4811 u72 72),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2169,(R Z5802 u102 102),Z2169,Z2169⟩,⟨(R u63 Z3128 63),Z6729,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4154 u78 78) u102 102),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u15 Z619 15)⟩,⟨(R u90 Z1527 90),Z5030,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2368,Z6030,Z2368,Z2368⟩,⟨(R u127 Z3261 127),(R (R Z6877 u44 44) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z811,Z4450,(R (R Z7798 u44 44) u108 108),Z811⟩,⟨Z1819,Z5247,Z1819,Z1819⟩,⟨(R u113 Z2572 113),(R Z6294 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3527,Z6991,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,(R (R Z7017 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z926,(R Z4520 u102 102),Z7839,Z926⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5278 u102 102),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R Z2668 u56 56),Z6348,(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨Z187,Z3763,Z7218,Z187⟩,⟨(R u22 Z1101 22),Z4718,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2043,Z5727,Z2043,Z2043⟩,⟨Z2977,Z6622,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z426 1),(R Z4020 u72 72),(R Z7441 u116 116),(R u1 Z426 1)⟩,⟨(R u92 Z1376 92),(R Z4860 u72 72),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2231,Z5845,Z2231,Z2231⟩,⟨Z3196,(R Z6776 u116 116),Z3196,Z3196⟩⟩,⟨⟨Z693,Z4208,Z7708,Z693⟩,⟨(R u92 Z1645 92),(R Z5137 u78 78),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6082 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3319,Z6910,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R Z7054 u88 88),(R u1 Z39 1)⟩,⟨Z971,Z4568,Z971,Z971⟩,⟨Z1925,Z5447,Z1925,Z1925⟩,⟨(R u113 Z2743 113),(R Z6400 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3849,Z7263,(R u65 Z226 65)⟩,⟨(R u22 Z1184 22),(R (R Z4758 u72 72) u78 78),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2104,(R Z5757 u102 102),Z2104,Z2104⟩,⟨(R u90 Z3011 90),(R (R Z6675 u44 44) u108 108),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u90 Z501 90),Z4074,(R (R (R Z7496 u44 44) u88 88) u108 108),(R u90 Z501 90)⟩,⟨(R u92 Z1445 92),(R Z4883 u72 72),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2331,(R Z5898 u88 88),Z2331,Z2331⟩,⟨Z3222,(R (R Z6813 u44 44) u108 108),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z743 79),Z4250,Z7737,(R u79 Z743 79)⟩,⟨Z1736,(R (R Z5160 u78 78) u102 102),Z1736,Z1736⟩,⟨(R u49 Z2522 49),(R (R Z6150 u44 44) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3417,Z6938,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3682,Z7150,(R u65 Z71 65)⟩,⟨(R u22 Z1025 22),(R Z4616 u102 102),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1941,Z5505,Z1941,Z1941⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6520,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3882,Z7296,(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u90 Z1262 90),(R Z4782 u72 72),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2141,Z5785,Z2141,Z2141⟩,⟨Z3068,Z6713,Z3068,Z3068⟩⟩,⟨⟨Z567,Z4120,(R Z7530 u88 88),Z567⟩,⟨Z1499,Z4955,Z1499,Z1499⟩,⟨Z2356,Z5990,Z2356,Z2356⟩,⟨(R u127 Z3249 127),(R (R Z6851 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4354,(R (R Z7761 u44 44) u108 108),(R u15 Z761 15)⟩,⟨Z1797,(R Z5188 u78 78),Z1797,Z1797⟩,⟨(R u113 Z2539 113),Z6212,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3463,(R Z6957 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,Z7193,(R u65 Z127 65)⟩,⟨(R u22 Z1082 22),Z4656,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2016,Z5694,Z2016,Z2016⟩,⟨(R u49 Z2920 49),Z6564,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z344 79),(R Z3983 u72 72),(R (R Z7390 u44 44) u108 108),(R u79 Z344 79)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z4828 u72 72),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2179,(R Z5809 u102 102),Z2179,Z2179⟩,⟨(R u127 Z3151 127),Z6738,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4164 u78 78),(R (R (R (R Z7558 u44 44) u88 88) u108 108) u116 116),(R u15 Z634 15)⟩,⟨(R (R Z1550 u78 78) u86 86),Z5047,(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨Z2380,Z6042,Z2380,Z2380⟩,⟨(R u63 Z3267 63),Z6883,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4472,Z7804,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1825,Z5257,Z1825,Z1825⟩,⟨(R u113 Z2576 113),Z6305,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3538,Z6995,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,Z7021,(R u65 Z26 65)⟩,⟨Z940,Z4532,(R (R (R Z7846 u44 44) u108 108) u116 116),Z940⟩,⟨Z1892,(R Z5284 u102 102),Z1892,Z1892⟩,⟨(R Z2673 u56 56),(R Z6363 u88 88),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨Z191,Z3773,Z7241,Z191⟩,⟨Z1148,(R Z4734 u72 72),Z1148,Z1148⟩,⟨Z2052,Z5736,Z2052,Z2052⟩,⟨(R u90 Z2995 90),Z6628,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4030 u72 72),(R (R Z7448 u44 44) u108 108),(R u65 Z441 65)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R Z4866 u72 72),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R Z2238 u108 108),Z5855,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3202,Z6785,Z3202,Z3202⟩⟩,⟨⟨Z697,Z4212,Z7714,Z697⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5144 u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2477 u44 44),(R Z6090 u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3325,Z6915,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3647,(R Z7085 u88 88),(R u1 Z43 1)⟩,⟨Z977,Z4584,Z977,Z977⟩,⟨Z1929,Z5456,Z1929,Z1929⟩,⟨Z2761,(R (R Z6431 u44 44) u108 108),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z237 65),Z3863,(R (R Z7273 u44 44) u108 108),(R u65 Z237 65)⟩,⟨Z1190,(R (R Z4764 u72 72) u78 78),Z1190,Z1190⟩,⟨Z2112,Z5763,Z2112,Z2112⟩,⟨(R u63 Z3025 63),(R (R (R Z6680 u44 44) u108 108) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4084,(R Z7516 u88 88),(R u15 Z519 15)⟩,⟨Z1465,(R Z4890 u72 72),Z1465,Z1465⟩,⟨Z2343,(R Z5943 u116 116),Z2343,Z2343⟩,⟨Z3226,Z6835,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z747 79),Z4324,(R (R Z7743 u44 44) u108 108),(R u79 Z747 79)⟩,⟨Z1758,(R Z5166 u78 78),Z1758,Z1758⟩,⟨(R u113 Z2527 113),Z6163,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3433,(R Z6943 u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3690,(R (R (R Z7164 u44 44) u108 108) u116 116),(R u1 Z90 1)⟩,⟨Z1063,Z4624,Z1063,Z1063⟩,⟨Z1950,Z5601,Z1950,Z1950⟩,⟨(R u127 Z2849 127),Z6534,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),(R Z3903 u78 78),(R Z7311 u88 88),(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1280,(R Z4802 u72 72),Z1280,Z1280⟩,⟨Z2145,(R Z5792 u102 102),Z2145,Z2145⟩,⟨(R (R Z3094 u28 28) u44 44),Z6720,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4138 u78 78),(R Z7540 u88 88),(R (R Z591 u28 28) u44 44)⟩,⟨Z1504,Z5008,Z1504,Z1504⟩,⟨Z2360,(R (R Z6010 u44 44) u108 108),Z2360,Z2360⟩,⟨(R u127 Z3253 127),(R (R Z6864 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4366,(R Z7766 u116 116),(R u15 Z765 15)⟩,⟨Z1808,Z5211,Z1808,Z1808⟩,⟨(R u49 Z2543 49),Z6219,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3488,Z6983,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z141,Z3737,(R Z7199 u116 116),Z141⟩,⟨(R u22 Z1086 22),Z4672,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2025,Z5711,Z2025,Z2025⟩,⟨(R u113 Z2940 113),Z6578,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z366,(R Z3998 u72 72),(R Z7401 u88 88),Z366⟩,⟨(R u90 Z1331 90),(R Z4839 u72 72),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2183 u108 108),(R Z5816 u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3162 127),Z6748,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4172 u78 78),(R Z7563 u88 88),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5063 u78 78),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2397 u78 78),Z6050,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨(R u63 Z3274 63),Z6890,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4482,(R (R Z7810 u44 44) u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1834,Z5261,Z1834,Z1834⟩,⟨(R u49 Z2597 49),Z6311,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3553,Z6999,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3574,Z7009,(R u1 Z6 1)⟩,⟨(R u90 Z904 90),Z4498,Z7822,(R u90 Z904 90)⟩,⟨Z1851,Z5267,Z1851,Z1851⟩,⟨(R u113 Z2633 113),Z6328,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z161,Z3746,(R Z7206 u88 88),Z161⟩,⟨(R u22 Z1091 22),Z4692,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2031,(R Z5717 u102 102),Z2031,Z2031⟩,⟨(R u113 Z2953 113),Z6586,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z376,(R Z4006 u72 72),(R Z7409 u88 88),Z376⟩,⟨Z1355,(R Z4852 u72 72),Z1355,Z1355⟩,⟨(R Z2188 u108 108),Z5827,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3175,(R (R Z6759 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨Z683,(R Z4186 u78 78),(R (R Z7692 u44 44) u108 108),Z683⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5072 u78 78),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6066,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 (R u120 Z3295 120) 127),Z6901,(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R (R Z7030 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z961,Z4548,Z961,Z961⟩,⟨Z1911,Z5303,Z1911,Z1911⟩,⟨(R u49 Z2719 49),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3800,Z7250,(R u1 Z200 1)⟩,⟨Z1174,(R Z4744 u72 72),Z1174,Z1174⟩,⟨Z2061,Z5743,Z2061,Z2061⟩,⟨Z3003,Z6659,Z3003,Z3003⟩⟩,⟨⟨Z459,(R Z4046 u72 72),(R (R Z7479 u44 44) u108 108),Z459⟩,⟨(R u92 (R u90 Z1433 90) 92),(R (R Z4871 u72 72) u102 102),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2318,Z5864,Z2318,Z2318⟩,⟨Z3213,(R Z6795 u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z731 15),Z4222,(R (R Z7725 u44 44) u108 108),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5151 u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2501 u108 108),(R Z6114 u88 88),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3380,(R Z6929 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3663,(R Z7094 u88 88),(R u65 Z64 65)⟩,⟨Z989,(R Z4596 u102 102),Z989,Z989⟩,⟨Z1934,Z5462,Z1934,Z1934⟩,⟨(R u120 Z2790 120),Z6498,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z256,Z3874,(R (R Z7283 u44 44) u108 108),Z256⟩,⟨(R Z1207 u56 56),(R Z4773 u72 72),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2122,Z5770,Z2122,Z2122⟩,⟨(R u127 Z3050 127),(R (R Z6687 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4096,(R Z7522 u88 88),(R u79 Z550 79)⟩,⟨Z1482,(R Z4910 u78 78),Z1482,Z1482⟩,⟨Z2349,Z5962,Z2349,Z2349⟩,⟨(R u63 Z3237 63),Z6841,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4334 u102 102),Z7750,(R u79 Z752 79)⟩,⟨(R Z1763 u102 102),(R Z5174 u78 78),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2532 113),Z6190,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3452,(R Z6949 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3699,Z7173,(R u1 Z103 1)⟩,⟨(R Z1074 u86 86),Z4634,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1993,Z5643,Z1993,Z1993⟩,⟨(R u120 (R Z2906 u116 116) 120),(R (R Z6550 u44 44) u108 108),(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨(R u15 Z315 15),Z3971,(R (R Z7348 u44 44) u108 108),(R u15 Z315 15)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z4807 u72 72),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2156,(R Z5798 u102 102),Z2156,Z2156⟩,⟨Z3124,(R (R Z6726 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u92 Z608 92),(R Z4148 u78 78),(R (R (R Z7547 u44 44) u88 88) u108 108),(R u92 Z608 92)⟩,⟨(R u22 Z1515 22),(R Z5023 u102 102),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2365,Z6023,Z2365,Z2365⟩,⟨(R u127 Z3258 127),(R (R Z6874 u44 44) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z791 79),Z4432,(R (R (R Z7788 u44 44) u108 108) u116 116),(R u79 Z791 79)⟩,⟨Z1815,Z5218,Z1815,Z1815⟩,⟨(R u49 Z2549 49),(R (R Z6274 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3498,Z6988,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,Z7014,(R u65 Z19 65)⟩,⟨Z922,Z4514,(R (R Z7833 u44 44) u108 108),Z922⟩,⟨(R Z1867 u116 116),Z5273,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2645 u116 116),Z6335,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z177,Z3760,(R (R Z7212 u88 88) u116 116),Z177⟩,⟨(R u22 Z1095 22),Z4706,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2037,(R Z5721 u102 102),Z2037,Z2037⟩,⟨Z2961,(R (R Z6611 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨Z406,(R (R Z4014 u72 72) u102 102),Z7437,Z406⟩,⟨(R u92 Z1369 92),(R Z4857 u72 72),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R Z2214 u44 44),Z5834,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3190,Z6764,Z3190,Z3190⟩⟩,⟨⟨Z690,Z4202,(R (R Z7700 u44 44) u108 108),Z690⟩,⟨Z1630,(R Z5127 u78 78),Z1630,Z1630⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6075,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3300 127),Z6907,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,(R Z7034 u116 116),(R u1 Z36 1)⟩,⟨Z967,(R Z4556 u102 102),Z967,Z967⟩,⟨(R Z1920 u102 102),Z5436,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2733 113),(R (R Z6390 u88 88) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3842,Z7256,(R u1 Z213 1)⟩,⟨(R Z1180 u88 88),(R (R Z4753 u72 72) u78 78),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z5754 u102 102),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨Z3008,Z6668,Z3008,Z3008⟩⟩,⟨⟨(R Z484 u26 26),Z4054,(R Z7486 u116 116),(R Z484 u26 26)⟩,⟨(R u92 Z1437 92),(R Z4876 u72 72),(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨Z2327,Z5879,Z2327,Z2327⟩,⟨Z3218,(R (R Z6803 u88 88) u116 116),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z737 15),Z4234,Z7733,(R u15 Z737 15)⟩,⟨Z1733,(R (R Z5157 u78 78) u102 102),Z1733,Z1733⟩,⟨(R Z2505 u108 108),Z6134,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3395,Z6935,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,(R (R Z7140 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R u92 Z1010 92),(R Z4604 u102 102),(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z1938,(R Z5477 u102 102),Z1938,Z1938⟩,⟨(R Z2829 u56 56),(R (R Z6515 u44 44) u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u22 Z267 22),Z3879,(R Z7290 u116 116),(R u22 Z267 22)⟩,⟨(R Z1257 u26 26),(R Z4777 u72 72),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2134,Z5778,Z2134,Z2134⟩,⟨(R u127 Z3061 127),Z6700,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4108,(R Z7527 u88 88),(R u79 Z557 79)⟩,⟨Z1495,Z4922,Z1495,Z1495⟩,⟨Z2353,Z5978,Z2353,Z2353⟩,⟨(R u63 Z3244 63),(R Z6845 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z758,Z4344,(R (R Z7754 u44 44) u108 108),Z758⟩,⟨Z1788,(R Z5181 u78 78),Z1788,Z1788⟩,⟨(R u113 Z2536 113),Z6203,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3458,(R (R (R Z6954 u44 44) u88 88) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3706,(R Z7185 u116 116),(R u65 Z117 65)⟩,⟨(R u22 Z1079 22),Z4648,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2004,(R Z5676 u102 102),Z2004,Z2004⟩,⟨(R u120 (R (R Z2910 u88 88) u116 116) 120),Z6556,(R u120 (R (R Z2910 u88 88) u116 116) 120),(R u120 (R (R Z2910 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z3980 u72 72) u78 78),(R (R Z7378 u44 44) u108 108),(R u79 Z340 79)⟩,⟨(R u90 Z1324 90),(R Z4812 u72 72),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2170,(R Z5803 u102 102),Z2170,Z2170⟩,⟨(R u63 Z3137 63),Z6731,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4156 u78 78) u102 102),(R Z7553 u88 88),(R u15 Z620 15)⟩,⟨Z1530,Z5032,Z1530,Z1530⟩,⟨Z2369,Z6031,Z2369,Z2369⟩,⟨(R u127 Z3263 127),Z6879,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4456,Z7799,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1821,Z5248,Z1821,Z1821⟩,⟨(R u113 Z2573 113),(R Z6296 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3528,Z6992,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,Z7018,(R u65 Z23 65)⟩,⟨Z934,Z4522,(R (R (R Z7843 u44 44) u108 108) u116 116),Z934⟩,⟨Z1871,(R Z5280 u102 102),Z1871,Z1871⟩,⟨(R Z2670 u56 56),(R Z6350 u88 88),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R Z188 u72 72),Z3764,Z7219,(R Z188 u72 72)⟩,⟨Z1129,Z4720,Z1129,Z1129⟩,⟨Z2045,Z5728,Z2045,Z2045⟩,⟨(R Z2989 u26 26),Z6623,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4022 u72 72),Z7442,(R u65 Z434 65)⟩,⟨Z1381,(R Z4861 u72 72),Z1381,Z1381⟩,⟨Z2235,Z5849,Z2235,Z2235⟩,⟨Z3198,(R Z6779 u88 88),Z3198,Z3198⟩⟩,⟨⟨Z694,Z4209,(R Z7709 u116 116),Z694⟩,⟨(R Z1656 u88 88),(R Z5138 u78 78),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2454,(R (R Z6083 u44 44) u108 108),Z2454,Z2454⟩,⟨Z3320,(R (R Z6912 u44 44) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R (R Z7063 u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z973,Z4572,Z973,Z973⟩,⟨Z1926,Z5450,Z1926,Z1926⟩,⟨(R u113 Z2744 113),Z6408,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R (R Z7267 u44 44) u108 108),(R u65 Z227 65)⟩,⟨(R u22 Z1185 22),(R (R (R Z4759 u72 72) u78 78) u102 102),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2107,(R Z5759 u102 102),Z2107,Z2107⟩,⟨Z3012,(R (R Z6676 u44 44) u108 108),Z3012,Z3012⟩⟩,⟨⟨(R Z507 u78 78),Z4076,(R (R Z7498 u88 88) u116 116),(R Z507 u78 78)⟩,⟨Z1447,(R Z4884 u72 72),Z1447,Z1447⟩,⟨Z2338,Z5915,Z2338,Z2338⟩,⟨Z3223,Z6829,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z744 79),Z4318,(R Z7738 u116 116),(R u79 Z744 79)⟩,⟨Z1737,(R (R Z5161 u78 78) u102 102),Z1737,Z1737⟩,⟨(R u49 Z2524 49),(R (R Z6151 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3418,Z6939,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z87,Z3684,Z7151,Z87⟩,⟨(R u22 Z1027 22),(R Z4618 u102 102),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1942,Z5591,Z1942,Z1942⟩,⟨(R u127 (R u120 Z2841 120) 127),(R Z6522 u116 116),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3883,(R Z7307 u88 88),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R u90 Z1267 90),(R Z4783 u72 72),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2142,(R Z5789 u102 102),Z2142,Z2142⟩,⟨Z3071,Z6714,Z3071,Z3071⟩⟩,⟨⟨(R Z587 u44 44),(R Z4122 u78 78),(R Z7532 u88 88),(R Z587 u44 44)⟩,⟨Z1500,Z4992,Z1500,Z1500⟩,⟨Z2357,Z5992,Z2357,Z2357⟩,⟨(R u127 Z3250 127),(R Z6853 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4356,(R (R Z7762 u44 44) u108 108),(R u15 Z762 15)⟩,⟨Z1798,(R Z5189 u78 78),Z1798,Z1798⟩,⟨(R u113 Z2540 113),(R (R Z6214 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3464,(R Z6958 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,Z7195,(R u65 Z128 65)⟩,⟨(R u22 Z1083 22),Z4658,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2019,(R Z5708 u102 102),Z2019,Z2019⟩,⟨(R u49 Z2921 49),Z6566,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z346 79),(R Z3984 u72 72),(R (R Z7391 u44 44) u108 108),(R u79 Z346 79)⟩,⟨(R u92 (R u90 Z1328 90) 92),(R (R Z4829 u72 72) u102 102),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨Z2180,(R Z5810 u102 102),Z2180,Z2180⟩,⟨(R u127 Z3152 127),Z6742,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4166 u78 78),(R (R (R Z7559 u44 44) u88 88) u108 108),(R u79 Z656 79)⟩,⟨Z1553,(R Z5058 u78 78),Z1553,Z1553⟩,⟨Z2386,Z6043,Z2386,Z2386⟩,⟨(R u63 Z3268 63),Z6884,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4476,Z7806,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1828,Z5258,Z1828,Z1828⟩,⟨(R u113 Z2577 113),Z6307,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3540,(R (R Z6996 u44 44) u108 108),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R (R Z7022 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z941,Z4534,(R (R (R Z7847 u44 44) u108 108) u116 116),Z941⟩,⟨Z1893,Z5288,Z1893,Z1893⟩,⟨Z2700,(R Z6364 u88 88),Z2700,Z2700⟩⟩,⟨⟨(R Z192 u72 72),Z3774,(R (R Z7243 u44 44) u108 108),(R Z192 u72 72)⟩,⟨Z1153,(R Z4736 u72 72),Z1153,Z1153⟩,⟨(R Z2053 u56 56),Z5737,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2997,(R (R Z6636 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z447 65),(R Z4032 u72 72),Z7454,(R u65 Z447 65)⟩,⟨(R u92 (R u90 Z1423 90) 92),(R Z4867 u72 72),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R Z2240 u108 108),Z5856,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3203,(R (R Z6788 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z726 15),Z4214,(R (R Z7718 u44 44) u108 108),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5147 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2478,Z6094,Z2478,Z2478⟩,⟨Z3327,Z6917,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R Z7088 u88 88),(R u1 Z44 1)⟩,⟨Z980,Z4586,Z980,Z980⟩,⟨Z1930,Z5457,Z1930,Z1930⟩,⟨(R u22 Z2762 22),(R (R Z6432 u44 44) u108 108),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u65 Z238 65),Z3864,Z7274,(R u65 Z238 65)⟩,⟨(R u22 Z1193 22),(R (R Z4767 u72 72) u78 78),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2113,Z5764,Z2113,Z2113⟩,⟨(R u63 Z3036 63),(R (R Z6682 u44 44) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4086 u102 102),(R (R (R Z7517 u44 44) u88 88) u108 108),(R u15 Z531 15)⟩,⟨Z1470,(R Z4892 u72 72),Z1470,Z1470⟩,⟨Z2344,Z5947,Z2344,Z2344⟩,⟨Z3229,Z6837,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z748 79),Z4326,Z7744,(R u79 Z748 79)⟩,⟨(R Z1759 u102 102),(R Z5167 u78 78),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2528 113),Z6168,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3434,Z6944,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3691,(R (R Z7165 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z1064,Z4626,Z1064,Z1064⟩,⟨Z1977,Z5604,Z1977,Z1977⟩,⟨(R u127 Z2850 127),Z6535,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z300,Z3915,(R (R (R Z7315 u44 44) u88 88) u108 108),Z300⟩,⟨Z1287,(R Z4803 u72 72),Z1287,Z1287⟩,⟨Z2146,(R Z5794 u102 102),Z2146,Z2146⟩,⟨(R (R Z3096 u28 28) u44 44),Z6721,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u92 Z594 92),(R Z4140 u78 78),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u92 Z594 92)⟩,⟨(R u22 Z1508 22),(R Z5012 u102 102),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2361,(R (R Z6011 u44 44) u108 108),Z2361,Z2361⟩,⟨(R u127 Z3254 127),(R Z6866 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4422,(R Z7767 u116 116),(R u15 Z766 15)⟩,⟨Z1809,Z5212,Z1809,Z1809⟩,⟨(R u49 Z2544 49),Z6220,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3489,Z6984,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z146,Z3739,Z7200,Z146⟩,⟨(R u22 Z1087 22),Z4676,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2027,Z5712,Z2027,Z2027⟩,⟨(R u113 Z2943 113),Z6579,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z369,(R Z4000 u72 72),(R Z7403 u88 88),Z369⟩,⟨(R u90 Z1333 90),(R Z4841 u72 72),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2184 u108 108),Z5817,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3163 127),Z6749,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4174 u78 78),(R (R Z7565 u88 88) u116 116),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5064 u78 78) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2398 u78 78) u102 102),Z6058,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u127 Z3291 127),Z6891,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z864,Z4484,(R (R Z7811 u44 44) u108 108),Z864⟩,⟨Z1837,Z5262,Z1837,Z1837⟩,⟨(R u49 Z2598 49),Z6312,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3555,Z7000,Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,Z7010,(R u1 Z8 1)⟩,⟨(R u90 Z905 90),Z4500,(R (R (R Z7824 u44 44) u108 108) u116 116),(R u90 Z905 90)⟩,⟨Z1857,(R Z5268 u102 102),Z1857,Z1857⟩,⟨(R u113 Z2634 113),(R (R Z6330 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z164,Z3756,(R Z7208 u88 88),Z164⟩,⟨(R u22 Z1092 22),Z4694,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2032,(R Z5718 u102 102),Z2032,Z2032⟩,⟨(R u113 Z2955 113),Z6587,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z377,(R Z4008 u72 72),(R Z7410 u88 88),Z377⟩,⟨Z1356,(R Z4853 u72 72),Z1356,Z1356⟩,⟨Z2189,Z5828,Z2189,Z2189⟩,⟨Z3177,(R Z6761 u116 116),Z3177,Z3177⟩⟩,⟨⟨Z686,(R Z4188 u78 78),Z7693,Z686⟩,⟨Z1606,(R Z5091 u78 78),Z1606,Z1606⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6067,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3296 127),Z6902,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R Z7031 u116 116),(R u65 Z32 65)⟩,⟨Z964,Z4550,Z964,Z964⟩,⟨Z1917,Z5308,Z1917,Z1917⟩,⟨(R u113 Z2727 113),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3820,(R (R Z7252 u44 44) u108 108),(R u1 Z201 1)⟩,⟨(R Z1176 u88 88),(R Z4745 u72 72),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u120 Z2062 120),Z5748,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u90 Z3004 90),Z6660,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z463,(R Z4048 u72 72),(R (R (R Z7480 u44 44) u108 108) u116 116),Z463⟩,⟨(R u92 (R u90 Z1434 90) 92),(R (R Z4872 u72 72) u102 102),(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨Z2319,Z5865,Z2319,Z2319⟩,⟨Z3214,(R Z6796 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z732 15),Z4228,(R (R Z7726 u44 44) u108 108),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5152 u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2502 u108 108),Z6130,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3392,Z6930,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R (R Z7123 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u92 Z998 92),(R Z4598 u102 102),(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z1935,Z5463,Z1935,Z1935⟩,⟨(R (R Z2804 u86 86) u102 102),Z6504,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u22 Z261 22),Z3875,(R (R (R Z7284 u44 44) u108 108) u116 116),(R u22 Z261 22)⟩,⟨Z1235,(R Z4774 u72 72),Z1235,Z1235⟩,⟨Z2130,Z5773,Z2130,Z2130⟩,⟨(R u127 Z3051 127),(R (R Z6688 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4098,(R Z7523 u88 88),(R u79 Z551 79)⟩,⟨Z1490,(R Z4913 u78 78),Z1490,Z1490⟩,⟨Z2350,Z5963,Z2350,Z2350⟩,⟨(R u63 Z3238 63),Z6842,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4336 u102 102),(R Z7751 u116 116),(R u79 Z754 79)⟩,⟨Z1765,(R Z5177 u78 78),Z1765,Z1765⟩,⟨(R u113 Z2533 113),Z6192,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3454,(R Z6950 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3701,(R Z7174 u88 88),(R u1 Z104 1)⟩,⟨Z1075,Z4636,Z1075,Z1075⟩,⟨Z1996,Z5653,Z1996,Z1996⟩,⟨(R u120 (R (R Z2907 u88 88) u116 116) 120),(R (R Z6551 u44 44) u108 108),(R u120 (R (R Z2907 u88 88) u116 116) 120),(R u120 (R (R Z2907 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u15 Z317 15),(R Z3974 u72 72),Z7351,(R u15 Z317 15)⟩,⟨(R u90 Z1319 90),(R Z4808 u72 72),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2167,(R Z5800 u102 102),Z2167,Z2167⟩,⟨(R u63 Z3126 63),Z6727,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4150 u78 78),(R (R Z7549 u88 88) u116 116),(R Z613 u108 108)⟩,⟨Z1516,(R Z5024 u102 102),Z1516,Z1516⟩,⟨Z2366,Z6026,Z2366,Z2366⟩,⟨(R u127 Z3259 127),(R (R (R Z6875 u44 44) u108 108) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4436 u102 102),(R (R Z7789 u44 44) u108 108),(R u79 Z794 79)⟩,⟨Z1817,Z5220,Z1817,Z1817⟩,⟨(R u49 Z2550 49),(R (R Z6275 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3500,(R Z6989 u116 116),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,Z7015,(R u65 Z20 65)⟩,⟨Z924,Z4516,(R (R (R Z7834 u44 44) u108 108) u116 116),Z924⟩,⟨(R (R Z1868 u108 108) u116 116),Z5276,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2656,Z6336,Z2656,Z2656⟩⟩,⟨⟨Z182,Z3761,(R Z7213 u88 88),Z182⟩,⟨(R u22 Z1096 22),Z4708,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2039,(R Z5723 u102 102),Z2039,Z2039⟩,⟨Z2965,(R (R Z6612 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4016 u72 72) u102 102),(R (R Z7439 u44 44) u108 108),(R u1 Z414 1)⟩,⟨(R u92 Z1371 92),(R Z4858 u72 72),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2229,Z5839,Z2229,Z2229⟩,⟨Z3194,(R Z6765 u88 88),Z3194,Z3194⟩⟩,⟨⟨Z691,Z4204,Z7706,Z691⟩,⟨(R Z1631 u28 28),(R Z5128 u78 78),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6079,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3317,Z6908,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,Z7036,(R u1 Z37 1)⟩,⟨Z969,Z4560,Z969,Z969⟩,⟨(R Z1922 u102 102),Z5439,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2738 113),(R (R Z6391 u88 88) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3847,Z7258,(R u65 Z221 65)⟩,⟨Z1181,(R (R Z4756 u72 72) u78 78),Z1181,Z1181⟩,⟨Z2083,(R Z5755 u102 102),Z2083,Z2083⟩,⟨(R u90 Z3009 90),Z6672,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u90 Z488 90),Z4062,(R Z7490 u88 88),(R u90 Z488 90)⟩,⟨(R u92 Z1439 92),(R Z4878 u72 72),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2328,Z5883,Z2328,Z2328⟩,⟨Z3220,(R Z6804 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z741 15),Z4238,Z7734,(R u15 Z741 15)⟩,⟨Z1734,(R (R Z5158 u78 78) u102 102),Z1734,Z1734⟩,⟨(R u49 Z2509 49),Z6139,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,Z6936,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,(R (R Z7147 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z4606 u102 102),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z1939,Z5484,Z1939,Z1939⟩,⟨(R u127 (R u120 Z2834 120) 127),(R (R Z6516 u44 44) u108 108),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨Z269,Z3880,(R Z7291 u116 116),Z269⟩,⟨(R Z1259 u26 26),(R Z4779 u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2135,Z5779,Z2135,Z2135⟩,⟨(R u127 Z3062 127),(R Z6706 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z562,Z4116,(R (R Z7528 u88 88) u116 116),Z562⟩,⟨Z1496,Z4926,Z1496,Z1496⟩,⟨Z2354,Z5985,Z2354,Z2354⟩,⟨(R u63 Z3247 63),Z6846,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4348,(R (R Z7759 u44 44) u108 108),(R u15 Z759 15)⟩,⟨Z1789,(R Z5183 u78 78),Z1789,Z1789⟩,⟨(R u113 Z2537 113),Z6204,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3460,(R Z6955 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R Z7188 u88 88),(R u65 Z118 65)⟩,⟨(R u22 Z1080 22),Z4650,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2009,Z5683,Z2009,Z2009⟩,⟨(R u120 (R (R Z2911 u88 88) u116 116) 120),(R Z6558 u116 116),(R u120 (R (R Z2911 u88 88) u116 116) 120),(R u120 (R (R Z2911 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3981 u72 72),(R (R Z7388 u44 44) u108 108),(R u79 Z341 79)⟩,⟨(R u92 (R u90 Z1325 90) 92),(R Z4826 u72 72),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨Z2171,(R Z5806 u102 102),Z2171,Z2171⟩,⟨(R u63 Z3139 63),(R Z6734 u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4158 u78 78),(R Z7556 u88 88),(R u15 Z621 15)⟩,⟨(R u90 Z1533 90),Z5043,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2375,Z6034,Z2375,Z2375⟩,⟨Z3264,Z6880,Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4466,Z7801,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1822,(R Z5249 u102 102),Z1822,Z1822⟩,⟨(R u113 Z2574 113),Z6298,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3531,Z6993,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R Z7019 u116 116),(R u65 Z24 65)⟩,⟨Z935,Z4524,(R (R Z7844 u44 44) u108 108),Z935⟩,⟨Z1873,(R Z5281 u102 102),Z1873,Z1873⟩,⟨Z2671,(R Z6360 u88 88),Z2671,Z2671⟩⟩,⟨⟨(R Z189 u72 72),Z3765,Z7220,(R Z189 u72 72)⟩,⟨Z1130,Z4732,Z1130,Z1130⟩,⟨Z2048,Z5733,Z2048,Z2048⟩,⟨(R Z2990 u26 26),Z6624,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4024 u72 72),Z7443,(R u65 Z437 65)⟩,⟨Z1393,(R Z4863 u72 72),Z1393,Z1393⟩,⟨(R Z2236 u108 108),Z5852,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3200,Z6782,Z3200,Z3200⟩⟩,⟨⟨Z695,Z4210,Z7710,Z695⟩,⟨Z1659,(R (R Z5139 u78 78) u102 102),Z1659,Z1659⟩,⟨(R Z2475 u44 44),(R (R Z6084 u44 44) u108 108),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3323,Z6913,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,Z7071,(R u1 Z41 1)⟩,⟨Z974,Z4574,Z974,Z974⟩,⟨Z1927,Z5454,Z1927,Z1927⟩,⟨(R u113 Z2745 113),Z6412,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3860,Z7268,(R u65 Z232 65)⟩,⟨Z1187,(R (R Z4761 u72 72) u78 78),Z1187,Z1187⟩,⟨Z2108,(R Z5760 u102 102),Z2108,Z2108⟩,⟨Z3018,(R (R (R Z6678 u44 44) u108 108) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z512,Z4080,(R Z7512 u88 88),Z512⟩,⟨Z1452,(R Z4885 u72 72),Z1452,Z1452⟩,⟨Z2339,(R (R Z5934 u44 44) u108 108),Z2339,Z2339⟩,⟨Z3224,Z6831,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z745 79),Z4320,Z7740,(R u79 Z745 79)⟩,⟨Z1753,(R (R Z5163 u78 78) u102 102),Z1753,Z1753⟩,⟨(R u113 Z2525 113),(R (R Z6152 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3420,(R (R Z6941 u44 44) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3686,(R (R Z7158 u44 44) u108 108),Z88⟩,⟨(R u22 Z1031 22),(R Z4620 u102 102),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1943,Z5598,Z1943,Z1943⟩,⟨(R u127 Z2846 127),Z6527,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),Z3885,(R Z7309 u88 88),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102)⟩,⟨(R u90 Z1268 90),(R Z4800 u72 72),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2143,(R Z5790 u102 102),Z2143,Z2143⟩,⟨Z3073,Z6716,Z3073,Z3073⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4130 u78 78),(R (R (R Z7534 u44 44) u88 88) u108 108),(R (R Z588 u28 28) u44 44)⟩,⟨(R u22 Z1502 22),Z5002,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2358,Z5994,Z2358,Z2358⟩,⟨(R u127 Z3251 127),(R (R Z6858 u44 44) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4362,Z7764,(R u15 Z763 15)⟩,⟨Z1799,Z5209,Z1799,Z1799⟩,⟨Z2541,(R (R Z6215 u44 44) u108 108),Z2541,Z2541⟩,⟨Z3465,Z6960,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R (R Z7197 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R u22 Z1084 22),Z4660,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2022,Z5709,Z2022,Z2022⟩,⟨(R u49 Z2930 49),Z6568,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z349 u72 72),(R Z3990 u72 72),(R Z7398 u88 88),(R Z349 u72 72)⟩,⟨(R u92 (R u90 Z1329 90) 92),(R Z4834 u72 72),(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨Z2181,(R Z5812 u102 102),Z2181,Z2181⟩,⟨(R u127 Z3153 127),(R (R Z6743 u44 44) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4168 u78 78),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5061 u78 78),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2395 u102 102),(R Z6046 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3270 63),Z6886,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4478 u102 102),Z7807,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1830,(R Z5259 u102 102),Z1830,Z1830⟩,⟨Z2594,Z6308,Z2594,Z2594⟩,⟨Z3542,Z6997,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,(R (R Z7027 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z948,Z4536,(R (R Z7848 u44 44) u108 108),Z948⟩,⟨Z1894,Z5293,Z1894,Z1894⟩,⟨(R u49 Z2701 49),(R Z6372 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3793,Z7244,(R Z193 u72 72)⟩,⟨Z1154,(R Z4740 u72 72),Z1154,Z1154⟩,⟨(R Z2054 u56 56),Z5738,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u90 Z2998 90),(R (R Z6654 u44 44) u108 108),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4034 u72 72),Z7464,(R u65 Z450 65)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R (R Z4868 u72 72) u102 102),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2241,Z5858,Z2241,Z2241⟩,⟨Z3208,Z6789,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z727 15),Z4216,Z7722,(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5148 u78 78) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2479 u44 44),Z6095,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3351,(R Z6918 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,(R (R (R Z7090 u44 44) u88 88) u108 108),(R u1 Z45 1)⟩,⟨Z982,Z4588,Z982,Z982⟩,⟨Z1931,Z5458,Z1931,Z1931⟩,⟨(R u22 Z2772 22),Z6444,(R u22 Z2772 22),(R u22 Z2772 22)⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R Z7275 u116 116),(R u65 Z239 65)⟩,⟨(R u22 Z1194 22),(R Z4769 u72 72),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2115,Z5767,Z2115,Z2115⟩,⟨(R u63 Z3037 63),(R (R Z6683 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4088 u102 102),(R Z7518 u88 88),(R u79 Z539 79)⟩,⟨Z1471,(R Z4893 u72 72),Z1471,Z1471⟩,⟨Z2345,Z5954,Z2345,Z2345⟩,⟨(R u63 Z3232 63),Z6838,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4328,Z7746,(R u79 Z749 79)⟩,⟨(R Z1760 u102 102),(R Z5168 u78 78),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2529 113),(R Z6178 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3437,Z6945,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3692,(R (R Z7166 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R Z1070 u86 86),Z4628,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1978,Z5607,Z1978,Z1978⟩,⟨(R u127 Z2852 127),Z6539,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3927,(R Z7316 u88 88),(R u15 Z308 15)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R (R Z4804 u72 72) u102 102),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2153,(R Z5795 u102 102),Z2153,Z2153⟩,⟨(R u92 Z3101 92),Z6722,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u92 Z599 92),(R Z4142 u78 78),(R Z7542 u88 88),(R u92 Z599 92)⟩,⟨(R u22 Z1509 22),Z5013,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2362,(R (R Z6012 u44 44) u108 108),Z2362,Z2362⟩,⟨(R u127 Z3255 127),(R (R Z6869 u44 44) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4424,Z7768,(R u15 Z767 15)⟩,⟨Z1812,(R Z5213 u102 102),Z1812,Z1812⟩,⟨(R u49 Z2545 49),(R Z6222 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3493,Z6985,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z158,Z3741,(R Z7202 u88 88),Z158⟩,⟨(R u22 Z1088 22),Z4678,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2028,Z5713,Z2028,Z2028⟩,⟨(R u113 Z2946 113),(R (R Z6582 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z372,(R Z4001 u72 72),(R Z7404 u88 88),Z372⟩,⟨(R u90 Z1334 90),(R Z4849 u72 72),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2185 u108 108),Z5819,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3164 127),(R Z6750 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4176 u78 78),(R Z7630 u116 116),(R Z669 u78 78)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5066 u78 78),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2399 u78 78) u102 102),Z6059,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨(R u127 (R u120 Z3292 120) 127),Z6893,(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨(R u22 Z876 22),Z4488,Z7814,(R u22 Z876 22)⟩,⟨(R Z1843 u44 44),Z5263,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2607 49),Z6314,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3560,(R (R Z7004 u44 44) u108 108),Z3560,Z3560⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29129 ok29129)
