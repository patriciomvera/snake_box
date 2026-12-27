import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s33252 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 666609716033650700) (lf 57349)) (node (lf 2214830097) (lf 1080963977066709046) (lf 990902974870536260) (lf 2214830097)) (node (lf 1153027620231151776) (lf 783718697226567720) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16980484331) (lf 1004396184787566604) (lf 16980484331) (lf 16980484331))) (node (node (lf 2885804043) (lf 3342697) (lf 747678906567671828) (lf 2885804043)) (node (lf 101716168335525) (lf 1135043458626453624) (lf 101716168335525) (lf 101716168335525)) (node (lf 63228026200147) (lf 14362001452) (lf 63228026200147) (lf 63228026200147)) (node (lf 1135043461982863588) (lf 860288694903832612) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161191059) (lf 878294296514854936) (lf 6936777502612443775012) (lf 14161191059)) (node (lf 7583670313) (lf 7896071233846752313360) (lf 7583670313) (lf 7583670313)) (node (lf 1810525) (lf 9150449847353957941294) (lf 1810525) (lf 1810525)) (node (lf 139105067245757) (lf 122606955855914) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6107389979) (lf 1335340) (lf 8707691958588081111082) (lf 6107389979)) (node (lf 864792845495894168) (lf 927825091759816728) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1990851) (lf 7600923351756606799930) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 134148203995204) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597575) (lf 3195211) (lf 6272640659568023879692) (lf 1597575)) (node (lf 15100813457) (lf 981890282822516800) (lf 134148203872326) (lf 15100813457)) (node (lf 56630687883271) (lf 783718699776720936) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943791) (lf 122604942393356) (lf 16040943791) (lf 16040943791))) (node (node (lf 24740957921293) (lf 3539321) (lf 9002839851673342902292) (lf 24740957921293)) (node (lf 1053944578863022218) (lf 8855139796094808195088) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132995625029) (lf 1008908577555300396) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880247) (lf 90166329475108) (lf 16577880247) (lf 16577880247))) (node (node (lf 702645114753925252) (lf 1116999920173121560) (lf 7748479277853414228004) (lf 702645114753925252)) (node (lf 11289920815357025861650) (lf 8855419019271705673744) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709890977949) (lf 119858981978166) (lf 123709890977949) (lf 123709890977949)) (node (lf 9335178535360133824700) (lf 122607492726834) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 51129237020685) (lf 131952334995500) (lf 8117414167024857743410) (lf 51129237020685)) (node (lf 138001394393259) (lf 9150666008041444212760) (lf 138001394393259) (lf 138001394393259)) (node (lf 15906676901) (lf 9298167925027583557696) (lf 15906676901) (lf 15906676901)) (node (lf 3490073) (lf 134155384815686) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1351813) (lf 3539285) (lf 828739304229896204) (lf 1351813)) (node (lf 10773348923200854310916) (lf 1080977173353726030) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15906611403) (lf 7084369471799921393704) (lf 15906611403) (lf 15906611403)) (node (lf 140753663541484) (lf 1004396185324437524) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3154255887) (lf 13086916643) (lf 990873288056635412) (lf 3154255887)) (node (lf 7315365933) (lf 927820693310373904) (lf 7315365933) (lf 7315365933)) (node (lf 12618104422856248672326) (lf 119852807913516) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249018041) (lf 860285396503117862) (lf 17249018041) (lf 17249018041))) (node (node (lf 12282159251) (lf 981874339434151964) (lf 8707773020082839044132) (lf 12282159251)) (node (lf 93696104730989123407855654) (lf 7600815246673852039192) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827023) (lf 13825114190) (lf 1827023) (lf 1827023)) (node (lf 2023647) (lf 105015977476156) (lf 2023647) (lf 2023647))) (node (node (lf 121508719730837) (lf 12215148598) (lf 1062950674377506872) (lf 121508719730837)) (node (lf 68723839311917) (lf 1134992876326191132) (lf 68723839311917) (lf 68723839311917)) (node (lf 66528037642341) (lf 9298167932724164952142) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260709) (lf 14966128720) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1187975) (lf 3408225) (lf 1062926485121794060) (lf 1187975)) (node (lf 6715398561535624495238) (lf 1080981571400237142) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131405532717199) (lf 8855401018067335692328) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880275) (lf 1004423673115541524) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140973581) (lf 864780748316999696) (lf 7453232293481722200100) (lf 1140973581)) (node (lf 1071961176664260774) (lf 102264245534736) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51133398278171) (lf 100067235512366) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846315739) (lf 1098983323579875366) (lf 16846315739) (lf 16846315739))) (node (node (lf 10268893333) (lf 819747502097350696) (lf 846767993974652966) (lf 10268893333)) (node (lf 66524816023607) (lf 95667712540696) (lf 66524816023607) (lf 66524816023607)) (node (lf 843811) (lf 136353804124246) (lf 843811) (lf 843811)) (node (lf 8657838145) (lf 122609103093828) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319067) (lf 15033983072) (lf 1062952873400762428) (lf 1319067)) (node (lf 532543) (lf 8264979100320919928860) (lf 532543) (lf 532543)) (node (lf 15906726059) (lf 9298239996915272777818) (lf 15906726059) (lf 15906726059)) (node (lf 3195187) (lf 1062970465587028060) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 90119) (lf 3178821) (lf 6125057699778824273932) (lf 90119)) (node (lf 4362346521) (lf 927843788759089210) (lf 120952453726276) (lf 4362346521)) (node (lf 581699) (lf 864783491727196200) (lf 581699) (lf 581699)) (node (lf 16980484325) (lf 1004403881369075724) (lf 16980484325) (lf 16980484325))) (node (node (lf 5033517067) (lf 3309933) (lf 6789167512429386874900) (lf 5033517067)) (node (lf 101166412513444) (lf 83572547584016) (lf 101166412513444) (lf 101166412513444)) (node (lf 102158438002440724053245970) (lf 16643981356) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 138555110105316) (lf 846766896274964516) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 14161240211) (lf 10939990040) (lf 828752495953510436) (lf 14161240211)) (node (lf 4362412049) (lf 9150449830861283524624) (lf 4362412049) (lf 4362412049)) (node (lf 68725718605909) (lf 1080959575597416494) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719085) (lf 860288695843356722) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698127515) (lf 107214597963820) (lf 7453331375972059414570) (lf 14698127515)) (node (lf 9150449853405433495704) (lf 9298086838244058185752) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1876069) (lf 9298239979323086733370) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 6375997510) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3457359) (lf 8707610877302113878028) (lf 1335443)) (node (lf 319523) (lf 1135012670153392192) (lf 9002956974950468698186) (lf 319523)) (node (lf 12027736550504384708614) (lf 9297942731852075089960) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8855513644349823500462) (lf 990868890211549196) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887652997285959254020) (lf 3391869) (lf 81368558632980) (lf 9887652997285959254020)) (node (lf 3020251149) (lf 6715371526736136437776) (lf 3020251149) (lf 3020251149)) (node (lf 46734814781461) (lf 105558753935404) (lf 46734814781461) (lf 46734814781461)) (node (lf 9150697582724241866934) (lf 990896932388569124) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85771907383428) (lf 783715955829489692) (lf 90164651655204) (lf 85771907383428)) (node (lf 133603213598867) (lf 9150666003643397701648) (lf 133603213598867) (lf 133603213598867)) (node (lf 15101304989) (lf 105565599039546) (lf 15101304989) (lf 15101304989)) (node (lf 974943) (lf 1099000916571226162) (lf 974943) (lf 974943))) (node (node (lf 85837127663781805736280084) (lf 11678277678) (lf 846777889579302968) (lf 85837127663781805736280084)) (node (lf 9224227824150620029098) (lf 7084306414808068325404) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7449944167) (lf 963883575726997582) (lf 7449944167) (lf 7449944167)) (node (lf 3440925) (lf 990902975072010314) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1105927) (lf 3490135) (lf 846753700457709580) (lf 1105927)) (node (lf 1026913085091496068) (lf 119852807913507) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15839494346) (lf 9150404808059149271080) (lf 15839494346) (lf 15839494346)) (node (lf 17181843692) (lf 860290892853379092) (lf 17181843692) (lf 17181843692))) (node (node (lf 5301985295) (lf 878294295977984016) (lf 8117513229723985657876) (lf 5301985295)) (node (lf 59926403915789) (lf 1080943082922672144) (lf 59926403915789) (lf 59926403915789)) (node (lf 1108007568553951382) (lf 138546787287084) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615723) (lf 860290894061338662) (lf 8389615723) (lf 8389615723))) (node (node (lf 14429905047) (lf 1080971123422527516) (lf 1098968476817162276) (lf 14429905047)) (node (lf 135802102669491) (lf 783709901133545496) (lf 135802102669491) (lf 135802102669491)) (node (lf 12986944728738600452128) (lf 131955220676686) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1827007) (lf 103360469008444) (lf 1827007) (lf 1827007))) (node (node (lf 8117414157133615939732) (lf 12886237248) (lf 1062950674377605176) (lf 8117414157133615939732)) (node (lf 11658900734477227884572) (lf 783712102706954268) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 13282160193960349040680) (lf 1080983764853276756) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3211559) (lf 134155384815696) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1253509) (lf 3514795) (lf 6272631656766815633428) (lf 1253509)) (node (lf 8486322024707295297670) (lf 1080983768276009050) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130856783569038) (lf 9298239969427482083368) (lf 130856783569038) (lf 130856783569038)) (node (lf 16309182643) (lf 1062954525352886292) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956877) (lf 107212048072720) (lf 747687705076613156) (lf 9731956877)) (node (lf 3154485289) (lf 117657408552976) (lf 3154485289) (lf 3154485289)) (node (lf 104575551798932480008470554) (lf 11677630510) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727732084797) (lf 860290894329774122) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10805780629) (lf 927848736896958504) (lf 91264834371622) (lf 10805780629)) (node (lf 35737953443865) (lf 113259898847256) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892581) (lf 138553095848026) (lf 1892581) (lf 1892581)) (node (lf 17249018097) (lf 14965932100) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826977) (lf 16107724912) (lf 8707773033276978577468) (lf 1826977)) (node (lf 1581247) (lf 8855301932278463594524) (lf 1581247) (lf 1581247)) (node (lf 16846250155) (lf 12818571332) (lf 16846250155) (lf 16846250155)) (node (lf 3359031) (lf 129749620686943) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 738667309266403340) (lf 77978150488493595035746308)) (node (lf 10805813401) (lf 963877535123947578) (lf 990907372917112900) (lf 10805813401)) (node (lf 1728707) (lf 1008898681950535720) (lf 1728707) (lf 1728707)) (node (lf 7584210991) (lf 76972189843468) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624254603) (lf 3277173) (lf 801722102096216084) (lf 13624254603)) (node (lf 90068884532267570048622626) (lf 9150269686876188377104) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 120410953375891) (lf 100061195714604) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147479) (lf 122606552907812) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944596496403) (lf 878307490654584856) (lf 8117396144929766834212) (lf 15944596496403)) (node (lf 11215908652483279650832) (lf 963849490866536464) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 53332555767837) (lf 8855446057362144362542) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664527069) (lf 122607492448306) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14698373275) (lf 113262784528428) (lf 8707709972986590625834) (lf 14698373275)) (node (lf 67623924949035) (lf 1134990677303263256) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047258149) (lf 981890277923520576) (lf 7047258149) (lf 7047258149)) (node (lf 3326221) (lf 120952655151174) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409392645) (lf 3211601) (lf 765688907835981836) (lf 1409392645)) (node (lf 1368227) (lf 963883580894396494) (lf 134148204068944) (lf 1368227)) (node (lf 12175328519692063694914) (lf 113260972589096) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129722695761) (lf 1062926485121916940) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537246859) (lf 3539325) (lf 81370840334356) (lf 10537246859)) (node (lf 59926403964965) (lf 8855193839290336739344) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327672045589) (lf 1116998268757737516) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710259515496) (lf 90166933577764) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1677910023) (lf 819744752848519196) (lf 90166933356580) (lf 1677910023)) (node (lf 1089973376418857106) (lf 702645110390882328) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1826911) (lf 138550948364346) (lf 1826911) (lf 1826911)) (node (lf 2105583) (lf 1004413779926663224) (lf 2105583) (lf 2105583))) (node (node (lf 86322065875085) (lf 878304193596047406) (lf 8707709980683172020280) (lf 86322065875085)) (node (lf 1548349) (lf 10469343260) (lf 1548349) (lf 1548349)) (node (lf 7449927751) (lf 1135020364117213262) (lf 7449927751) (lf 7449927751)) (node (lf 3408159) (lf 1062972121162809418) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4765048839) (lf 3440987) (lf 846753702739410956) (lf 4765048839)) (node (lf 56628540203047) (lf 131948912214051) (lf 56628540203047) (lf 56628540203047)) (node (lf 15839494284) (lf 7896071247040891846696) (lf 15839494284) (lf 15839494284)) (node (lf 7986896947) (lf 122605479182356) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892722831) (lf 9663963152) (lf 9003001981259928535060) (lf 13892722831)) (node (lf 25841409253391) (lf 7084333429808762830864) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761433) (lf 1117012562409111596) (lf 1761433) (lf 1761433)) (node (lf 8255332411) (lf 1004413778718703654) (lf 8255332411) (lf 8255332411))) (node (node (lf 31338296188949) (lf 92363473387560) (lf 1098968476817358884) (lf 31338296188949)) (node (lf 7010591510958326464662) (lf 927825091356885016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17248821469) (lf 14630469716) (lf 17248821469) (lf 17248821469)) (node (lf 8658067569) (lf 1062954528037240892) (lf 8658067569) (lf 8658067569))) (node (node (lf 270363) (lf 688163) (lf 9003002001051137835064) (lf 270363)) (node (lf 139101174472861) (lf 9297942725255005323292) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925227) (lf 1135039055815114836) (lf 1925227) (lf 1925227)) (node (lf 3244331) (lf 1062964973599031378) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1384593) (lf 3228003) (lf 738671707447132180) (lf 1384593)) (node (lf 57727112241189) (lf 1080987068958376032) (lf 57727112241189) (lf 57727112241189)) (node (lf 62128917192721) (lf 1008901980485435436) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727597867109) (lf 1098959680724262932) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3422724115) (lf 981891930814890000) (lf 765702101170208804) (lf 3422724115)) (node (lf 4362461225) (lf 136349106503696) (lf 4362461225) (lf 4362461225)) (node (lf 138003542139091) (lf 136351119769646) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 122606955561002) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12416458905) (lf 1008913530189774888) (lf 909818391173873702) (lf 12416458905)) (node (lf 106115288719529) (lf 131951596797976) (lf 106115288719529) (lf 106115288719529)) (node (lf 1876131) (lf 136355548954736) (lf 1876131) (lf 1876131)) (node (lf 17248952513) (lf 122610311200836) (lf 17248952513) (lf 17248952513))) (node (node (lf 1826971) (lf 878304194132918326) (lf 1062952873400860732) (lf 1826971)) (node (lf 1581121) (lf 8855364982673246896156) (lf 1581121) (lf 1581121)) (node (lf 13429788193594314408036) (lf 860268902083624972) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359035) (lf 134155384815720) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 8117306059743079727116) (lf 1335429)) (node (lf 10805780625) (lf 1080966176089964602) (lf 1098999263142838340) (lf 10805780625)) (node (lf 11953940565910645915652) (lf 95668786282536) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194343) (lf 122604942311436) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624369291) (lf 3408249) (lf 828743700665794580) (lf 13624369291)) (node (lf 129205167022219) (lf 6420169578360718196752) (lf 129205167022219) (lf 129205167022219)) (node (lf 981902380672499858) (lf 1116992771199516716) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130803) (lf 909832139095752740) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182981044251920580612) (lf 963877532842246168) (lf 846766894463025188) (lf 10182981044251920580612)) (node (lf 1466419) (lf 1134986279256752144) (lf 1466419) (lf 1466419)) (node (lf 12839366271999406669852) (lf 102266795671606) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872513900345131228) (lf 945860937054306354) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51129237069845) (lf 119857706909740) (lf 1062942977796128810) (lf 51129237069845)) (node (lf 94905178124558541550600218) (lf 8265123213309972791320) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564549) (lf 8855401031261475225664) (lf 7852564549) (lf 7852564549)) (node (lf 3326229) (lf 129749620613190) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630683653) (lf 3227987) (lf 6936804511016068513804) (lf 4630683653)) (node (lf 10773096719422698307588) (lf 1008919577168183374) (lf 1098993765584797778) (lf 10773096719422698307588)) (node (lf 99740291233317385788735498) (lf 123156577386536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8657969257) (lf 860277698713649172) (lf 8657969257) (lf 8657969257))) (node (node (lf 10537246853) (lf 3441023) (lf 1098959680724058132) (lf 10537246853)) (node (lf 4094009381) (lf 9664036880) (lf 4094009381) (lf 4094009381)) (node (lf 12544308438262509879316) (lf 981897974504865836) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130805) (lf 1098983323445657636) (lf 16712130805) (lf 16712130805))) (node (node (lf 10268893331) (lf 927848736091652124) (lf 990882084149575716) (lf 10268893331)) (node (lf 31339772796951) (lf 6420223625954293252120) (lf 31339772796951) (lf 31339772796951)) (node (lf 778319) (lf 123158187999296) (lf 778319) (lf 778319)) (node (lf 2056431) (lf 1004423675531460664) (lf 2056431) (lf 2056431))) (node (node (lf 121506840682645) (lf 981891932828155950) (lf 101160439021624) (lf 121506840682645)) (node (lf 33539064438813) (lf 85767544471580) (lf 33539064438813) (lf 33539064438813)) (node (lf 16577781927) (lf 9150548944137946316878) (lf 16577781927) (lf 16577781927)) (node (lf 3522847) (lf 122609640030288) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1368199) (lf 3244381) (lf 76972793823244) (lf 1368199)) (node (lf 100617059377319) (lf 138551552344148) (lf 100617059377319) (lf 100617059377319)) (node (lf 61028331806791) (lf 9150449844055423057960) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577896691) (lf 122605479264276) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706439) (lf 819744752043212816) (lf 6272640672762163413028) (lf 13892706439)) (node (lf 131403384971431) (lf 8855220860888101011472) (lf 131403384971431) (lf 131403384971431)) (node (lf 136354475983000) (lf 1135030259721961516) (lf 136354475983000) (lf 136354475983000)) (node (lf 16980599027) (lf 105014501376038) (lf 16980599027) (lf 16980599027))) (node (node (lf 1261038684137005078) (lf 11274616867) (lf 6936804525309719674918) (lf 1261038684137005078)) (node (lf 9076653868811560468630) (lf 1008889885857513496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942181) (lf 16912449620) (lf 942181) (lf 942181)) (node (lf 8658034785) (lf 6375915588) (lf 8658034785) (lf 8658034785))) (node (node (lf 221199) (lf 14362894422) (lf 103358791188540) (lf 221199)) (node (lf 1135012671898730652) (lf 10469670940) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 8255266891) (lf 8855446079352376918102) (lf 8255266891) (lf 8255266891)) (node (lf 3178801) (lf 1099000918718709842) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1006739467) (lf 3178857) (lf 738671709728833556) (lf 1006739467)) (node (lf 3825541157) (lf 1135030264486920288) (lf 3825541157) (lf 3825541157)) (node (lf 1513271053890756624) (lf 12482723884) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 13724936101522781798484) (lf 860280998322323492) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5570453523) (lf 1080971122617221136) (lf 8117333094534983532580) (lf 5570453523)) (node (lf 7583834159) (lf 9150404794865009737744) (lf 7583834159) (lf 7583834159)) (node (lf 8191345281055680184474) (lf 864786791604420654) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 1004418177033715754) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3959660571) (lf 1135014319756378152) (lf 9002956955159259398182) (lf 3959660571)) (node (lf 136901614297257) (lf 9150404799263056248856) (lf 136901614297257) (lf 136901614297257)) (node (lf 1892515) (lf 8855301946572114755638) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 129755190755396) (lf 3187075) (lf 3187075))) (node (node (lf 1826959) (lf 107214598209590) (lf 9003074060844199149628) (lf 1826959)) (node (lf 141300197728441) (lf 8265123215508996046876) (lf 141300197728441) (lf 141300197728441)) (node (lf 13429788191944845590572) (lf 1004392886252634124) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3277117) (lf 6789068428839538032652) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 666609717644263436) (lf 90117)) (node (lf 4362346525) (lf 1080971125167358006) (lf 1062960569982206020) (lf 4362346525)) (node (lf 1153027620231119008) (lf 11274649640) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 139104396091621) (lf 860285394758287372) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5033287691) (lf 3178861) (lf 747678907372978196) (lf 5033287691)) (node (lf 11342766245) (lf 6198790635077291409424) (lf 11342766245) (lf 11342766245)) (node (lf 50033483997203) (lf 14630469676) (lf 50033483997203) (lf 50033483997203)) (node (lf 138555110105330) (lf 1004403882979688484) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 12013723795) (lf 89620398571544) (lf 801730898994544676) (lf 12013723795)) (node (lf 4362444817) (lf 8043645186436697161744) (lf 4362444817) (lf 4362444817)) (node (lf 53332555817045) (lf 9298023799943902789678) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067180253) (lf 1062954526829281322) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537361555) (lf 548908) (lf 9002839863767970807850) (lf 10537361555)) (node (lf 1116998273120780456) (lf 7896134288639582126104) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1990819) (lf 8265006138411358617658) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 134155384815684) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 3244363) (lf 6789149493632830849036) (lf 1204363)) (node (lf 15101075617) (lf 1008911880586788928) (lf 1098993765584617542) (lf 15101075617)) (node (lf 12027736550504854511682) (lf 8264925063722461151272) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911055) (lf 945860934504169484) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887580933094851559428) (lf 3187075) (lf 846758099175309332) (lf 9887580933094851559428)) (node (lf 8633913991695749628042) (lf 756683905188560912) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045651) (lf 1080966172666970156) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781975) (lf 122606553006116) (lf 16577781975) (lf 16577781975))) (node (node (lf 702645114753925252) (lf 1135014318682636312) (lf 846766896878944292) (lf 702645114753925252)) (node (lf 102816619585683) (lf 9298140877041540218896) (lf 102816619585683) (lf 102816619585683)) (node (lf 16980353243) (lf 131953610063926) (lf 16980353243) (lf 16980353243)) (node (lf 9445872510601273245884) (lf 1062954527366152242) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 51131384569877) (lf 131954482479148) (lf 1062947375842721842) (lf 51131384569877)) (node (lf 102816351084699) (lf 756690502258327580) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443547813) (lf 9150666030031676768320) (lf 16443547813) (lf 16443547813)) (node (lf 3522841) (lf 111057050402890) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10000375941) (lf 3359063) (lf 8707691942095406694412) (lf 10000375941)) (node (lf 92370051022980) (lf 1135020366734786638) (lf 92370051022980) (lf 92370051022980)) (node (lf 14832722061) (lf 7600878305864728363048) (lf 14832722061) (lf 14832722061)) (node (lf 16175186156) (lf 860285395295158292) (lf 16175186156) (lf 16175186156))) (node (node (lf 5301739535) (lf 878285499884830736) (lf 81370840432660) (lf 5301739535)) (node (lf 7315234829) (lf 79170474704912) (lf 7315234829) (lf 7315234829)) (node (lf 12618104422856248672278) (lf 123151745450028) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153058410315284664) (lf 1004400584578973734) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429642899) (lf 981891931620196380) (lf 990882084149657636) (lf 14429642899)) (node (lf 93696104730989123407855638) (lf 8264898033328603856920) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843297) (lf 117661569302606) (lf 1843297) (lf 1843297)) (node (lf 2023615) (lf 122608163536956) (lf 2023615) (lf 2023615))) (node (node (lf 121508719730829) (lf 13087719478) (lf 1098979471933341752) (lf 121508719730829)) (node (lf 68723839311901) (lf 95667980976156) (lf 68723839311901) (lf 68723839311901)) (node (lf 66528037642281) (lf 981902372551442516) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309861) (lf 129749620613200) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1384583) (lf 3440993) (lf 9002956940865608237068) (lf 1384583)) (node (lf 8486322024707362447522) (lf 1135024762163740707) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 130856783569098) (lf 8855419032465845207080) (lf 130856783569098) (lf 130856783569098)) (node (lf 16577880243) (lf 105013293416468) (lf 16577880243) (lf 16577880243))) (node (node (lf 2214731789) (lf 927831143100301328) (lf 747687703466000420) (lf 2214731789)) (node (lf 1071961176664260750) (lf 105562780467216) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 67626072694859) (lf 102266258800686) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846315707) (lf 1099000915765919782) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416393367) (lf 878301994170105896) (lf 846767994779959334) (lf 12416393367)) (node (lf 31339772715033) (lf 7084333434206809341976) (lf 31339772715033) (lf 31339772715033)) (node (lf 942187) (lf 123159932829786) (lf 942187) (lf 942187)) (node (lf 17249050865) (lf 5369266239) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319063) (lf 16107044899) (lf 1098981670956597308) (lf 1319063)) (node (lf 516155) (lf 8855274910680699322396) (lf 516155) (lf 516155)) (node (lf 16040943819) (lf 9298240000213807661152) (lf 16040943819) (lf 16040943819)) (node (lf 3227955) (lf 1062972122370768988) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 155655) (lf 3195205) (lf 6272631652368769122316) (lf 155655)) (node (lf 6509830169) (lf 927848738104918074) (lf 6979977284) (lf 6509830169)) (node (lf 614467) (lf 927833887449907240) (lf 614467) (lf 614467)) (node (lf 1135039063399416036) (lf 860290892316508172) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9597722763) (lf 3285391) (lf 7748398204264028389396) (lf 9597722763)) (node (lf 1400875) (lf 6715299469142098378768) (lf 1400875) (lf 1400875)) (node (lf 102158438020455122562727954) (lf 16912449580) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023543) (lf 1004406082002976804) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 13087473688) (lf 828752496087728164) (lf 14161436819)) (node (lf 7583834153) (lf 9298023783451228373008) (lf 7583834153) (lf 7583834153)) (node (lf 51133398294557) (lf 1135002771931168814) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224653533) (lf 1004403883919212594) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12550627475) (lf 105564055535660) (lf 846770193803214890) (lf 12550627475)) (node (lf 1116998273120665752) (lf 963853888913047576) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 7315726437) (lf 7896134310629814681664) (lf 7315726437) (lf 7315726437)) (node (lf 3195149) (lf 14965932102) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597587) (lf 3490127) (lf 6789167508031340363788) (lf 1597587)) (node (lf 352291) (lf 113255335444515) (lf 9003002010946742485066) (lf 352291)) (node (lf 1663051) (lf 100066832859176) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 1004423672578670604) (lf 1974385) (lf 1974385))) (node (node (lf 9887652997286160605188) (lf 3416479) (lf 81369229721620) (lf 9887652997286160605188)) (node (lf 7315234859) (lf 7084306408210998558736) (lf 7315234859) (lf 7315234859)) (node (lf 64327135158293) (lf 963875879145439276) (lf 64327135158293) (lf 64327135158293)) (node (lf 2039929) (lf 990882084351082532) (lf 2039929) (lf 2039929))) (node (node (lf 85772108734596) (lf 878297595318222876) (lf 90165322743844) (lf 85772108734596)) (node (lf 837769598262853778) (lf 9298239956233342550032) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 139103322218653) (lf 12482936890) (lf 139103322218653) (lf 139103322218653)) (node (lf 115457138689183988937637950) (lf 105015709040696) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280076) (lf 11677491246) (lf 846777890384609336) (lf 85837127663781805736280076)) (node (lf 9224227824150620029082) (lf 8855193845887406506012) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7986815079) (lf 981897974504915022) (lf 7986815079) (lf 7986815079)) (node (lf 3490077) (lf 111057654505546) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617368583) (lf 3539287) (lf 7453331359479384997900) (lf 2617368583)) (node (lf 125355399856260) (lf 119859854393428) (lf 125355399856260) (lf 125355399856260)) (node (lf 14765605004) (lf 8855274917277769089064) (lf 14765605004) (lf 14765605004)) (node (lf 1990771) (lf 105013293121556) (lf 1990771) (lf 1990771))) (node (node (lf 9731956875) (lf 89619861700624) (lf 945837292588253204) (lf 9731956875)) (node (lf 59927477723149) (lf 1116971880478507024) (lf 59927477723149) (lf 59927477723149)) (node (lf 1843415) (lf 1080981565829988396) (lf 1843415) (lf 1843415)) (node (lf 8389615707) (lf 105014501081126) (lf 8389615707) (lf 8389615707))) (node (node (lf 7896026202252887867526) (lf 1134996726765027356) (lf 8117513238520078680100) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 10200907800) (lf 101717107859607) (lf 101717107859607)) (node (lf 12987084341976450695200) (lf 136353267253326) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445859000902036996286) (lf 990896933999181884) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117414157133615939724) (lf 13087801408) (lf 9002956965054864048184) (lf 8117414157133615939724)) (node (lf 106115557187741) (lf 8043564128240474112028) (lf 106115557187741) (lf 106115557187741)) (node (lf 13282196222757368004648) (lf 1135026961187029076) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3227943) (lf 1004423677276291154) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1384581) (lf 3539297) (lf 6789140490831622602772) (lf 1384581)) (node (lf 1384489) (lf 1080983770423492698) (lf 1384489) (lf 1384489)) (node (lf 62128917192783) (lf 11677319212) (lf 62128917192783) (lf 62128917192783)) (node (lf 9224480056519836713138) (lf 1062972117538930708) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10805715085) (lf 963859940119330832) (lf 8707610890496253411364) (lf 10805715085)) (node (lf 4362461229) (lf 119856431841296) (lf 4362461229) (lf 4362461229)) (node (lf 104576584825608357357961242) (lf 119858445107246) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732019293) (lf 1004406082405629994) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12416393365) (lf 107213658685480) (lf 945847186716393510) (lf 12416393365)) (node (lf 66524816023593) (lf 10201235480) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925349) (lf 131956428636256) (lf 1925349) (lf 1925349)) (node (lf 17249018081) (lf 115461539381316) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269911) (lf 16912769148) (lf 9002920938456868274236) (lf 1269911)) (node (lf 1564859) (lf 7896134290838605381660) (lf 1564859) (lf 1564859)) (node (lf 15772246187) (lf 14965850175) (lf 15772246187) (lf 15772246187)) (node (lf 3424567) (lf 129757338239080) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 738667309400621068) (lf 1106053)) (node (lf 10805813393) (lf 981886984287633466) (lf 115455700910148) (lf 10805813393)) (node (lf 1459221260487139394) (lf 1080956277062205480) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7449927727) (lf 122604942295052) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476787339) (lf 3309941) (lf 7748434233061047418900) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 9297843639466133225488) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605092909203) (lf 963870381587218476) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147447) (lf 105014366879780) (lf 8121147447) (lf 8121147447))) (node (node (lf 46731190542357) (lf 927848735823216664) (lf 828752498369429540) (lf 46731190542357)) (node (lf 11216124835161132335144) (lf 981863889644453904) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 68725987057693) (lf 9298167915131978907694) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664527037) (lf 105015306485810) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8043618171440365453450) (lf 10939433004) (lf 9002857878166480322602) (lf 8043618171440365453450)) (node (lf 67623924949019) (lf 8043744270026546003992) (lf 67623924949019) (lf 67623924949019)) (node (lf 7852630117) (lf 1008911876090396736) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 122610311200838) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 765688909446594572) (lf 2483134469)) (node (lf 1400995) (lf 963883583041880142) (lf 1099008059235991632) (lf 1400995)) (node (lf 12175256455500754599946) (lf 11274977320) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584194665) (lf 1062972117002059788) (lf 7584194665) (lf 7584194665))) (node (node (lf 86321394720901) (lf 3359103) (lf 1098959680724041748) (lf 86321394720901)) (node (lf 33538124898317) (lf 9150341744470226436112) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327135043605) (lf 1135012667535654956) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710259515448) (lf 122606553202724) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3691192343) (lf 878301993364799516) (lf 1062939679261229092) (lf 3691192343)) (node (lf 8929061901273685835922) (lf 8264843990133075312664) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 794719) (lf 12885590080) (lf 794719) (lf 794719)) (node (lf 2105567) (lf 122607895183416) (lf 2105567) (lf 2105567))) (node (node (lf 103914386186381) (lf 927848737299611694) (lf 9002857885863061717048) (lf 103914386186381)) (node (lf 35738222026797) (lf 819740897712635932) (lf 35738222026797) (lf 35738222026797)) (node (lf 7449927719) (lf 8043744299713359953998) (lf 7449927719) (lf 7449927719)) (node (lf 3440927) (lf 1098989367538040895) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9666409167489918418951) (lf 3490139) (lf 8707709956493916209164) (lf 9666409167489918418951)) (node (lf 88859811120685952419553314) (lf 131952334995540) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1695823) (lf 8043645199630836695080) (lf 1695823) (lf 1695823)) (node (lf 8255332435) (lf 909832138022010900) (lf 8255332435) (lf 8255332435))) (node (node (lf 11745222795) (lf 10939924496) (lf 1062930883168501780) (lf 11745222795)) (node (lf 61026049810471) (lf 7600842263873569800208) (lf 61026049810471) (lf 61026049810471)) (node (lf 2040033) (lf 1135026961187029036) (lf 2040033) (lf 2040033)) (node (lf 8255266907) (lf 122606687223846) (lf 8255266907) (lf 8255266907))) (node (node (lf 1261025489527685140) (lf 107213658357800) (lf 9003074047650059616292) (lf 1261025489527685140)) (node (lf 9076653869361651925158) (lf 83568521216024) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1153045214564941984) (lf 15033172052) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067553) (lf 1062972120223285308) (lf 8658067553) (lf 8658067553))) (node (node (lf 270359) (lf 688195) (lf 1062950674377801784) (lf 270359)) (node (lf 105565801365660) (lf 100066027552796) (lf 105565801365660) (lf 105565801365660)) (node (lf 7315742795) (lf 8265123247394833252438) (lf 7315742795) (lf 7315742795)) (node (lf 3359023) (lf 1062972121699680338) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1384601) (lf 3260771) (lf 738671708118220820) (lf 1384601)) (node (lf 3825541159) (lf 1117015863829921888) (lf 3825541159) (lf 3825541159)) (node (lf 1513271053890756686) (lf 1080959575597105196) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 68727597867093) (lf 1099000914557960212) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5570207763) (lf 1008895936393117712) (lf 765702101304426532) (lf 5570207763)) (node (lf 3154452497) (lf 138548129792016) (lf 3154452497) (lf 3154452497)) (node (lf 138003542139083) (lf 138550143057966) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329235005) (lf 122606955577386) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1515673) (lf 1080956280485314600) (lf 91266445082662) (lf 1515673)) (node (lf 106115288719513) (lf 136349643374616) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925351) (lf 138554572243056) (lf 1925351) (lf 1925351)) (node (lf 17248821441) (lf 12818645060) (lf 17248821441) (lf 17248821441))) (node (node (lf 1237135) (lf 864791194952532022) (lf 9002956967253887303740) (lf 1237135)) (node (lf 4362575929) (lf 1080949679992766492) (lf 4362575929) (lf 4362575929)) (node (lf 110016824881924623630630956) (lf 1004384090159480844) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3391803) (lf 1099008064269221996) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 738667311682322444) (lf 1597573)) (node (lf 12953329817) (lf 1080971125435793466) (lf 129749620686916) (lf 12953329817)) (node (lf 11953940565910645915652) (lf 6862972514117985091624) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194319) (lf 909804096918732812) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624500363) (lf 3424633) (lf 7748461254658811691028) (lf 13624500363)) (node (lf 837765199679471754) (lf 85771570872336) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1089988771729391762) (lf 1135007169977434156) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130791) (lf 1004413778584485924) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981046450943836164) (lf 981891931351760920) (lf 846766894597242916) (lf 10182981046450943836164)) (node (lf 63225878470707) (lf 8265105194513416765456) (lf 63225878470707) (lf 63225878470707)) (node (lf 12839492372788973043740) (lf 105565330604086) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445872513900345131196) (lf 1004418177570586674) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 18143888187405) (lf 119859854393388) (lf 1062942977796210730) (lf 18143888187405)) (node (lf 103916399648939) (lf 8855419023669752184856) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852564517) (lf 8855419045659984740416) (lf 7852564517) (lf 7852564517)) (node (lf 3375385) (lf 129757338239046) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630814725) (lf 3277139) (lf 828739301813977100) (lf 4630814725)) (node (lf 10773348923201055662114) (lf 1008919579315667022) (lf 1098999263142936668) (lf 10773348923201055662114)) (node (lf 14698537163) (lf 131952670539816) (lf 14698537163) (lf 14698537163)) (node (lf 7584161873) (lf 1004392886789505044) (lf 7584161873) (lf 7584161873))) (node (node (lf 702640716170477700) (lf 3506559) (lf 7748542319452104507412) (lf 702640716170477700)) (node (lf 3020201997) (lf 819734300642869264) (lf 3020201997) (lf 3020201997)) (node (lf 1761367) (lf 1008919572671741996) (lf 1761367) (lf 1761367)) (node (lf 16712130745) (lf 1099000915631702052) (lf 16712130745) (lf 16712130745))) (node (node (lf 10268893319) (lf 89620667334684) (lf 90166933372964) (lf 10268893319)) (node (lf 30239992635415) (lf 92369177608216) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843423) (lf 131954281152576) (lf 1843423) (lf 1843423)) (node (lf 2056415) (lf 122607895380024) (lf 2056415) (lf 2056415))) (node (node (lf 103914654638221) (lf 1008913530592428078) (lf 945857082321043512) (lf 103914654638221)) (node (lf 68723570860077) (lf 1008892084880769052) (lf 68723570860077) (lf 68723570860077)) (node (lf 135255904018598) (lf 9298122896727891165262) (lf 135255904018598) (lf 135255904018598)) (node (lf 3178789) (lf 120952655151184) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208351879) (lf 3277149) (lf 1062926485121695756) (lf 11208351879)) (node (lf 127005338443943) (lf 981902379597906006) (lf 127005338443943) (lf 127005338443943)) (node (lf 61028197556295) (lf 9298023796645367906344) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846332147) (lf 945860935041040404) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892968591) (lf 878301992559493136) (lf 6789149506826970382372) (lf 13892968591)) (node (lf 131403384971407) (lf 9150368766067990708240) (lf 131403384971407) (lf 131403384971407)) (node (lf 1794139) (lf 1117024657037197356) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 122606687420454) (lf 16980599019) (lf 16980599019))) (node (node (lf 1261038684137005076) (lf 11275624488) (lf 828753596270444582) (lf 1261038684137005076)) (node (lf 1515577) (lf 1080947480969183256) (lf 1515577) (lf 1515577)) (node (lf 876647) (lf 119861129461846) (lf 876647) (lf 876647)) (node (lf 8658034753) (lf 14965850180) (lf 8658034753) (lf 8658034753))) (node (node (lf 516123) (lf 14630469667) (lf 909830483788464188) (lf 516123)) (node (lf 138551150198940) (lf 131951865233436) (lf 138551150198940) (lf 138551150198940)) (node (lf 7181262891) (lf 9298167937122211463254) (lf 7181262891) (lf 7181262891)) (node (lf 3244337) (lf 120959097700444) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1812045835) (lf 3211625) (lf 8707601874500905631764) (lf 1812045835)) (node (lf 7046766629) (lf 1117024662070427760) (lf 7046766629) (lf 7046766629)) (node (lf 1728595) (lf 12885426220) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 1004396186398179364) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10134659219) (lf 1134996725959720976) (lf 765702103586127908) (lf 10134659219)) (node (lf 7583686673) (lf 7084387473004291375120) (lf 7583686673) (lf 7583686673)) (node (lf 9224371956933029675162) (lf 8043645202929371578414) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 990896932791222314) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107144219) (lf 95668450738220) (lf 1062940778773151782) (lf 6107144219)) (node (lf 106115288604825) (lf 8265006119719660945432) (lf 106115288604825) (lf 106115288604825)) (node (lf 1990891) (lf 9150449851752004452406) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 129749620613188) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140627507527822) (lf 963877534855512118) (lf 5369282628) (lf 8191210140627507527822)) (node (lf 869299194305118368) (lf 9298140883638609985564) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13429788193594314358828) (lf 860278797688422412) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3350935) (lf 6936642381429482881036) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 8707529812508821061644) (lf 286725)) (node (lf 6509830173) (lf 1135014320695902262) (lf 1098989367538040900) (lf 6509830173)) (node (lf 1597507) (lf 819747494782402600) (lf 1597507) (lf 1597507)) (node (lf 16175177957) (lf 1004400582834143244) (lf 16175177957) (lf 16175177957))) (node (node (lf 2885902347) (lf 3195245) (lf 7748380189865518874644) (lf 2885902347)) (node (lf 12416524455) (lf 684626311150501904) (lf 12416524455) (lf 12416524455)) (node (lf 63228026216531) (lf 15033172012) (lf 63228026216531) (lf 63228026216531)) (node (lf 136355885498596) (lf 846766894127480868) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14161207443) (lf 107212584615960) (lf 8707664933691781955620) (lf 14161207443)) (node (lf 7583834157) (lf 8265006115321614434320) (lf 7583834157) (lf 7583834157)) (node (lf 68725987057755) (lf 981880382318870574) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067180221) (lf 1098983323848310826) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10537361547) (lf 1597484) (lf 846770192997908522) (lf 10537361547)) (node (lf 1116998273120780440) (lf 8043708241229526974488) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1597603) (lf 8855301948771138011194) (lf 1597603) (lf 1597603)) (node (lf 3326211) (lf 111057050353734) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335435) (lf 3293515) (lf 6936723446222775697420) (lf 1335435)) (node (lf 8265006124671490523280) (lf 1080969474624847936) (lf 1098999263142838342) (lf 8265006124671490523280)) (node (lf 12027664488512300269574) (lf 8855220874082240544808) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911023) (lf 1004418175020449804) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652990688889487364) (lf 3219847) (lf 846758100785922068) (lf 9887652990688889487364)) (node (lf 3020251173) (lf 6420223621556246741008) (lf 3020251173) (lf 3020251173)) (node (lf 51132995624981) (lf 1116994970222805036) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781943) (lf 945860936114782244) (lf 16577781943) (lf 16577781943))) (node (node (lf 85772108734610) (lf 878294296783290396) (lf 8707709969688055742500) (lf 85772108734610)) (node (lf 133603213631667) (lf 8855446040869469945872) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832853149) (lf 136351656640566) (lf 14832853149) (lf 14832853149)) (node (lf 1056863) (lf 1062972119552196658) (lf 1056863) (lf 1056863))) (node (node (lf 51131384569869) (lf 138549404860460) (lf 9002956961756329164850) (lf 51131384569869)) (node (lf 138001260044443) (lf 6420223628153316507676) (lf 138001260044443) (lf 138001260044443)) (node (lf 134156258156708) (lf 9298239982621621616704) (lf 134156258156708) (lf 134156258156708)) (node (lf 3375389) (lf 122609103142986) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074117765) (lf 3408215) (lf 9002839847275296391180) (lf 11074117765)) (node (lf 125355601207458) (lf 1135020368882270286) (lf 125355601207458) (lf 125355601207458)) (node (lf 15906463885) (lf 8264961092519480180776) (lf 15906463885) (lf 15906463885)) (node (lf 140753663541484) (lf 1004400583371014164) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5301723147) (lf 734172510832263184) (lf 1062930883168305172) (lf 5301723147)) (node (lf 33538124849165) (lf 963849490866208784) (lf 33538124849165) (lf 33538124849165)) (node (lf 12618104422856248573974) (lf 131948912214060) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056315) (lf 860288695038050342) (lf 2056315) (lf 2056315))) (node (node (lf 12282159239) (lf 1008913529384468508) (lf 90166933454884) (lf 12282159239)) (node (lf 93696104730989123407757334) (lf 8855193843688383250456) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 70925010313297) (lf 119860592590926) (lf 70925010313297) (lf 70925010313297)) (node (lf 1958111) (lf 909832140706365500) (lf 1958111) (lf 1958111))) (node (node (lf 6936696433977169445004) (lf 12483584058) (lf 9002920936257845018680) (lf 6936696433977169445004)) (node (lf 68723570745373) (lf 6715398554930970476572) (lf 68723570745373) (lf 68723570745373)) (node (lf 13282196226605860044900) (lf 1008923970718318676) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326245) (lf 129757338239056) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11342585989) (lf 3473761) (lf 1062926485121990668) (lf 11342585989)) (node (lf 8486285992611741450374) (lf 1135024766928781398) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 122059683872910) (lf 8855446054063609479208) (lf 122059683872910) (lf 122059683872910)) (node (lf 16846315731) (lf 81370840555540) (lf 16846315731) (lf 16846315731))) (node (node (lf 5435957261) (lf 927848735286345744) (lf 7748380198661611896868) (lf 5435957261)) (node (lf 1071961176664227982) (lf 113259361976336) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 50033349713947) (lf 105564793733166) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846119099) (lf 860285396771553322) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805780629) (lf 864783498371137576) (lf 8117414160427787976742) (lf 10805780629)) (node (lf 66524279136297) (lf 100065759117336) (lf 66524279136297) (lf 66524279136297)) (node (lf 876579) (lf 131956025983066) (lf 876579) (lf 876579)) (node (lf 17249050849) (lf 12818448452) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319055) (lf 16107462768) (lf 1062952873400778812) (lf 1319055)) (node (lf 516151) (lf 7600923335263932383260) (lf 516151) (lf 516151)) (node (lf 16040943787) (lf 9298276037806919712880) (lf 16040943787) (lf 16040943787)) (node (lf 3309875) (lf 1098999268176199772) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 286727) (lf 3227973) (lf 6789140486433576091660) (lf 286727)) (node (lf 6509830161) (lf 102265520816186) (lf 129749620490308) (lf 6509830161)) (node (lf 680003) (lf 92364614238248) (lf 680003) (lf 680003)) (node (lf 1957999) (lf 1004406080392364044) (lf 1957999) (lf 1957999))) (node (node (lf 10403029131) (lf 3457393) (lf 8707628896098669903892) (lf 10403029131)) (node (lf 32438747504683) (lf 7084234350616960499728) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438020456222074355730) (lf 864791188308672556) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147507) (lf 105014366863396) (lf 8121147507) (lf 8121147507))) (node (node (lf 7748434236364146507923) (lf 878301993096364056) (lf 7453313358275015016484) (lf 7748434236364146507923)) (node (lf 7583637521) (lf 7896134284241535614992) (lf 7583637521) (lf 7583637521)) (node (lf 68725718605853) (lf 8855419035764380090414) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224653501) (lf 105015306387506) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14698111123) (lf 107215269134380) (lf 8117414162626811232298) (lf 14698111123)) (node (lf 1531963) (lf 1008889885857841176) (lf 1531963) (lf 1531963)) (node (lf 7852597349) (lf 8855365002464456196160) (lf 7852597349) (lf 7852597349)) (node (lf 3244301) (lf 115455096930374) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3539279) (lf 6936741460621285212172) (lf 7158066364012550996100)) (node (lf 417827) (lf 113260637093966) (lf 1098993765584617552) (lf 417827)) (node (lf 58829979639883) (lf 102265856147496) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856946281) (lf 122604942589964) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 86321394720907) (lf 3441021) (lf 945837291111743508) (lf 86321394720907)) (node (lf 33538124898341) (lf 756683907872915472) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327672045637) (lf 1008911876090232876) (lf 64327672045637) (lf 64327672045637)) (node (lf 70926621122665) (lf 1004423674189283364) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1237015) (lf 10940022812) (lf 945846087204765732) (lf 1237015)) (node (lf 1089973376620322978) (lf 702645107706527768) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16980353181) (lf 131953878499386) (lf 16980353181) (lf 16980353181)) (node (lf 2105595) (lf 122607895085112) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663780156267462668) (lf 13087653934) (lf 8117414170323392626744) (lf 85837127663780156267462668)) (node (lf 9224227824150619963546) (lf 9297915703657241051164) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047274567) (lf 1008919572671791182) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 122609103339594) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764852231) (lf 3359067) (lf 846753701128798220) (lf 4764852231)) (node (lf 1368103) (lf 123156241842260) (lf 1368103) (lf 1368103)) (node (lf 15839346828) (lf 7600923341861002149928) (lf 15839346828) (lf 15839346828)) (node (lf 7852679251) (lf 122605479165972) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956871) (lf 107212047745040) (lf 9002956945263654748180) (lf 9731956871)) (node (lf 1433647) (lf 1134986279256424464) (lf 1433647) (lf 1433647)) (node (lf 15101255833) (lf 1117010363385823276) (lf 15101255833) (lf 15101255833)) (node (lf 8389615675) (lf 122606687125542) (lf 8389615675) (lf 8389615675))) (node (node (lf 1253401) (lf 1135014318951071772) (lf 9002956954059747770404) (lf 1253401)) (node (lf 135802102669479) (lf 819738698689380376) (lf 135802102669479) (lf 135802102669479)) (node (lf 106390194929471084095471648) (lf 138552290541646) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105473) (lf 1004423675799896124) (lf 2105473) (lf 2105473))) (node (node (lf 8117414155484147122316) (lf 13825761358) (lf 990893080071340088) (lf 8117414155484147122316)) (node (lf 139101174472891) (lf 8264925057125391384604) (lf 139101174472891) (lf 139101174472891)) (node (lf 13282196226605860044840) (lf 1080987063388209236) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3309863) (lf 115455701016658) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11342651537) (lf 3162467) (lf 6936714443421567451156) (lf 11342651537)) (node (lf 2751782949) (lf 1135026961187029027) (lf 2751782949) (lf 2751782949)) (node (lf 53331750412305) (lf 864786790262095916) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007157) (lf 1098959680724000788) (lf 2007157) (lf 2007157))) (node (node (lf 87970662170764) (lf 963877532305375248) (lf 6789167521225479897124) (lf 87970662170764)) (node (lf 3154485265) (lf 123154966773776) (lf 3154485265) (lf 3154485265)) (node (lf 104576584825608357357895706) (lf 123156980039726) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889492573) (lf 105014769516586) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1253525) (lf 963877533915988008) (lf 91266444984358) (lf 1253525)) (node (lf 66524816023577) (lf 119856968712216) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990885) (lf 136354475212896) (lf 1990885) (lf 1990885)) (node (lf 17249018049) (lf 122609640030276) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269903) (lf 16913031292) (lf 990895278289190972) (lf 1269903)) (node (lf 1564855) (lf 8043708243428550230044) (lf 1564855) (lf 1564855)) (node (lf 1941613) (lf 14966128703) (lf 1941613) (lf 1941613)) (node (lf 3506487) (lf 134153237332072) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 7453223273088327909388) (lf 1138821)) (node (lf 12953329821) (lf 981891933633462330) (lf 1098993765584617540) (lf 12953329821)) (node (lf 1459212463387459588) (lf 1116985074618040360) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7449731119) (lf 105012756267020) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624270987) (lf 3252619) (lf 9002812830075578630164) (lf 13624270987)) (node (lf 90068884532266470469812234) (lf 6198808649475800924176) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133605361344659) (lf 1008906378532012076) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986798647) (lf 90166329393188) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182728842672787832836) (lf 107212584943640) (lf 8707691955289546227748) (lf 10182728842672787832836)) (node (lf 11216124835161132302352) (lf 1008885487811330064) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 68725718556701) (lf 9150666020136072118318) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664395965) (lf 97862910869554) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1286173) (lf 13086916652) (lf 93463857627178) (lf 1286173)) (node (lf 94902964506261946789871642) (lf 8265105198911463276568) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7315693637) (lf 1080969471202066496) (lf 7315693637) (lf 7315693637)) (node (lf 3277077) (lf 6980100166) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3293521) (lf 8707628891700623392780) (lf 4630618117)) (node (lf 1466531) (lf 981897979403911246) (lf 9003002015344788996178) (lf 1466531)) (node (lf 12175328513094792527882) (lf 117659019165736) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 70926084186193) (lf 1098983321835044876) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 9731940485) (lf 3383707) (lf 81369229738004) (lf 9731940485)) (node (lf 59927477723179) (lf 9297915697060171284496) (lf 59927477723179) (lf 59927477723179)) (node (lf 12544308438262509879364) (lf 113255335444524) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13872528070710259417144) (lf 1062954526426628132) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5838675991) (lf 837759151358033948) (lf 90165322760228) (lf 5838675991)) (node (lf 1499191) (lf 8855139800492854706200) (lf 1499191) (lf 1499191)) (node (lf 778331) (lf 117660629778496) (lf 778331) (lf 778331)) (node (lf 2105535) (lf 1004418177973239864) (lf 2105535) (lf 2105535))) (node (node (lf 88521223348365) (lf 107214061338670) (lf 101159767932984) (lf 88521223348365)) (node (lf 35738222026781) (lf 864776894657429532) (lf 35738222026781) (lf 35738222026781)) (node (lf 6912794663) (lf 8265105228598277226574) (lf 6912794663) (lf 6912794663)) (node (lf 3473695) (lf 1099000918181838922) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1171591) (lf 3539291) (lf 76970512121868) (lf 1171591)) (node (lf 88859811084653856798556166) (lf 131954482479188) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535523139655) (lf 8265006128515753967656) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255332403) (lf 1004413777510744084) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892706443) (lf 9664225296) (lf 1098959680724336660) (lf 13892706443)) (node (lf 91277957943849737030778894) (lf 783705505637187600) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1843353) (lf 1080987063388209196) (lf 1843353) (lf 1843353)) (node (lf 8255266875) (lf 1004418176765280294) (lf 8255266875) (lf 8255266875))) (node (node (lf 10330428900450345598996) (lf 783718705078321192) (lf 6936741474914936373286) (lf 10330428900450345598996)) (node (lf 9076653869361651925142) (lf 963853888912719896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843877) (lf 16107044948) (lf 843877) (lf 843877)) (node (lf 8658067521) (lf 1099000917242314812) (lf 8658067521) (lf 8658067521))) (node (node (lf 778273) (lf 1597524) (lf 1098979471933636664) (lf 778273)) (node (lf 138551351550138) (lf 102265050841116) (lf 138551351550138) (lf 138551351550138)) (node (lf 7315742763) (lf 9150566962934502342742) (lf 7315742763) (lf 7315742763)) (node (lf 3408175) (lf 1098993765584617535) (lf 3408175) (lf 3408175)))) (node (node (node (lf 756688309946728580) (lf 3309923) (lf 7748371182666264117268) (lf 756688309946728580)) (node (lf 7046766631) (lf 1117015865977405536) (lf 7046766631) (lf 7046766631)) (node (lf 1513262256791076880) (lf 1135002771930857516) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 112434676557187077582389332) (lf 860278799299035172) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3422773267) (lf 1008913528579162128) (lf 7453250307880231714852) (lf 3422773267)) (node (lf 7583686697) (lf 7084369458605781860368) (lf 7583686697) (lf 7583686697)) (node (lf 138003407855819) (lf 8264961095818015064110) (lf 138003407855819) (lf 138003407855819)) (node (lf 68726792364093) (lf 93464864358442) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269787) (lf 1080971124227833896) (lf 1062940778772955174) (lf 1269787)) (node (lf 136902151184567) (lf 7084369463003828371480) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990887) (lf 138555109113976) (lf 1990887) (lf 1990887)) (node (lf 9482761497348356702400) (lf 6980100164) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1826967) (lf 927841589735833654) (lf 9003002003250161090620) (lf 1826967)) (node (lf 96718788228421268288241696) (lf 1134992876326518812) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13429734148749317144620) (lf 860277698176778252) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3506491) (lf 1099008066416705644) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 8707601870102859120652) (lf 1138823)) (node (lf 15100813465) (lf 1135009371618508858) (lf 134148204068932) (lf 15100813465)) (node (lf 56630687948871) (lf 7084333443002902364200) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175194287) (lf 1004413776973873164) (lf 16175194287) (lf 16175194287))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 828743702276407316) (lf 7453250302387237781643)) (node (lf 1053944579064422562) (lf 7084252365015470014480) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1089990970752647314) (lf 864793387331960876) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130743) (lf 90165322702884) (lf 16712130743) (lf 16712130743))) (node (node (lf 86321931657363) (lf 1080953530968047640) (lf 7453331372673524531236) (lf 86321931657363)) (node (lf 11289668611578869858322) (lf 8855401004873196158992) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 15101305051) (lf 12214501430) (lf 15101305051) (lf 15101305051)) (node (lf 9445872513900345000124) (lf 990896933328093234) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 33537319477269) (lf 123156241842220) (lf 9003001993354556440618) (lf 33537319477269)) (node (lf 138001394393267) (lf 9298140881439586730008) (lf 138001394393267) (lf 138001394393267)) (node (lf 6778560549) (lf 8855446067257749012544) (lf 6778560549) (lf 6778560549)) (node (lf 3408153) (lf 134148203790399) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1155205) (lf 3391829) (lf 828739301948194828) (lf 1155205)) (node (lf 88255274378863047984037892) (lf 1080977167783411747) (lf 9003074078436385194076) (lf 88255274378863047984037892)) (node (lf 14698504331) (lf 136350717116456) (lf 14698504331) (lf 14698504331)) (node (lf 111225898279995991999184976) (lf 860278798225293332) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1171471) (lf 3539327) (lf 9002920916466635718676) (lf 1171471)) (node (lf 7315234853) (lf 837748699420786704) (lf 7315234853) (lf 7315234853)) (node (lf 65426781003847) (lf 1080977167783411756) (lf 65426781003847) (lf 65426781003847)) (node (lf 17249018101) (lf 860280998456541222) (lf 17249018101) (lf 17249018101))) (node (node (lf 12282175639) (lf 107212853379100) (lf 1062939679261245476) (lf 12282175639)) (node (lf 65424633258023) (lf 6715371531134182948888) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827035) (lf 136352327729216) (lf 1827035) (lf 1827035)) (node (lf 2056383) (lf 1062954527768805432) (lf 2056383) (lf 2056383))) (node (node (lf 103914386137229) (lf 1080971124630487086) (lf 990893079265837112) (lf 103914386137229)) (node (lf 68723570860061) (lf 1080949679992438812) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528037642343) (lf 8265123242996786741326) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195173) (lf 122610311200848) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 1062926485121712140) (lf 11208417415)) (node (lf 100617059360903) (lf 1008923977362178134) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929465358) (lf 8855364989270316662824) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662547) (lf 1004418175557320724) (lf 16443662547) (lf 16443662547))) (node (node (lf 7600842263877932630150) (lf 837759150552727568) (lf 6936723459416915230756) (lf 7600842263877932630150)) (node (lf 131403384938639) (lf 9297942718657935556624) (lf 131403384938639) (lf 131403384938639)) (node (lf 51133398278219) (lf 1135039055815114796) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 1062954526560845862) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893333) (lf 11274838056) (lf 828753597881057318) (lf 10268893333)) (node (lf 35737953558569) (lf 1116976278525018136) (lf 35737953558569) (lf 35737953558569)) (node (lf 942183) (lf 123159664394326) (lf 942183) (lf 942183)) (node (lf 8657969249) (lf 111063492804676) (lf 8657969249) (lf 8657969249))) (node (node (lf 778263) (lf 14631329882) (lf 103359462277180) (lf 778263)) (node (lf 138551351550108) (lf 136349911810076) (lf 138551351550108) (lf 138551351550108)) (node (lf 16040960235) (lf 8855446081551400173658) (lf 16040960235) (lf 16040960235)) (node (lf 3326257) (lf 120953259155548) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2885787659) (lf 3228009) (lf 9002749779680795328532) (lf 2885787659)) (node (lf 57728185999397) (lf 1135039058432458864) (lf 57728185999397) (lf 57728185999397)) (node (lf 50033618231379) (lf 13825065004) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028069) (lf 860285396368900132) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10403094675) (lf 1135014318145765392) (lf 8707628904894762926116) (lf 10403094675)) (node (lf 4362444841) (lf 7600923328666862616592) (lf 4362444841) (lf 4362444841)) (node (lf 9224371956933029609626) (lf 8265006131814288850990) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792886373586534460) (lf 1004423674591936554) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107127827) (lf 107214061027372) (lf 6936804527508742930474) (lf 6107127827)) (node (lf 136902151184553) (lf 8855301930079440338968) (lf 136902151184553) (lf 136902151184553)) (node (lf 1925315) (lf 8855401025763917086774) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 129757338239044) (lf 3219847) (lf 3219847))) (node (node (lf 1318945) (lf 981891933365026870) (lf 120952453644356) (lf 1318945)) (node (lf 1153027620231151800) (lf 9298167905236374257692) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 139104396091627) (lf 1004393985764278284) (lf 139104396091627) (lf 139104396091627)) (node (lf 3375425) (lf 666609715228344332) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 9002677717688710758412) (lf 548869)) (node (lf 2214797329) (lf 864793393975787578) (lf 115454224498756) (lf 2214797329)) (node (lf 565315) (lf 837761893560320040) (lf 565315) (lf 565315)) (node (lf 16980517101) (lf 860288693293219852) (lf 16980517101) (lf 16980517101))) (node (node (lf 5033385995) (lf 3244397) (lf 9002758786880050085908) (lf 5033385995)) (node (lf 12416524453) (lf 6420151563962208682000) (lf 12416524453) (lf 12416524453)) (node (lf 102158438020456222141603906) (lf 16107044908) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 138554908754148) (lf 860290893927120932) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 12013756563) (lf 878297595049787416) (lf 6936804524210208047140) (lf 12013756563)) (node (lf 7583670289) (lf 8855301925681393827856) (lf 7583670289) (lf 7583670289)) (node (lf 53332555816989) (lf 1008901980485746734) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067049149) (lf 1099000916034355242) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12550643867) (lf 100066497314860) (lf 846770193132126250) (lf 12550643867)) (node (lf 1116994424628641944) (lf 8855364980474223640600) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 8929278100447367282850) (lf 9298167921729048674362) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457287) (lf 122609103093830) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1597579) (lf 3359055) (lf 747674510937079820) (lf 1597579)) (node (lf 303139) (lf 1116999922857476160) (lf 8117513259410799607882) (lf 303139)) (node (lf 12027736546106338197510) (lf 9150368779262130241576) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040714415) (lf 990896930777956364) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887652997286160605194) (lf 3375485) (lf 9002857866071852417044) (lf 9887652997286160605194)) (node (lf 4094009387) (lf 92368640737296) (lf 4094009387) (lf 4094009387)) (node (lf 64327135158341) (lf 927847081589604396) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 1004418176631062564) (lf 16577650871) (lf 16577650871))) (node (node (lf 83572884127876) (lf 107212853051420) (lf 9002857874867945439268) (lf 83572884127876)) (node (lf 133602945163411) (lf 9298167898639304491024) (lf 133602945163411) (lf 133602945163411)) (node (lf 16980386013) (lf 138550679928886) (lf 16980386013) (lf 16980386013)) (node (lf 1007735) (lf 1098983324385181746) (lf 1007735) (lf 1007735))) (node (node (lf 85837127537679366701088780) (lf 138551552344108) (lf 9003001997752602951730) (lf 85837127537679366701088780)) (node (lf 7010609527555859234970) (lf 92369446043676) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892455) (lf 9298276011418640646208) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 1004418179181199434) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074183301) (lf 3424599) (lf 846753700323491852) (lf 11074183301)) (node (lf 1026913085091496068) (lf 117660831105108) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15906611341) (lf 8855256902879259574312) (lf 15906611341) (lf 15906611341)) (node (lf 17181843694) (lf 860288693830090772) (lf 17181843694) (lf 17181843694))) (node (node (lf 5301723143) (lf 878287698908119056) (lf 1098959680724140052) (lf 5301723143)) (node (lf 59927477723173) (lf 1008885487811002384) (lf 59927477723173) (lf 59927477723173)) (node (lf 14430134423) (lf 136347495596076) (lf 14430134423) (lf 14430134423)) (node (lf 8389615731) (lf 1004403883113906214) (lf 8389615731) (lf 8389615731))) (node (node (lf 14429642887) (lf 1080953531236483100) (lf 1062939679261327396) (lf 14429642887)) (node (lf 101717107957927) (lf 9150341748868272947224) (lf 101717107957927) (lf 101717107957927)) (node (lf 12987084341976450695248) (lf 123159127523406) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1958079) (lf 1004413780195098684) (lf 1958079) (lf 1958079))) (node (node (lf 8117288054694580748428) (lf 13087752250) (lf 101162049732664) (lf 8117288054694580748428)) (node (lf 11658900736126696767532) (lf 7084333436405832597532) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 108807751488355205487820840) (lf 1008926169741606996) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162407) (lf 134148203995216) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1187973) (lf 3490145) (lf 9003074034455920082956) (lf 1187973)) (node (lf 8486322021408760414342) (lf 1008926176385433690) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1071978770998050958) (lf 9150666016837537234984) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315699) (lf 122605479460884) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035389081661512728588) (lf 89619862028304) (lf 8117315080136474017828) (lf 10035389081661512728588)) (node (lf 8781505959233624260750) (lf 9664364560) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 67626072629275) (lf 113261375242286) (lf 67626072629275) (lf 67626072629275)) (node (lf 2072701) (lf 1004403883382341674) (lf 2072701) (lf 2072701))) (node (node (lf 101715631349909) (lf 878307491728326696) (lf 8707709970787567370278) (lf 101715631349909)) (node (lf 66524279136281) (lf 105563317338136) (lf 66524279136281) (lf 66524279136281)) (node (lf 106994141370981130044981282) (lf 136354072559706) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050817) (lf 6375997508) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564833) (lf 16107044931) (lf 1098981670956613692) (lf 1564833)) (node (lf 516143) (lf 8265006121918684200988) (lf 516143) (lf 516143)) (node (lf 16846250187) (lf 122606552866852) (lf 16846250187) (lf 16846250187)) (node (lf 3326259) (lf 1099000919389798492) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 155659) (lf 3260741) (lf 6936714439023520940044) (lf 155659)) (node (lf 6510092321) (lf 107214866645050) (lf 134148203872324) (lf 6510092321)) (node (lf 1663171) (lf 963862685005742120) (lf 1663171) (lf 1663171)) (node (lf 7584211023) (lf 105012756250636) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 3482023) (lf 9002776801278559600660) (lf 11476770955)) (node (lf 90067113590792198824411146) (lf 8855121781696298680336) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 133605361377491) (lf 927841584031383596) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147495) (lf 90166329376804) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 878304192119652376) (lf 828752496758816804) (lf 1220629)) (node (lf 7583834129) (lf 8855364976076177129488) (lf 7583834129) (lf 7583834129)) (node (lf 68725987057749) (lf 9298140893534214635566) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224522429) (lf 122607492431922) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12550627467) (lf 113260637044780) (lf 846770195413827626) (lf 12550627467)) (node (lf 33539064487979) (lf 1080947480969510936) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258181) (lf 9298086860234290741312) (lf 7047258181) (lf 7047258181)) (node (lf 3293453) (lf 122609640030278) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3178833) (lf 765688907030675468) (lf 1089541)) (node (lf 1351843) (lf 113262784577614) (lf 1098999263142838352) (lf 1351843)) (node (lf 50033081278475) (lf 105564391079976) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211049) (lf 1062954524816015372) (lf 7584211049) (lf 7584211049))) (node (node (lf 9731940491) (lf 3506557) (lf 990873288056537108) (lf 9731940491)) (node (lf 24741897609229) (lf 8264898028930557345808) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995510293) (lf 1080969471201902636) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306077753) (lf 105014367158308) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1677910035) (lf 13087506460) (lf 990882084149559332) (lf 1677910035)) (node (lf 1089971177395601554) (lf 7084252369413516525592) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1135030266232520860) (lf 136351925076026) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105591) (lf 122607895101496) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736230924) (lf 878301994572759086) (lf 846777891995222072) (lf 85837127663781805736230924)) (node (lf 9224227823600260169882) (lf 783712100156801052) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274535) (lf 1080977167783460942) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 1062960569982378058) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764917767) (lf 3391835) (lf 8117414146134136815628) (lf 4764917767)) (node (lf 30239724216359) (lf 123158389325908) (lf 30239724216359) (lf 30239724216359)) (node (lf 129757137682572) (lf 864783493069537320) (lf 129757137682572) (lf 129757137682572)) (node (lf 7852679219) (lf 81370236370964) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745239183) (lf 878297594512916496) (lf 990873288862040084) (lf 11745239183)) (node (lf 3154468903) (lf 95667175669776) (lf 3154468903) (lf 3154468903)) (node (lf 2040023) (lf 1080983764853276716) (lf 2040023) (lf 2040023)) (node (lf 8255332443) (lf 122606687141926) (lf 8255332443) (lf 8255332443))) (node (node (lf 31337759301653) (lf 92369915838504) (lf 1062939679261524004) (lf 31337759301653)) (node (lf 100617327796375) (lf 864774695634173976) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450596896) (lf 14362001492) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658067577) (lf 122608163815484) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117414157133615890572) (lf 13826023502) (lf 8707854095871248138296) (lf 8117414157133615890572)) (node (lf 139100906021021) (lf 8855220867485170778140) (lf 139100906021021) (lf 139100906021021)) (node (lf 13282196226605860028456) (lf 1135030259721961556) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3162411) (lf 122609640210514) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1253521) (lf 3195235) (lf 738671707312914452) (lf 1253521)) (node (lf 31338833174565) (lf 1135026965952036954) (lf 31338833174565) (lf 31338833174565)) (node (lf 62127843434513) (lf 95663149137964) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727597867123) (lf 1098983322371915796) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1204243) (lf 981874338628845584) (lf 6936741473815424745508) (lf 1204243)) (node (lf 7583686701) (lf 131951059927056) (lf 7583686701) (lf 7583686701)) (node (lf 121510733439179) (lf 131953073193006) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 93464864260138) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12416393365) (lf 981891932425502760) (lf 1098969576328691750) (lf 12416393365)) (node (lf 66524279021593) (lf 123155503644696) (lf 66524279021593) (lf 66524279021593)) (node (lf 1876163) (lf 138553498501216) (lf 1876163) (lf 1876163)) (node (lf 17248952545) (lf 120959097602116) (lf 17248952545) (lf 17248952545))) (node (node (lf 1564827) (lf 837769597188259894) (lf 103361072988220) (lf 1564827)) (node (lf 1564847) (lf 8265069172313467502620) (lf 1564847) (lf 1564847)) (node (lf 68727060930605) (lf 12818645087) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522871) (lf 134148204068959) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 738667310071709708) (lf 1204357)) (node (lf 15100813469) (lf 1008913531397734458) (lf 120953259130948) (lf 15100813469)) (node (lf 1459221259480481796) (lf 1134999473395957800) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194347) (lf 76972189859852) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476885643) (lf 3375481) (lf 828743699860488212) (lf 11476885643)) (node (lf 102816082649227) (lf 702640709660016656) (lf 102816082649227) (lf 102816082649227)) (node (lf 1089990970954113218) (lf 1080963973643681836) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986667575) (lf 122606552924196) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980732527781374738436) (lf 963859940656201752) (lf 9002839860469435924516) (lf 83418980732527781374738436)) (node (lf 11216124835160998084624) (lf 1080943082922999824) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 12839492374438441861204) (lf 9298239972726016966702) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139104127525053) (lf 122607492530226) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15944730714125) (lf 117660831105068) (lf 1062942977796112426) (lf 15944730714125)) (node (lf 94905178124558541550665754) (lf 8855401009271242670104) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693605) (lf 8043744292016778559552) (lf 7315693605) (lf 7315693605)) (node (lf 3293461) (lf 14966128710) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483200005) (lf 3162451) (lf 9002776796880513089548) (lf 2483200005)) (node (lf 1351717) (lf 981897981551394894) (lf 1062964968028962898) (lf 1351717)) (node (lf 12175328519691862294538) (lf 119858042454056) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584194641) (lf 1099000914021089292) (lf 7584194641) (lf 7584194641))) (node (node (lf 10537279629) (lf 3408255) (lf 945837291111759892) (lf 10537279629)) (node (lf 59926403964941) (lf 783705503087034384) (lf 59926403964941) (lf 59926403964941)) (node (lf 12544200348022960848916) (lf 963883575726948396) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13872528070710125199416) (lf 1062972118612672548) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5838921751) (lf 864780749122306076) (lf 945846087204782116) (lf 5838921751)) (node (lf 31339772796967) (lf 756688303235072024) (lf 31339772796967) (lf 31339772796967)) (node (lf 778327) (lf 119859653066816) (lf 778327) (lf 778327)) (node (lf 2056439) (lf 990896933730746424) (lf 2056439) (lf 2056439))) (node (node (lf 103914654638229) (lf 963877534318641198) (lf 909828284765208632) (lf 103914654638229)) (node (lf 68723839311931) (lf 927827290380140572) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911015) (lf 8855401038958056620110) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 115455096930384) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1237127) (lf 3178845) (lf 76971183210508) (lf 1237127)) (node (lf 88859811120682653817520134) (lf 138546787287075) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 61028331806795) (lf 8855301938875533361192) (lf 61028331806795) (lf 61028331806795)) (node (lf 7718199347) (lf 81370236452884) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222791) (lf 13087408144) (lf 9003074038853966594068) (lf 11745222791)) (node (lf 96218744414351) (lf 8264925050528321617936) (lf 96218744414351) (lf 96218744414351)) (node (lf 2039961) (lf 1117015860944044076) (lf 2039961) (lf 2039961)) (node (lf 8255135803) (lf 1004423674323501094) (lf 8255135803) (lf 8255135803))) (node (node (lf 1261038683667218452) (lf 878297596123529256) (lf 8707628905994274553894) (lf 1261038683667218452)) (node (lf 9076653869361651826838) (lf 981868287690637336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876645) (lf 16643981396) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 12818366532) (lf 8658034801) (lf 8658034801))) (node (node (lf 221207) (lf 14362632278) (lf 9003074058645175894072) (lf 221207)) (node (lf 1135012671898730652) (lf 105563585773596) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7449960491) (lf 9298140915524447191126) (lf 7449960491) (lf 7449960491)) (node (lf 3506479) (lf 1098993770618060882) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1138699) (lf 3342691) (lf 8117306064141126238228) (lf 1138699)) (node (lf 57728185999399) (lf 1135030262339436640) (lf 57728185999399) (lf 57728185999399)) (node (lf 1513271052884099088) (lf 12214255660) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 13724918087124272316500) (lf 1004393987374891044) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5570256915) (lf 1080953530431176720) (lf 765702101975515172) (lf 5570256915)) (node (lf 4362461201) (lf 8855256889685120040976) (lf 4362461201) (lf 4362461201)) (node (lf 9224371956933029675210) (lf 7600923345159537033262) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419804) (lf 945860936517435434) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1946378259) (lf 1116999921246863400) (lf 1098969576328790054) (lf 1946378259)) (node (lf 101717107875993) (lf 8855256894083166552088) (lf 101717107875993) (lf 101717107875993)) (node (lf 1892547) (lf 864791189650931766) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 14966128708) (lf 3162371) (lf 3162371))) (node (node (lf 1564815) (lf 927848737836482614) (lf 1062952873401057340) (lf 1564815)) (node (lf 106115557171361) (lf 8043744272225569259548) (lf 106115557171361) (lf 106115557171361)) (node (lf 13429788193594314407980) (lf 738667311078342668) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3522875) (lf 6051198665889813790732) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 9002749775282748817420) (lf 1204359)) (node (lf 12953329809) (lf 1135014320964337722) (lf 1098989367538040902) (lf 12953329809)) (node (lf 47834057990151) (lf 7600842277067709333544) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943823) (lf 76972189941772) (lf 16040943823) (lf 16040943823))) (node (node (lf 1155085) (lf 3506553) (lf 8707691946493453205524) (lf 1155085)) (node (lf 1053937981793255562) (lf 702640712344371216) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8929206034056095482002) (lf 102260219002924) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 105014366961700) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321931657349) (lf 1080971123154092056) (lf 846766895268331556) (lf 86321931657349)) (node (lf 11289920813158002606098) (lf 8265123208911926280208) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 139103322218715) (lf 117659958689846) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513899808129212) (lf 105015306682418) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 33537050976269) (lf 123158389325868) (lf 1062942977796407338) (lf 33537050976269)) (node (lf 103916399583387) (lf 9298167903037351002136) (lf 103916399583387) (lf 103916399583387)) (node (lf 16443613413) (lf 9150593972437638709312) (lf 16443613413) (lf 16443613413)) (node (lf 3424537) (lf 134148203995206) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1220741) (lf 3424597) (lf 828739302619283468) (lf 1220741)) (node (lf 10773348921001831055364) (lf 1080977171206242382) (lf 1099008059235991656) (lf 10773348921001831055364)) (node (lf 8634058124478159274122) (lf 138549740404776) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753663541484) (lf 860280997248581652) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1140973575) (lf 1597475) (lf 945837291111841812) (lf 1140973575)) (node (lf 4094009357) (lf 864770297587662864) (lf 4094009357) (lf 4094009357)) (node (lf 65426780905495) (lf 1117005965339246636) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712114361) (lf 1004396186532397094) (lf 16712114361) (lf 16712114361))) (node (node (lf 14429659287) (lf 963877533110681628) (lf 909817291662245924) (lf 14429659287)) (node (lf 93694038668630720082395158) (lf 7084306412609045069848) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827031) (lf 138551351017536) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 1062972119954849848) (lf 2023663) (lf 2023663))) (node (node (lf 121506572181645) (lf 1135014320159031342) (lf 101162049634360) (lf 121506572181645)) (node (lf 35738221912093) (lf 1116978477548273692) (lf 35738221912093) (lf 35738221912093)) (node (lf 66527500754985) (lf 9298140911126400680014) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227941) (lf 6980100176) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11342585991) (lf 3375457) (lf 990868890010124300) (lf 11342585991)) (node (lf 127005875364007) (lf 1080981565829988387) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644900102929432590) (lf 1080956277062533160) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662515) (lf 990896931314827284) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 878304191582781456) (lf 747687702660694052) (lf 1187857)) (node (lf 855780147877691534) (lf 100065222246416) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 67626206978131) (lf 1135043453861691436) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980598971) (lf 1062972118746890278) (lf 16980598971) (lf 16980598971))) (node (node (lf 101715094462613) (lf 13087604776) (lf 8707691956389057855526) (lf 101715094462613)) (node (lf 35737953558553) (lf 1134990677302935576) (lf 35737953558553) (lf 35737953558553)) (node (lf 843843) (lf 131955757547606) (lf 843843) (lf 843843)) (node (lf 8657969217) (lf 111057050353732) (lf 8657969217) (lf 8657969217))) (node (node (lf 86441664369572614215221262) (lf 15033720928) (lf 103361072889916) (lf 86441664369572614215221262)) (node (lf 1564735) (lf 138548935098396) (lf 1564735) (lf 1564735)) (node (lf 15906726091) (lf 9298167939321234718810) (lf 15906726091) (lf 15906726091)) (node (lf 3162419) (lf 122610311299164) (lf 3162419) (lf 3162419)))) (node (node (node (lf 5033271307) (lf 3309929) (lf 6789149498030877360148) (lf 5033271307)) (node (lf 7046897705) (lf 1135039060579942512) (lf 7046897705) (lf 7046897705)) (node (lf 63227757764691) (lf 688172) (lf 63227757764691) (lf 63227757764691)) (node (lf 1135043461982863588) (lf 1004400584444756004) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013707411) (lf 878287699444989976) (lf 9002776810074652622884) (lf 12013707411)) (node (lf 3020234769) (lf 864770298930003984) (lf 3020234769) (lf 3020234769)) (node (lf 9224371956382669815962) (lf 8855301942174068244526) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245805) (lf 105014769811498) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107127819) (lf 360483) (lf 828755796904312874) (lf 6107127819)) (node (lf 136902151184537) (lf 9150449835259330035736) (lf 136902151184537) (lf 136902151184537)) (node (lf 1925283) (lf 9150666024534118629430) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 134153237332036) (lf 3285391) (lf 3285391))) (node (node (lf 2214830105) (lf 1008913531129298998) (lf 134148203790404) (lf 2214830105)) (node (lf 9445602264933595545760) (lf 9298239962830412316700) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16175177963) (lf 860280996711710732) (lf 16175177963) (lf 16175177963)) (node (lf 3408193) (lf 666609715362562060) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p33252 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21a442447eb913a1faa9aac2fd19114d4e33b84191022224a8b7c0f116f14206840916ea6a30854200534f843610029a6c79711254d2e2fe86030b0d4d263a582dd03f54d1e06b80d3005910662038418a68b006c2b78246a68715dc0108264a68314cc3b0854aa2d70bfc1808b068937104424d5081a1024214259916aa10312ac2539080a67f0fbc067812aa67b080c1da817903514cee2559210a67312cc2559212a66f1d6429b912f08fa213442788b51156217c422854b03a6130a99ac7590a222dd4102933390d606a43d6c8070f594cc69988aa3060a2ac2998c303061e304a897c1810dae11f4275512d8dbe0ea283bd077225a41bc252912e8a9f14cc2a7532f8c32185c2c3532d90c6226e44e889a96eb14cc10285110a952cf65ba932d167e0d8459e532d86da0d9c6204b7586de0d941b58b7492232444480836d12cd24461b7836b12214cae6278c5108fa314a6cdcd951b3211f46cd532980b200fc03a52bd8fbe20228f1d0d1243212a491a4b79880e00e408c92e70831126e334849a968f2de45a3516fa10e45e4254916e9af739cc7ec84a91f05289e85391f30952478a24dc10b093525de3b192bd262e161a490c977144e0da44904c498aee008413343ab87d60eaa5bfc04100b201d25bccb7906d20d7c6244b7998b20d8c6bd4b4796f22d1c1ae8b7ea64f040424e53258036008403a5323a62e4c6a990c01f00e94c7e29f853b09b14c76199802d052e063c1d6531b80b2099a98cc53d0a7e125a98bc5b90b6e1d2a18fc22d063d4c5620881010935452e36f83aaa0ef452c83a84a120ed452e25784a922954c4e2ea822b056a4a8a95ec76325794c463b383fea61f104424d51ffa3fe481422a920e875b0fac1d6530d87d61b7c1d6530b8bd6026c15042e587de0b92984c3e9042a0fea125c22f0b46092a983d307205a0aac829530785820a9c81a5257857e495a982c58f0b950a3e115807d051d480e2ea85db24054c0e17093018c4a18842c34415880e1052692c22b00fa0a523e7c2b70f9d100e3b9840296cb2d949808d1b06da3492980c35f06ce34f25b2cb7316ca0d845b352ff808e048297ec7510df14bee1f5865b0cbe0eba97cc03508354bde1f5865b0cbe0ea297ac22b01120a52977c22f25dd106e2ca841a8f9f16542ea8407045601f401a82950f9e106a408c85d10214bce2d186808f2f21743cb52f1808a090a977c04504954bb62cf87130d014bae38a8682a5d3101c0d09289256a4b9e40987998ff61e62972c3e90ee6088c1ff52e38ee6154a970c7730446100296fc0cf01d94b761e892db8ece100296cc75507e94b5e299875d08e2153296ac21f08014b4e2038595082d4b4604482928fbf228c3ef4249845e011c12452cf8216127a1a1c3e506850c9e016925f064e0d52966c045048d4b2e29f8143259300b40c181fa8fa722d43e947a790c21b6e45587a68db31b6c36c8586848f08bc123426584620992963c3e90eda0dd420152c587d2100a233c54101b6119a961c80310cf21a443352c1808649ec01652bf8dae06041cb52bd8c2e1d2a95dc53d07d61b943a552b98446100a95bc66902160cba0e7c6590b0e1a6c34241cd839a07840e752a38ace4a8c2fc52b5896603c408d52b38b2208fa958c5b500a210a2957c61d0c894ab63b18718a557210c45a879aa5531bbc2fc52a78ef22022952c5672547220c451886ca54318c494fc5d30be94a762ea82b70be94a6e05d81b1036a07ea94cc05700aa004c9489297873e07ea94ac4170bf24a4e4068887912a221a948c1bb01d602ea945c6330b911f3e94587cea51f09ec11e477f8efe224433c528d8d4e05241aa481f903e4a2e451880882cb18cc2fa415d82ca05740fd52898b3200e4259841aa50f12ac079811aa50b166c1205283840a077c2a587af116a217a940c11b0f821e564458794a4ff04d434881590d6a49f63d08869113d1c8e30d86448c9307940f182e50e7e0d5a095c61d05c904960958017024917ee04780ba8bef15c42b781b1036a1c8a0b3c5fb0aae17da0afc15f02ce04820afd27b03f6057c09046438c861cc4324527b81fa03ec0fd526b855649aa938c22f0502090a3e3d2710f8d119e3138466a4f30fbc171472383f604ec02e80fb24be49e2390c7210e5a1c8a929c23524a549e60a1814aa4cf001c0019266a4ef1504233481b90ba206a40ac8a3103d1de63bc8814a4eb001400085af04a949ce40a9271914621e2937c8a30f9d49b640b8820a4d7001400185d5052520ee3bf883aa4d3001c000887b8b5a109a3bec77d10f5205e3be8816a4cf174c21a47e19046225441c47c98f9222943f052658bf2207c4518882904b168490d42df87de0b7a3c1c78310491f8e45187c68fa31f8c44a87d0a4c708bc12552618ea61d742f84793820204a20a3c865111e1e4a0a1c143028e00b292fc145028200b209dc13b027200b2200c3e9080149761e582150801496e3f888b5114d1a2607f832e80cb017c032802c8d071a242b68682a4b30af415d82a52069454e8a982c3203d495e16182a92321495631d863723a5494e07f865f065d49460f181eb0395493e0f281ed039508f6113823ca49b08c42ba832504d1492e39a872d030e0eaa924c0ff005a160419852478c6e18ec8fb524580b601740fd5243808604a2920c20f07e9) (ReplayFast.packedGroup 6 0x5629ecc0c908bd4f4e1ee8c8927a635c43b8936126da01c457853d78dca13fa9b6c2ed26d94f5610d837b25894f4e183928595e21a5603893608c2704dc26243978d9a05e41f185130ea60814299885f10c21fc436d889107320e5c0d481ab0df61be4942807d0baa193c07885f5110649bc3ef87b905260c7c34a861310e14f4607680cf05f233c29e7c6e303160ca41d747a98f524f363cf8154a7970c3c69e53c98db61ec2458c7ad11614f1e037838aa78b0604276536f825a07ea9b0d36f26c14f0e1918350a78304f41ab53bf80b209929dec29f075d4eee2229276a71b1834322536fa71a1dc49b753b9a6fa15329dbc221271514ae10b852b0aa54ed62d08244a767062427e53b18c1e11729d7c4ab240d4eb62f68450a75705ec28693a98d9613b29d3c43b09f94e961118552a71b35c49c68c3ca74703449d0c0b701d94e7e0c886e509f94e7608981a8a7371e8c42a539981a203b29cbc0cf24f14e563d381aaa727033c9c2539182f206aa9c7c2210aa54e361808c88a717149c2a953898f42200a9c3c17b0d9611f427553858c3a49e29c1c62724f120ee41d880ea7031b2c275537f912221da9bec6fb26f7224443052998bde4a62201c3e908054de605b81c6a6ef085c2948552a69320443da533790e2217a991c78510bd4c7610a92c480af015402b81faa6071e043da52e983be21d2971c61b08d14b6605d92d1803a01d295cc59926a5159e4458566a56b143c6ab52b38a264dd2954c04104854a6e01c9352a533190c6b852958c3a0b82948c10b0cd20cc2942c6f90b261bea4bbc23112ed4a0e11a931ca4930fbc9a4524180864a6a193c3ed064d45ae2999282a25f007494c4b47880e4a522fbc0430bed0b8e11882e2967b1a4499b492187de4c0a488c2312645152e3ac854a917b164c95448bb846a492245cc2fd22d522de29a912e916b244449048b3967a2d1a455c53b25c522a61f092d88837101c20d48a580724ba2451c5db25a122763b886448c93079c32448958ede4ae243dc40910f5223e01b928490d3089c959485d807a4a42429c03925690c76116831c8473089c11c429184560a4214ac22b05290a4e11582928873102c21c454d8a661532211c409084510a62048428868b0f941a242578452095a129c22904a509561148254886b102c21a434187ca0d0219fc3e5067d0b561f382d4847f089c11f423b844e08ea120c22704810c861168320900f0f8492043f587c20fd220bc407082d104e203841289131034244442588121092213c409084d121e2068486891b103424644e98a6a13a2276c53509d9117629c845c8f5f201c3d74805900e20123fbc8070fed1fbe40387ee8f47201c3d141df90d2077a3d5c8690f5520ae434882a8ff721a442947a190d21e82008c7fb00211f763fd87dc8f8b1fec3e247918ff61e423f3c7fb0fcd1e0642e8780906b217441a478f90ba1e3a029c88f00a52236447888c9053223c414483f913a20fa423c89d108d224645588a8909f22ac427483d915620f23f9c8ab0fe521c645a88708f0b22d43c2484d916a2132421c8b51085209e45a88268fe322d43f847e9916a1fa2445c88b1121216e445885a8ff3222c3fc4859912a2162419c8951065208e44a88228fb722543ed478d912a1e32418c8a510611ee645187b88eef228c3bb4837914620da395c8bd0e5521de45b872a90eb22ec395487391721caa438c8b30e55159e439856690df21c42b3486d90de159a3dcc86d0acd1ede43b85668f6b21d42b341df8f6e077a3d9c7b503bd1ebe3dc81de8f0f1ecc0ef47858f5e077a029c78700a500463c280108f031e04008477b8ef600423bbc77700210e561f18394872f0f8c1cb439987c60e62275c53509d5130629b84c0898714dc26144c58a6e131222fc53908bd10ce2058432886f102c21b4431881610c2245c40d09154dd6299854a8a8f14cc2a345498a6615229a0c20f268144b61f5912c96ff0a0c5bf531187d24c42201c22308054c6e118931aa2970fac8a5532788224c9a978c22f25e14b5e10692d6a5eb176c97a5373843e4b7a967c669259d4a262039288a57f0f8c95f52b188124ac2095c3ef025549c6023927085c30fbc17042e787de0b9a121c22f048509161178244853708cc14d429f84660a7a14ec233053913de29e84f6887f103c21f4689846a1a22232c54108c9118e2a0846288d31504234435387da0d4a1abc3ed06ad0d661f68358892f104424b43af87d60eba1d4c3eb07510e9e1f583a684cf08c413342638462098a134c23104d10a8611982a0865708d4195432f846a0cba24fc411093d1266208849884c308c413044c98a7e13221a8c3ed06a10d561f68354a4bb0fac92e4333846a0cca196c23506590cc611a8330854708cc151449d882212721fec3e907f90ffe1f483fe87f70fa41fd44ff8a7a13fa27dc53d09f513e629e84f889fb14f427e45538a76154a98cc5a125994c2e2089318989308cc98545858b0a31229b8c5a304914b7610a92dca56f08d495b528d87da4a329b7cc3d19120ba41808d7126db33c49b5c61d0c8d4da602d8264a6cf00f403a536582aa4d8e431879f913a1e7a171c26104ce16dc17153619a7a4d5461e535fa55e33c29aec2df01ae033c03a47b18f62077a9adc03908314d6608d92e708314d5e1e28c889093)) (q (ReplayFast.packedGroup 6 0xcaca52c56d002e091aa4fd49f07da0fbc1f48d1b18560bc4670549f87da0fa4a4f817307015286619835d1a65527e76283e9293e5282a51c65d264d527e26b949ea94352841ae836316cd528659d835f185d527e1f683e90d2a0e0c762836106ca30baa4ec3ed07de526e02c8260a9330f8c3668870a92f1fa43fe549588264f6c11e5493846608c417054918ee24f52333c7690c81198e3338662a91f1b3437d548d8ede4e3aa45d32d0d6d52260649410a863083406194310a9d521e05b82130395521610d83faa907064437284faa7df1d4c9f740cd81960334016421d843a4e2e3b2938aa903088c455547f8d2e04dc1a2547d843e51b61be946ca8f70b949f5873124b951e61e2828d27f951de1e283bd194551d628981aaa8e704d434884c2a8e31f143db546f8b3a1062a36c76d258951ae13f8279229d1fbe2a794670fde21aa960c08f04664b02a34c20502f6141c9cad39526e91fce10287f2a8ab0d9ca2a546786ce04cc3498344a8cb0b0c15e901aa8c70b0c15e900ca8c3410c15d9114a8bf453c15d9064a8bb17bc37e545b829213229dcc6cb277151661058158a8af1a443594c93826604d4649545582665142084c18303890416084810503f5514e3ae8d60a8a31d649f4c20b27d14bf6365850925f922561f683711129513e1f5818703f551360c383aca49b1cb4323434fa49a0d3aa25c62701b611a29e6c137279951260db927aa88f023ca224b7396e6105aa22c5e1053d510e14f8093011e03b2986c3cf261951060c3914aa87f197c34247f382f21b5c28383990fe606aaa1ec03d01754c8e29981352646153a9f1c62727c550ee16f81f306b150e62f482a08fdb1b2c37d47a18f421fb23d4c7a9035d50de0a08350a86b0b7c14b925ea8670c8c9a3543188ba20a64148864a833143c10593eea82703fc19552d78a1e1b3497e937b25ad4fe6186830718294fbe9ba937b0df14ee63a993b8a7db4d1c17244f98822103c27c53e381b60b929e6c69706854eee21d93ba905b1ebc41653c9831a07ea9ddc72d0e6213f40f69276a7070dc4962872f0e6235b29abc8b103551fce3d587f48fab1fcc3ea5285a79206a2827c16f02493fee2c784169aeb010c05d4d7183da13f26abc25905c20b7c39f8d569adb09641728d5783e60d5a6a5c0db270534f603f8035082e33c60528c3d8f22204a5eec813082d2dce2e58af18efa202a34ac69525091c8e81c82bb220d1a569f78af10e462f749f18d710d2a1dc49708d6d19e24d5c6ba4af1a7c635c434a940f27dd1c8e34a8bdd187a35c43918d750ec64fb469e92e119e235b2391cbdd16e64fbc61e8d71279a079457880e50d2a1dc49708d6d0a2611b48278d4b0e46186c9dd4b7397ba30f46b893f903ca2dcc6a5861b24ee4fbc3b884410c892dce5ee8c3d1ae22bc4072869508da35b410e8b73024a355c0898ffb088e190a9fccc3d1ae24f3634a940d27dd30f61878c3d1a794e9e10b93f88dc70fac3715355807e015c016529980ae01d28d5d37b26e9359e36e93a69ac30814089941316e933c6578846d1a96186c644c6070c7d30f61008af10d2a11c46b6822325ca1dcc2a985270a3a0d6c26a84cb0a0235d46b38d5716e635840899387026a4f344284af18d2a2bc494c8d3d26aa30f464482eb060a33c46b880cf02560964142828300da2d948d582b9221d4a66578929904261a5496a83fb080235c43988c8906020bbc61e8cf1019e506294ccaf10d2a4a6496d8d3d19120bac1828cf11ae250be30e942d8ec6191aa15c5a304894a6694c8d74a85305cc1c5529997ba2bc434a929919120f148f685131ada4b849c78d3d0ede0c146b8529997ba1a5464483c52852111c94c91f0a853413415d82c3223e47c4a13c041284b168493154238276497c1c3536d909e2182578caf126da4fbaa10d3db08314db6578942126da35c2a10d3e315e1507e12e832300594b563b892d4a59702b405992caa7f705e49fd541d83060614016541b831607eaa0cc28505c94fee1de93faa5b7087c96d54178312072a1a7c34f065d4c360c3930ca82b153ca09d36302b51a7e34f874aa823185422e46e38dc60eac331c6630e95503e10a940d8ee21002a05c047049550260239262a80f172ca02c77d0f79500e40188670a9d50060bc83b503550e5e1de8396a7ff144c3a9854ca69f1d9c9a753fd82f24fee3668398a7f31dbc2a94d2f8bc20a7234ac6951a5d4fde15d9030a7eb1dc432353f38ede4dda9f8c8910ffd34be5788d2f27df34f49f6c30319114f4608f811d00594f2e12c835703e604aa697cd2f26db1dc49b68c88a6fb20ac43a535f8ee6085c2a981c326e514ae3b2852a9a5f4d7c6978529042e35c49be8af1016e22ac9e88d3ca6fb4f8c6b852b58a52085c4554d2f9ae24d7c69783d11a7a0c146444d2f8d2a35d46b88d6d15e24f2c9af83b10796322469785ef0d9a4ad49be53e98a9e4f9e9b18158a6fb1d749be92d6a7a70d5c5b253618efa22129afd3d327ce4d8464483051a7a4fa49af821f258a4f4c1e682ef19e2033c9b98285015e4fae16f82e50c420a829f4cc8927a61d9c1828d3ca7cf35c49f2c6070c854e96293876527494d7e57893d327c635c43b18c890c0e0bb49af53e3860e32229f0c03b27bf104c9eec23f27b71f1440953b78eca4eda9c4c3f52712) (ReplayFast.packedGroup 6 0x21a46bb8e749d3306549ac47e1888e11147548e990112176c26e848b0fc210da73aced907d60fb41959413065a008c1f5857b07de0a8c73c8ea51d1a38e42548005059e388e1f78ce89aef0fac1f694d7065a15b46bb92ef1c6935de1f583ed06560cb42b6857b07de008c151864b01de4e6c6bb80051c463b849778e0f1bfe0b3c259803907da0fbc1f48ce11cea3392770d2ef1be1388e1f583ed065a15b4a5392ef050e381a6bbc8691aee16642c98e8d1c1e53247bc4d7790d20fac1f694b90b2a3b8475c8e3529923fca434c31910d216742cd94dc90d34e6ca5d8fd710d2535c71a4869a9764e6c4348fd71be23b6471184a901e600ec32694db047e49fc3e187c10f2e222c08c8d770ced3f5e7eb9494a9e717542fa54eba9b608fa7ebced929d612a425994d71fad53ae9f094db84da0012a4ac3eb07da0cb476c8e5b29ae39bc253857b262a38fc01d800504da0a94a4a4d7787da0fa41b3836d1aed49fe93f823ea9af0fac1f68ee0a97721a47b9527f8c9a12ac07987bb0f861f0441b87971116122494381190cee19e40ff874f24fd52e618c94dca7370fac1f69412a62b0fac1f794daa4cf1abc33b4869a4ce21a2936d39b02b1499e01d800504e252ea7b5c4a9083121a676c8f6b081a383c00285af04e208a41f583ed07de0caca09832d0046392c325857b006e0a8c4348eed0f761ee42ea85db1ef211147ae4f65859e3bb27abc3eb07de1784a6d4eff8baa22f274fc07f09ba10da749c77d251520762d686310b9108e62d68eae83df1ebc4259472800b207400282390b2207bc7498e9f1eae16b4a4e826b047a1ef43be8f651d5f18ec2e44e9f9d26207400282390b224a3c00282390b2252e2749c81d03de3a4ca4e826b000a08e42c894ba9d2707bca838004903b2074002803b2a19207600282390b2207bc74f8e93103a1f1411d826b29393a4e0f7800529ae00cc01d80011eae383c2228f5d1d263d9274fc1ef047200142c8949d04d608ec002803b0f7e221c00282390b223de40b285d50ba65412749c455084d08e611c800500763dca11cce9f03de5274135800504721f0c4088eaf1d253a7e0f78005054a3a7a757c005046e53ca74fd4b11dfd3a4e20b8f72800b07bc00294f51d5d0016a8881ef29ea00142ea85d32a1100160f794f5000a37d4a88949d05863a4c13593611d3d001e22a926724da49a2002c1ef29ea3a340f794f5293a544475786330b160fb41f7805904d2169c2ba8e9304d653ac0038001000a00e471c85c910f221fc3be8779102210a420984bb262a3a9423f84a110da3aa42e984431d315446a7581ef2a223abc7498eb50b5a545c74684450b1e3a6474f949d08aa09ac934863b0ef221e42e45517a9d654446fa80351d195456176830319fd544e2d685c8a6c3162c2d686310b924d842fa5511a9ea07baa75c1ef29ea53ac746550f8c8e03b431d80e5161d53ae0f794f529e63abc20b880b0efa53d4a75550daa0e07baa85c3f318f5542673c94d51d31541e15294b11dd9541677694d51eb9540ea5c823caa0305345bc54ff90361ed2a7ec36706da3232a7dc38f193953e655c94f798d60bdc63d54b187d60fb41f7829d29620a6aa7ac283293953cea7985910b1e3a32a79cf730b3a3abaa78cc0105ee3022a77c13528ae53b693e8154a9d73a4c2d6949d04d6172431d8e9ea9d3167c388867ea9cf13bc24b516f896645baa6fc03b29be08faa72c6af0d29538e2bd8680a9c31c4c34354df8f7a1df4a5554dd87d60fb47bf8ee11e19536e04782a2a9b301f405254d787da0fbc2d3805904d153561f583ef0bd6026c15154d3909221d2a68c5d50f71533e2ed843484930a0412454cd8b22501c43454cb8a7203240ef477b902e1dea545ca8b06c22a32a58c573003a09a2a57c1bd0e3952b62ce803b1db95086a108240884716b4211549f8c6217d29a6c64b09153b76a5c82409db30fac1f6810b0cd20cca765cda306ce35e2764cb0905da3402762c3eb07de52b275eccb106be3262697c3eb07de34ba73ac36106be04649a686769bf718cc64341ef9d7a07bc76e87470e6a0fbc1f48dfb1db219043198d3b05ee33ba6fdc1ef1bf63b1476e949f0e8e1cd41f683e91db219043198d231a762bbc1af8e3d80da2dc26fdcecb1cea0a1ca4f4bd58b1605920f7c3eb07d22f541ea8bd51d9639d4a648dfb1c7a0fac0f381ef07d252bc7644ee18cbe0cb25eacecb1cea53246fd8e3d1dc23b240cf81e703de07141f48bd517ad3b86a6483eb03ce07bc1f4871729612f567658e7529920fac0f381ef1d923b840e28bd507662ec2a64c5a125dd3b861f583b5077e31e275ececb1cea011c75e94251db93af675e94c91dc20fac39e873507d217b4a658ec90e361bc469f8bdf076a34c2a65cebd1d830fac1f483d29d7b53241f683eb28263b047658e75008e1cf439a83ef07d2498c2b585a1053a3b7475e94cb03821c641ea54cb8bda3b8439e83eb0e6a3b2438d86f1071e34c2a64cecb281639d2a63c07d015153163738686a9871e343df54c187da0fa40b794bf8d7e0e12a5ed4b9047d3b2ea4f826b1db21644765803b297721a4a5cc7c3296f204420b54b58e221a0aa59c65d0e221a1aa58c1c707a552be0e2819f17ae2f541db8bdea95b023c14d54ab8b5a4c12a54c101024d529e1f583ed065a))) (q (q (ReplayFast.packedGroup 6 0x394e9738116962314fc2a08da908da2c42725c7450e6619026ecc4b309523fc47118fce961b14fc2a08b0c963714ec29f85411b6a3764237806f16352c36235847100de2c32724c4551f2d391e3a287330c8d38e69f886f89c4f14fc29e864b0c9a3894705c101093d37c6716858f1c1638e46f980391c4e1064405877d1be21aac713931f00e630ca71cce2d1c72167c723803b281237e2723c16d1c16163c29d853f09b21aac6f88e43a96e21fa71cce151c4a38b4705858f0a7614fc71b8e39094e1064405877d02da37c471fc6ab09b1385629f853d1c2938e60fa873303d21d0401d8df9276a05b41438283258a382436193d29c6b1f1411f4e2f894e3892713c4b3095238dc7128e238cba4c2a70ac1010931383e20892ce9c1709ac9da827b1bf1381e38b8e03838214ba6ffc5a1281137c6a558e189bd31d4c37e4d778caa1b341904d2b84360dfc9624d25846208bc1444ce38a66143c339854b265a1aca4d5c37706ad228e57885c890d31dac9c747f9871a0a823f0c05104a91f2e07280a48f6f158c24547b3858a1eda029c0530f651f26952949e8f83067c94347b7833e4a0412047978b162074a02823c8f27053426c45f380fe02922d9c18909fd15662ea82b71a490f661a3826687070d1c197431b8d4e516a168c07f0ba6499421a426f8fb61f2a0cec03b28dd00161ec8869000a06741378f0d1c1e392c762803701e23bb41688383059e0c6a1efc59b0c9e08fc18f87df0f750e0e00282711ee50c6e18d87bb047e15642aa831f0f92094a18dc7e30fbe35da168c3d905a2383c7628eed10d23c3401b8de9000a08a41f583df07da0fbc1f48337067a3cac2f987931efe1afc4d58ce319ca1a0c1c1869507220c6c389826b0eb63de435985970baa225c11f88710f7616cc3dc479389623dbc0e18ec08be700147078ec51ec90b467078e231d8a3bb4167800484df06741ec8869000a00ec2ce82d11c0637c407885f31c0e0cdc137823f0f761f8c3ef831f0aba095c0288e148be717cc25784b31c4e38d4328c6bf25d50b462f986511c8612bc2598f1d05a23c9a328c5f30ca21e4c3cb84af1cc51e5e2f986510f26398c7ed84b305a23fb23c9c00504e216bc3cb87931cbe1edc1688e6e8f6f167401d8407000a08a4327823f0f761ee42ed84431ca51e4e00285af04e2167401d84ad094239bc72d865d0f6e391c19b823f0f761f8c3c947b78b3a00ec35f868325da1b9c73482b10fc11e5e00282710b3a00ec1f683e901e212bc259823f0f761f0c3f187971d8206540e181151fca0534a5f80050b5e3cdc19b8793859e094a328cec51c7e12bc2598efb05a23c122f9c3ef07d234cc67482eb18fd0a4607c82908b8f167401d82408793167401d942085a30fac1f481c30e2a0f5a148c657091506761ec819d1e82382c01d859d29d61f0c40882d11ea2106c1488ec51dd10a4672482d11ea200ec2ce94eb0f7649bc002822905620a447a282cf11450f1ea65887486771c4418ec59f0d0d0b4601d859d29d61eec7ab8ee924de001411482a5059e228c2228f44852312bc2218f4a833b0f640ce8e0f0076167476e82ad058e37fc6978e2e833b0f6443485c71c9621a4786800507d60fbc0ce87931dd90676078803729aa3d5c98a8f5d1ef217442b5857b0816165ca7587bb0f8a1f7c14886e703390a46002822907de1a1c7bf864f0de21edc18f825119e5067601b8de90b2e0b1ca7587bb0f821efc93787df0ff2221c0ce8eed1db24c520cec0f1000a0f7c1c785d505220a5419083c707920c742f982d305a2021432886550ebe067419d92e89127003c19047e78b3a00ec20b45c78b8e0fac1f48d2b1a660ecc63f45c787da0fa43f38e4309663c9c2e38f090d7e05cc1c245c79c8612cc79384a91e3219742578f1d0b3a00ec002826f047e1efc3de88870efa224c15685c70dce1c447918d198baa17e22e3c0050d061a1c355859f1e3e3c8c2d785c70c623c4a449cec51dc91f9e00283eb07da0fa43f38893095212cc2578e39066e346468d83b318ed38e673c859d007638e4740c2c71db939f61db8c7a9cf33d5c7828ef71df6167ca594e399fe63cf47e88f030cba1afc71c93149ceb1afc3424e398ad61a126fac6bf0d05224e7628e3e8fcf00141f583ef0f251f862ea8b468f270e3c3c943d987d60f6474388691cfa37d47628e79071e00141f78793859e338a39ec3210fce1eda1ecc8691cfa3a3473a8e8107b23a9407c86571bea3aa41f583e91d8a0f541e98e79037a070c71c873d0fc23ad239ec0391d521cf439a85ed0b2a1c6420c88111dc10f666fa87931bea3aa40788e9911263b8475c864f07b13b8644483eb07d23b141ea8e790dce1c4c75a85950baa0aac2fc4e9980720fac1f4879710223a6475c83d50e26106c75a4e9987d60fa4429819507a50f662cc803907d60fa433c86e71d320f62025c2290102012c0084ea9a4fe12a42538e3929823ae273acdf507d60fa473a8ee127363aa475284a91c7206f41eb4ea9a7363b841f583e91fae0f5c0e18ea8a7374e6c73e4ee19cfa3b849cdce87000a0cdc1f683e907e6346a770cee124ff3a941f583e91fae3aa40e183d29faf12bc3c9ce3900861e4a770c4a709423ae438a8ea89db317442fc4793837a1e4a73ace7d000a0cdc1f68d1c9aef094c2ae831e90d3) (ReplayFast.packedGroup 6 0x388c7e7853d0a7e370c25e8115026a15046d5820b1bda14c43d78fc108b215143954081822a14f429f8dc3026a082c6f6873303d214c47ef80810f5e21ac9a092c51b21020603d80871c5a110c7d64011883220247cb80111702012c7118fcf1f5a2e24780822b0482103424287f68023106440487c11f2e0454105804b0a7e203444388150ef2204c7118fcf081a37b43a287330a6214f42a08da9145604d425e8fc108421ddc213807702fe156c2d880111f5a2e2421f8f010bbe01f40408feb0c7e38b40ef8daf088618d47ef84df10e900460bf81150416012c7118fcf081a37b429884e309ba01fc0088fdf1c5a1ebc223872b24c23faa210c04b1c463f3c2a0853f1b5212f42428115026a28ac105840d1bda14c402684210f7213843d781df10d6215427684dd0ba63f7c9ba8feb0ea61c446d844ed8da637b42988fad09da2e242a28f010bae21d2270c4e10f0e3f7a2b2c5651f59214602885b5084d1fde29e8541083e10743bb87b900ee10bc2e8843f1f591f0629d8d52848314fc6a7404b9eee3fc4588804b0f823cec01d8eb3006a38b414392f080973fc42cc8419101e222c025864d048219da3c3c4e503023eb45c4844108863c047f587cf1c5915965c48f00848304540ccc14d1635020e15b94c68023020c02684350aca004205cc1c10249012e05c8ff10b321064407888b10121f7c40981151bda14fc298853d1f9e10449678f211732193c3cc8599080e214c07886790cee07fc0bd8d7706420c7c28684eb077a04cc42888550fd61fdc3d7946700964ff205ccff10b321064407888b10261e6440487df080e04546f6853f0a7a02e47e78411259e3c84116864f04823f7c70a8e6710a603c433b81ff03320c7c3c385130cf11e1e29d853f0a6214f42a08dd31b7a04dca3980c7108e1e1a120cff1101e222c40987990b320904373853f0a7a10449678f210a7638542978e67032a214a120cff10a7e14f420892cf1e42193c08a814d0a7638fc33a40b99fe2166420c880f1116202441b8115029a1934243848b01e602e43e082410cea2c6e355931e8f8304540a687330e820d6c3cac6c3263d090608a853b0a7a371c07bc13504161d4c9b2937481733fc42cc8419101220dc326848b01e6399c07b80ef001e04542438135101e222c4098791029a37b4399853b0a621d0429e85411b8e36ac105931f0d561b0c33a835b0a26055409281270f3602e43c28e2d0186028a08ac2410bda1d143998fc10c7e04543e08b1b04823ddc2ca8795173b2024209479584821e547d685d3102a392421a4b1b822a09043ca8fad0a8210bc31b8dae822b3ddc08a8dd902da399a588c4b3094e2e7473347c18a8214f46d5853b1b8e1d143998fc10c7e1f023bfd40b1d65166e3bf880e848309047168feb0a7e14f42cd8fcf1c2a12647118e6701de3fc42238fdf09622c447bb47c188d637222cdc2411c5a3fac2238fdf0f2a3eb426e8e5b0f2a3eb429e85411b5639247e042419fd61e5404f824108961c4458d811484833fac7f88bf51fbe1f0470a8fcf1eee129c6ff8eb30b3600cc20c80330b3638547e7864d0a7614f4409880f0f8a222c1208679058a1b9c7018f4e8f833fc473380311cde3f3c73480f31b9600c429d853d022e1f040ca8f4f0e2e14ba737cdcb0a7e14f424c80ef1cd204626e5c4b31eed2fd63ca8501173f027c2254b999c2a399a5b6c2b71dfd1e5629f853d0f2a3f3c2a08b6d087e008c24c4b6d8f2a3f3c2bd930a8f2b1e5471684451fd6110c7ef8f770b2a12845b68e6701e62de25c7c53b0a7a2fd46e585071b9d2e36a058718971314f42a08b85813617ac21f47958f2a399c5b6c16d02292c3607f865f06611e560798031161a3fac2208f771fbe12a40d08117082b1e544078414961b2c347bb803101e610342548e5325f12c3629d853d032a06840cf8fdf1e9e2c347f88b318e2a14ba586c1a11fbe06542558b0d17123dda586c53b0a7a2a4e373852e822b04547d68b851f2d045658681151f9e2a4c5b687450e6614ec29e84411f8218fc5c6847d16622e625c2cb0d022a3f3c5498b8188aa3f02549c53d0a822e1423e8b80822b385473381151c5a2e3c5cf41158a7a4c2c29f84991c2a399c32e8ff101de14ec5b68a930dce14bc0ca8031022a39a63ca880f25123dda5cfcb6d0e8a1ccc2238fc10c7e2e325cece151f9d2cc62358b9a95272a4c3a287331662399c7e0863f171a2e3e6ec8f76971b14ec2a08b8d170211ac5c740c7818a031c3bb4b9191361ad2598cb0d0a7a38547e78b31173a11f45c84b31973e2db2549cb6d16622a4c5cfc52d02492cc65988e66971314fc29e80390b324a24409880f0f32222c08c867901de03cc325849f1f9d2cc65b684471eee38b4549852d0e2e37647a7819f16612a4e5b68fc1088e07e429d81e90a822e245cf846d01da2a4a731c5a325dd397e29f853d1c1d2e2e07f812696db3f7c29d853d16de2db42818b6a962316645bc4b0d96222c347ef8b8b1c2a3f3c72dc4a11eed2e2e73384af1eed2c365868e4717163f025cac53b0a7a0b241628feb1e9e1c447014b1b89ae1a0a586c7450e6614fc2a08fc1161a18fc2208fad1c92350a586cfc10a7e150458d8b0d1b6e01bc2368b1c971714ec29f854117062e542358b96962314fc5c5853f0a7637147e0806f1621)) (q (ReplayFast.packedGroup 6 0x21419d8b891c82162c726803508410cee0428437171239045158e61067639cc52f8e4c867700445158085086e2e2472081651c76398472685a30baa0adc2ad858b006a17d45a3864b298902165158165086e02140088b891cf6175415b858b1d2200d420b880d110e527c7514085802210dc515833b010915663d6872a867738545c4833b0bf219d42ac8ef88ceb2e24326940b0ab23c1a2fcce150e7607c47b6864d0cae3e0c7878653075a2c3219dce150b162e2419d8ef109be3db411582b70baa10343e48f6886772e242ac833b0b7b1aac2b2c16d263d156601a858b0843105c2ea82b700fa00d42fc433b8b160ceca058f068677385477c84070a7614f425392f9101e222c33a86e70de214bc0e08eea810b00442c58b890ab2021477e8ef1080e385477c84a125f2203c405888b0efa1084326833a88432e240088f070dd610849b8433b8dde19d2042c2b7045600442c58b891c2a0cec37580851eda10342b288830da502160088e1506761bac2c585bd0bea192ca058fd90942195c3e78f29071a0212375c0110b5a502c7d045f5806a101c2ea82b7045621bc3dc92a30f1a2024a63851525f116f6a058fe686771754115858b0b7a101c52f833b1f96129c326934925f116f62ea82b70456162c7b684df0b7a3dc22acc0110b162e2470a940b0ab23bc47b684df1ee23e0c11582b70baa16f620686ef0c9a4a8a2acc58b171210ac01a8417102620343c888870ab23bf478386af1dce05bc161853d0a8222f42e8843f00ee008c054819525fd156601a82b7152629442ea82b700fa00d42c5853b0a6214f42a08b470b7a105c37686eb0d1a2024409880d24de1e4444385590526531ca6c949f0bea0f8c2868513018218b46de937d282129465288fe695270adc01a8e1514be3f2c32685bc94bf101c2568b6d25264be2528c5d50d56162c5a385bd0dce192c97945bd8baa08ac2c58407082e202440687b9110e16f42fa4a2b82ca00447358eb7145616345494a2b945600d47be4a2b8022059451584171ef928ae405877d1cd63adc5158a510b96297c549d40b1fe9297e35586af0a8a3cfa528c04704d6090a515c5ad1f351f2e23e8dac82d705ac09345658baa49bc3dc85590cae19341c68f0f161a3e0a0b2c0330022164421b853d0a820aec42887c30f1e20440b285df087e105c03b87cb1ed1059600888510f7e221c15d8591086e2e242b28e4102ca39aa369cf7d1de205962ea81648acb1d1439986410022385442887c3102200cc2c886d2886f15945158436949307048274a2b806600442c88e1510a21f0c4088e470da7105c3698f6c90a300cc2c882bb251d1e56a03823c886f159421b80351c8e38547b680110da7027c0fc81e91ed203b431d80e50a7e14f43694437886e027c226478782da1e5221bcb9f0aca14ec29e84371bfe0afc7038e8a886f159421b87870fef37fc74847879bfe00442c68e151d4e3a6c253807f08321fdc75145d788aa214221bc7450e66191c5cf8565086e1e1c5288011149228ac2eb8fb494a30afc528865328163a2a528cdff1d7528ae5158a499d22502c7c14a2b80fe00442c785d71f92105c3fbc0e519e1175e2c782410bad1e1e70a80110e6607a47e98eb71fea194c9b88f5308021e1c31d8fc48f0f14fc29e8d9b07e60a1c79f44378aca2e7c00887450e6617b432084371c2a1e1c51586330fed28ae2e9807f0b163a9c7ec937105860594444878f01520654416c07302491fde29f853d05863314665847d199d1e1e70a87330a7e07a429e8fa71d363ed4319865326e210047a38d9b07e60a1c79844378e8a1ccc2f6864100222e7c2b28e15058610dc7d38633013e07e429f81e90a7a3e9407680e50da510de008858b1c2a1e1c2e9807f08161d1439985ed0c8200442c5853f082e3db426f864d0c66059444188150f7210dc528847d14bd1e1e2e9807f0bf314ec29e8813101a1e4444380a90bf20654549477f807e4c8409346d3962e2c8423e8b1c8ca7070429d853d166118d62f082a08baf14ec29e87110a5e0654054807f28163a6a2d8c5ad1d2d159672a8e511cb2115472c809f00221d140fc873303d21504a87455b8b5a39422a2c16f263d13b6416845c89c3115475144df8b5a3d6a25ec53f0a7a382a210c26b26090cee2d68f92852305cc98f4249806a02a4120c79117b905fe2f0860a822b137414840878efa1712042c0ff06610206143824480971ac444d887280233ddc0258e231f9e14ec29e80111bb212847338fdf01023d3c38a8e0281030204759859d007602147408fea810b0204759859d0076012c7118fcf002212847ef8dd91cce111c7168b951db9020602580111bb2502c733401180960204008803900761dfc7334081809616242ca859d1fd63acc0408087010a197c73a40859e9e0204a648e2d03ea07a40f88741010a0d641248e67038a067c5ec40878e2637d2042c081022a0534143873303d210041c0408183ea1d0404083551e76045439981e91a3a0d7c9628d328103012c0f481f10cbe1a1c19d94c90e263f7c7168f4f039606945ec40118096388c7e78115029a004407780f31cce00fc0934011883220243e08f97009614ec29f8115029a136435f88371c463f3c206853d0a8200446d58a491b86122c063841f0ca61ddc040817f010a021c2b2417f8096) (q (ReplayFast.packedGroup 6 0x2142fa8e19007e12f41258f8f1f0e10343dc85db1de6023c01680ef01fe16fc7884339817e169c74b419b8f76163413d823f00763d6a05fcecf00a615a4141824480a71ccc3a08ecf00a63c442af8f2f017e3a5c26f819a817f02fc7ad419b8b563e8205fc0531e22157c797827d0dd5014e76780591bd605443a281f903ea14c43a0822d0632156c797835504ce09a413582831d2e49e42c88b891f0e102c2d88fa10b5203c401b823f0f761f0c3ef878f1c463e3c32b831f064216fc19c8e19057601fc3bb80a9014a05e40cd80bf00a516fe5c48f870816023c3ef822d0f720c842e887f88b533b3c1418e970b2209ac18c822d02a202142fa8e191c2a023c7c786570b52023c5c48f8708161cec0f88f4307560ae411d87bb0f72174415045b19e5e1ccc3a0866d0b571abc36186948b5306f4038943c8ab73b3c33a8285277e156c2d58e971d9e137c7d0858d1d9e193c2d487e510223d6c01c84b3083116ae2ad85a7806e05447c585618b2209ec19d9405047d156e0a8874503f2021c74b859124f23e2c3e48b8906763e6c7c3887d057a221c95044df850650aa0a8c4df0b5a1f3c0a884b30952156c7d041518f9e00e42aa81510b5a16bc2b08fa10d7e106440987c510121f7c2ae85a71d9e16a42d58f110cbe0cbc34a801f0b7e099c11f82810b6116ae29d853f01e21e4c5bc45a9866a0d1c78880f1063d15863e780390ac216c42d685af02a216ac2d485550aba4d4c35685bf1d9e00e420c880f111619e49a9835b1bd614c4140882d10e61fac4258f1106820d1c615484b8072106440487df01e20c7ca338b78905b0a0429e86cb186d15862aa855d0ac11f3e2d681510aaa157404385f50b6238542a2803b1f1e3e842538561a6a610642df93dc8abf3b3c142805907b1156e7118f8e82a31f3c2d6882d0ab63cbc26f8e5f0b5a3e3c45e886f01e637ac2d585550aba157c2b0853108322de4404881302a2053c41b87990916122408d84c502f6212c3d780c70a82350245ec4a909bd21be01c84de8f9f16bc2d685a703ea1d041aa882d0ab63b3c3e7803710dd1f3e2d785ad1d9e07d43a083550b4e1f3c437c5b110db0a0c98d47cf8b5a3cbc13e87ce905b16b4797810f0bf216c413e87cf0076137a3e7c555047e1f0c40884df0aaa105a3e4c7c9022a021c0088fa10b1a3a5c7c58f5b0076105c578833a8f93021c00885af0b5a16c476780110b5a1d14399827b0c8e3e2c142863b187519d6142931a822b17d404380850022385433a8ea71bf211142238e9b1d223ab42c784a10826202441b81151cfe2c3432f92530f921f3c39d81e903e2511c1d68713037a4bb496383dc8fef023c14f47cfa4a60d1c3a281f905c91f262fa92530cbe2c3411a8085010e37e402180110e8a1cec0fa873303d207c43a08e8306ae1e3474583ff075a1784047829f283e35b413f83f312cd1e362cf94e08f0f021421b45458d7e151233ac5f5010a19d47098e15088a111c7b08f6d1ee213743c384451ec23da422a8f5a8f0f14f42a08d448e5736ac2878dbe8ddb09ec37546758cea0044375c5910da700eca5e467584f600422fac0870022156c71d85911c9a00ec20b880b0efa396419dc59104f63aba125c53d0a82024421f40878bea011412585f91ce617e433a80110b1a156c2fa833b0e8a1ccc22184471caa3934735863f1cb2102c2e986310dd621b436980868dd7150451e84551ca11b4e43787b5110e20442f88673082519d629f853d0c9a193c72e8e0f1c8917e619d85f50bf206fc41693708bf317e439987410f0d17e619d85f5037e413a2fac33b010a37cca0580111c3216b42fa84371c66162c5248e331c6e17e47138e151c4a103439d87330a7e14f4706871b262638045c48e1d0ba60b049518a6d14c611f452b45f98a7614f437386f10a5e070470645f5802207d439987411c1217d41ab8dfd0bf21b0ca728e368bf33854712853f0a7a494c70283371a42347c23e8d1c8beb382421b8e3300221d14399874104fe1904319828326e21b0c71b86af18cd10de6f88e12884308ac2c594d086771cec399833b08422e34210833b010a10dc2fc86d30dd6011c39981e9049619d420085f48dd71d1439d81f90e6607c40de92ef25e249c417283dd07b615ac2b693d506e24bfc344802327791b4e7158e330dde502c71b46759fea3f9c37a8f548bf3502c2fc873303d238dc7fa8fe70dea3d540de92c507b917e639981e9258a17d62fc86ef0de638cc2fa8f528bf338ac7f186f11e9a17d60de83dc886f108419d87450e66190402380110e82092c21b86c303d21ccc96285f50c663fd479f86af19be0c146d345f58bea14ec29e8de11bc6140c6e845f59fc63f9c79c86330d5e379221bc047050e090a210ce61067639ac2108e730dde1cec3998719010a37cc21b85f50a0e17e405b8e6b00221d140fc873303d219043198cdd16560c0c17682ff1b4a345c63492c505020b922fcce6b00221d1439986410c662ffa2face6b00221d14399853d0c8218cc6f044379cd600443a287330a7619043198de2884302147318df2867702146ff94c91be5021600884371712059404284210bea0cec6ff8e7a8beb00d43fb433b867637fc751433b80221fdc19d8ffa8843390472c8e4d0b1e00d420b833b90261e4415480e529b1021621b80111456) (ReplayFast.packedGroup 6 0x8b604281151bf23834719803b058e1e5c7104117801a08ec1ef822d033200342c78165007203cc20c88130f321f1411f8116847717d408a865308a108b613f80be822f046c29d853d032a2cc42d440bf817e15142fa81650072163c20c88130f32066407986bf0b4e156c135822d0716053408b800d25d616aa116c0830ab609ac05f86bf0b4e08ec97585450bea00e42c781650832204c3cc8809033203cc00685b106e650ac13d8837102a09ac0418053081205440fc81e90a7a15046fc8e7f1d5a08b432b855f0f723a6c02c85d101da10fc00a80748b631afc97585450bea09ac1c3814d022e16ae13d942b0b5337e40d08eac8477197c1a3832f065a007c11d45a7833202fc2a285f501e6059435f855b03d21ccc200858f04d654041c544e19bf2138474540bf810602fc13d855a8af30e6c1aa455b801a163c2ad803b0af2382404281650832204c3e288508af3156c01d858f0a8a17d40b293de8ab7020c14080be89c3067c08d4199801a163c71180831c4a021401881650832204c3e288510331127e42188968333137c753400d80a600340cc80390b1e059420c880b0efa388c041815109be3a9c19d8fb88333163c29d853f010e17d470a85451d4e3cd413e849e801b014c00683df033217d408a85451d6e3cfc13e855a83330f7c006819909c209ec75b44e18072014c2c781650832202441b881501e60f7c2bc84e1088e3ab2270c4451d361374245856309c210c22bcc00d07be09ec0ccc0390b1e059420c880b0efa204c3e28799101220dc0a885cb0d5606642c7803902ca106440987c5047e3ada0ccc44501e6046c11f8e9b088e3ab40cc84dd269a4bb22adc58f0a7614fc2fa81151d6e127ea6f86ab090b05b426c43df89be020a006c00d0a8a17d407983de88ff1d64a3443df8a8a17d401c858f02ca106440987990d7e14ec29f87930231066675681a31d150036006827f010609ec05fc4df1d0500362c78151001a021c0b2803908323a4c405400d80a600342c793e10b1e104c405877d103a3a8a006c05302ca12842fa800d00763ab40b681bf024900362c7840902a214f405f81990ef20f7c3dc800d085211f44ed43df8a7e14f423f84811ab506664048416817f163c2e885d304963a6c2de94de8107014c204815103ea1d040418085010e17d46fe8e771c2a089c2c88ed503320f7c2a28ec706ae09f49298ec30cae3b342428115047e3b7c3dd80bf0f710f7e77184a71d99066604185f5010e39dc70a8ed50b220f7c77181990c9a0534766848516364d4a1efc0830bea021c73b85910a8a3b1c13e8ecd090a4f7a0ccc0830bea021c73b859100a63b8c0cc8ec704fa1abca6f8ecc833305bc5b5408383323b8c0b280531d9a12142c7841910161df44098799093e07d4399853b03d21d0429e8b79023605340ca8083263e3b5c35586bf0a5e1c54a558ec706ae0ffc13594a11a39020e0cc80831dc506660b28ecd090a163c20c880f1116156c76a849f0c9a2de40cc8676810705940298ecd090a163c20c8809106e20542ad8ed5093e020c76884dd0916158c1ef8430810705942ad8ed51d9a12142c784191012205441b88130f22020c406888710161df40a8844504963b4c76f85d10ad615ec31885f10b8a1b9c35586808107140424f853d0a8237f40d080830b3e157c7688b890bbe3afc21f94c7002a0abc9318e768abf13743db8e9e810737f476f844f1712020c75f455b9d9a14fc24f81650a76163c2428e2326163b8c325935316f21aac3c9449f8a7e14f407980f11daa383c7614485807200ec0438e7687bf1154769423b868e1d240fc849e82cb08ec7118165006e16441ef84a905023cd413e94bc87bf08ec7118165006e16440a881f50e823b347b684a51ee20a04796827d047e1ef43be855b0d5612141aa85c91ed2197c31883de8ab71ef43be859102a2172a242c05902a214ec29f84d900e617247b482670c6215d41efd4e91ef90a0629d853f0d7e05cc26c423b82ca00dc29f853d04763b347c184ab1eda1044967849926163c3c0778575050219d419a827b07bd0a067c187330e821b0ca728f2c8477059401b8591021e014c29d853f0a7a12cc6bd8ee308224b3c24c930b1e5203bc00f85750c9608ec18f833504ce09aca6f86ab00e6136211dd4b70fc905960b2823b05023a442598eba8503043c29f853d090a156c2598d7b05023b8a2adc53f0a7a3b347b6828185021264a52930a890b07d429f87410a7a156c76684851ed9156e08781f50a7e1d0429e84b31af63b8c242c411259e4c2c1aa857510d908ee0b28e231d4e137c76a4165895212ac7488ecd09be3e0a05fc5d10ba6092c76840539f16156c7a1863b0e661d143238ecf017e014c2b9815109be3a5c2c8816504f60ae470c824b1f0e08ec25e85f48477102c113853f0a7a150470a8f8f1a92357c6b2823b085a1214a38455b8c761ccc3a28647017e014c2b9853d0ab602142fa8e191c2a194c1258f8f1f263e1c26e8d648ab702fc76784df1d2e12f601b8338893f0e6c171433982a215820b2c0bf00a615d42c88165067200dc3d98e231f1e12a47ad43398a7e14f407780f3093e3e3a0cdc1bd1ae902fe02985771f4202fc29f853d0c9a193c7c792cf1e2102fe05f8e97044e3b3c02c8fa10b1a014c2bc85770aea15cc0a8819b0672))))) (q (q (q (ReplayFast.packedGroup 6 0xc0c712c69515de0db471e4e1d9c3209ac15582c1058618cc2b58589235240e48be808f053e0b3416c8ded22b1386639f87310d860aac160863307fa386413f8c5718ce0d841b686af188e2d148c9813d1b4e0d5a70cc2ab05820b0c319856b0b1246a481c917d011e369c14f9159059a380e13a8dec9bfb0bdc6394df58e6204e41fe856b1c0637d42d191251b5e4454153827f07e643f4047829f05b20a247028c569beb380c09c87310e721c6c1fe8dfd1bea3784706c305060e01c45714df59bfa0a9c39c87310e360ff47068de504fe37d46d391809c1b1cc41fe8e0b860a0c046174dfd8e7e1cc43618dfc9c0f319c1828c589c071cc409c83fd1c06449488a83f3195e381631d91469c071cfc39885a30d860ff46fe8c870c76542c8e44dfda3f253948d84df584ea09fc8af4c079812305c1db8c069be3322c63c83b7077a31ec9a88bb09bd7084c0e245f7826a4fa209cc56b0b1204e431d85f704d637c41438deb1b5e0b0415590ef011e0a7c16682d921ba37b488c4df184d618ec2b58589050e44946f582a71b5e43f4047829f059a0b6487591331bdb16bc55e45f7827217dc9548889058237ae31d8c86911318ec2b58589111236bc15590ef1b4e023c86e829f0b5e09d41669119157b172443c887f0fc6204493a8416911318ec2b48c1304ea43746d393bf21de0b342ea8bd511062224937881124d64b4c88c45f78c764aa489285f7054e43f46d390eb04ea30ea2fbd1250e721cc4609827521d617dc55e867d0e35379663483c118ad37866b983c1078a2f6c9a88d3a9bb300d4451c8a3082d372e2d785c89b5f36bc16082bf203936be80782c32249369e2b585691b4d32961828307193a100410f8ab5078a2a5264ecc5b078a2ea255ec56b0ad201649df83d905b236bc88290fd071e328c2e18ca48bef15ac2b4873100b24efc1ec82d91b5e441487e85f7157a0e3c1858c9c801b03c40064243861232ba09cc1390486372c1608d909b9737ec6c84dab912e1aca2fbccdd194617dc1db9351195d3646143914684870a1c88f41398272090c6c882c1057e41826c8d04d058647c2121c2430e721cc4601827522ea438c8b186330b461c6c6e542438ad615a41218d911b4f0b6413282dd803a0a7a121c56b0e721cc46d382431b5e0b7438d85a3089a451c8818c490c6636ac87b42438e721d1439882429b5f1ce41d483ab05b235ee04b829e85bb15ac3988daf1af6369c55e82dd1b7f0b6414e4abd88024d442fb830d043e2a5c55e83bd15990b7616e863319ba328c1db8cae85bb468c8cd838f05ba328a6d3d11f0082369a6bdcc13182e301c6bd863326a247c41db8c08827336fc09c8dd91bc20b04978911e9bb336fc6ec8c130c66378697891469bb309d48ba90e322c618cc2d18dcb99ba1bc48bb4dbf8e721cc438d85a3228e447c31982c1190d04e62b493bf0e721d1439882d902720ea4121c347122104e601e82d91b2204e46d385f70c66090c8a345f7977a51dc66e42dd8c660c2ca7d91a2827336bc16e856f0e8e1d1405b80b10bee04e26d7c56d0ad20d1c1ec801f066504e63a3874500b201d40168171027204140c1810c9b570e3c6514da78486447a6c8cd9105820a9c8cd4d91a3e20aac8c54d7b9746304c60b8c070c660ef48f84d77816e4cc49a88c5715560c1c6044b738b1e2dca6b6c20b2829359e39c924c9acb082c9914d4f846a507a193c581064d34ae2c6926689bf140c26f4d2180723daa68fc035082d338e3a78ce299e314149dc4bf588da50c25eec58f29bd0d3e02e834e973f5194a2f4b998ea251725cac20528e92e363a994189223527448846eb840a1baa270c50709c108fe01b823e9703163c9ad4b6d806a10625a3c3e729952cc6285938696434d7c970454b8a66152a58ec771258926ae09e89aa962308149ff4af18a46359a455c21f1155223e113888e900f1d8440345f9821e17e2549c0d125c5020e0418eda94db07840f680ec94c70ae4152918a94bf0bcc176894e94af295c17582f1129d295e4b282e91315294611a823314570f544edc3dd030e0eba4b3c59908312466047805500b244bc9f5829a922f011c0e08128917b00fc0b6812690df1a4c1a1486d8a424e9a425c08f011649e241cc54d1052117a416c18909f5207639f87390cd64cba3fcc1eb03c6071a3f2c5e3087d1f3e292849c8f9312b425990ce8f6f16bc12a47b3957231f42368c848f2f150406881fa8e9308240aa46eb8a0e4dd2356c9171232161a329c8591071187e5eb8d3302262d9a2dfc61f0b0d16c628e843b2776154c0f081e509fa1ce493b45ab818611bc307845e8b53023c15045a78a7a4f222afc76d1a55156e11080ec8a8b08541ff44e182f608ea26fc8b726da15221efc205035108ee10281aa845b080ca0040c78186031c3c480a4833338bc70940bf9f6a2e24783400d8c9e0c7a003c00d000e3df408a800d07be3a4401b81510ac23da2003c00d1ed200341ef8e91017e014c11680851c2606640038f611712092c77885d105624d82116c00d07be3a4402980bf006e066615e8796822f2e241588e00817f020c26f800d04f63a42006c58f001a066405f8117045a09f41ef8e8b1bf20214018819f02ca03cc9ac422d8106137c08b8199001a014c116858f02ca00e4079841910261e643e2823f09c1) (ReplayFast.packedGroup 6 0x3b161049388960f2c1c761c3051c830c1c5714d7d811a3b0a1c9c1391c323b5409c89ab1c320e4c48c837d00d63a0c1428d7d1dd1380ea1e81c3089135f62b58b171d8a0b7a58bc5a9079617ea1c9c9ab1232386474182850b122c1c16683931c062e7a1c9c139123226ac70c8e83160e01ac1428e9f1da2364431380730ade15ac398873f0b4a0e1472083931de61c546be85a90aa63c0416f8b1703e641dc94883589db306140c783da9c0b2e7c3198e049c7b3be41838301154d2b6656c830705de0c0455248b99c7a22e418283071555246609c856f0ad615a448c8f1f07ee063431493bf01a203b401e806f00c23b441c380af1db106361fb8e190ade1d1c3a280cf26e600f40378ed1070e06340fd834b1e3a508a0c6c62703193c7e48c806f1da20e2a78ec08f11193b4670c8ed0923304e44d58e191d0638f456c8ed112323b567688ed50b4924661fb8e190e8e1d1401e8f1d1b2224640b181fb1d8b034ca1e83d11d893c7639c87450e62244402c837300e9380e78e82c32022380c8044f1da266380c8754f19a28e0b0c80b4f138a461c62788c5131ce93b96772830505de0c0460e4f099e12453a772cee518ae0bac6124eb980ba3ae2786d0fd05524072784c2ab21f535f68a38d7d058616a480b4ea581a63a92783cc5f05fe2c5a782c2c30556402a781c4d309aa0e12722c75b04123912780c3031b1a11b46ce4d7da28e0aac87b445f826a04cc6be43939b220e1477983d481eb0d6c398860d13ce34ec34a89e31ad635249ea83710a6608343ac80c316e2348c5fa854f08be0f94099869310c6217c3f5878510e2519c43780f50bb20e4a77fc2ff15dd3bee3498ce288bf1a546b58d490eb20834236845e9df32bbc17f8c3a88bf117c414854e9b2307b46c882de9def06440c483da95b33bdc55882e915b13bde17682ff18493ba67748aee9de73bcc0f994349de71d1c3a2873f03f650cc1ac4eed9a760c0c5774eeb9a760bac6774ee985da33ba583d515160e0bac56c4ee585fa0ba467f4e3d9c7a22e45584ee395be2a245768ee1a8aa1a5276ec63324193b6e76e8eda9dbf42c43e490d49dbb18ec31b90d29db7431431990c29db31d1c39f9423005a0d640838796831b0184033856f0ad64dcc2d2808d25d61124016818d087d24663a38745007a01d448c935c9dab4bac2284ed38d2604cc9744ed18d7e1692767c39b06b126ae4d58c869d9b0c2c63d4ec7861a2ae2762c6830b493b0e0d980ba9d6b3ad417a830d156d39060218e409d832d2417a8b369d7f300c17a8c6a86230154a3d426f8f9a206c958425584aa09bc1884c01859e300275cc34b04cd3ad655182fb180126ae4d58e829cd3083c7344e839c0a18dc7414e059c0a453a741c63322893916a33949707e937ee1b08b4c9b230e7c04b93ea9357321c6fd8d910b461cc439f8e190d8626ac9628e7303c6086c95486370e7e396c8e38e451d053ace542830d166d26ae70c8d911bf6168c954873f0e621b0c31b89ab238d3aa659b830b169d19561b6836f18110e4e32a85b507261cf2752c08f05bd3a7e0f281bb0bf60b7a74cc4d319093a4e5a7830f15093a361e683309d174fe45654e679cce0be41858c009ccf302417a8c6c9c5b38b45de4dfb9bf636466c88c871c32474c2d1873f0e621b0c9548e671ce626ae34a8c7b05f20db41b08c6b169626ac63b4e678b461cfc39886c32552474c44492c527aa078c7418e6706ad3a0e34a8b4b06ce31da740c7470e8a06f473cd27b024136466c88c869cef03443144e75a6824b0c4034e698ec2500c4034d919b2239a2739c21f258939be658830b182939a639885a30e7e1b0c31d8e690d2939ae1878aca9cd3472435792329ccf096472d4e638dae4cda730c11318fd396e63582fb1571395664586951ca319cc63f4e41837a0484713c0230175389663582f918f51ea60ff87a89beb37d417d82f9157d37d6636830f156d36466c892a89bc302dc1ee4d918c763642444cc7b061e2ae209cc139111239046f082c122460b04161873107fa1cfc2d186c3235e41446fa8d3b060638949784de1827222247208de11c4e321a724c1491c8b09641ab4e279c4e1cc472083fd2a16444a4d5c2591355378639887390b461c6c6438c8b0e62168c6f083fd0de2542c8ea4e419c82168c89182c1190e39042d18e449c8f0c3454b4e418e721cc438d8e191c820b047238cdd0de24542723ce191c892e4634986b481571a4c5c840a78156000c0534e458c6e4512720ce19224538fe0c884fe9c7b0c0c17f8c569c5f11b465e4e2d9ac23312713c637223d21964328c7a9c3b387455f830b15453876186830f1811386614392a89beb0b046f0c63723dd35de1858c86911304e48fb8df511121cc41fe87390e3615bc3a3874523a60fcc6bb8c7b1bc234fc15f82a7060e0bbc1dd83c520ca467c5718ce51a522f5c047821305b6061c0fd83ab020601926bbd1d307e61cc41fe87390e36386415f82a720ca467c6d3917b04e635dc64e4e19a3a60fcc39f87310d8648fc6598cb10ce632a26fac5a3229d222609c8889050e453a446c0cf05bd222609c92a9229d21961858c028c7b2194446863c827315ac09c8df51bf60b041558e190b4636bc877808f053e0b641448889223d38666fa81391bf61cfc39886c30c660ff470c8e1d1a76)) (q (ReplayFast.packedGroup 6 0x31413c818d1c8e031c65782f118e6033c2ad8cd50ec201bc0768b5b042638b2063c2790616399c067855b195a1d7403780ed169e084c5da8d61195103160c68e470272089c3068c970c4e033c631855b057a30444a88c131812302c3ae820f08d6369c1d8806f01da11342288b37042610ac2808ba30a9a217c43088270db611740ec80c504760f7c0198111018d369e723818d192e033c09c8c63057a304c2ad8c110eba30246d383f301da08641098b371def2e8c6b08c0c9b4f391c0c68c97019e04e463182bd1826189c60586330ab6304423591ee992f3b947338c1298c706347238139046e16241668c6324b20aec6d39029192e416c6f68b9e992f0aec067862701da41841108cce98c7391c0678627031a04e42c48c13181603b41108c1108d6418490680332a05315e2358c108eab00cc0d794d8847b00cc05381afa98608f20c6c7551c8e04e40d782a5057a315c0c641d18e62087c20080ad036607420c6c0df0ad615a40c686290fee114c8cd8477232e20c440587e698af06bc723875502720a9415e856b031a1fdc8cd863b233d1d560d787550fe70bf41808d3a8eab391c3f981af02720af415c8731192e315c110809f016e4e3c9c58bab0a021474634820318c61d54768c17b26ae1fb264bce47035e04e415c82bd0fe61cc41828c538442027c05b938f27162ea4280851d18b6314c62787510d9605ec3f688af0f561fec0d684eb02264cac2668b3e8fe706bc77281391c8e325c77b8f4b0fe60bf469d47f38272391c0d78ee5192e3bdc7a582a505722eac0758c5718ca1d84067856f0e8e1d1405780b50fe636449f58ef303f604b409d8b451da23b123f9c0b5015e027c2b787470e721d14398891100b2497c01681fb0b4e062c63187f318953d2e31382a5057a0ae41828301199e31545d4875d1e960814067809f0ade1d1c39c8745015e02d47a7824d1b224fac77981fb188204b40a18c510d2e51a42a78c5310c6211c261847b09fe110ca414f4fa336369c8ba4f4b8ad61cfc0f182192336369c2d4839b22ea0d648d18c41066e0e048e44ef79dca189c16682a5057a0ae48c88da722ce09b477b85891e2347846f691f69def47c4667c3051e2106be0d78c86994711ac5a88d6119692e566428b4b28a631fa0d7c5690272300c136827b035e4efc8b9863722f506be72381af031b1cc410f8401031a39ca432cef709f9074610f87311ce6033c74f947a835f04e460182791c8e06bc4328caf016e2ef40e8833fa76e33720e8c203013e1cc43aa83c307ea200c3d5938f0a0214740d5817b199d06be09c8c0304f609e47238865195e3354178820f0ec231cc0e8833f076206bc4038bbd10062e54433934083a332bc13682791bc207420d7c0cf0ade15a43a38745042602b405981b3079e07ec12e81ae992f02dc7234b958a22331219fc7390e621c6c38f866d0cfa140466d948b0a9507461788c730ec2083c66e809f0ade1ce405b8bbd0786144c1fa880110061fac3d5822d172a328c0eb817507560eb405a83191b4e0cfc64b80eb1de506be77c93ea835b06b40e881ae9e6f00dc11e45598a6615645ca425d8e8e1d1492f944f03f64fac0c1825d00593cbe15e92590576369c8144dbf9c3a2a520adcdbf1529055e0ad81d302ad3bfe0eb81a89d6b0ae415e82bb20a53a7e39c87450e621cfc75c92489623144c588937b1731391e54a8dbf1c3b3bfc6434dbf86023b1a54acc3b1357300c1838aa68f6f1edc1808e468f6f2a541838ba287272b6475a8c1315920bcc6394243917238746098243159104e6398813913560e4c3db8f4f258a078c74f8f2f12320a242bcc56b0ad21cfc02c82d91b7e15e41344f2f9d3e1cc496282150b4a2174048802303c2100c22487150d0615b439c84cf261e13fc2974e9f8e624b140f193d51ce6100c39f85a300820a0c36183571d3e3d44797856b1e3a3cdc7a586271ea73524577846d1ad53d467a083071e4d3a7e39892c503ca39cc2b5856910ba3a7c04884650c513d3e4d587b71e9b01c479d4f4b853e026c2264f37a07e0b0c8e44f19860a0c1c57f4f09860a0c1c5844e0583160192701c7470e8a364401e8e9f00ae189c2b7856b0e720b7c04785fb1c0600b40e1843f020a13ea3dbc39313561cc43db8f09080639cc9548ad91e6e189c5cf8e0504fe31745588c6508da3c62784cee511724aa448c8b9f1e6e369c13f80cf1d0603b410c86491da11ede1c981390e621edc01e92c51ce6086c968885c8f6f04e44d5839325e200f42b7856b0e8e1d1445c8ee501d203ac74187b71e1222346c885a9011e07ec779813b1da23d1e13f827321d13c267418da71e1209fc61d47b7859a162488a9113055643b46d390db04ea16bc88585c900a221e43f187b69e8b1d6c7624f439a2a0bb45944f418d2a2a241b38ade9e7b2acc1838c669e773b0c7764f2f9e5e410c15491809e73411416191d69e6f518c88a4f2f85860aac8154f2b9dd23ca618382ef159d3c9e34a8d2306ce2dc2791c30706022ab2790ceeb1e3f0c141778ce49e3b49548e48633238d3c46626846b18a93c363ae94689e0b3c0417e836f16f93c065a2836d18ad3be602e82669dab315c6328bab1e2231a2768cb4518ae0d7c6234e079c0e0bf41808da292333c147864393923201c41c94e778ad615a49b98e7701d9) (ReplayFast.packedGroup 6 0x3b1e75293ea965703140378b3a952b056c062806f169526ae7638a9490cb26ac5d5463d98d20bfc59540c590ca18f426986950e6203142fb863d26ee132c77b4f2797b6044c6aa4ef788060d6c3048d7317b6357c6aa874f03fe044c33994ee90cb17dc31e8ef704d61cc4062937710ca3c9c2fb863d10ca03142d0830715360534a40812515ce111c0898f570c7641e415d90029eaf400415d90729e4f16842c4814d26ee520409284471e7a3c9c55c4f3d9cc22ec2793cf270c7603948014f27a0e607648554c4786ce311a786c1330f3e056270ece1d182518f64328ed50c7a21940a685f7018a167c3138f0d1ea635ac6df8d23197a04cc79394510d293ca62368c5c9e1b189c31e88650bee03142cf8ef7197a3c34576830719093c3634a814d1e1a0c1c572846b1dc53c363d98f01a8aa31da77bc86502b518f6432863d1dab396c7748c869cb73ca472d463d818a167c2fb8ea910ca16843138ed50c7a36fa76ac37104b20a2231ec865018a17b431e4ea98e621cfc745c3750d8539de87f82a9203d2a867178ac893572ef417f8aa08c7b18345ca89ab06020c3431e8ac708d62b0231ec301061a170c31e8ac6972b3a2c1808f3c90cb17dc062821f10ca52042238e7690cb01c42fb821f018a15ac2b48ea910ca18a40688e77088a1192432cb95018a167c39885f71ce605341c384cf08be087c20083b106b616842f685710ade15a43a387390e8a033c73b891100c2019c37a81d11d4a00b43048445088e04146b58c3b10ca51643ce88911daa420413690769dab37445f98dc90ea6144c3f64ea98bee3aa40624b9580e22e523f7cc850fde31da5cac5f70e6239cc76a8375018a3afc10f840107620d6c0a6856b0ad21ce43a28911111a39dc2d4809f03a20f34222844710ca2e541808c39174e3c3461b4b95972a2ec276ac7310bee39cc0a680c5070e3aa63048ea89d7f3afc18087a785de306211dc7a704753aa6398821f080215c42b787470e8a39dc030806701d202bc05b925f005a506c1ed4e6f98ce0bfc59440f581ea2bba716ce2d201a0a948154e2d85760aa48764dfd85524042414c8290b5532f6398873f06fa1b0a620c2ef060e2b6a374c26f018d17de2fb8c4104861ba40378b4516b60bf45be46e9988204e412180cf018a1cc47a78e6f188204e412180cf0bee03142cf87310e7e1ba436184cf06b637f417e8c6518c21d8409a8cbd1d8937f666a8cc50ec235845de8cab84264e82374ce6f1882090c030814d0272189c06785f7018a167c3a386e905fa381c7808dfd026a31846558bab077e3b526fecf45197b18246f2495198be35845d546e98e8e18346098cbd19aa336c1b487610dd2332c0308e2c8dd31d8429c820907c204d43488f4528b225443cd88710dd237f2716ccab1c5939be2fb8d3a9c1b1d4c28793749beb2a3c1818b7c988317dc62080711dd935fe23e84c2994f0db41af8d7e988317dc6434c0fa556056232ac513078639d22fbc0c50b3e1cc439f8e0d048604e43138c41060a0c2c3af8c0b00de3aa432a8e6f0d86134c267835b1822303c23585f68cab31041828e0d048604e4313830b18161d7c0678ca70caa3042653ce0d048604e406780c50e623d3a32ac06f1d521954030874708d6514409a8c0f19563bda620ce0d048604e40678627018a167c398873f194e0c040378b3f1e9e31546678c410eba1b0c267835b0bee3142620c30118b21d5c0378b3f0bda1d1c3068c55199e082c31e8e8110c620fc62c806f167e3154a2a8c4100c2136418d847b189e32ac5d48d610226144435784b89957084c6fa80ec994f167c398873f194e01bc7548f571cde1b0c26984cf06b632b42358caa9eaf30242e185ed0e6218347ab8f5d88d618f27abcf4f195918f6105863c9eab1d1c3a283b11b224dbc7624f4f8ab6111c9c74e0d9c1a3d2e03888889dab182476a4f018e621cfc1ad8f010d86381a797c1eb06b13c46099886e995732b46558ea90eba17da75ac20507724e4244cc89111311fbe10587ee9d031d742a74e678eba151a71ad08f054a41f22b3c5670cf1380e28f84fc9bfb182466e4df58ae215bc9654c63960e37d45648b9f9bfa32ba09ccc971dca399c65782f118e503162b880c500e204e23f0cd9103f51bd60218e80816b02d492f463d8eba18f42a74579820e07ea11bd27d02b106362359454828f1bd437891d08273031409c82370e62051c3f092591d6a0634144857905b2078c9628b06831b0af415d826b031a08dc5cf8589050a40a42d785c910f21f8c6318da7859a3ba2631c2bb057a031c82e49518eb2056493e86b28fc304e40628147031a321a113c14906ad06360c682bd0576419431d9060828f031413581390ad6089c64382b9057a0a944a887f7233e16240a3880b0efa544c8cc4227818a04e43f0856b007a063415c82bd054a089c8f88b172335089e31d9247162e467a0c6c26b031a18dc3198226831b09ac0c647e1818a1f8422e8b0702720a9415e82b912a309ac4a882cd0b12318c16d8e031e22459a631d157233e37b48cb495184d6162416c8147232e204c01d8e348fc33b0c22ec889190d089e2c481d9241506362c4818d03b300eca81418da41a18ec90d41478fce465a073c14701cd031e2da87e0818b391c0c680c5043e39da062c18d027203141368f2f0272))) (q (q (ReplayFast.packedGroup 6 0x323c1f281330d26218c42f81110fd6226c438834506861ad436386c904a2170439e4b578e622d4410f8401076239cc1ad8b570c1a392496e925d0d2a1d5c6428c9f991614cc7288f9719223acc64f4e498e622d4410f8401076239cc1ad8cd119ae331c5df875d0a22044c6474cd1990a2ec43988b51043e10043ab83b11ce60d6c3118c7e999b32fc6648623178132fe7cb8c7e996f08c411a8352993317943fb4c8f83fe4dd443188610f3e1b6c5ddceff02a921de29b8b310d96213c43b4b5f96aa3afa5abc2550e622d4475f8e2516ab0dc47394623841639845db851116ea075c99945bf8c4616fa5a8c2551cb52aee3a786730d6526ae1ad836d080632ba12ac25513551bd628881130a924d8c0a942558dea01c412a48898a524e3a12ac6f504aa2aec4448ac5844651b209dc13b25911d2693e874895771bd403882550dea2aec56284d51d252b163988ac1a7aa2d2a55dcabb1112095437a8627018a1ce4398873f133e100c11192e119260d6c34a875716a22b0431d85530ca231dc5c8889f112e21243f4886f063219ac23d9473158a11bc65b4ac184461cc45608c7e96a7226c733866d28ad2b06560938b0d052d463108625165b26144c08586958305349bb938b024a3cf4863867319152aee2658254931b010c091482996a6143c5af47ef931626342c344e7851201ac931441fa9fa3af212ac2551e961bd220ec235082219a42c342558e621bd49ea861d0c42189431380c510521fbc12a946d042a10745ac899d177632f4661867b024a044c3058eda883b1bd439893d50eba2d2c37a899f192651b410a81fd0a9e218c3cf8f3d02a5095664287ef0c4e1bd4414899f0e624f541f8826b059a1834299875d157633345ae8cbf193204d410583e50d2e153c431885f108e1fac43884c3098a11ec20f841d09ce2b2c12a8e7306b651fa273c5330e7218340618bf50f0a10ac273817509fe334255dc75d0fde189c37a8829133e1cc49ea8abb1ce60d6c7408b4a95771d743f786270dea20a44cf873127aa2aec29987390c1a2d445a68a8516aa0f9409b8693041a030c2a78bf510c6217c215884710e21e1426184e702ea11ec27f8b569577189c37a88291e02267e1b8938304b219223f7c4cf0d2a189c37a87ef105320a465d846f00e22b1a414c46b08e201c456047ef990a1fbc37a873f1c92189c038873127aa1d5c4cf8b5116a62a144148b2c933f1d5c105854f10be209ca2a8abb0b56323a3f7c4bb059a1bd413586e90e7e1bd4724873127aa2d2c3ab87ee9207240c4828586931f263c4c88586933b26744cf85869c930dc47244ecd932626542c34e678d2e04dc39c873f108e1fac8624cb5864a0eaa37ac61d0dea321a5dbc20b02264d945ba49ab8c3a321a37acc031d9a26ac03786f4964308cc118888c8deb18746438bb713561cc410f8401019e4dcca408b210dea111c76d8ca39e7a2d2a5dbc9ab0c3a2edc64341d183a24dca5dbc7311ce6399c1ba835b018a189c26786bf196a32143988e7306b61894313875d20ee11ac9b981d119462eda83bc75d0e6239cc1ad86210c4a1ce439f8b2d10c6211c3f59077120624145a68b550b0e1a5c09b90c589864f3423d83190cd541de3988e7306b63a0664993e8996b2d4c6618cb519261d7423593e89ccf1cc4739838709b2052434a87311ce60d6c63f80cf0e8e1d1410f81fb02ea10041d88c8516963e5c64592dd1e7a4cd45d84b2d9d02399c5ba820b0a1e2cb496e8b5ea0cb337496e8bbc9c3b233446585869357187470e861d13553fc67f88d029fdb3fb417482eb189d41861788c6e9f273e4c1768cfc81bb03740fd4eb38d2636aa561ceb317450bce56182f31819056e0ad8c16847708ec2a4505d81260a7a82dce75182140ae815905b05d60ba462d505b9a060bf4614502b98ea305c1788cb2a05313fc0f584c8983b082c0998c1ca03b044c7f9c6cb02f61be4458c8b103513fc6680867319f13fb667c82fd18413fae09a8ec491333f9434a46b78e9e226435b4fe78ce630ca7f2c67319d13f467f282e91fa13f9667e82fd18453f8e34a8ce51fbf0f041b688a89fb746aca474fd79fae0bf41748b629faf2ce41758b3e9fa30bac62a4c27984e0bf41748d00984f309c1758c589f9f1d4c9f44fcb8d923f16128873c9f8331ec1b68b4a9f5b0f0c5dd4fa59f4a451413691729f4b09ec13a90e29f3730447cb8c0c9233496448c4f978416338c339872717193e4e5828f8785d62b5a543ca8705d62a327bfc1130359226644c86fc9b5752646d54f79a9da1aca7bbc39b05393dce0d688b10df93dbe3ac854e9ed73c0434a4c6d8046007c06e4c1da6ca152255bc6050c852a9660e8aa5156e0bf41748ad0956f2afc1788ab6954b30745518aa505d62aaa60ecc1d05fe0c241798c6c983b53c418182ed183938d608986731c693d960a48358818b0314321860501893d5e7ab82ff05d22b3a7abcaa705da306277bc1ff0e9e144c6f4d1ab1bd13b0655c8c0305e631aa759ca9705e62eba2fbd23104f645220adcacd05e631d2062c0c500de056c2fb80c50e624f546df40c5818a056c5b84a959d820c041778b3895073acc18083071505056e0ad807115292cae09b84c2952b2a5418385f702b61cc49ea80c515112a5639885f702b64f540628b4a82b7056c54a83011655) (ReplayFast.packedGroup 6 0xd0c3d184d905ba13241a08585025a07ac31e93ea8f47247c18089008c7b1d641058bb71df600ac197892f13da0f3c1d5434392d60c0452a415b818a150c0a2815b0c7a0d020adc1450c3a0d0c0ad836706ca2a0c5a247a1818a150c1c3863d85ba136212ac61d1c7a05120adc61d028a03140ad834304aa2a0c48e891f260109563ac8243041604cc77d8bb704aa4b74273c7b710c90d0e5ca8e6e868318741a0930114060c044b1434194020c044b042dd82920c6c31086250e7e104420e930104620d6212ac63d06020c1c55a415b9e463c1a0a2c14509ae056a0a2c14500e2031412a815b1c4a0514a7c86190c36185c1be946d03c61cfc39883fd197a34941a08355042a07f4562947d099e0b74766834313390b76a36821503c232f41be873107fa19ec27383db04d20b7497d43439a4a240c70e898f0b0e324c23686f5124d0d0632f86870b0e00ac746414582b6135c0a28e9902b505165a58e2502b62b0432185ed0c32185c12a80c50e721cc439f820b028a39cc36187a3068219b432f867b20561d4c287937510c2224437e83b11be20eac60392f6828b2b041ad814504aa056c63583430f42133c64047a198ee300c34b824f068b0d143d094588687056c2678c92828b38940ad86190c2e095406287310e7e0d0c73986c3028a197c1a047d385e231aa1a1c25502b60dd41a143418fa61fba0adc34109aa056a3e9c7d30b0e295c4bd47d392fa0bc44a94391841a11b42a7434182b60d0412a839100da53e21c8c255068731ec63582f118050d0634a815b04361cc4962834125ba25fc92e8e2518fe10041d8837306b6186c12a860d0722322c2878342872332ec64a8cd9194214e4349874f1b550d060ad8e2518fe524410d8731258a0954200861b0c1a2ec41b9835b190a31ac63e8c0318ee14cc3ac8b75040a0f9c064824f0d26218c42f8ce30fd61f4c4388cd106820b541c88c7882b7056c5a5462382f61e120adc6950c46056c9f98e2486871d3c6358c7d18f231dc1f385390d9a1a4c9bf86f882ef1acc2c68176851f07fc14783f4867f0bdc4be415b867e188c9db815b04aa53e219fc62302b60cfc30c861704aa031439c873106851e8e7338c0c86873f041ee81251e7a1a0c4bf90a7214237c45968384867f0d0c12a8caf173e2ef44d58cc515920cfc18bc11304120f0c28a88a9051f2004401879f0f562eea0bbc69302660f9c3a781ff0fd21e14438946710de05dc7e5415b8c464e9431182231c4a186430b92e108060fc41a18255018a049479e868312fe0f6c0ad838d01be5234a21908f0f4609ac18b87d924de4bd485e8443200e0a3c14282cf210d1e8e9df8245199a3004843415b8c464b841ed897f0d063cf40928e2508060d6c12a80c502b60dc441e8a9717822ecc10387a2907b39b473886170e721cfc0ff884112ee2b3463a8cc91936030409981550f361e743f48785107a21bc0ba817b06320ebc669866b053e026c27e847b0a0212e24bbc1ff0e9e0bcc63b48418c32185c7308ebf0f471d3c179c1330d263de20adc62325c20f6c4bf86831e7a38941d8840306b6095439c873f070e2b0c179815b03fe1d3c28a94ef12ee297c192866b08f612e442087ad0f462eea52fc6190c2e09540628e1d14be4cba311cb4b0c461a52603c7f714d9188e31193e51c4925de208831b132d1cf63a387390e8a1cfc9978977046608d439e4b2d96ae2cb2311c62319090d4e192932e828b0d541a9814504c92d5e19283a91af60eaa311c623193e107c1a18c870c2e2d5c12a8739070a1a0c4bf8e510426510c038902b180e3a041d8944c9ca3049479e90a0980f1d64105902b1d02301c7288e669d033e6c7cb8e67a0c232a2728c6730a1e338c2a5872710c2224472886f6993f0d0c6438b5700e2327a311cb4b0d2a188c6424ccda0fa09b48434c9f84aa18649df80c51d01188e3988b57043e100473983431cce188c9f28731043e10041d88e7306b61d64398860d193e333275fc989130e4cba64fd25d193d3af60f980ec9d671ce439f83250e7b1cf41ac4e6796ae09543988b55018a0d0c7338619277e3a0626c86190c2e1cfc0a48359083a0c6a733c7311ce6087c200862387620d6c3ac8cc51f2e188c8324e61934a269c2c34e518bda190a712c343190d2d5e55c8b5704aa53da668c3cd191532fe0f0840094bf297c4bd4b578d2a1cc45ab8215258a4d441d8925d25ba09543068c8516961d641ad8c9f06e20bcc7cb815a96af1a546428b5716962ec43ac873107fa0ec496281fd18fe2d7e0898b75266a218c0eb879f02a52d5e1ad8ac106e2321434a8b4b18fe2ec463b875902662eda560c2551d810bce1798c6e86870954712873104aa0d0c5608ebe86870d0c5ab4b5182ea45aa1a1c25506862d44a3e8ebe93074d8c9ba473d83d60eba1a1c2551c4a1a545a88255130615d4315857b0c52087c9d18b5106864edc668434396a2087c1a187310aa6100473986510e790d0e3988b51043e10041d88e7304aa18345af8cbf06b60d0c66c4cbf86b632fa724c20b19c532fe65f8c849307260c5abc2551c49260e34a8b570e622d444448b5716a24edc06286810e7b031431585c1029a3cf4092873d12ff3944645473da1ae18dc86345c18bba182a1a1cbb107620f6c1c68c8b041614cc3ab851318ee31ac4bf898326ea)) (q (ReplayFast.packedGroup 6 0x2f447cb8bcc835306a461148b195aa2f2417f821518420dc496248a981ea0654674811301ea049434188a906e2428444c8cf2915303d4432cf570289169e6888d09034f1d640d3445f81ea117c78f814488bf1a5422f80f51cb64edc22f80f51cb64b6c1d8873125ba051417785a68fdf11ac67345a79ce60d6c5e1875719d21e8c676445f8d2a169c0a282ef01ea0c143988e5b08be340c9c788890a02147467c8ff1178e33ec0ff83c502264bf40bd88b08d6f179414e45a788be4b841d8873101ea396c739835b018a18ac2e0814505de4e3c280865119e60bbc2f78fe5246618ec35b445f8c5603d40a2845f1e4111ee2358cf688bf05141778ced1cb61cc40a2821f08020ec4739835b05de0d0e67481d19f2e33ca0d4cc211f2e30a20d3c20b0a221e8c0898b75176e0afc43081d70db6069a07ac1450c3a074407a81a916fa0c0c17e8a8f00e22d120d4c0f503a21fba07ac1a906864edc07a428f877e044c285828e8353074430e81450686117c30e814503a206a407a834308f60bf41b68071099637942d38c6088f718746d2861d1b46183439887390c4e1d3c6c685390442033c0388d95099603b42a98f050ce63664221869128ae227c44b8849293251cc6c2847b1c7e366a1a1c61d035207441a140f58352074407a861d028a367418182fd164a01c463241a9835221949db8145060a074407a8d3890cb074476181448c4353b435a41a9828a0c1418081d101ea1cc40d48621111201c462a4621828a07441828307035203d43108b0488bf01c470341a9828a0744180830508be06a40388c5a8353051407a81d106020c1422f81a9019e1cc443283b100e217bc629855a90cb031430e85c108be051418085ef0e6221940388ca490cb491c8f847238ce634ca0d4cd9f17ce36846c981ff078a044c3398515173222b4457879f0f5606a40eb815288bf0514183830503a203d47848b0516162a7478c81ff078a044c3398515173222b4457883f0f5612e40d4847b02f205ec57d8b030a3a520a0e8c61d03a22dc40a281d108be0c040388b3a88bf074430e8b7103a205141838a8883a31a5407a81d108be1884432445f83a218740a280c50e62117c06788a900e2091479393b71e9e35cc39186731aa922a607a861d03a235aa22fc1d101ea18740a288651152117a3d4cd2317b635cc6aa87158e9e1c5222fc40306b64b841d894810996140422f8aef17b63c9c05087a89153267c6df48658c3a35aa420c2bd05764012391c1250d0641f415e90d68e2b07fc089867305e5074639887151ce61c8c3db86250e622d540e847238e621c5473987b70e621c540678145060203d45aa8723024a3d3c76d8ba7022630ca391c73116aa05141808c388e2b051418380f50e621c549bb8aec8e2b03d439187148f431b2c9bf47238c3a05141838a9b04464e2c0a28307018a170457985ef15e62b9c0928683022619cc86b4715828a0c1c57646218e624dda2d3c1351e890f4e02285fa81eb18743d08b7101ea1a5212ec25d05820a9c8c0425da2fa0aac8d8415ba4ae4c1a07ac75904ba082c3d080f502b6150c30e8145018a1ce43a2873100e2018403382451e0a0e2c38a8911111a033c2c185810c3a18843a387390e8a1cfc2d383d301d602bc2d480b7005a0ca4082818b075619ac7aa866d1af2187c17943d3819e160c2c081450e721cfc07683d90426210439183d307361c4c14b866b005a124e24984d890830ae415f900c8b4f033c2c185810c3a051406287390b82169c1ec93eb005a02dc194818b07ba0eaa38ac5830e7e0c9c05780cf01da38b4324c2d90c91169e30e8145018a170405783d9a8c6518212ec73101ea087c2008e73019e056c2c185810c4a189c3a387390e8a1cfc12e83cd00e201840339373015e508c9f5802d07b2169c08287e50cd61c54389844884bb1cc4739821f0802033c2c185810c421894038806100ce0e1c12e8e9f111a3bcc2d4937284bb160c2c08d911db20b6412e802d279e0f6a41ec7390e621c6c223871c8f431e8434a47d9857a0a9484647a18f421f643f7c145060a2d9a3d0c145060203d42a186270fb21e840388cce8f43051418287a10fb21fba3d1cbb703ae1e8a3f7d4551a351f663d080f50e6239cc3dbc071070d1e860a28305060203d43d087b700e22cfa3dbc73116aa2cea3d0c0f500e21e8470581448f4303d4312873116aa074439880f5043e10041d88b55028a0c043138c31174e11ac3d083cd185a05e461987a382264cd23d0cba7076230fc7f38b1081eb1a543d180f502b6187431381450e721cc430687590f421edc5478b77170e0c0c3498b7d258a0ff40f0821507622cd4050839117ea11fc431842b1736211c27f847b091e2cac5cb47b78f421e8c2a1861d0c4e348c7a994548f431e8c30e81451dda18740a2899f1c7903d634a87a1070a1e8c30e8aef04aa1e8c3d085430c3a189c7a9820d07e21d641ad85430c3a189c7b788631136348c3498b910d66163407a47a3828a1e8418386270f4611ac57247a3860e150c77147a184aa267c0a28ec30c3a0d0e776814482b7056c038861d028a03141a19301028a187431ec9e90b0b0c1c46b434393ca0c1c4694341870e4b1216ec233046208d4a1d415b818a18742a181450e721cc439f87a102b6033c5908e732602381c2088027116a) (q (ReplayFast.packedGroup 6 0x34fc0a281a705d606542d383dd0d06187c0928723214d19c61b3871483a305140d382eb022207442d3c3c51a7d07460888145034e0bac69c814505d634cc3ac81ff16bd069e16a81a701ea117c2d38bcf1a2a1cc444481d100e204e22d3c1a708be03d43388d1705aa4edc22f80f5034e34540a281d10b4e0db467f4671834e117c07a8d09028a0f1422f80f5034e34543a781ff05aa1cc428a81ad022619cc67f8ff304a23434147c51d271d069e34a81a704a24e9416a81a704a2523428092d507621cc4739835b043e03d406293f30a3a0a3c5e88bc917961d3c33986cb0df222b444d8abb0d262f1444a88b0851f0b540d38251291a4b5428e850101ea0ec40ff8cf3113233a4675874f2039069e9f281a70d2906a60f18ebc834f069c16a80f5028a06a4a4693f30a0214745e88bc717922f2c3a7820907823f7c33986cb1c7106a616a80f5035201c481541a985aa03d40a28ce505fa0db41e08071035106ae36683bb1719069e16a80f5028a069c338948d0a0214740d58d031a16343c3ad836d051d06ae0ff874f078a1b4467c8d051fbe05ec40187ff0f56224436381aa8da31d3c0ff81130ce606b47f98cfa8ce333f46898d07035b0db418b41a781ea05140d68d0306da069c68541ad828a07fc3ac851326ea21ac4028fdf10c21b6c1e28ff119f23bdc08982c303590b5633882d5028a0bb454443958a2651e41ca87f505861eac75a467181ea0b545b04623950e0bb41818b628acf188c3cd4395878a51e41c8d25b291d0b5607a839507220b5434a43918ace0514583847f07222b4456e836d078219c456b93f315320c5c56a467186da3e5c56a4391828a2c1c23f83031a061d3c1c88cfd27e62f1c1e280a10c8617b46818ff119f2044c28a8f728723051423f83031a061d3c583861b19ee081c1c8886b100a3f8a1cac0f5028a0e5433886d106063392368c67101ea2b3a338c3950acf051417582ed15c511fe23f8adb0606340223fc2ed05d62c221cac695274a094216ac25108be03d40a280c505aa0bb477484030ace0d6c97083b109965204280864315e6234c46b8adf15d22b9c2f6874f265e2d4c33988ad0df90b56128845f01ea33bc9f980f504a2100c0a2856706b633cc6708bc30e2a33a2128c14503a20ba412882d500e230e216ac11104a21cc4739835b25ba05140e882e900e22e9c0d38c3284a305140e882ed15da05dc30d811125ba1b9c0a281d105da03d4306853304161d6416a8395079a2a6c7a081a704a10e5696e814505da2a6c39883fd06b60b543ac820b0a66186c373814505da18340d3839504a3234446a8ae515c22b7c1468179026609421cac7310802078430d861707ce1ce41d6914b15ca2b7c14f809b256e032409984ff0d922baa16ac61b25ba051417682e9018a1cc4306873f08fe159c96283fd03c60ec41aa835715ca2a6c5708319049a0324146817905aa1f541ca456786e23d5a23fc6170e721cc41e683fd16ae0dc4464873c82ef04440a2845f01ea05dc6b587311ce60d6c96e8bdb034e35521a1c5331cc61baa128c69307ce03245a387d7113e21d416a8b910d661b4436a82510b1a159a088c1d102220d0c3988e730f6e1cc40a282e916aa30e21a1c14505da2bb2088c11103a203d4398847f1ce61edc07a845f03a204441a1847f028a0ba43988b55187e1cc45aa92d5076239cc1ad8f97186511fe0a282ed0e6211fc338835b1eae0dc4579820b05da2b7c77d8ae68ce34b141fe821507b511fe176873124ba2a6a1a1c73102ee087c739840106b60ec46b98f971aa905de7748144822306543ac814503a20ba422f80f5018a1cc41a1821f1ce610041ad83db034e044430d847f0ce2192c0bb8d588d93141c0bd916a82ef06541ed838d028a069c30681768d8f0b0c3f6417784161d64289937510c6226c42f85331a3a27444e98d410d262e4406481768ce31ce430d86710c2e1b1c997467187ce08cc11a89c113d619c44e646c787ce009c01589ed1386273c14f832f0ce3144c09980c916a20eba23fc37118650d4e208948314dd04460ca8731043e10041ed838d076239cc1ad8759041614cc1f3860d13ce278c6b98c3b0a262d549ba8c8f1a46218c42f81110d2604cc3f5889b10e21acca33886f0d8e1b243388fc4868706540a282ed08be03d406287310e7e3ba41a9835b1e820ff465b8f5711ae0f6c1a1932e86a7186c3ac820b0a66051417680c50c1a2bcc7ab88d311ae2b9446888d50a264cbc06493750c96218c42f889b0fe251e4570834315be1a4c0bb8b9086871cc439f8371064a4b140f1835483a303d467681d125ba03d45e1845f01ea0d0c1a9836719c10d4e07a88a88687051439883431ce60d6c1a9441da0d20aac83d43438eb2051406287390e62183439f8cef0c2e186c30c88a906b64b141fe8acf19ce07840f183b101422fd41aa847f0856107427f8cea83a303d467680f503a21cc410f8401076239cc1ad83429163186430b892b12520f6c2c39443277e3aca454c14506a7069c67441d188be03d40e8835b06ce1cc41fe92c5042a078c0a280c51dd2338439f8cb706aa26b41a983da83a303d40a28731115222c467488b526a20ec40e88cec916b2a645e88bc5179a083477d48b199d2069c689871519e922a607a81450e6222a44588f5706e24b141fe82150762) (ReplayFast.packedGroup 6 0x14dc32684868a2f14d429b864d0946145c32984868a2f14d429986ef0946145a20dc5350a6e129c3268be508352ffe377851697cf12b42598f911c9e24960b6892497cb20ec2434be18ef210925efc5390a6a174c21844238a7214dc2114bd3882e2f36405827d90622f3211fc27d047d2f4603f8432979f18c42394bc5978a3e025e6c63b08e52f2e080802c9793132c6d94b798a7214cc3f38b7908e92e1e29c8533170d2f1629c85331fde163c31d8473105e20c43bc880b082e49a47cf4bc38ece0ff22a6c75d0a992f061228569277d2eee238846f1a8d2ece1f6869d0e952e7e30e8b10973703143234b999cee0aec1529036972f49141344b95874250e2196c66306592e464f689d5171b19cc34a46618cca19843a547db8ee24daa3dfc2bb10a209ec3df87db06252e1e3f38b7908e52dee23c8b799066203232dc65b0cb21d2a5bbc6cb0a121bda34dc53f0a7a15046a18d4508fa350234cc69b0d32161a5b1c76926961a6433d86c296bf1dbc3234b578eda39ca2a7c75d041a11c42a74b558bbe10fa5a9c11f023a0fbc9a381fb030a4f425a8c9cb061e27a25a3d493005a4d1c02c82e4959b2b3499c8ede967f09b413c915c85cf08c41734b3d8a1211f491a4b398b3e538c3054b35881e15f42b7860b08912ca6594830319b52b36566921c966732c47848da2965f15a42b9860a965b142433991e2964b31e473e8c8a95f316a457c82a08c831ce43968640800f001c0084b118ed2191a57dcd551a660c3c5734af9812e072a577cbe51b020ef46c74889876e2ffa36ac8890da92b8616c826491631d743a98da488f70bd423d48a9916222a2139c27304fe45ca1a7c103069d2b7e2818b3c931f16744c74925837e249235bc7570d6d2b7636e8e0295b718549ec42278d4e089a541c3cf288113b629c84ec913f0ad444f456194c229ac23e8a54858f00ec2b042b5856a2a0a0c6c18d18210ad616582b5058e402a541ca83201e0ac48164a8385922a0a0c6cc0b180a305459b818d1825058e0b181fa95832b04566426580b2099256bc51710b321644064ad1855e462a369c59d0da5298e5318c12959f402415990d8959b48e425490d4958b4b7c1324ac1894e12cc560827121952b0e99c921c92532b04494907c9583129c2599074953b00e401d9072953316841234a9785e20c2c68442638b6e098a458c8b105e20c2c68848a991523152548cb45167e0be459c4a8f86361362545c2c520692a1e6048b3706da3052541c2b7059643ba531cc571815297e04494ce8b8f4f6c2e3417782ee32ba4f3c2c5055a40824f1c0512605274e6108c4f05f2317a4e8c59922a1273684b90a1094e426a4d5c0f309522de24c7c5950b1e453a2cbc5910b2e167490d42658b6e09924bfc271007653324bdc271299925de4bb84b30952472a4bbd1c3095646ea4b0d07520fa129c837492989524532492c0430241240e326867891ab207c21a48d188fa044c85f48b585d6307a458cd9d05ea33f2454cc6505f2308a39ec2350e791f8601c84b325710b5633487e08407080c16a441f883e2d3a30bc41f1bf62d72179c36705e50b5630b82d4913f414c8c882af2249226686484a7215d225621d8464816b02bc05a4755855e1d52101c6170412080c599488991120edc1e18be09113361c1da8bfc90df19cc28793ee90cb4a4418d425780a2095a11bc135046e515a3ffc51527391fae3a792b287230e449fd473d8e7a00b2073c0e70a991f86085849c8faf1a54571836d15111f56571869506c22b7a0ecc59d03b11ede3db8a8b06da0d9c57a47b796122a441af8af88f5707842a9408d811a367458282fb19f91ea639c873f205108ee0bc823a8ebf144c7ed473d8e8e1d1408185788e47063c702422184424e6238ac75f07e91bf61aa828506b11b565f38d83077a3682368c0d108c91ade3ac875b1b3918a65bb836116f9187e6538eca8c2f083c102820b165d09562b482548b4f36945f483bd1b090b565bd81ff17cd09562b5862882ef2f6c1da8d2c82231d1c39c87450e6205da046cd6b05f233b2045c08d011607ea07ac11101ea095416a445f8e8e1d1416c82db0fc10b5607a811110c909463a387450d6e417494b40f580de03d20e8c2e919dd069e04b81fa82ef4c5c134411180e603d608880f5028a05dc59d82e916c105de03882d4822307440a280f51e4204440e881770d29044612881d1028a069c174845f187607440a2845f01ea3bac2d381110d29169e39885a711120b522d3c6950e620b54739835b16aa074422f87a8824304040904029805600a49e7932e83a3074434a431994c6447c15390f683a34f940e84251a76e0b520e8c1d1028a069c17482d501ea169c12893f317be1d3c3988e7325aa5234280821f0c2e510c1d8835b018a1ce41ed861f0c8617b437e88ad0fd60c647a786c783da0eba18cc23506323c445e98895064a2494997461f8ce62f622d3c145034e0bac17482d500e230ba0e8c2d503a25234280822101ea185ca21861b028a069c17487310b4e4b5405c83b10c3e30fc5aa851d1ab207fc1f381131a9a35a46938539019205ec09992848c3f52343988e7325aa194430d814505d2386471a861f0a3a354230fc7310c1a187c6198b551a39187e365817b0a6a1d3c0ff83e702661a4c43a8b471a81169e0a281a705d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49449278211289e2be2447c61f174121b62cf926290b300fc5e5483b87160d5a419c77107f9208e3b88e7284c7098c32341a78536024c0d3482189e2125a40cc9771399205e16a831a8f5711f4a3947a98e6e132220fc44b16aa1142125c24b083d1d2661e80a68e5316742c891be8e4b163c4e84715806a090612080a685cf08cc173461787de1dbc30e874a8af30fb40a08579058f1a741aa424b87e2185a046c0111f7a0b1c756874503f21ccc29d81e90a82191c31d824b05060a1c03882e5258a2c1c550808c84971c5422882c71d5a4b342b5824b08911c567de80110c761d143998647058e3ab402081f903d22a6414182871dae0b949628715288e3bf41678c7300e22c1a38ac1e90e660b1c7568287258a07e43a2828305ca3ef4008863b0c8e38ac07680e5160e2b222dfc22b00fa1dda2b3c22913c5147e46a87e6858f00440a88f71058e3ef227fc7531bd1122e326848a88eb11d484a84a7212511d625984a92349085e28488b683bb213c42241558ace05520ead32f0c8d03561029394800714e400180d50a6a13fc29b8bc8800713fc06a80030cda1ca429c81d503ba1c9429b851d2902132c26984d51b52362c6dc8b8306da11d47bc86b317d6043c450821710da06240e488051b6e0ec438a44ff8a6614e406a8d4688eb044c7bc446190b2146213ec21f07f5035606a827d0a6a14dc2d88d5a8863064437283aa84fb09f406ac47501aa10ec23140d9910653ca06ac4cf0e7e13fc0f984c90922000c32e841108c2188406c80d503da53a45788431005a00f422644ff912a11d2218c5710b0619fa13ec5370a663572001c5350a6609f40018d628093118c232873f03e61322001c0030a3e012423184650e7207b427f40498a3e000c23180030a3e1884291851f086209f40248bc50a6e14cc6ae8411091e133c2df8a730ce629da329c6dd09fd188623184650e7235c2298c19127ad147e13e85330a72351a27bc52309ed10c613e8003009210c429c85350a6636b45268dc7149e118c3d4848f0b7d10c613e85370a66371213ec4d3099614d429b8d5b0996000c5e2827d0b6214e429b853084fb1d9428f87ab15b9087630d9276800714e429b853304fa10ec3298db50006134c6dc40038862000c7ee827d087614dc32985390a6636d4a408d8b178a36a429b85330a7236d433984b11b7608745c1836d0c41194e13e843b0a7214cc2658d4684fb10c423a827c8c431ca40ea81dd0e4a18822edc0d108d109f629b85350a66374ca408d9700062f142ed8dd504fa14d429985371ba61ca40ee87250ce6375c10e852b17262fdc089836d0e921ad22edc5350a6614dc2698dd288632f1429a85370a6610c42ed8dd30a4e370c6eb867309a637522edc5390a6e14cc28e843b1b6914c66d48db90ce636ea218c43108eb14d429984cb1ac510c629c85330a3a10ec6a344258ec61912001cbc5000620ec2c68653105e20c43bc880b08464b4c01a8e170826129c5f38f8c80072f142c680031ef610942568f9908461de423a88091f5e105c01a85da884b16347bd841310121de42118f9884fb14d429b8dc28007000c13e84451ebe14e429a85310ba210942184531800609f422384451ebe205c7778425011109f62228447178a1634298841310121de42118f8504fa2f12298c4ad04fa3ea223ac5390a6a20ca001cbc50b1a14e429a8475104214c421188190ef2208c4048417000600d42198e1a904338447af815d084b109441045319c2e10e47c24475978a163429c85330a6211d45e684128a63110444784759c2214e429980e50a6211d2447c58d095a38a401a8417111e202240bc5390a6a14dc29985a90fee4e7c2338db3099636f22edc42b17c909f62c685390a662f4c29c85350a66000c219827d104110e601a815d103e105a044c5390a6a02242ed8438809301247ba804916f1109640b842496f320ec7bd8f590b5a168474784230ef221e419d483b8a7214cc31884730a6320bc3bc842588463d62024cbc50b120124212853116f212b441d841296f33f84329882f111f1de42118f909077202440587791062108c7cc86538a7214cc5e745318b42162429c8533179a1f9c20984ad1d55109602485890a7214cc2128531006a105c404880b0ef220c421184730c623e642d08e948a6301242128531088e194a419c8190ef2208c40484330006105a329c049084a14c428088330846194a419c5890a7214d429988190ef220cc411880908e6105c318800308662f92329c5390a66194c23986311f31194e2c485390a6a20bc41888151016105c001843308863e12298c5390a6637dc2d08e310c6211cc41787790846385a212c0490c762e1a0aec5390a6a2f42024cbc50b1201242f685a50082057425984a71cca3f340b694a882bb14e42998099082504866e184cb1b8d026640588310c6e11ca04ac5350a662ffa024c83b16f22e1c41d87e710121de440987c50a7214dc4478e65012a012421240958b1200ec3298fcd020200fc6f787e7101e216c40488150ae215bc29c85350a6214cc600802d1fba01dc2198fab01320254256851902ba0654090488f860e223a600c5710ade15b429c8535007e0404993802d09de01dc2198faa8ca7129c329483b9fd216847584425884a3e52329c4191076194a5f2cfe11c62110c7d746538a6a) (ReplayFast.packedGroup 6 0x104434886930d5a0c6c486422b93c224bc1cb822a9a4b009c2be8d2503260a7c4e583b10b0200ac4c283bb078a271c4978187289a0e9c396832f06e61512692c3c11309348e39793c09a3b0dac32a4ccf88221a443498cce94b714dc29a8a5a9a374fcc53f4d17a91a2cd2487c40f0822243a4fbc41113ee0c6c51948db8822236a68ac531143d1526208813502661522689c6930a91344620889af063626da499c4110d221a4c49943c78c2a0f1a687c945045a285a686c3e107ce064c4dd4d0b8c1e184451d8c9f1375342618782fb032626da683cc9f1369341653092d511d934063088a4099ff0f841f38193135933f64e1831b13b133ee0c989b48b37166c2094cf5830e0e9a679c19312ad123629b853509191e261d8878899e31d4c36441298056006c094478987e652144e54557806a01fc05287890f2220544098557086933ae3b683fc84af16d412b4549940a0c6c53244e18a5a11221cbc45f139e11b411dc07111ad08ae4f683b103fe152443086db081e1044115853113ba261427082c319e108ae4e38753076207fc2a488611122217c3f8862b080a08eca4793fb04560adc1cb4ce987ca0f9c4d74ce7a922255a664c767191130b627b80270a5a02dc20f4bff881e1b42329c40f0822194a48dc513040a1d4c598936d26e9117e2078c9a8327246c673819308be272a322c61d0c89117e038845f272e033c1728bff043e00842bb826719d20dcc616839b07f532ee65d8cc9129933a65ff845f272e33a46798021019e0b942bb8267178a4dcc04f93f519d533ce10f80cf07de14ec94b92e099d71044207853114ea24bc4f6898513ba27841e2946899d315dc067845f05ca3ae40108267178a100c2088a8e88bf087c398840119d2117c10f802b004203d42af92c7099e052a674c0cf07de008416f8ce905c62f1407a4ce98e620a147394bff843e009c2be83db05422ffc200419399ce246c4e584f725b60f34013857d05424e5c3a280cf27d61d9c739821f07de00ac2bb819303f60a1475c4ce78ede246a670c40f016e14b42274c6187963182669c34d04cd334610a946c9237246c4e54c2d84360dcc09e8c2d06a9278e26889d8923726143ed863c921f246c298890e8bdf27b44ee87510bde0f144f14ccf93fe0c6c52e48db91b60c6c4764a7b8eb2151a53acccf14ea1d7453d4ccf8eae1d645384ccd842a0f449884a8194fe287c5228a6f1502248c502860f0eae0f8c0c0853901861b5c1038ed29993332453c493392660c6c49f4cc98a0e29ba65fc767079a32fc8a54cbb997614342898a66997725142828942994f329c28a8513149d329e49e850f1289148629084f8994b0ef4a4744f7881e104436e84f69943149427c4c9f8c4e103c06d927683d707ac0f181c89193232418482f1119d232646482f712ad326e30d846289f3062427c4c93867e233417588ce867f0c0c19f4c8fa7e62cd263ac411026604d45574c61a4964d42557c9f90636291a359c3750d3a0d540f192c6893f1a441b69473093e1aca06ec0dd155d317e108944e98430edc437470b8e161c0c3a54bcd8b3e30825e2c21f258d2cfe891827521b925960b98955967e3d1c5e2426d92aa09b45e64955a04e09ec80447d385fa1f4a17cc97312aa0be44b24c5798ae04e206ec30318a9022e04580dc98af090c07a8af898a731ec55c8309180525de2cf8976987b0b5ca0d8634958f39d45634c2d8e5e4b12610d3010b0e178493c4ab396122acc17e8aca983f3c9c5b84c1797e636546e686551ba12f8ea0e821303f603b4056925e974717742f0939692a325445a24889982230245d18655182d169e2d3888917c60f0c6c44889876a2222564cac91c5e33521fccb9507f21d2a558cc651e522ac2607c46d28a9184e34b8135181e184a606cd2316e20d7c69d498f8046049a2e3ce830b8e30022cbc597131e44cc2c591308cfb19ec33e8586980f17ec93c4c01980218ec76e4c01a41618dc90d4b33909650f2594cb3316523c247354bff8e624e5a5fbc28728552fae062926282d700fc0b54be797ce09d413d90ea97cf453c136917a952f2a5c67c82f51b292f963b481d497af0b9409580c50b812e4e2f08b9297a72f4c86f827522612f4e13d826d22d92f465e8827b04da45c25e8d13f04ea43825e7c59922dd2f3613a901a979700e420b4bc98b1e37b25e2cb3f21b609d48894b3f84f62cfa5d0c27522b509062c780e50481224e397873f0c8d0a561c7889305292e4e31a829d01260b925c3c4470391171e36987e70602171a5c1c84b168d2de6072803500fa02943c4879124de204c14985578aae105a57cc0cf05c90876068821c868b0d1469d8071185e0c0463d4345a67e18745cf8645049a1a5469c807100de30bc5b3836f15f2346c099869306892be65cf869500de2d9c0388c2f06de0e2c033936b0ec634fc34a861d0c8a34e45b3820b267e4e4c06789cb15f234d409a94590f3e218c65587eb17ad2be64508865052e353a578c5e10b512b761d882b91b5d2a863538f64953313bc16a4a77a80e2142539c25905c929361bd948493c71434768486590ca4a324e8c56b0af61a1a4e6cd311a7e0ecc64549778cba1a1a46ac4ad16d922de27794a28d3f14fc34f476f819e32aa322c0cf0ab61dbca4684470c8922860a486a7251a0d6412c838a912b)) (q (ReplayFast.packedGroup 6 0x128425481ab217a0a2e0c0852e842f16042b7867f00961a54015801b081e10442988a1f0ce648a425490bd03a705b409141ab881e10449009227094e48aa0c0c4d5024504a62c0802b065e2a0a055c41114220c6c4f8404b8156012c1de8129125d012e094892f13c2012c4ea84f90d2a0ed42c0856f015619fc1c6802b004e15f420784110ce6143c1cc91e30516064c19982a3234e46741c791f5037a112a09fc3671c91012e2808695076a1d3c36683e30a4a0a2c0e9804b045a293c4fc8533042e14840c98a2f136a185443a886726ea082c2688b6a8097140429281d305161a541da84110ce62784025868b0d26132409f839703562622025c39903261494280804b030226e430a8611146e117c535404b8732272c29986730e9e1b341f1840f082221d443988710096219c44d88a70a8e2aec37c86f706b60ec41dd85ed0c6201242a2844d0ee202dc56441818732064c2078411030201246ae8d01136506060c083991396085428086cd08be0edc1d8940c876f1dc4339874f10de1be410688ad115e226c43387fb1576151c9d4835b08ae39cc47243998d9a083c6104217876e0d8473a41d385160ed434a81d3073229746678a6713fe077626f81dd042d0e66145848303a7296c34a83b50e9e1b341f1822d149e292c52389f90a42060451781d3100621d430a89b503260edc270428b8d2a0ed43a786cd07c6104418d8a5b08b608b45278a4b148e06042908a2f03a61fd440188750c2a26d40c983b7100e0dac1cc835b12d60a2c6ab41d390ce21243fd93750a8e4ea40e984550989148664f8bff08be26d44748a550a9e184499b445b88220c6c52d8695076a1d3c36685810ade02ac33f83e3081e19cc2908a5d199e299c10b847d0ff648a4911887508b6342c51d845f14e11486208831b0907276434a8adf13b90ed609480ab0d2a104452c894d076a0c6c53283bd14f22b7c6508a6e877b14a464743b58d2a0f8c0558a59025225341de8a05090629e42908a6f076a0e3426a852927e6345c54088fc876b14d4689840f0822327c22f89bf14fe0ed43ab88751092137c0248a64890716c40558129129a0ef434a8d1314b20f8c29987590b6629bc2818adf14ca120442f88710dae291464f84828daf18544df81930766269a2d8c0ab0252253465085b08b6702ac0948ca1129916c60558a050252253452c86950b6229e453785b30eae346a2d9c5b3137e0ed429a83bd1a260f8c43a884909be132c53245b39a26327c0c98a4506c216cc3fe83f50412135449145b38a6a0ef41f188710c1e346a2d8c0ab14de14d45028129129a0ef434a8d1314b20f8c3ac850315be2994240885f10d621c42418805032613861b0880689070ed44df44818a96082c2688922877b103c20886c50dae16cc5374129815604a44f643b58c2a1844522845f14fd04a609489d48687103c208916b149e16c4024846314b61834974431f945e2ffc47441298b0215bc055867f0d2a0ef43398195071a104409483db144d04a60ca8128815713dc055422d8d2a104455740ab8156035620785271a6a112a055c695015608b4533899b0eb2103c303831f11e211346708449013e250c28081790772035218fc30303260bb44dc429393ce2b3a116c0ab0d2a08b466786070dae14d43b1838d07c6103c224844d0a0214b404f831f0eb6343c14987a4863f272c07a8cc8845b181c34a840f045a0c7c49e86eb0a0e218436d844d013e3ad44ca431f8c0e103c270422d8c0e103c27085030d2a2b7c3ac845f0c0e1b5c29a876307c608b44998939127e0c7c0c9892b0c2a21c442f854b0416134447f431f8eb24d0442f8293a71a21c2116c5030c0e060436b8695081e1bac42f88610fe2213436d93c509d6120c2408343059a064c1da933d045a4afc73a8399095201fc1b0920305520a4c3e8831e86871a5456f845f135a1a543ac83e3139e27dc30a8cfd0685273e3ac83e30d260d0c30a89ce81571a54207841114ea02ac52a8a7114d62b7c2818a610636280c5958c2d032626f430a8049148130b61b08e750766268a595c41115be298418d8a030d261b5c299850307c6103c1a188711292217c2a5820d009230b447c40ab93ba02ac4f044df88fa2caa055ca750d2a137c6838bff1a12183c3088a2f13662b7c281819313ee0d849a088630c5e02aa684cd0913a92abe3488693155d342653a84df1a0e342423586d70a6a0f8c34a85030a8e217c67e88709a132ffc1f18695145e2b7c4fb8693068630b449c4d078dae14d41f18695081e10444748adf0a0623b446d86931a0e21c442f8a7b08d601244724d078c1e18444728c9f119d137e0c086d70a6a0f8c34a820d08e2153c42f8d090d22137c6834d099a121a52683c8710c1e18446838a2e9a1314d4684854f10d6217c10684111ae235e4438868b099204b43d780c1018634426bcc60f0c2234464fb8c9f1a2135c62a7885f0d2621c430786111ae20c3c0c94d71881e104402489b29abb183c30a89bc9a8b11546a24d5b8ea60f049a0937b0fd9353686384a72155351685c84a7215134fe2078411217642fc22a90b69a6b009c00d852b276e02ea375c7590dd534c61ad8bc293630f8c1f389b09a5b1d9c7394d1388221a446894d27881e104436686cb138e14c44ee4cfd88221a443498cfc872f16042b7857d0aee) (ReplayFast.packedGroup 6 0x45e42ca80390acd07be23e84c303ae4e020e9c1d313aa02642c0856f0cfe012c34a840f082207bc907922d094212a49178d4d042e1d3c1168a0b147614c453d8a370a5e21840df8891089a17b45bb422d881e10440248484842f103c2088a1f148a14c40248a6f08fa29920f7c9d50d2a19cc5228c9f17fe117c4df88fd05f629fa0e9c9d50d2a06ac1de82a2835713544ea809900961a54015801b081e10440d58673143e29944918531077a29bc09188d1129906ae4ea80990b0215bc33f802b00361044907922d095212846a6922f0a52048a0c0c7b91739028e1f083e719f502660258695081e10440018099045a283c52c85310e9e292c36580a3149e06ac5178181127a14bc225809f28d20f144ca41ab993e14841f389b483031044207853114961414236846b11d2295405b844d0bda26546ad89cb07964b52051c09914b2000c1de893d0822103c0258a0f0a62292c0bd850d0d961a543a7822d09aa245463a81ff014628bc0c089b503260f0c1b68f4483030f9c1e340a383fe31d42078c9f08ca26d405e83e7068502662c0856f0cfe1a540d5821701460a2c199809903a614740c084550546277423e89d8830312a4015801b030242e20e9c217013212a4199828b014606ac2c0856f0cfe012c015801b081e10442978531142e0e3c505845503a642e204cc3330516028c0d585810ade19fc025840f0822488c22a83970d2a07bc10b83330b0215bc33f8411244606ac22a80a305160a8c26a84110056006c09190cd0072150c34a874f244611547ea8501009614741cc86cb06a613ac42688a716ee026496943999286044c48743538e9e000c207817b0d9624e447f8933127e118ca39860d29a507be19985810ade19fc20892230356115414580a300961a542078a1f129a14c42978a6f02f607ba199c0a30d2a19cc4a68411081e012c50f853114de05ec145852f042e12cc253802b003607bc0c08d3e83df2534001840f054629145328c9f0da211944df88fd017a0f9c10084d5124615240f7428b9722028c10b85810ade19fc145835308220ccc91a43538096103c2088cbb194e3452199c217014616042b7867f0056006c20884a123c6048c208816d23c50a2e2c0856f0cfe00ac00d841105160ccc250818123c50cce015801b082248d4257818121990a2e015801b082212b425384b303024322051c0a3191e028c1458b9109f206ac2c0856f0cfe1a54207841106663434533844b089214245968b3d037a17b491a8a5d06a601241cc433381460a2c5c884f9035616042b7867f0d2a10442879225246a11541998399876e11f451b428b881e112c05b8c8f11fa2cd453c846d08be2912051cb910a52085c0d585810ade19fc34a840f08220e6491184550516028c26c84bb009227dc5228a3b027e244a051c039021e10449118455032a15bc2be840f02e620641da9063089a01fc07280a30f1620c4305862b08ed0ed620881c30f1247ca145c5810ade19fc208839924463f5429285290a02103c86681bf089a17b40b6828a873314942948217035616042b7867f0d2a12a422b83b508fa0e6222bc5290a02103c22a8f9d217206fc0e0844d23ce17b41a98a6f14ce11b423588f114d64b544e583c113350d4e22b800309c611f41a98d1314f229943ac933709010d4e00184110e9e2ddc45788a710ce21c43498ccf08da11ac9a088db13964b54682831b1405085e10b83530a4a2e442c0856f0cfe104490a821706a6103c8ff83b508fa1a5429483998732117c1db43998d2a0e641dbca4513ee28cc51d813f09a2244a1ccc40f08222ffc02488ed073229721dac40f082228dc2948bff08be012453388f1073311c42b04353842e06ac2c0856f0cfe103c20884f9172248648ff921509ba28dc199c45f1669085e0d585810ade19fc34a840f0822085c1998399076a19cc4a683530a1648448fe847d08aa29940248a44876b104490c921509ba250c28a8352873316042b7867f00961a5450f8a150ce6142490c43338b0215bc33f804b0d2a103c20885310c42287c505867323fd085e2c0856f0cfe012c34a802b0036103c2088217242a19cc50f894d0a6214bc26a81231246044c85642178b0215bc33f804b081e104410b91ff06660e5e29785311416285c1c7cbff08be237c2388a1a866716042b7867f042e103c8ff804b0d2a00ac00d851d05460e3c23e894309aa048c199890e871f1604015856f0afa15dc00d893f09aa048c3568333822642ca151c40f082212ec02484cd13ee291449c86711225085e0d585810ade19fc02586950056006c20784110ce612ac50f853114de14bc23e8a650092133452281231a8906ae2c0856f0cfe103c0d58b91240906ae2c0856f0cfe103c2088217172248a425081ab0a4a16042b7867f0822103c5c89229094206ac10b85290b0215bc33f840f1722085c2089229094206ac25490bd038247ac0df921f1f6611342f6828b02de1e248e2428b80061a54207841109b20c6c024828b0e9e0ccc6678a67054628ea199c6950e9e0ccc48689fd04162ddc9bd854a86671a543a7800300961a4c09f8913121e0a8e22c87a116ed04fe349813e851729e44918a050eb2082c17942178b0215bc33f802b0036103c2088217054612b425384b303560a2c85d42a3842e16042b7867f0056006c20784112452))) (q (q (ReplayFast.packedGroup 6 0x2e7c025401b8036028c013401b809627a40138099004215dc00d8193139609a41be82891622190c4368cbc804f0264013804b019205ec0158a0311f2030403784d314c2247c5388137041605643cd87e928fe093c4de819305fa268a015c04b0ed200842bb8267004e00ac00d840f018205f4549933f00de190c0e989cb02de39cc35f93b5024e2f447d281ab13f224545238a2f0416115430941d3804215dc133933f05e20bf44be417d80961da40be936b119105f602589cb0abe4c920b7c1d3009623d44ff816f02f9074e269804a82fb012c3b4802b0036104473984d313761afc1278a4f024e42020bdc0df02f5032602584d7004202642bb826712ea258c99283e5004e012c549933f12d2255c29c80c9018201bc269896d120225c409a869728b2082c4b5879b0f3e210c3c2886309be05d4706896f0ca625e20b7c76906fe39ca04cc04b01321afc025809906f2257c0b7804b01320de400d817d0056049c2b7824713aa06ae2088181a1022f4c13a8ac082fb012c04c837926862e7c4f4409988220c6c0c08a6102de247c09a817d12ea0264013804b09a62954538876106122edc47c894904264e8402581f3019e4d0c055418182fa05bc992804b02fa06045cf93430c8602ac0d4931912aa254a0c0c17d0132012c5cf9343268a2554175895682fb27a404c804b0d3a4f2c051c0711925026602589cb0eda1a742c0802b0d86028c2c0856f01321a1a013c04b09ae009a0bdc04b09ae4c920b7c4d70095009e013890a82ab1da43614129a8fa272a013c02706b6012c5ab89cb06d201c44af40c1899e012a051c3310d65009e051814d06b6009c2be82a1264a03040c98d5706be270a060c04b01460d6c2078c9313961db4962840307fa07f40f282150762133c060846502a903064d8804b081e133c232816f0252237c47688f5118e03040bc8537026a1444089928482530bb44dd89b7125604a44d9416f936a0bb447441558b0215bc2be8577119a265c4ce8995124e2644094c13508da1bd2091c81514bd035639c871c8147028c1af89c301460da406a823b12bd0356051836906b60354025869d07e2257c9e58b5081ab0cfc05140c1919e032447240a386b6012c4e5876d01460ff2055c69d06ad028e1ad89cb00961db405580a3127a1044207853113960d6c04c804b0eda02ac05180d50822103c298831b0096272c04c876d032627b44ee89ad13b204d49628cff0446087c4f088d70ea6030436440d5925e27e41b180d512be27b44ee89850446087c286822b0c7903560ff835b00960d8c4af898528fa2c7446b89e9014217ba055c3cb0a89028e1ad809913961044207853101460c6c4f6892f13ba27640ff817b1662246c42a89e10f5a4b941d887fe814716041ad80990ade1a1c015814d0036048c0c980210aee104419782692102270c19b892f08ea044c848409983a6272a025c0a3125e012c04c8a830252053406a858100561044547832e8097012c4e340a38d2a06ac3ac81290132012c0518a0f16ea13dc4318a15108e05545db83670f5602aa0aac129009604cc09a80aa8147104420785310d2a04a4051836d02de1a54094836d0356292c2838e75077e2652051c411081e14c434a81ab0eb204a40c9815502de028c5258c75136a1b2406080c9063d05be34a81ab0eb2358409441558132272c1e68d30827b14d40aa4129921601bc02589c701aa278404c817d0a5a009c2be930d053e064c0c0812911860c0c4824129811a009c2be8099261a0a7c0c383cf0dbe0fac2c0856f042204a444a81c9027a1a14920871d05ae05bc69141818132275427b850313b905f604c84f701aa05f40c08a4b127a141c52741818302140c2888942830325142858a6682fb026427b869502fa06040d587590a962dd410688c68303035434a8a4b127a1bac527417d93aa085c0be847d0301085e4f1890a82fb05f448541d3879a2f0a0bec9e302fa06ae06a89e082fb05f40c0c09909ee27720bec17d0302218c34a869103a612cc3ac84bb1136035426c82170d6a05b40d542178d2a1abc06a841109b205b486541d38d2a12ec41f80d5082212dc26c810f242606ae33684110d5e05cc40c418190be213443188470d2a1a4426181d709d61b3c20888e90302481c238846d14aa117c517418181321b9c2cc859a82fb217c4268863108e1a5434884c303ae13ac36784e90bb21d64260889b080a1ac42d6817d118206ac2c78180835716042b784110d0a48520bec6950d22218c44d8759108e130435885ad10be213426181d709d61b3c27485d9107e101425c84b50072163c20b8809117e1ee20aac11302a9035606a80998132132c0d5409993c210440be831b0d2a02644ea89ed0a1e29ec430889117221d642a18d2709b2349437c417d8096271c34a809913aa27b42878a7b10c6226c433875903a614e40be83e50d2604fc55d836106ca064c4e582171a4e21d210bc6151aba339c483417d8822103c2988695013227544f6850f14f621844488b910eb227f436586f902fa064c1e0898882fb16042b7867f17221a543ac89ed13aa02642878a7b10c222445bb86cb10be209c431883f10ce21ac0e98539004210142bb841119d209a44d786150192522456d8875085e10b434586910d1a1a3c4fd84d109922434096820b0f5e13940be84b50972) (ReplayFast.packedGroup 6 0x2c421e844a89d710140e344e9813617ac14f44e584264de2271c20d10dd13861d781fb05ae4da226fc0b71bd5046615e81d880030004005811889bb53fc21344cda906110c29844c58b324a6a261c73f0e621b0a137c26f04ad13062e785550b99006e00d8be48973006c5f144b780362f3225ac01b0cf912ae00d93ec890b006c42c41d580360752241c01b168d120600d941c88eb006c5b1445f80361a6222dc01b16a5116600d873c816b006c05a445780361c8a217c01b1039033600d80cc885b006c9e8441f80364b02208c01b2601103e00d8d4e880b006c9aa43eb80364cba1f2c01b25050f8e00d8920839f006c0e743e180361b621e3c01b24bd050e00d814280cb006c032402d803600b21e1c01b0b0d0ef66208f4287730ee415293f6877343dc154901687670ecc8a9413b80360fbc425813b28790276536809c876f006c0338b8301d90ed609a876127d10ece15d82bd20cd0e9e00692bd17010e6628e88aa872f0e244598e2c804f009c22642f989f6107a128c20504a105e60bc82f8872b294400c41ab8b0606aa094c18b02510e3e3328820871b166446a437f8b3a1c9211fc591047d0d9e1418bc086cb14ec30b43538ec222c21a1c08f1729000e0018e56867f000c7b3433d80063efa199c0031f750cc60018f14864f000c77a431f80063a8217bc0031c3d0b9e0018fc285bb000c7d142d380063eda15ac0031f8d0a8e0018f88851b006c16680db268d0a2e1b18f0c81cf083407342518ea61d7a123c1ff0de908b62f2825084471d643d142178ea60e520efc60f1eb906ae3508326832707fc3f5417586be3912013c4510a4a10fa00cc233045e064c06d81ab13020a348778019004e0af40ba40199302064c10b81df0031085e00c802725ba085c06d88cb05f626820c9c019032602dc0c98019004e14b40eeca6d290d064e0c981dd076626020eec1dd1391064e11a8233004e44b446e8193140e0bdc06d41938326503c00c41dd804e4b7400c41ab846a08cc013912d1389064e06d88d305f627920bdc17300e905e606d82f105ea2892012c55303c60d6200cc01913020a9c15282468033260411a8233004e44b400c80250546281a012c2350466009c89680db03ba0bb446e4019804e006496d8233045e00941dc90ef004e036c17582ef057a28940bac6072321009600c80db004a0bbc4a3402581b64b541758936803308cc01380db045e009400c80bb056a05d446282fb128e05e4303822f04662a2c87e4179804e08bc1198607113d05d61dc817a804f009400c898103560a2c0bc828b02ea140401389eb1302036c0c9948d04460a341168934844715c42bf89810c1606ac11782330445064e145817513d6064c16989370a26288a169c98105470bac06d428b835626040ef89810326085e06d82eb05da23820bac0271302064c06d817505d6281a0bac1ab1302036c119828d231a085c0ba9190842f08cc11789810356036c14682bd21dd05d6223817a804f260406d82eb046606ac4c0822f04620a2c013821703562604117823302ea088e87782bd232105d616780da804f08d411983a7030e027c0c9893713d6009c510850d044627cc0f0817507521cb436281ab01b60f9c11884470aa646848c6916514460cf416987530ab10a2e0d5817b130106ae4f58981032608d411983c1078a06ac67a8936848f036c1178231046643bc16790dc8477000c7a4422d8a2a2832115ca5701b5088e11a823104660ea41d387371e5d085e8aa90dd0562459a0c9c19303bb4b544c081dd13c9077e05b817a83bb0bbc06d419393d6064c46982fb01b5064e4f2940f125a26041e2819283a70854a0b4193804a0064a078179817605ea06dc9a902f2064c59081d301b611b40ef88f6832726a40c98b2111a5064e0ee895b1352524c39f82dd138226a40bc81931392524c119823105be079439893d528da3b84484419382f207744d48217061e0e341f881df12e6064ca49873f05ba2804734835f00e6247210bc9a9061e08d4118823329264a5416f87390d8e286206dc0db046208cc94a8a3e82f305e44ef41df846208cc94a41dd935208c4119929513522c844f2830d11a5074e0bc89a901b607740e988f283bb05e44d480db08e211bc51c41d388d6238a0d5c98b14520eec5034193934228941d98a1881b7036c31382e682f326a4a49873126ee26a4a49823104660b7c0f287310aa626a4590949304624f8c119929505be02f40f2873f05ba08d40f68739075e183401280190a024e2c28e84cb0356064c05d8178832723ec46c88dd11de239c0c988ea8357290c4fa8a2d146228240c98a3482f3275c0bc8931126a250449d8193129505e60bc8a1313de283450c8a1d07ca1a5c3a8887682f306ac2f68179140229a453e819314a505e64f5817907c6080429c86cd0ea2329445788a71056077c43884bf0b5506ae1178233123226644d289871326064e34b81dc82fb2b44826417b845e08cc09b816fa01e0aa48774137854a0aec81640278322009a094c323075d03261d583a70bd21fda060c6b90d7a1d2a051c5af0b2209c42e540998072394c20c404b8a1614542888dde805741348f681a12145009e11a82330dca0eba010cd5907862f6200dc9850036012c013830502520082013c01b05de0c041828cf28043161400dc9e90036)) (q (ReplayFast.packedGroup 6 0x204028803900223fec405877d0b1e05442e284c50c62193c08b400b800210ac028803900223fec407888b10261e6440488370b1e020a000c08100a200e40088ffb10161df42c78151001600047d886310b8a1aac02780071f6a1abc1488f30810703cc32692870916240c4d5848903fe4eac09a926c809f004413a80d88003004406c804f0002014c1388e968003002c02780a30102014401c80111ff6202c41888130f3220243bc815101b209ac2eb845501060594213847700b2000422680df029a4d9a051c08100a200e40088ffb10161df4404877902a2036431885c31d6e028c029800702ca11547fa8427098a00242b1851e809f0204028803900223fec405883110261e64404877902a2036431d827500a6020c0b28455084e11dc00080df029a2dfa005c0d904d607d49da81e90022036413a8de70102014401c80111ff6202c418880f1116202440a87790b1e054406c8053000e059422a8ebb084e0454004800b009e01343f086790866046c2e18cf108e507d606c826b276a3a6c0f4c011097a020206cc051007203647fd801081b3202c3be808100a200440a8858f1d5d020602880810d5603647dc8e231c2a397c7e4844f1cb1036604086ab002205447c5805101b23f2414080071e6609dc5ee93051d4621fc04388110a0d036604086ab00a2129c32687e12572021c01d8ea281030144008858f0a7614fc2b28e590f26159a03ec5d308aa1d143998541002218fc0a88631147a1ed426e8783001210d2028c01100fa3da40288f830b1a05447ad850b055e012c04684551ec22e2422085611de23df470982b70c62108406c407d802201447c1804b0a7614fc2a08d471a8601f43578f2d02e62da4105813527ce152a03ec5410022054402887330a7e1d0429e86950d86350434d8f6d1c2a125c726856d02ca02042ac8e9080a301f41408f2d0022001c13b8f5b00a2384c025808d088e3df42b08f610e8a1ccc2a080731ed218fc22a863118b901f614080511c2615847b0804b011a3cb4223931f1efa1aac7ad8011000e162c0a882771ed2172c93985d680a301f4042803100a101f603f807d03d101467118f6d01e63d6c003805105023cb400882770452093420687770f021eec3e6823f04ae3a4419b81f51e1d113e22787e08acf26ac7dc8e231cbe3f245e78f168ac3012c221808c8aab1ef43be95128a933a9c70a8e3a8a8f2b9c6aa830d1865142e20384091eb5141e2c78d2083eb168c3a081f506ae197c197801724c511b672f8f0a882b19ac0b841f98ae64efa08dc039082a046a0f8cc83190a141464541e99ec22e2477841158c9a193c08a8ea6822f14fc29e8f251c1e3f4a08ace5f1cfd012e08b804b0942129408a80a11c99012e0258e23022a3db42578e5d014305b4092404b8096140439d87330a7e14f42a0871903e22d540118499014207a47ec84a11f0507a6251855481431ccc39d850100961c640f884450c0e07e40f4853d014233046e4830701da2c4a050c1150e661cec280804b0e32181c0f88541088a11b40fc853b03d2141c6d68cc30142151c28540a183f214ec0f48e210142142e0768b1488db07e40f48bf317720c1c0768a9e809704540258561171d012e29d853d009611b4281850917f911b629e853b00962fec2878bf883e3045408b81f108da159c2a4850b0add11b67da84a308d915be29d853d0a822fb42888dbc8acf11542b384a31f4111b67d38e1508d9159e7d0846d1c2a3e3a2a4c53b0a7a15045f7850317d907c60f88fb91c2a3f24236c4b10be907c62518fc8822f045429d853d1aa635442838bd8822b14ec29e8567022a143c2a441158a0207c40f48117038e02dc23681150a7615bc2bb8d6f0a760f4469c45778a760c0c576456f8ace14040f881e9022e071c05b853d0a062bac23683030a06045429e8d6907a234da2b3c5610a0207c40f48117038e02dc23681150ace34cc1e88d588acf0c0c57345618a76354c29e85051aa1156601b897a889f192c326864f26163c6a21bc2ed19f1045e08a846d0bf206f408780851bf2140421b844f022e38ca2aac4ad1ed915262848d6288db11b429d8c8488db31fc29e8503190504562a4811508da143c281853d1ad111b62a4811508da14146ac446d8a7a354208ac549022a155429d85610a12354a08ac1150a0207a40f881c91c2a3ee208ac5490a0207a40f881c91c2a043ca43853b08da15642b081151aa5158629d853d1ac5045629d85410a123704593846f1bc6392c7b684ad022a3f622acc1f10a02521c2a4846d0a7614fc29e85410ab236f43e58db48ab315240f88501290e11b40f481c90f8211b42aa810f0a7614f428484a309422c7c2378ddd1c9604547c145558a7614fc29e8ddb1bbe11f46e7446d8a82155428185051b6211b458c45558a7a15042a7846d0e55153e589850f1645152628081e903e2072439d87330a921c7a21bc1e903e2071c21b810f0109152639d8733021e021408a94af086d0abe326864f1eda397c78742938526455481282af21b907be45787fb115a211c0f741718bfe18141e14163802a007404b807502e2058a2a3c46d08de3732290c03d253112a60dd85fa891303cc25484888a2b1b74789450d95420e12137c133026a09ba27cc8d313020bb406d44958dc2125441644e58a4a062427244f78a4a) (q (ReplayFast.packedGroup 6 0xfae14c827d010a017c20f83c585760af427480711dca08741a883c5288e47a48f2845523e10f16825904908aa41321a8c8b518990a66213806300d60a64042805f0812448c144806d1b5e0d4441983fd17861db40bf83bd0b3e1abc8934351810a0a64213806b00c60a240368daf0bc20a74a22809700be448c2048c63086a0d4423f86af224e191c3b186828533109c031806b010a0a2414c806d8fee023c2b9806d05350a6615d805f083e1b4c8234085810a017c87782a9201e0aac892841f2246111488e91192236447c091c58f047211540918878810b0a9402f841f0da6461202fc05f00e2021202fc08504fa0a9c15c805f08120fcc87d827f185d021615382b900be0afc80582c121fa109c0428299088a43d4135862b21f61aac260887f102221e43bc90f321ee0324878429988120fcc042883301ea0a9c15c805f057e402c16090fd088a43d487b846321e6115457e82ed19ed03262c7845524d2105a042c427057e0a9c15c805f20160b0487e8409160e4c241fd83fd178607840f181e50e5e1cb4398876d165e111c22283ad077a43dc93b90f921ea43ec14486af0c76018c13490ff0dfa2c34879906908aa068c5f8405f88120fcc00c805f288a34bc2f0801d0126025c14e808504fa03241e2842107d60a62210c7690dbe180c22f804b0c3211d21e2c085019209f402f94450126102403880f507e650b414cd02b078a32ac5e382e908410326042827d00e23b92042c05f0bc20a74a2280971a5e006421380c9086a03d414c87630dbe180c144808501020f0a21ac01d07d70a24588835180321ce406283eb196a044214cc0c91066017ca2382bf08120fcc15c8ec920361abc341901e8193017c2f09447057e0ae42048b0707fa2f0c3b6860b077a167c80d86af203d017e160840915ba51ac64c805f084e09f41a886671dc9017e56e808f1932102421a845b04fa017a036c019005a09a40c583230191017e047829b0fee006401e806d00be115c064829916c9116e22d840907e62b8c236c2ed19c9116e56e808f089f4c24a1e44358cce10d46758b06886b199c15c8add081209f400c80eb01d201b40328e8302be3032213caa510662b621a8c40907e609f41a88ee5084a3272204c40905720a9c16082bf21da4454a23900c86a309f4140842700320fb41a880b301d201840cc4351842600640d48a6d01da0d440308067038a032c219c0ff0059109e13e8c2701ea3b949df85690ae615d4a1680b7195640ac82e8fed0cfe19cc5cc442197520bac5d2441f881209e413f91228813441c15282bd057645f48d894472071101e5738a8902262a6a14cc323053200b20fbc70d165d079e0f381f701d9101630f8629111d06be15d80e5006606bc01985f287f302bc01643a9804612aa1d2c2fd05d233da079c0f3065d0e8e2f3843e87230e94150438399162ec463d8c851a3a300a0c7c18f00590d868a181a1202d0d2e8069111034241aa196c0ed14da04340664321831600b20cbc141021903c64ed83a8809b042c3348382801b166401a864f081203c42599289179e0cb4404880f03fe4ae40cb87df11160034190867902661b343a786fb072222442df804d0f610ce62c785ad29560c042e2433787460042196c4b310a64b9c4b342f38362004211fc03f047d0ade15b82f3219a12b485642f38942128c85942b791324342158c61b24ee119c82e42af87d20d341a581a7012e0042148c69d1d150a06615869506c230ba000c00109c109de000852082c700040b14271800213aa060c0010181095e000832c8277000409d423f800239e20fdc0011879022e000808a83eb000462f41e980021c2a0d3c00107f1066600084b882cb00040d3415f800215e20a8c00108b505360008660822f000432d411580022e5a082c001176503ce000866281b30004a2440bf8002513a051c001083d02360008104810f0004202408580021b8a02bc00100ad020e00092408103000498b407d80022442029c00102bd0146000927a809700043a54011800207ea005c11305e5001e00082310dfe1c24300931707850006000808500020144005804b1be638540cc8e370aca1aac0088087000e05444bf8df880971584000808100a2101c025808d002217d4043858f037e111c029898d01fe020c74d85491d6e39fc32b807d1d2d020e025808d0a7a14ec00085f5037e111c297805100221cec39986d304e2001c05c871a80a700040b685f48017002c008805300a2020401d833880a70144029858f0021014e2b080010102014400885f5010e3a6c2098809101e1de440a888b0106014c00384551d76013c2de8676810701440408001010e104c40487790ac23a6c2eb8e96801700046f9800b0bf237e2005c00100161e1c719400b80a217b41e482b100163802027c5630aba10d4004842680172e24226400181b2014401c804b011a00447fd880d110e00042158b8908821584027827704e2020c259800a810701442c78081014602fc0418ff51e7e2fdc75b40bf9bf238245fb8e36814702fc7738bf71cf5013e000856100960234220842b0102014401c80111ff62034443858f000e013c7fa8e37017e020e318929c809f00440b2800b00a200e40088ffb101e222c3578d2b0c9a013a005c0510016013c58d814d02e62f3c2368f34809f012c04680010882) (ReplayFast.packedGroup 6 0x16402f816f001a0b6402682bf2036404c2d6944b202e18ec6d7858f053a058c32393f50e5a1da415e823910f221fc3bc88110192405404d8b55189211040c89483065e0eac017840f0cd2042c1f242bd857e09fca14900c853b163c00c826b00d608e443c887f0ef22044064901501362d546248441005a064437294830756124424d41638c76090c9708ab10c76013415f805f1b5e0bfc13f8b0f201a11540b99015265211047fb81cd2032068c27340a38b3e12dc19d860a809b017c02690dd167e403c89185af223e18ec0299118809b017c88c805f224605bc6d7800d201e447c2c782d707de18ec0728d1f10161df44188477009a544c88d404d88a609ac13f9107074a058c5aa8c490882064437284fb009a0eaa041c459075501760478083036a0174051405f80be0a7215cc14b00210a7615c82bd23ee47c48f0863b04f60af415c803b065e16b48f2429b82ea2bda02fc00d053a1874323872d00be0a6c5788409025607b41d581e5011e4cfc22383bd803200f4a1e83bd0955102614e800d0c3a191c396805f05361814194c2d7011e2bc42f083ef003200f402c802d03160eac1948103078607ec12d80eb017607d403a43ad80320eb214ec00d053a033c00c840917ae0b9406280f5082219ec41e829a88130a74038805f053600341e2829c87d730bc1828c3a878b023c57882d9019e0fbc00c803d01d60edc0c581fb078e040c77c914b165d0eb65eb82e50c1203d4208867b10790cee3848116853b0a6c02f82b9075a47748ef863b001a111423391db053a45842d7833b10f21de42eb91d8853b023c22291db15e250f40c383ef00b20a748ec828508aa4c2458783031b190eb61d68e3c877b03fc0e44311a87a0fbc45c831105390eb613586d2853b50f445c821504390a6e15c82bb208e1bb482842298b5a0cba10ec019287a09dc2168b8684374e5c4468085818a03d42e085b700db12d441e405f85720a948c786ed2309003614d8085001a36bc3218e8300be01c407584010e62176c10d82a7058243f48a3913d09d201b48a08be70811086e042800d1d06190c6d79125223e0aac87784e900da0e9459f8c5c80bf02140068e830c860a6c6d7803d00be086c135828506fa0ef411482c1229e43ac8a3821d226508a6042800d1b5e448c89290dd0b160aac11485af21de172427487f70bf621e443e911d0ba215ac2bd92dd110e102c34085f10f7219bc893429b801a190c7904293850a4efa091c2cf179100361499447001a021400c807101d60184074806706320a741f492d525b62cbc05b8447015e11149df829b005a014409182a721f643e486c90690c76068c13a8baa8247448c877911d22362cfc091429da88e021477292e3088a0a741d282a721e6115487a43a5a23a115488d432f8b1e228a149c085026e0a4c006416f82de0a9c15f900a852701c41d2821f25aa4b6c2008b2f0e5a1cc49df829914da176c065944507720a4c1d6863b04ea312c62e8c6907760cba1d2c071010a3b94549829d065e0a9c15f900b202e404c274835188aa4052197c085223e403c88d82a908aa43bc274911c853b0e941a8429ba2320a9c8784137a2460afc80d400d826e0034153808500be0a6ca23821b21f643dc135837d050a03d486c93f521e2087631d821c85370fa415f82a72036402c80b94450c76024c0b1826b06fa0a1407a900927ea404410ecda7179104de552800d054e021402f8285026e511c87d90f721b243c42d7944718c618ac552826b0b1e2f242e482ed05d621fc40888350c0e111c20984791616143c87c4137954a017c1428c630c5609ac00682bf054e021480d900b201213a480890150b5e405c2c785c910f21de42eb9012801b021402f9123001a511c877821d223e18ec09b821a843b021402f9123001a511c8778aa518c618ac09bc26b050a437416780f397924462006c00d01e6017c9fa80f506fa3d5a079c085201e0aa487794450126021415490ef09d2447c0728085223e447488d846508aa2bf41758ad280a7163c6ec400d810a403c15490ef0bc20a74a2280970126008c00a8e851d0e3a242f6805f160e2b641b880f30ada167c197912722324404630805320da2294006911a81e7178414e944500462b640bf837d06e203d41f4876701e632fa042c08500be08741f5837d01ea0fa400c803d00e20a14031813709d2023c2fd829b005a318410a848108c6040c0454137857a0a9415c91910632463c8aa84450b5e46241e2833a810b017c1f582bb057204dc826905109d2412c14290250b5e021419d43eb843a017c1f582bd0572086c07592d501d210043988469083e13a4a23806d23d247c48f28be708aa491c62e441f857a0a9415c91910632463c8c384450c7609ec8c4840988aa317210dc03d15b25034a07821b25b10fae1f482bb057a0ae409b9053288a024c0b18299843e03b210ec21d054a0ae402f829904d601c41428c630c56190ca2384450632463c8aa91890b2216bc2e483c590f21de42eb918685330a9415c8aa51dca190c5499447088a0c648c79187231209ec204421d85760ae402f904d20a20ae415d813709d2412c2c8827b0c760f145528285204a16bc2e4808590f21de42eb904880db00f402c806c80bf0214274805f07d6447414c827d083e01c4772821d2236447c204c45506a1))))) (q (q (q (ReplayFast.packedGroup 6 0x21404181690e1a0f3c0a68257021905a6594800d07aa4e7c9e792ed02d2132c15e4169853605a457d42bd95f6125c40c413b801a03d442580bb037a0b3406d83ef0bc20b5c58b80a3011a020c09d42ab801a01ac03880f5109602ec0de8483088a35f42238073050a0b941708b9303e60f2c1e7839b273e0e140bf810d154215b424b42a786fa3cea14ed48109b10a6e00683b106060c1414d425d8436088e57383071aa9085e16680db07de0a840a1821684372e346b9830715e5025e1cf80970c69085e1cf8010829b0b3406d83ef0e1a1804304814d078505a600683b102d20c1c6ce8f971b4905a65858f971609058e2038307183d056e382870d0095046e35d86c1009503be06282e481af117c361404582c205a4008400d801a0114954406d989630945d58c65042e31a2022c0450236086c984800d00823c8402fd2630b42190a022c0450236086c984805f001a006406b804100e201cc0ad806d24c615ac062816301dd011608d821b26120034a648071008a190c583404580be086c00692ef00e601c4062856b0b125324022811b261209ac00c82cd05c2058c55b80c704460b048d79159235208e62d786331579035e00c80d705ca04ac09b4223a3a6457c8e08f1d1791087610c844882df209491b84a7247d046e08d8a4d00be00340b78071043620cc1fd83fd0082078c397876d24c60d5c2d08f5100d9086e143800c82df046c526805f001a011403885fb25de532455b828707f60ff412e81e30e5e1db41ab8f508277206457d411b80be003400c807100820a1c03992630ad61684062811b02b601b4077813b02c70b9425581f301264f0c150411b823604ee55b8f20826f189409b411b9d4a50f2077c0c70cce2d9206bc1ed03ca37fc0e240c98b72334a036c06d05820afc82140c79d863032042c085060a37d2042ca8d060e2df2041c405060e1eda036d039058646c202fc00d05064aa202ec26709020f1c008401f803e120a027c7370e5a1b0a026c08f00ba35d2006c04d001a013c02f8643267e00f494a812b03ca07b42fd861d10962bc422383bd2496191a02fc05f272603ac321861d109600f424183ef15e207ec0c58103249a0eaa02fcab70c861874425803d090650f40c1801f07de006422386070c8e1cbc3968769065251349c281e50392087445d848504b61a0c20a404f809a00f40068019010a3a94041800d010a013c160805f059a01b48758e3d04d644cc8a78e83179101b6006805f009a013c15382c1010a3a94036943d059a00642228af1088e0eb40c381e503e6035c16d8311077a0724135807322960eac630848502fe1cdc57d858906b20a241c286ab019203bc06385b50f9a1f8c40d88790236172c8a2411b8bae08e489f40efa1be439c25090e4819344e489484a1226d01b600c90fd05c2031407a85dd0c4a01b2042c04f0582013401e805f001a0fbc00c80590192033c07580712896021404783c5005a451c89e808d0432450422a8e831a91021600680c9009e0b04153804d00be006487e939717460212036c06d0b81032602c804f0582013401e805f001a0fbc00c80c9011e17ec16b82d9005a04ec02e80ef00e6096c12c82852612046c7418c0d2229046e02685fb2612065402f800d00321784051811b07e63904606411ba21241ac88b84b30235032602782c1054e013401e805f001a006487e8319019243ec039825b04b20a1431d90ed026e212c0b1943c826f1cfc39880c501ea17742e084b50d8503ce01c832e809f04dc321804e8107033c07580611d8e0b94016818b0e72020a027c05f009e437409b9125223e003416691230c6e09d4079404f80be448c026803d0032017c09b9125055643bc0478059005a003416b911f0c6e0fbc2c5816f01be03ac04691212896446c20685ad043244741d285d3147a11dc4178779102a013c3dc4219811e17ac62484cd087d05be026801900be04dc89282ab21de023c02c800d05b20b5c88f8637287a04ec0398259050a441c0b1d309181904ee01e88b900ea085409d413780be01340069123007a0fbc00c8163026e18749fa884b0c8e120c396876902de4e4c0758071065207ec2b483c71df105be30e884b007a01641f78019287a1204302832924f2079410e807304b20a145b2910682c7447c31d82cd167e03cc86e4137803204dc5d18071078a086a09bd11f007a0324142813707fa0fec984873103ca301a09bc03d01920a14883825900e618ec60640c980b2090c03a9485269e0dcc5978266809b017c09b804d001a033c0768213053201c4064861d285e191c99f8b9f0e5a058c807816f193a0efc1e08bac82df017c0269013202e403c006944b019e03b410c821314da0a640b782fd04fe40341c48347075631241a88aee82c70034064861d0c8e1cb40268b9f267e18ac038805f026e033c076821914da0a6406f816f057e447c88c911b0b5a163c0298d1f04fe202c8838831071211dc1a383a507563122064c00d009a01c402f8137019e03b410982990192403c80b863b1a760efc17e8baa8193017c09b82bf2232017c02682bf223616b488f863b001a033c076821904260a642ad858f00a6347c17e827f101636745be8be90efa0ce41118d9481470fbc051404d80be013415f90132036405c00682cd2022163c064900904da031c3e382388193) (ReplayFast.packedGroup 6 0x1e9c61d40a38426071a04bc129005901a6383825c803f52c40f2905d0ae60452000c01f00020034077861d252a025c05193f500d1028e3b180dd0e0a01f204bc64301dd01a600f80ef0c3a00049c280d303e64a5416680db001a028c12f83d51622025c0348483025205cc06240a3818e007c9da800101de4e4c140861d16be028c94a82cd01b64c6c2b4857500360e5c0b98e2d0faa0bfc10640c7800203bc9c280d303ca07b430e801327264a5400f82cd01b60fbc01e827702e6031c12f81ab02e1031e0008445001a03bc30e9393034e2ccc1f7801f270a07b4323872d2766079413b84d10ed217b45af80a305021d4c106800d07620bf417f80c7043503be000801f026e38f49cb888d043e03bc07a8625258e19d206ec61d059a036c1f785fd0ec6180c38280850095025e006838b07aa025c062c737073a0d52051c0dd05fa0bfc582409782e2023e1ea832501e10006000806f0296157c07a801f012e0afa000c01f0296025c006808f05220c1c07a8013059a036c1f7800d019e087c03382e5055e39cc3968767000206641ed400184be0b3406d83ef07360a5c1cf83c70001023e006801f0146052c10a83cb011e4aa404b80c506220c12009c01d00250316006801f0296028c10a83cb25be023e16680db07de023c0d985a904ee015c2b985e5019e0b0c17240a3803e4aa4062814b012e08640518219018a025c0a5801f0609086606293730295031600f808f287a052c006885d019e0fbc01e8343059a036c030802d011a08643b68b5700fa0b9439f80c508b2104435f866a8433007c047943d28960fbc006885d019e0b3406d803d00c200b404682190296025c15e838707b6100c298852f08910a463b686b305224b1c16c839b042a1c041ed43118eda4abc71e40a38eda4abc051430781ea0afa182c0f5113a3d441c383d885b31db496383750c920412157c3f7055d0b0e059805c857f227471e42bd8ece0d02140c2bd05fa0bfc585420f83e63b3a0a5c137012e190a09bc01f0501025e006820f0e261c1438680970bc2007c16680db07de181c30482bf079a18d400e802301a60b0c39f80f5026e104475483f70656004433584c70abe052a161c2cd01b60fbc02582e5010a16e413342bf803e083c30382818fe60faa107c2810fb6083a140c281003e38f207bc51301ed0a0610780cf17ae0b649fa80cf17ae003404b83ef041e087c008801f059a036c597931b016a03b2107c00d07ba1dbc15f82fd05fe2b8a106c00d07620a041068303041e2ab45598efb15510836555820d18b10b0630e82cd01b60fbc3b4845f00950afe00f800d07ba1dbc6178303154d02060408266857b316c1818ab4841b083462742aba21e442c22a910c810737f4878401f810618749fa80830c86020c00f800d0c0e0f5214dc4af056d096e15b84b323c5007e04186430106187400f929504b64e1406982cd01b601ac24193cf02e1007e041942f0535004e009801e854f1a7c35183c28537020c3ed80830536017e020805e8537020c321829b0512096c041861d00d600341ea829709060e841cd8b5f00e60b3406d817126d62e7c3978683092619aa14dc083001a0f541cd8073050a04ac0f9936b04731cbc3b486fd0709083610684e30e4e338a10dcaf516162c045848b0315fe1a4c0f787ec82c7131c00840c78a9e140c2828b188107020c063804105062fac17040efa72e1cc473940c781060a6c077800d0796031c6248163089903be14d899f02c6020c166800d05560af402080ef24c60a9c0f280cf0b12168c1e6946d07a609ac0398f511e72086c11c82c322be47048e985af006a1064405877d1e3a172211cd0232076410411c9042857b0a0c04142ab9c32020a153c2cd01b6498c2b580c507520a8214dcf3b0106033c07740c7818e4bba077c041050603bc931425d8e1e012a0e1d44b1709069e0e18b3282d305a425784b1238505a68de84b323a1058ea138082810b1a9435083c281073d34038808300e602140b18cd10145058e0b18083010a0f640398f4d133e01c47a8408582c601cc0358f4d133e01c4041800d010a51b466884a9024a05a2042c0f516664b747a881a70d0602120d3c0f5034d058e04180711e9a0df4142825d02c6020c0388f4d06fa0dec14280a304bb03d417081a7801a00f45998b17038617ac2244163a5ba1a0c12e83b28147058c09280a282d3058c3ec841c8277228426c40c78ad616a2051c8411fee0b0c83d408384d601c4039808301461aac09d828904b2095c0638cd102c604940b482bb1ffa3ffc5ee900282d341cc83c90711fee0a6c83740bb8b5a014a051c08300e601c416680db01ea02ec144825b04b23cec7a88e2d0bc20b5c05181a702d1095e15382bb2076410481f903d0076095a153d109201a444c887910b053700d412bc63b0451069e12e92dd02c6049483582bb1ff105a682282bb222d053687d82a9203502ee07a807300e209ac16683ef001a0a1417282e11726034c7a6899f0796069c1e68b2f02fe15b42cf86a9097604940b1825d21721ba4843408380e201ac16680db010604ec09b884b0176334479d413b80e20a9a041c06b00e211140068d7d088e01cc07a884b090602ec42e81bd05560a24126825b04b204ec04192dd0d063d44042c25d222e0a948c1408381ea49e40f983ef001a)) (q (ReplayFast.packedGroup 6 0x5c400684f884572c8427c421b80d6018c03884f9005904f60ff813c83a30c2c23d41c7800209020d3c00d01de4fd40d38d4b1549069e32181d10882003402c8075005e03bc323876927ea2d7c99486071ace4ed40d98b5500022a940d382cd270a086c0f681e50712071c444822b04f6471c8df917f16f24102115c00122264424887900d0696090210dc00d09f24e1412f81ed02e20be410cc48f09b10746006844b01de191c3b493f516be190c3038aa5270a07b40f28001034e140499481cb0762071405941cb8002069c0a6905b00020c2456341bb800231fa0d9c01525a1069e0d38a86835b2dbc1b48c38813b00b4066809c8357129414d9214820f041c00841939742471a0bad1e304b64cec15b41499f821a52069d42705110316153804a801b01c400680b58002300a059c1b3190900360378145285a051400640ad815a02cc016400d83262d7c9fa81ab04d608340ba83ed00c2019c00680d301d603a405a80af002200b4083838b0189034e0ba857500020834069826b0375034e53680610426052426f8525264e2a3a006c06700c2064c2b993f50356224c6b3820d02ea09ac069825f0019064e5af93f5032609ac9df817500ce00040d5806107da033c0cc820d037506ae135822a832709ac10693f50716086a069c3ed107607cc069400d872a0fb41ee83d5033241740064175841a03d40ba826b00022d7c9fa8647195a2d3c646838919621d8c105821b19660a2c10c886303262ed20a2c001028905d611c81750ec603d4644417582ea00040ea822d047219141f8826b0002072c178902b175e2d240d68c6e82eb00040ea822d035608e4116800103a205d211cc76907e209ac5cf82630702086a116c26b04324cfc3e9421b84d6190c9da8954843301843b78260841b1da400081450c8d07561b4835d169905d60008b5919ae32540ba824d049e4cfc63841cb8396331a0e8cfad19b1072e6588b5d177e0c5c66f41bb87061a520d9cc7b0357322c32a8bb0834f069c658836916b9069e1b5836f169d05666048b3706be30120a6ccad19622d3c6598f971951052e13083230059052600c81cb039a00fc2404137a7e61362096c441092a2d5200dc7691126006c2cf86c282532d0c62a835f1889048e02b82b8822b00e47fb40f381e61a52088c6a30b7503ce1b7836b16cd03be30e826481db2dec68f40d383320f72063c3ed02920cdc94640c591260d5205bd20f275e42aa04bc03d25a2217404b408f8a3a2e12045c2151639020e3ac874f1bc500162428005011901b68dc86af241d00a629784c70a61003609480cc8003000432180b680030004036860701dd000603680011eae02dc03684f901161da430281d50c8e359ca1385ed000200341d8807300c600a426184d3051219b432f81110d66023c311811509d2511c105844b0a0213fc579830305da340a014c00100da02dc27c808b0ed218140ea85750c8e01cc1be800d07ba034c035806307aa0314149826b1ace509c31586bf018e04dc04180f100522e642538669024e12cc84281232115031e2ff8605288a3ddc06340d381a60c0c1758ad481a710dc57140c780461afc26784f7093210ba062c605288e02c4014802c812f00f46be8276811702dc07a806d00024fd45528073012e052c000806d016e4fd455294270512018c035826b0c8e1cd46b3800d04ae13e41ee848107aa511c22281bb01e20d3c231808a812f01b400080b701ea4fd45528073070a003405b93f507aa0f74000806d154a0a14039862300c601ac5af81150c8e1cbc6b384f90c0a17fc04b80c5011e16ec1e140c58bfe0d6c10580730e9a51147bb8023047204b40ac879f10c64dd4280816b0ff1025ea2380b1012d02fe2d680f2816f0004795806d80da190c05f406d80da181c05f406d80da1aac03893b501be000400680bf0c561da43238265018a0fc410f8b57016e06a411681370356130443f888110221f7418a86bf01060dfc3f38d1f20120b3c80540b780da02fc3b48647173601c4033806100020034a2380b7015e0f6c014802d01b60ba44ad40c5800201c405f806d0ed2191c13286190e7e134c35593b50bda01bc00683b1045640ac7eb8fd102e2082c3258fed0a1e383427f88630cda1e7c36184cf06b6056473a8157026a1f845e98c50817f01c400080c506020742036c071001a03d4036870d017e4fd407a800d00da01c438680bf0e0a0fa4025806f043e0af406380858c12180404240c781b60bbc1748972817f00043238ee480db01c49da806f000203b405f83e9043e208c7398403165e1cbc39693bf12aa031c03681a905320d5c0659445026e0ee4716863b188e319a036c1a70bda01c40338061000203a4a2380af016e00b4036818b0022040c1d7406d801a0ec403682ef01a502fe03893b500ce01bc000800d1dca08ac6b3814d03520f741ea8213017e032c066944502520e5a0a6cde1001903b607a814d27ea00340a6821f00e24ed4033806100de000459793bf034e0e1c06e80ed019651140d580c481bb087c1f480e9016a02bc05b80dd002106ae09b826d04f609d415490d8834f15fc2b8860a829b01c49e3414b8fae0c0c236408381060a9415d902e826f053415282bb206504567c983031f0d03be0008f2a81bb0c841ed40d3983630a45d282511845031e54a8b44818b) (q (ReplayFast.packedGroup 6 0x134c2659481089a14a429393b5017a3e9461f8b3b0d2a30d45d3874f1fce069a05ec527165e4efa042c0b3013a01fc14c80bd00260004226844b276a02147d280c901ce14041ad86d1187230fc61d8c3116761d741058fcf0c1e09bc41c40c9a1c607648b440858896113404e807f26e6004c1f48231277e526c0428b2e816709dc009809d00fe1b4406f80c906b6100c05982928193004c04e807f0da20004064840314c601fc04e80c91ce61cbc5ab84030532032c9b9806700c206a44aa814b2936219426c40e78e2e4b6a064c09d00fe0a6405e80130da24dcc06482931676306426594810a3a14a41f38c33186a30dc5d381350279032604e807f043e019c03081a914da004c1f480e709a6132ca40855125c20e1c524865104da08c40648ac5068e0334025838f0219039e9b986d10002321c05bc2f50fde33b203fc1d100fe09dc13f407f83a201fc13b818680ff07440918013013a01fc26594810efe4b8432882772902151c00080b70a3a126205bc13b016d01fe13b801304ce01fa061d20f03b24522042c08503d101fe0e88013089a112c2f68501054a2a9c61c8c3b18622cec4ac895d040e1d740ef80c30c1e039c6b693e910722fd4018812f026a04c42d6842900fe1dea152c013013a112c22685ed03a20fa47d28059019207a414d830d15ca2a245798aed03be3f3c2e181350d2a133c574429b8002321a0e8c277089a004c0e8426d8536039413641d1824600041c9844b08ce1dfc14582a509a6132c28e8529296a074424c82ab02762b0c85842ab8c7609ec60f89608553100c153c01305150a965538c3b08de30c2145cf5317762b942358aec83a32b9c6a0846f1aa90276226809d276a074413fc0b504f309fc13c914483a34ed404e80f309a6004c000824301be1b4453180b3800209fc13c913b203644fc89884550aad027622693b5016602740c3c00102c746e48e3910f021f09ec0ec409d8026027426982430da202cc9da80010026043c0ab8d770689055e0e888a8813b004c04e822b0485027605993b50026090c368809d021f00040c38c30813b004c059824303ce112c9da8955013a4c6c2dc81e9165d0276059844b09b2019c03081e7002605e4353831b251a21940f482d502161dd495d8163013902ce009817907160e0426983ed0166043c01f877f117a04940d4806101fe066414580cf11520d4c225850102ae2a4414bcb7105ea2d820abc1570416260a0e8c1d11a760bc467740b38716134c26793b500260a5c121806701663e9415241e9828a07a2152cc3518722cec1da8c2e8167004c0598242852f0e2c26984cf0026090c0338296853700045e98bd104da0dfc69e429780264ed41c586bf0da206a435d838103c602cc1ac849b03020a4e61c8c3108d630ea059c44b03520e2c1c083ed002605e4000834705220e3c381832d042602ca148c14502350a2e10986bb07020d6456281e902b607720f1cd411aa611ac6aa40f381e62cec617836d0d29052e118949b02960d52040c05915c204140404129981a078c23581288503056c96d4277a76a1132138c2351541099ea25839284c72744305426195922eec55c4033807600ca12ec5e90721096e76f87c9095e48ea0cfd1ed20be067c8604257800217dc12b912b04f6482a12bc3c9220645141d3907282ef05dc09b425183ce114422685db009613cc21f41d58002051409c8243198a32bc5ad8cd50bb64e5c228844d0ec235845c285251779072e92381cb0da905660ea8158849f32bc5ad8369182508ae2ad80cf027108660a28483072507560ea8c8d06c62d3a0ffca9713a5045601a8114806700cc01b8ffc805316b401441f3828a04e4121944b089a07cc9cb41fd886210fa066c0cd053107ce6248431170904de6578cdb16b604dc66541e39682310c1af8c4c839b2f4c136837f0e29072e2358aee82f308ac0bc41af8ada182a0d3c1ff046d064627a84f10895061e15594ad0e5246dc0d7903a82c71cfc57081a906ad053690e84b1242d04eea568928826f1d6c1274133a93a0164a4d80cf05c5048e00b9320805309eca664013801a06cc27c86430c0a181c2ff93b51ace224c01481330882048ca2294d50c3a0b041b2812b00264fd40f681e503e601d441d8017071222cc138895500022222099c0291126359c32193b50bfe181400681b302465114158861d05820d9409593f503e620ec1c489550002305459b8aa31822302c6078c04824700a494a80ef801a05149fa8aa48053190c00681b3034e511416b92e30c8600a4220800d00b201d400b8d67293a224c077804b0ed21d340d981a7288a0b5c31a93f516be4ca4303860516aa0644a4181370aea097c099822502c6048a099c389116600040c881b309f2073413883b103fa1a040e5814d07ea321440088290f3e3b140ab813302d2324209bcb55043205c2014c00d00b201d400b8d67293a224c077804b0ed206cc32181a7288a0b5c31a93f516be4ca4303844b0276099c2ba8137044a00a40c8852e8053048c0148010826f14040068187026e1f3c0e584c90762078c0e2413b8ed2097c0b8832502750136a58804c801707fc00540078c12001a127c36d1fd507be28481ee82a308440a8401f85ae007a126c75b093d071e01a81c6848300045ea423984560f8a116c0010625020e3ab808282e3) (ReplayFast.packedGroup 6 0x27c0408023000a037418d93b709b10266003803d0366048c04b943d281e086200cc051047e06f400c80ac811f01840038081807a0fe203fc143099101ee081810680f300f4a1e821928f603ba03bc007007a01d402c8055048604ac552406782ea0adc25881aa8027004c1f786bd028a045c57c80c1263617a42b480bd0541013e0a2811b04ba49e2017cc851ed62d2a013c0c710c900862c88794802704cc446400f8b3e098a003d2a90002001c007818704f2300a007c00f0002001c0098021182600bc6004021801e019c010937300fe0a640658451013600040038fa529364efc19a8bc5068e15a42b98575004e10fc09286850a46095c2fb8b8d19150086954800f000e004c1338021241644ac60080aa804300bc0108fa4805f00040ec9145202e3a0c05d91348043048c45e85970366016403a802f082e20344438021228a451c741907304821744027400f801e019c03f937301be4ed40038077241644ac82b859104f61d54274919480ef4dcc06f93b5000200848a290170b1e00d420b88130f22536427490f6801f019c003807f00260e4c09181b3276a00041f8842b059a512c5aa88bd0882136ca40800f241647ec8958f6320ae4824855859104f61efc42885ad0066068411e86390c5e1eec3e180e301c21de43c780a9001201ec214887b09da2fd409a8b42801f0004a568001228a3a7480b913520e6450c2c780350b5a0d8425784171012204c40787790f22216c05380a90a32146c0708009001e01ec3a984291aca0262033d2a900ee001c13c80f30d56019c8959145202e44d42c794ab006a390a033c00103b2482c8fd90570b22019a03bc001000e01fc2158013030e0e2c1c086ab07da1b0435f824301be023c89591451d3a405c18f913506fe00d42d684171012204c40587790f221df405280a729b252ac2e2800900ee01ec03c819521ee3e9431c862f10f610a404e8203010213b49d886c5097e4df2047c0070042482c8fd90570b2209ec033c5ad14ed008600094ac800f001c00980210136099a010d2a900260084003840300ce4dcc5ab80cd2936255414940858e262f0a034c71312ed019e01082a9000d013e0138c1e800f008403f801301ce037c0f38a6d03520004003845304421e5ca2585db0426099421d804f276a091422885a3024a130c079925508ee20c4442852f183e1b9c0b3909e809f255464b4007a552039c02780070002171c009824e800f03cc0d4802100fe004c220886900ce01fc22080f30352079c0108007024a22f407f81dd01b20b1c067949a800f004c079807f088221a40f18001049e18ec0348007010a0a4a034cedf04b60532027c01301ce29b4010807f0146134c027925503a9013e220804f0002037c04780330e5202dc03440a381ce008400980a324aa08ac0ea40a381ce0184010801302f229b406f807f0146150c2ad80cb019e07fc22093b7271e1a0c396816905f21214047909d1ff2425c394863b01d9028e03f802101ce06a453680130882028c26c88bd004604043d482f88147000406f80a3011e00cc39480690c7609ec6338c650d6e2542034d1bf2082473484e8069082d02de31d80ab84f630ea047d113201a44241a581c6809f22f40928023020204b40ee82f90f1a013a042c345035a0da45b4846b16e1019e03380f2800f52749df8575000e0c72034c1a10e91019e4aa80ab0251008601083e906b601fc00980670eda0dd4269806914da06a49b9821f0532526c3cb80cb0d761afc2678085011e0a6406583e9035229b410f8797087e4dcc06f80d1024a02dc0a28250816f032405b40d1800206540e68a62816f139405b40c987d2051414040b7852602dc60f80c8811f4ed4122825504a101a6009826700ce004c269828a80cf00841f4807f070e023c53681a900ce087c14c8797019601a4066948125c21dcc5248399074610fc3f2804b0af615fc1a494e70659033603f806707d206a4536821f0f2e01a426c40c9816e0a5c6af8d6b17b603dc6b9408f8026099c0d9838700420fa403f8013054e52049708773011e1944954851d08820e8c21f87e50b4a15ec0258393069a08e2059c1a1038d026e068829880d30a64065937303521a9c2648069019a08c413840698922042c21f81f915410086010801300d2512c64b40698716134c009829280430e2c35f801302f20e041f6838b09a6039c53681a900c2019c010904f042606643cb80cf02ad00860738021028a176a010c38b09a6133c073806700c2004c0bc838107da01fc0108023019610f404d819909324aa41c583810d3a01a41a380c905be07fa034c3ed01661144297814500d207ca059c441016607fc0a2939681670aac5664021835229b403f838b07020fb404286c1002605e41ad802d01661394082834709360c8c08693b5048a114428a802107ae420413a816f0c6e169c60f90a4821b0d1c06481ff019e4faa082c3ed021a064414840e78026090a064c3470936060205ec6df0d0d02ce1d187e502090276110876b010a0a3c21f4021887e148c60b83d7248e00840e540858bc6179c08d407f8166004c04e807f0da24dcc042840316ae09f469683b1017a113422585ed276a14040c38c3f187230ec6188b3b0d2a082c0ef86af09fd02f605e836704e6064a05ec279030d0216059809d00fe4dcc009835b010a)))) (q (q (ReplayFast.packedGroup 6 0x1841794023a1aa00048598023021e41f2011d2a9028a000414190870046423c17082cf0086017c6394043a1aa18ec8634023a1aa0a0c84385af050e4284135800100e6017ca1390d70b1618cc6e58b5b10f2220443e87e30fba221c94f90bd09d20b34129835f04590076a64802307a606fca04856b0fee01149f18061003a010ca54821c8047008c97881bd00ae0a1c984405d8002052202bc0230162532497880610c86010c0b68023036206d402b8283050e06f40df940b09f2021c005943700ba2d94261809680bb190c390805d00023c7466e406180c201c41f783e918c501863a3806080bb01748d991ad0dde46c2023c0470b462e2c26b943e810327343738b2507760f04694401188c60044232407d8b22155479b40778d221b2c23e9473108a211c427887303b64e02026c0330229011616b804c803b058408f811d042208cc03b801d01260544022407785420a7c14681f480b7016c1344075902e4a32022c16104660144022818f02c900f603a84c8805731f4642846b190d005e01e80730056005c26784cb0002006404e8371005d00ae01e8145050a005c08893f5162201cc1c2831b154219a40b84017805600f403b80168057083400bc03d050a01cc26c807d0056167c59c87130e121c44a1f92e10d0a3c0c32c8016805701f401e807309b2001c01587650e2e52042a981e500ce3c0a015c07d007a01cc00384d9050a051401583dd1e060f54631937700ce0b84397820e805700041ad94810a5200aa03ec03d00e6136403cc0f516bd01de1be801880cf05145398c628097051463183ef009501260008c52807b05cc002402b8d2a31fc6458ab919022d2c5d88b8d0e9e080411b4025828a4fd200fc45f02a9005e0128078802707b400f40118bca0262005c2350865001e723800725c20062003c00b024a001c96e8018800f002c008904f000d0046003800b09f2004c02180b1002e1364a5481430021005e27c8385078e1364a5486a70991004e0038013001609ac00c83710d12005426c803d0056005a01ec21507d2493c03e4017802637fc2208525264e012404080168057318431a401189921cbc9a84007801604940058dff04d6001c021844509b2049ca5480ff251a4c245b280490079001e0088013001637fc22585df09b20054015808d000d00ae62484e9011e512c34481fc800f02040b180070292074c0f840118026002c6ff826b088206fc0dc852509b2005499380110d1200ac024c049051500ae00b80810c6a492c1ff8b650079005e6458c7f171a030a008c4d9251a04942928010801713e400c80170056002c30480770ece1c741f084d9050a0442005c02b0032005c1b8801309b21a54041806700021a546458b4b176231fc63b8b8d0015019e0f58215014a4d42015c4470a02006400b837106b600ac033808d80020272033c001011a2d2a015c215038a04240c2821a802f006405184d9014e2f0c1fe83fb00261cb439881e103ca00ac222801709fa1274033822318fd00ae234828b005600045d840a7999a07ac10a8545002602960e4872f0306062424e84c8805700ac0cf40a380321104051828b1daa267c000802e814711940f284630e620ffa04ecc87157211c4642409b828a025e1708c62811b3cf404b4081810202340be409985b6417204bcb4b190a307463b408f84b2089a046c2c5055a40c2040d01721ee0acc88f40758e5e01d203dc06d241500ae03d802a80ff16b45b9407d80a205aa038c07100df01bc002407b83460694800407986ee0de428684d880b7016c23440778e62035200ac015131d01d639b873f0e860312030c7350c8d005e00b8e268037006c321405d828e475c37991ce80ab2afc565836d1509013e44b86b0807b46e4369910e804f46a40ec9106804735d401192428033000422e40138af606ba003d209295a450a002c027000a013c5ab806107d2004c26986bf000e4bc400c80e901d6003401e81450bb602bc02a802d011a02d47d2818103c501560008080809f009c009800d0272051457c401981d203ac00c4013800a001c01e805900ea03ac009876d258e100403e83430265004e003803d00b201d407480eb001a52740028001027205141db884b24f20144046807b009e057c98d81590ad215cc2dc82a10026062c02a88191e3a3312027c007007a016403a80eb01d2527403d808d00a2003409c81451096013c0cb838080ab05fc0ad914a804f01dc003803d00ea015402c8123036601e2002c007004e001402e80e9070e39cc3988469000209f4978840301d6003401e818d12aa526c099931b109615cc10b84d880bb009c0068179000203cc00380e901d600141c3803d18ae04e40a2949d02664c6c1db884b0ad215cc2dc808d00f60a8403f818b00ba452c0bf8f1d190d017662b931b00020ec41a1813700fa07dc78e402780ee00141c383e90366001c04b844e8023205c26c4005800e00f4002809900c2023c003809901d203ac030800d028a00041f6803d01e604e462b8179272e0edc425825f00ba009c0a0801103f6062c78e817681330fb404c8076811f39cc696827d0e5e32dc06e400587da0e2c0008099001a0014040c0db129e0bd44d04005800e0fb41c5809901d203ac03092f1013e0204970808f00460014547408187da001c1c5809901d203ac030803d25e2) (ReplayFast.packedGroup 6 0x840a293f500920004006801d0016076489c901301660052005c00120aa002c8da401d80020034315801d03b201f482c800b237d0076000800d0c56005411491090016404200ac0012226002c80d4013803600040ec9135228a02fc839400f800a01e464d800d00021eca005c0e500a9001626b802100ba01c400280630026034c26b8005041a0004643802100ba018c0358071001e3b6c00e801500160494226845119a202e4013400f8002003a010c4d7000a08341358001007a321c01081d91d05008626b8005041a00dc1358071000200f43558007004200e401d913500fe451201dc4d7000a09ac00081d9007900868619073216a00ec010403789ae00da01ec4d7041a006c01bc4d3000a01c4000814504c211a4a2581e528da318a007c00f194500c606181d9228a443c89a86af00fd006e012803f0506006c018920d005301c4003401ba25600c48558037003e006c01e86ab0052482a01ec001241a020c0a491b88037006c018920d0106482c0128b1d07f651b4962870d007a2ce4036401b807a0514018920d0106482c00f801b27ea1aac0368085167100f6905912b215600dc014c02923f5006e0f2801b0062483404191b9004a05140008071044a2d7c269803c803700c490680832372010400f801a808300d40228031241a020c012808b19a22ce403d8694807f0094018920d0106034a018c5ed2416190c018403d80ce092a011c0011caa008a019c4d100b900c6319829a805b044c123815301ca1e7436d8f7e802f00b42ef8025088210ec30585a1165e005c0a2846903ca512c144805b00ea318c03992c7053900b60a28462804f015c04d401f80e6009200cc07100c9004e14380408023013401840038a12000a003c0a102da00fca548017002a22f400380fb0086066c00f93090031001e012826b02da00fc00b80d300b2009c27c802d01f652a400f8007001f334400c4007808a13e402c800f007e00b407e80fb001605b4a548017000e070400884d906361324009872f0e6e4c745154011808a100c9bb83d50e5a03c400882f8803f13e42ff86051ace01bc01e801f0095009e27c802d00a2002ca128125008a06dc0dc82150896015c0008cf50102009c00d8018803f003427c8061003d00c60199011006241ba037c61d0c3631b2011cca3004501a609f8b4a80cb00047498b5a804316b4010405d80e22dfa029c1d7029e0f7a024c1492132425c024909f004a09ac08c906b0506427484b863120fe16bc02e8ff9011a014a02ed07f0b5e425c318808d012e2f2443e82cd059e221c84480870481012684b802504d60004a1381d920d5008e0928022804b0174012804880bb01bc723404980de012200dc35b0036022c02e401b86b6003427c8769003615ec2b6808f01ad006e00684f906b6006a025cb5f09b1011e09a8d7e808b011c022859f0dfe1c2403884f925ba181c30081cf0095000e0018076808b05142128044808f14b402280930c0e011696e803580e20062004c0011909000e151833f000601c419e858f08461de440487e717960272001c33f00d20b9c2ca80090132000c17b8035008a4b4c21c880905ba20dc023833100ca0222023c33d00d20b9c17b833f006a4b4c40987c50132000c0228047014d022645b82d280d3002404a833c80130264001833f008a14d429b93ad05ce0024044823b0e2637fc034831f05a606744048837090e192c18e408980120ccc19f809900060bdc02285350a66069428c885b101e06740444009a75a0b9c199833f008a1284169865d0f1a0ccc04c8003008a0a8c17b823b034a502c18f833f05ee14e429b859d058a1f9c124880900122f8204cc09f05ce0cf415182f7067e00d404c409f867a0cfc17b85350a66163c04a8333095e06842308b6c812b0cfc2c782f7088210e416e4089a8160c7a032c65701f21232022c045056a0bdc0328089012a0b4c19f84b3124a000a04ac4a7067d022619f8065056a02241738593008a0bdc04a831f0076027c20c4095808a0bdc03282b501120b9c04a80032512027e404881517be110c16e4095808a0bdc038801c80cb0ad404482e7008a0bdc199809f067e145c04a82d310ae216c40a880f17be067494482dd063e000c048822f003a0404032806e813f0ad4256833e808b0ad404482e7008a0ccc37780a5067d011604482e7008a0c7c16494ad067d011615a808905ce011419f80a905a6027c29a85370a6612cc05184ef0241011615a808905ce02a416985930a72000c055823b05961bc416882dd15320cc40228057064d02ae080891681530cfc01a841a813302649694089856a022419f859905ee10e416e8441066602a419e40a385ee0b7419f85990966028a054c5350a660e342568813101e1f1442d85190342000c6ff80a790a20c7a052c5350a660e342568ad68147057440f8b6c81334a9c2114089856a02642228447064e0b7419f8333011212b440a8809251206740018dff063d027618f801d0005026600094470a7214d4222846719722bc4223939e812f162c046928a81271904956408f828a023a030c0610181023e030811680a30184028408d84d6001495489648023512c2748010810f17443fb408380e2005a02fc71717850106020817a80af312427484310385011637885930baa3464441926f0fbe193c14a4043836a)) (q (ReplayFast.packedGroup 4 0x81401680030a22153443086db00522d2a003c00519d61a52002c005000231dc0128019133e00aa002c3350d5600b40018001003e00ba001c003000a1a52001c0230062004c0058017002a1d5c35584d5003a1a0c0088b8d0006003428e80072902006c0138209049a53bc31b84a5247900c6265800a8047008c005c0010015008e18780170d56006c95a84d50d06008600b84d30045005e293800708a21124048852b0041002e0058016805b002c14d402b801600da001c74f0d22011c00181ef16ee210c316804e8037000463d4019801600d200bcc85002e003a001c74f0005005e2388c86800f001c0418017080600d200bc0070002321c0dd801f007e005c0228bb1190a11c4288802b0032328c00d402b800e00046438045176214442388113003600f2014c51100a600b200dc0450106017c09290c0802f001c0008c87007e0bec00f81bb004a09ac0418029000a136459c84bb002e00ac00d803b0dd200e40198a9d006100fe000800e807b001c01a403ba44212cc85a4039a2ee12cc841401780e2005a01bc0711da9009e03887d6804301c4a1e401d80e22b9a00ac07115e5004e0388ae8802301c4544400f80e22ae2006c07115d5002e3218007a84e00343158083004a001c13580730026003c2208445002218ac13580130002) (q (ReplayFast.packedGroup 2 0x3c0018bb1005a002400283b1061e006c1e88cd10796322c72a92d718f10016000800518d6000c5d88009000e006c66892dd133e1a546458a4d00d231da003c02d00020c3c0074005859a00aa001c0190006001434a855f00020024016875d1ac22d2a001c019000a1a542af835b000e0ec4000800f0012) (ReplayFast.packedGroup 0 0x1000e006ca40801709a61a0c294801f004100060dd80250002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33252 : (runProg 6 (evenMask 217) (s33252,get4 s33252 0) p33252).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h68 h86 h88 h90 h100 h102 h104 h106 h108 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u100 (R u68 Z1853 68) 100) 108)
  have u98 := (R u108 (R u100 (R u68 Z1859 68) 100) 108)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33252 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,(R Z6894 u104 104),(R u1 Z3 1)⟩,⟨(R u15 Z760 15),Z4458,(R Z7744 u98 98),(R u15 Z760 15)⟩,⟨(R Z1656 u88 88),(R Z5193 u86 86),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u102 Z2787 102),Z6044,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u1 Z206 1),Z3800,(R Z7058 u98 98),(R u1 Z206 1)⟩,⟨Z998,Z4732,Z998,Z998⟩,⟨Z2089,(R (R (R Z5334 u26 26) u86 86) u90 90),Z2089,Z2089⟩,⟨(R Z3013 u90 90),Z6186,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z441 65),Z4056,Z7216,(R u65 Z441 65)⟩,⟨(R u24 Z1195 24),Z4853,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2348,Z5462,Z2348,Z2348⟩,⟨Z3210,(R Z6340 u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4258 u26 26) u86 86) u90 90),Z7432,(R u15 Z634 15)⟩,⟨(R Z1441 u90 90),(R Z5029 u106 106),(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u113 Z2537 113),Z5655,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3325,(R Z6567 u98 98),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3663,Z6917,(R u65 Z27 65)⟩,⟨(R u79 Z793 79),Z4534,(R (R Z7781 u99 99) u104 104),(R u79 Z793 79)⟩,⟨Z1785,(R Z5215 u106 106),Z1785,Z1785⟩,⟨(R u127 Z2847 127),(R Z6076 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z261,Z3864,Z7117,Z261⟩,⟨(R Z1074 u86 86),Z4765,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2141,(R Z5359 u86 86),Z2141,Z2141⟩,⟨(R u127 Z3057 127),(R Z6207 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z506 u90 90),Z4116,Z7242,(R Z506 u90 90)⟩,⟨(R Z1260 u26 26),Z4895,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2378,(R (R Z5516 u26 26) u90 90),Z2378,Z2378⟩,⟨Z3228,(R Z6440 u116 116),Z3228,Z3228⟩⟩,⟨⟨Z689,(R Z4302 u86 86),Z7584,Z689⟩,⟨Z1482,Z5054,Z1482,Z1482⟩,⟨(R u113 Z2574 113),Z5749,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3437,(R Z6600 u99 99),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3715,(R Z6979 u116 116),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z889 u26 26),Z4640,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1958 102),Z5236,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6112,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3946 u106 106),(R Z7154 u104 104),(R u15 Z308 15)⟩,⟨(R u24 Z1091 24),(R Z4791 u86 86),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R Z2210 u44 44),(R (R Z5398 u86 86) u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u108 Z3116 108),Z6242,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z550 79),Z4170,Z7270,(R u79 Z550 79)⟩,⟨Z1363,Z4929,Z1363,Z1363⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z5559 u26 26) u90 90) u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3258 127),(R Z6494 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z716,(R (R Z4370 u26 26) u90 90),(R Z7650 u98 98),Z716⟩,⟨Z1515,(R Z5087 u86 86),Z1515,Z1515⟩,⟨Z2658,Z5834,Z2658,Z2658⟩,⟨Z3493,(R (R Z6644 u104 104) u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z174 68) 100),Z3759,(R Z7020 u104 104),(R u100 (R u68 Z174 68) 100)⟩,⟨Z964,Z4684,Z964,Z964⟩,⟨Z2019,Z5300,Z2019,Z2019⟩,⟨(R u113 Z2952 113),Z6156,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u24 Z356 24),Z4006,Z7180,(R u24 Z356 24)⟩,⟨(R Z1177 u88 88),(R (R Z4814 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2302,(R (R Z5418 u26 26) u90 90),Z2302,Z2302⟩,⟨(R u127 Z3162 127),Z6290,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4202,(R Z7343 u98 98),(R u108 Z595 108)⟩,⟨Z1401,(R (R Z4952 u26 26) u90 90),Z1401,Z1401⟩,⟨(R u49 Z2517 49),(R (R Z5575 u26 26) u90 90),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3274 63),(R Z6540 u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4408 u26 26) u90 90),(R Z7695 u98 98),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5134,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2733 113),Z5867,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3555,Z6695,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3632,Z6901,(R u1 Z8 1)⟩,⟨(R u15 Z764 15),Z4482,(R (R Z7750 u98 98) u104 104),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5197 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u102 Z2796 102),Z6056,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3816,Z7070,(R u1 Z213 1)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R Z4737 u26 26) u90 90),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2107,(R (R (R Z5338 u26 26) u86 86) u90 90),Z2107,Z2107⟩,⟨(R (R Z3017 u90 90) u106 106),Z6191,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4066 u26 26) u90 90),(R Z7228 u98 98),(R u65 Z450 65)⟩,⟨(R u24 Z1199 24),Z4857,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2354,(R Z5491 u106 106),Z2354,Z2354⟩,⟨Z3214,Z6402,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z648 79),(R Z4264 u86 86),Z7436,(R u79 Z648 79)⟩,⟨Z1445,Z5035,Z1445,Z1445⟩,⟨Z2541,Z5706,Z2541,Z2541⟩,⟨Z3372,(R (R Z6575 u99 99) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,Z6930,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4550,Z7807,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1789 u36 36),Z5221,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2855,Z6087,Z2855,Z2855⟩⟩,⟨⟨(R Z272 u38 38),Z3874,(R (R Z7128 u98 98) u99 99),(R Z272 u38 38)⟩,⟨(R u24 Z1079 24),Z4771,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2145,(R (R Z5366 u86 86) u106 106),Z2145,Z2145⟩,⟨Z3068,Z6218,Z3068,Z3068⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4130,(R (R Z7248 u98 98) u99 99),(R (R Z510 u90 90) u106 106)⟩,⟨Z1280,Z4901,Z1280,Z1280⟩,⟨(R u102 Z2389 102),(R (R Z5521 u26 26) u90 90),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3242 63),Z6448,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z694,(R (R Z4314 u26 26) u90 90),(R Z7633 u98 98),Z694⟩,⟨Z1495,Z5062,Z1495,Z1495⟩,⟨(R u49 Z2595 49),(R Z5817 u106 106),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3454,Z6615,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z88,Z3722,(R Z6983 u99 99),Z88⟩,⟨(R Z914 u90 90),(R Z4653 u106 106),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),Z5245,(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z6126,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z320 15),Z3984,Z7159,(R u15 Z320 15)⟩,⟨Z1095,(R Z4796 u86 86),Z1095,Z1095⟩,⟨(R Z2241 u99 99),(R (R Z5402 u86 86) u106 106),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u63 Z3126 63),Z6250,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4180,(R Z7277 u104 104),(R u79 Z557 79)⟩,⟨Z1371,(R Z4937 u86 86),Z1371,Z1371⟩,⟨(R Z2476 u44 44),(R (R Z5563 u26 26) u90 90),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3262 127),(R Z6507 u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z720,(R (R Z4378 u26 26) u90 90),(R Z7671 u104 104),Z720⟩,⟨(R Z1525 u26 26),(R Z5095 u106 106),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R Z2670 u36 36),(R Z5844 u106 106),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3500,(R Z6652 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z182 68) 100),Z3763,Z7038,(R u100 (R u68 Z182 68) 100)⟩,⟨Z969,Z4698,Z969,Z969⟩,⟨(R (R Z2028 u99 99) u104 104),Z5311,(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,⟨(R u113 Z2958 113),Z6162,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u68 Z380 68),(R Z4024 u106 106),(R Z7185 u116 116),(R u68 Z380 68)⟩,⟨(R u24 Z1183 24),(R (R Z4820 u26 26) u90 90),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2317,(R (R (R Z5424 u26 26) u90 90) u106 106),Z2317,Z2317⟩,⟨Z3184,Z6306,Z3184,Z3184⟩⟩,⟨⟨(R u108 Z604 108),Z4224,(R (R Z7355 u98 98) u104 104),(R u108 Z604 108)⟩,⟨Z1411,(R (R Z4971 u26 26) u90 90),Z1411,Z1411⟩,⟨(R u113 Z2525 113),(R (R Z5580 u26 26) u90 90),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3295 127),(R (R Z6544 u98 98) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4412 u26 26) u90 90),Z7710,(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5145,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2744 113),(R Z5915 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3572,(R Z6703 u116 116),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R Z6907 u98 98),(R u1 Z18 1)⟩,⟨(R u79 Z785 79),Z4492,(R Z7755 u98 98),(R u79 Z785 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5204 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2815 63),(R Z6063 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3847,(R Z7097 u98 98),(R u65 Z227 65)⟩,⟨Z1045,Z4749,Z1045,Z1045⟩,⟨Z2122,(R (R Z5345 u86 86) u106 106),Z2122,Z2122⟩,⟨(R u63 Z3024 63),(R Z6196 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z460,Z4080,Z7234,Z460⟩,⟨(R u24 Z1203 24),(R Z4883 u106 106),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2361,Z5503,Z2361,Z2361⟩,⟨Z3220,(R Z6416 u99 99),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z660 79),(R Z4284 u86 86),Z7442,(R u79 Z660 79)⟩,⟨Z1465,(R Z5041 u106 106),Z1465,Z1465⟩,⟨(R u49 Z2545 49),(R Z5733 u106 106),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3380,(R Z6587 u99 99),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,(R Z6939 u104 104),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4626,(R (R Z7831 u104 104) u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1892 u38 38),(R (R Z5227 u26 26) u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2871,Z6095,Z2871,Z2871⟩⟩,⟨⟨(R u102 Z282 102),Z3879,(R (R Z7134 u98 98) u116 116),(R u102 Z282 102)⟩,⟨Z1083,Z4781,Z1083,Z1083⟩,⟨Z2155,(R Z5371 u86 86),Z2155,Z2155⟩,⟨(R Z3092 u44 44),(R Z6223 u116 116),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z517 15),Z4138,(R (R Z7254 u98 98) u116 116),(R u15 Z517 15)⟩,⟨(R Z1286 u90 90),(R Z4914 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2401,(R (R Z5531 u26 26) u90 90),Z2401,Z2401⟩,⟨(R u127 Z3250 127),Z6464,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z702,Z4324,Z7641,Z702⟩,⟨Z1500,(R (R (R Z5074 u26 26) u86 86) u90 90),Z1500,Z1500⟩,⟨(R u49 Z2606 49),(R Z5822 u106 106),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3462,Z6624,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3737,(R Z6989 u116 116),(R u1 Z104 1)⟩,⟨Z935,(R Z4661 u106 106),Z935,Z935⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),Z5262,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R u49 Z2927 49),(R Z6136 u99 99),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z3993 u26 26) u90 90),Z7169,(R u79 Z335 79)⟩,⟨Z1141,Z4802,Z1141,Z1141⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z5410 u86 86),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u63 Z3137 63),Z6264,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z577,(R Z4191 u86 86),(R Z7291 u116 116),Z577⟩,⟨Z1388,(R Z4944 u86 86),Z1388,Z1388⟩,⟨(R u108 Z2492 108),(R (R (R Z5567 u26 26) u90 90) u106 106),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3266 63),Z6526,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4393 u26 26) u90 90) u106 106),Z7684,(R u15 Z726 15)⟩,⟨Z1542,Z5101,Z1542,Z1542⟩,⟨Z2700,(R Z5851 u106 106),Z2700,Z2700⟩,⟨Z3521,Z6666,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z186 68) 100),Z3769,(R Z7044 u99 99),(R u100 (R u68 Z186 68) 100)⟩,⟨Z974,Z4712,Z974,Z974⟩,⟨Z2050,(R Z5323 u86 86),Z2050,Z2050⟩,⟨Z2976,Z6167,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z414 1),Z4032,(R Z7192 u98 98),(R u1 Z414 1)⟩,⟨(R u24 Z1187 24),(R (R Z4824 u26 26) u90 90),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2327,(R (R Z5429 u26 26) u90 90),Z2327,Z2327⟩,⟨Z3195,(R Z6312 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u68 Z608 68),Z4240,(R Z7374 u116 116),(R u68 Z608 68)⟩,⟨Z1425,(R (R Z4976 u26 26) u90 90),Z1425,Z1425⟩,⟨(R u113 Z2529 113),(R (R Z5584 u26 26) u90 90),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3299 127),(R Z6556 u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4424,(R Z7716 u104 104),(R u79 Z750 79)⟩,⟨Z1606,Z5169,Z1606,Z1606⟩,⟨(R Z2774 u38 38),Z6030,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3589,(R Z6708 u116 116),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,Z6913,(R u65 Z22 65)⟩,⟨(R u79 Z789 79),Z4502,(R Z7765 u98 98),(R u79 Z789 79)⟩,⟨(R Z1736 u36 36),(R (R Z5208 u26 26) u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 Z2837 127),(R Z6068 u99 99),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3859,(R Z7111 u104 104),(R u65 Z238 65)⟩,⟨Z1069,Z4753,Z1069,Z1069⟩,⟨(R Z2131 u106 106),(R Z5350 u86 86),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3045 127),Z6202,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4100,(R Z7238 u98 98),(R Z483 u26 26)⟩,⟨Z1235,(R Z4888 u106 106),Z1235,Z1235⟩,⟨(R Z2370 u38 38),(R (R Z5509 u26 26) u90 90),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3224,Z6426,Z3224,Z3224⟩⟩,⟨⟨Z678,(R Z4294 u86 86),(R Z7459 u99 99),Z678⟩,⟨Z1471,Z5047,Z1471,Z1471⟩,⟨(R u49 Z2549 49),Z5740,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3420,(R Z6595 u99 99),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3701,Z6971,(R u1 Z44 1)⟩,⟨(R Z885 u26 26),Z4634,(R Z7841 u116 116),(R Z885 u26 26)⟩,⟨Z1897,(R (R Z5231 u26 26) u90 90),Z1897,Z1897⟩,⟨(R u24 Z2877 24),Z6102,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u102 Z291 102),Z3883,(R Z7144 u99 99),(R u102 Z291 102)⟩,⟨(R u24 Z1087 24),(R (R (R Z4785 u26 26) u86 86) u90 90),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R Z2159 u44 44),(R Z5392 u86 86),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u108 Z3100 108),Z6230,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z539 79),Z4160,(R Z7261 u99 99),(R u79 Z539 79)⟩,⟨Z1344,Z4922,Z1344,Z1344⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5538 u26 26) u90 90),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3254 127),Z6480,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z710,Z4352,(R (R Z7645 u98 98) u104 104),Z710⟩,⟨Z1508,(R (R Z5081 u86 86) u106 106),Z1508,Z1508⟩,⟨(R u113 Z2635 113),Z5826,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3467,(R Z6632 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3745,(R (R Z6998 u98 98) u116 116),(R u68 (R u65 Z117 65) 68)⟩,⟨Z948,(R Z4672 u106 106),Z948,Z948⟩,⟨Z1983,Z5266,Z1983,Z1983⟩,⟨(R u113 Z2940 113),(R Z6144 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3998,Z7173,(R u79 Z344 79)⟩,⟨Z1168,Z4810,Z1168,Z1168⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z5414 u86 86),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u127 Z3151 127),(R Z6282 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R (R Z4197 u26 26) u90 90),Z7332,(R (R Z590 u4 4) u44 44)⟩,⟨Z1393,(R Z4948 u86 86),Z1393,Z1393⟩,⟨(R u49 Z2511 49),(R (R (R Z5571 u26 26) u90 90) u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3270 63),(R (R Z6535 u98 98) u99 99),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4400 u26 26) u90 90),(R (R Z7688 u98 98) u99 99),(R u15 Z732 15)⟩,⟨(R Z1550 u86 86),(R (R (R Z5108 u26 26) u90 90) u106 106),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2717 49),Z5857,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3545,Z6672,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3793,(R Z7050 u116 116),(R u1 Z195 1)⟩,⟨(R u24 Z981 24),Z4720,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R (R Z5328 u26 26) u86 86) u90 90),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R Z2990 u26 26),Z6174,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z426 1),Z4040,Z7198,(R u1 Z426 1)⟩,⟨(R u24 Z1191 24),Z4836,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2343,(R Z5457 u106 106),Z2343,Z2343⟩,⟨Z3200,Z6328,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z621 15),Z4252,Z7387,(R u15 Z621 15)⟩,⟨Z1429,Z4989,Z1429,Z1429⟩,⟨(R u113 Z2533 113),Z5605,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,(R Z6562 u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z755 79),(R Z4444 u106 106),Z7732,(R u79 Z755 79)⟩,⟨Z1645,Z5183,Z1645,Z1645⟩,⟨(R Z2778 u38 38),Z6036,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3602,Z6889,Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,(R Z6898 u116 116),(R u1 Z4 1)⟩,⟨(R u15 Z761 15),Z4460,(R Z7746 u98 98),(R u15 Z761 15)⟩,⟨(R Z1657 u88 88),(R (R (R Z5194 u26 26) u86 86) u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2790,Z6050,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z207 1),Z3810,(R Z7061 u104 104),(R u1 Z207 1)⟩,⟨(R u68 Z999 68),Z4734,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2090,(R (R (R Z5335 u26 26) u86 86) u90 90),Z2090,Z2090⟩,⟨(R (R Z3014 u90 90) u106 106),Z6188,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4058 u86 86),(R Z7220 u104 104),(R u65 Z446 65)⟩,⟨(R u24 Z1196 24),Z4854,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2349,Z5463,Z2349,Z2349⟩,⟨Z3211,Z6342,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4259 u26 26) u86 86) u90 90),Z7433,(R u79 Z645 79)⟩,⟨(R Z1442 u90 90),Z5030,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2538 113),Z5659,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3326,(R Z6568 u98 98),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3665,Z6920,(R u65 Z28 65)⟩,⟨(R u79 Z794 79),Z4538,(R Z7786 u99 99),(R u79 Z794 79)⟩,⟨(R Z1786 u36 36),Z5218,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2849 127),Z6078,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3866,(R Z7121 u104 104),(R Z269 u38 38)⟩,⟨Z1075,(R Z4768 u86 86),Z1075,Z1075⟩,⟨Z2142,(R Z5360 u86 86),Z2142,Z2142⟩,⟨(R u127 Z3061 127),(R Z6208 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4120,(R Z7245 u116 116),(R Z507 u106 106)⟩,⟨Z1273,Z4897,Z1273,Z1273⟩,⟨(R u102 Z2382 102),(R (R Z5518 u26 26) u90 90),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3229,Z6442,Z3229,Z3229⟩⟩,⟨⟨Z690,(R Z4304 u86 86),(R Z7616 u104 104),Z690⟩,⟨Z1490,(R Z5057 u86 86),Z1490,Z1490⟩,⟨(R u113 Z2576 113),Z5750,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3439,(R Z6603 u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,Z6980,(R u65 Z66 65)⟩,⟨(R (R Z911 u86 86) u90 90),Z4646,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u102 Z1959 102),Z5239,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z6118,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z309 15),Z3976,(R (R Z7155 u104 104) u116 116),(R u15 Z309 15)⟩,⟨(R u24 Z1092 24),(R (R Z4792 u86 86) u106 106),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R Z2212 u44 44),(R (R Z5399 u86 86) u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3119 u116 116),Z6244,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z551 79),Z4172,(R Z7274 u104 104),(R u79 Z551 79)⟩,⟨Z1364,Z4933,Z1364,Z1364⟩,⟨Z2454,(R (R Z5560 u26 26) u90 90),Z2454,Z2454⟩,⟨(R u127 Z3259 127),(R Z6500 u99 99),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z717,(R (R Z4372 u26 26) u90 90),(R Z7651 u98 98),Z717⟩,⟨Z1516,(R (R Z5088 u26 26) u90 90),Z1516,Z1516⟩,⟨Z2665,(R Z5838 u106 106),Z2665,Z2665⟩,⟨Z3495,(R Z6647 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z177 68) 100),Z3760,Z7026,(R u100 (R u68 Z177 68) 100)⟩,⟨Z965,Z4689,Z965,Z965⟩,⟨(R (R Z2024 u99 99) u104 104),Z5304,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u113 Z2953 113),(R Z6158 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u24 Z367 24),Z4018,(R Z7181 u104 104),(R u24 Z367 24)⟩,⟨(R Z1179 u88 88),(R (R Z4815 u26 26) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2312,(R (R Z5419 u26 26) u90 90),Z2312,Z2312⟩,⟨(R u127 Z3163 127),Z6292,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u68 Z599 68),Z4204,(R Z7346 u104 104),(R u68 Z599 68)⟩,⟨Z1402,Z4955,Z1402,Z1402⟩,⟨(R u49 Z2518 49),(R (R Z5577 u26 26) u90 90),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3292 127),(R (R Z6541 u98 98) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4409 u26 26) u90 90),(R Z7696 u98 98),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5135,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2738 113),Z5870,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3557,Z6696,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3633,Z6902,(R u1 Z9 1)⟩,⟨(R u15 Z765 15),Z4484,(R (R (R Z7751 u98 98) u104 104) u116 116),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5200 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2801 u86 86),Z6058,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z221 65),Z3823,Z7076,(R u65 Z221 65)⟩,⟨Z1023,Z4738,Z1023,Z1023⟩,⟨Z2108,(R (R (R Z5339 u26 26) u86 86) u90 90),Z2108,Z2108⟩,⟨Z3018,Z6192,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4068 u26 26) u90 90),(R Z7229 u99 99),(R u65 Z452 65)⟩,⟨(R u24 Z1200 24),Z4858,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2355,(R Z5493 u106 106),Z2355,Z2355⟩,⟨Z3217,Z6404,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z656 79),(R Z4270 u86 86),(R Z7437 u104 104),(R u79 Z656 79)⟩,⟨(R Z1446 u90 90),(R Z5036 u106 106),(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u49 Z2542 49),Z5726,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3373,(R (R Z6576 u99 99) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3686,Z6934,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4621 u106 106),Z7814,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,(R (R Z5222 u26 26) u90 90),Z1871,Z1871⟩,⟨Z2859,Z6088,Z2859,Z2859⟩⟩,⟨⟨(R Z273 u38 38),Z3875,(R (R Z7130 u98 98) u104 104),(R Z273 u38 38)⟩,⟨(R u24 Z1080 24),Z4773,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2146,(R Z5367 u86 86),Z2146,Z2146⟩,⟨Z3071,Z6219,Z3071,Z3071⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4132,(R (R Z7250 u98 98) u104 104),(R (R Z511 u90 90) u106 106)⟩,⟨(R Z1282 u90 90),Z4902,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2390,(R (R (R Z5525 u26 26) u90 90) u106 106),Z2390,Z2390⟩,⟨(R u63 Z3247 63),(R Z6454 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z695,(R (R Z4315 u26 26) u90 90),(R Z7636 u104 104),Z695⟩,⟨Z1496,Z5070,Z1496,Z1496⟩,⟨(R u49 Z2596 49),(R Z5818 u106 106),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3456,(R Z6619 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3724,Z6984,(R u1 Z100 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4656 u106 106),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),Z5255,(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨Z2912,(R Z6130 u98 98),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z328 79),(R Z3986 u86 86),(R Z7160 u116 116),(R u79 Z328 79)⟩,⟨Z1096,(R Z4797 u86 86),Z1096,Z1096⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z5405 u86 86),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u63 Z3127 63),(R Z6254 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z562,Z4186,Z7279,Z562⟩,⟨Z1375,(R (R (R Z4938 u26 26) u86 86) u90 90),Z1375,Z1375⟩,⟨(R Z2477 u44 44),(R (R Z5564 u26 26) u90 90),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3263 127),Z6518,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z721,(R (R Z4380 u26 26) u90 90),Z7677,Z721⟩,⟨Z1529,Z5097,Z1529,Z1529⟩,⟨(R Z2671 u36 36),(R Z5846 u106 106),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3501,Z6660,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z183 68) 100),Z3764,Z7041,(R u100 (R u68 Z183 68) 100)⟩,⟨Z970,Z4700,Z970,Z970⟩,⟨Z2038,(R (R (R Z5313 u26 26) u86 86) u90 90),Z2038,Z2038⟩,⟨Z2961,Z6164,Z2961,Z2961⟩⟩,⟨⟨(R u68 Z390 68),Z4026,Z7186,(R u68 Z390 68)⟩,⟨(R u24 Z1184 24),(R (R Z4821 u26 26) u90 90),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2318,(R (R Z5426 u26 26) u90 90),Z2318,Z2318⟩,⟨Z3185,Z6308,Z3185,Z3185⟩⟩,⟨⟨(R u68 Z605 68),(R Z4228 u106 106),(R Z7356 u98 98),(R u68 Z605 68)⟩,⟨Z1412,(R (R (R Z4972 u26 26) u90 90) u106 106),Z1412,Z1412⟩,⟨(R u113 Z2526 113),(R (R Z5581 u26 26) u90 90),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3296 127),(R Z6546 u98 98),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4418 u26 26) u90 90),Z7711,(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5166,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2745 113),(R Z5918 u99 99),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3575,(R Z6704 u116 116),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R Z6908 u99 99),(R u65 Z19 65)⟩,⟨(R u79 Z786 79),Z4494,(R (R Z7756 u98 98) u116 116),(R u79 Z786 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5205 u86 86),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u63 Z2824 63),(R Z6064 u98 98),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3848,Z7101,(R u65 Z232 65)⟩,⟨Z1046,Z4750,Z1046,Z1046⟩,⟨Z2125,(R Z5346 u86 86),Z2125,Z2125⟩,⟨(R u63 Z3025 63),(R Z6198 u99 99),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z472,Z4092,(R Z7235 u116 116),Z472⟩,⟨(R u24 Z1204 24),(R Z4884 u106 106),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2364,Z5505,Z2364,Z2364⟩,⟨Z3221,(R Z6422 u104 104),Z3221,Z3221⟩⟩,⟨⟨Z669,(R (R Z4286 u86 86) u106 106),Z7443,Z669⟩,⟨Z1466,Z5042,Z1466,Z1466⟩,⟨(R u49 Z2546 49),(R Z5734 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3395,(R Z6588 u99 99),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R Z6943 u116 116),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4628,(R Z7832 u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1893 u38 38),(R (R (R Z5228 u26 26) u90 90) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u24 Z2872 24),Z6096,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z284,Z3880,(R Z7136 u98 98),Z284⟩,⟨Z1084,Z4782,Z1084,Z1084⟩,⟨Z2156,(R Z5372 u86 86),Z2156,Z2156⟩,⟨(R Z3094 u44 44),(R Z6224 u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z518 15),Z4140,(R Z7255 u98 98),(R u15 Z518 15)⟩,⟨Z1287,Z4917,Z1287,Z1287⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z5535 u26 26) u90 90) u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3251 127),(R Z6468 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z705,Z4340,Z7642,Z705⟩,⟨Z1502,(R Z5075 u86 86),Z1502,Z1502⟩,⟨(R u49 Z2607 49),Z5823,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3463,Z6625,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3739,Z6990,(R Z113 u4 4)⟩,⟨Z939,(R Z4662 u106 106),Z939,Z939⟩,⟨Z1977,Z5263,Z1977,Z1977⟩,⟨(R u49 Z2929 49),Z6138,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z3994 u26 26) u90 90),(R Z7170 u116 116),(R u79 Z340 79)⟩,⟨Z1142,Z4805,Z1142,Z1142⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z5411 u86 86),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u63 Z3138 63),(R Z6268 u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R Z4192 u86 86),Z7292,(R (R Z587 u4 4) u44 44)⟩,⟨Z1389,(R (R Z4945 u86 86) u106 106),Z1389,Z1389⟩,⟨(R Z2504 u104 104),(R (R (R Z5568 u26 26) u90 90) u106 106),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3267 63),Z6528,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4395 u26 26) u90 90) u106 106),(R Z7685 u116 116),(R u15 Z727 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5102 u26 26) u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2706 49),Z5853,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3536,Z6668,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z187 68) 100),Z3771,(R Z7046 u104 104),(R u100 (R u68 Z187 68) 100)⟩,⟨(R u24 Z975 24),Z4714,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5324 u86 86),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2977,Z6168,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z415 1),Z4034,(R Z7193 u99 99),(R u1 Z415 1)⟩,⟨(R u24 Z1188 24),(R (R Z4825 u26 26) u90 90),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2329,(R (R Z5430 u26 26) u90 90),Z2329,Z2329⟩,⟨Z3196,(R Z6316 u99 99),Z3196,Z3196⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z4242,(R (R Z7380 u104 104) u116 116),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1426,(R (R Z4977 u26 26) u90 90),Z1426,Z1426⟩,⟨(R u113 Z2530 113),(R (R Z5585 u26 26) u90 90),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3300 127),(R (R Z6558 u98 98) u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4426,Z7722,(R u79 Z751 79)⟩,⟨(R u24 Z1617 24),(R Z5175 u106 106),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2775,Z6032,Z2775,Z2775⟩,⟨Z3591,Z6710,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R Z6914 u116 116),(R u65 Z23 65)⟩,⟨(R u79 Z790 79),Z4504,(R (R Z7766 u98 98) u116 116),(R u79 Z790 79)⟩,⟨(R Z1737 u38 38),Z5210,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u127 Z2840 127),Z6071,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3860,Z7112,(R u65 Z239 65)⟩,⟨(R Z1070 u86 86),(R (R Z4754 u26 26) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2133 u106 106),(R Z5351 u86 86),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3049 127),Z6204,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4104,(R Z7239 u99 99),(R Z484 u26 26)⟩,⟨Z1248,Z4890,Z1248,Z1248⟩,⟨(R Z2373 u38 38),(R (R Z5510 u26 26) u90 90),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3225,Z6428,Z3225,Z3225⟩⟩,⟨⟨Z682,(R Z4296 u86 86),(R Z7472 u104 104),Z682⟩,⟨Z1478,Z5048,Z1478,Z1478⟩,⟨(R u49 Z2550 49),Z5744,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3432,(R Z6596 u99 99),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3703,(R Z6972 u98 98),(R u1 Z45 1)⟩,⟨(R Z886 u26 26),Z4636,(R Z7850 u116 116),(R Z886 u26 26)⟩,⟨(R u102 Z1899 102),(R (R Z5232 u26 26) u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u24 Z2878 24),Z6104,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z294 u86 86),Z3885,Z7146,(R Z294 u86 86)⟩,⟨(R u24 Z1088 24),(R Z4786 u86 86),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2189,(R Z5393 u86 86),Z2189,Z2189⟩,⟨(R u108 Z3107 108),Z6232,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4162 u106 106),(R (R Z7262 u99 99) u116 116),(R u79 Z543 79)⟩,⟨Z1355,(R (R Z4923 u26 26) u90 90),Z1355,Z1355⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5539 u26 26) u90 90),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3255 127),(R Z6484 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z711,Z4356,(R Z7646 u98 98),Z711⟩,⟨Z1509,(R Z5084 u86 86),Z1509,Z1509⟩,⟨(R (R Z2645 u99 99) u116 116),Z5827,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3488,(R Z6639 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3746,(R Z6999 u98 98),(R u65 Z126 65)⟩,⟨Z950,Z4676,Z950,Z950⟩,⟨Z1989,Z5267,Z1989,Z1989⟩,⟨(R u113 Z2943 113),Z6146,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4000,Z7176,(R u79 Z346 79)⟩,⟨Z1171,Z4811,Z1171,Z1171⟩,⟨Z2295,(R Z5415 u86 86),Z2295,Z2295⟩,⟨(R u127 Z3152 127),(R Z6284 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R (R Z4198 u26 26) u90 90),(R Z7336 u104 104),(R (R Z591 u4 4) u44 44)⟩,⟨Z1394,(R Z4949 u86 86),Z1394,Z1394⟩,⟨(R u49 Z2514 49),(R (R Z5572 u26 26) u90 90),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3271 63),(R (R Z6536 u98 98) u99 99),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4401 u26 26) u90 90),(R Z7689 u98 98),(R u15 Z733 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5112 u26 26) u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2719 49),Z5859,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3547,(R Z6690 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3794,Z7051,(R u1 Z199 1)⟩,⟨(R u24 Z983 24),Z4724,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2083,(R (R (R Z5329 u26 26) u86 86) u90 90),Z2083,Z2083⟩,⟨Z2992,Z6176,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z434 65),Z4046,(R Z7199 u116 116),(R u65 Z434 65)⟩,⟨(R u24 Z1192 24),Z4838,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2344,Z5459,Z2344,Z2344⟩,⟨Z3201,Z6334,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z622 15),(R Z4254 u86 86),(R Z7395 u116 116),(R u15 Z622 15)⟩,⟨Z1437,Z5008,Z1437,Z1437⟩,⟨(R u113 Z2534 113),Z5606,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,(R Z6563 u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z757 79),Z4448,(R (R (R Z7734 u98 98) u99 99) u104 104),(R u79 Z757 79)⟩,⟨(R Z1653 u88 88),Z5186,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2779 u38 38),Z6038,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3613,Z6890,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,Z6899,(R u1 Z6 1)⟩,⟨(R u15 Z762 15),Z4468,(R Z7747 u98 98),(R u15 Z762 15)⟩,⟨Z1659,(R Z5195 u86 86),Z1659,Z1659⟩,⟨(R u102 Z2791 102),Z6052,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u1 Z211 1),Z3811,Z7062,(R u1 Z211 1)⟩,⟨(R u68 Z1004 68),(R Z4735 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2095,(R (R (R Z5336 u26 26) u86 86) u90 90),Z2095,Z2095⟩,⟨(R (R Z3015 u90 90) u106 106),Z6189,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4060 u86 86),Z7225,(R u65 Z447 65)⟩,⟨(R u24 Z1197 24),Z4855,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2351,(R Z5489 u106 106),Z2351,Z2351⟩,⟨Z3212,Z6346,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4260 u26 26) u86 86) u90 90),(R Z7434 u98 98),(R u79 Z646 79)⟩,⟨(R Z1443 u90 90),Z5031,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2539 113),Z5660,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3327,(R Z6571 u99 99),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3668,Z6921,(R u65 Z29 65)⟩,⟨Z810,Z4542,(R Z7793 u99 99),Z810⟩,⟨(R Z1787 u36 36),Z5219,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2850 127),Z6080,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z270 u38 38),Z3868,(R Z7125 u116 116),(R Z270 u38 38)⟩,⟨(R u24 Z1077 24),Z4769,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2143,(R Z5361 u86 86),Z2143,Z2143⟩,⟨(R u127 Z3062 127),Z6210,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4124,Z7246,(R (R Z508 u90 90) u106 106)⟩,⟨Z1274,Z4898,Z1274,Z1274⟩,⟨(R u102 Z2383 102),(R (R Z5519 u26 26) u90 90),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3235 63),Z6444,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z691,(R Z4310 u86 86),Z7622,Z691⟩,⟨Z1493,Z5058,Z1493,Z1493⟩,⟨(R (R Z2593 u98 98) u116 116),Z5751,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3451,(R Z6604 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,Z6981,(R u65 Z67 65)⟩,⟨(R (R Z912 u86 86) u90 90),Z4648,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u102 Z1960 102),Z5243,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6120,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z315 15),Z3978,(R Z7156 u104 104),(R u15 Z315 15)⟩,⟨Z1093,(R Z4793 u86 86),Z1093,Z1093⟩,⟨(R Z2214 u44 44),(R (R Z5400 u86 86) u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3124,Z6246,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z555 79),Z4176,(R (R Z7275 u104 104) u116 116),(R u79 Z555 79)⟩,⟨Z1366,Z4934,Z1366,Z1366⟩,⟨Z2468,(R (R Z5561 u26 26) u90 90),Z2468,Z2468⟩,⟨(R u127 Z3260 127),Z6502,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z718,(R (R Z4374 u26 26) u90 90),Z7666,Z718⟩,⟨Z1520,Z5089,Z1520,Z1520⟩,⟨(R Z2668 u36 36),(R Z5839 u106 106),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3496,(R Z6648 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3761,(R Z7034 u116 116),(R u68 Z179 68)⟩,⟨Z966,Z4692,Z966,Z966⟩,⟨(R (R Z2025 u99 99) u104 104),Z5307,(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,⟨(R u113 Z2955 113),(R Z6159 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u24 Z369 24),Z4020,Z7182,(R u24 Z369 24)⟩,⟨(R Z1180 u88 88),(R (R Z4818 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2313,(R (R Z5420 u26 26) u90 90),Z2313,Z2313⟩,⟨(R u127 Z3166 127),Z6298,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u68 Z602 68),Z4210,Z7349,(R u68 Z602 68)⟩,⟨Z1403,(R (R Z4966 u26 26) u90 90),Z1403,Z1403⟩,⟨(R u49 Z2520 49),(R (R Z5578 u26 26) u90 90),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3293 127),(R (R Z6542 u98 98) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4410 u26 26) u90 90),(R Z7703 u99 99),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5140,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2739 113),Z5872,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3560,Z6698,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3635,Z6905,(R u1 Z10 1)⟩,⟨(R u15 Z767 15),(R Z4486 u106 106),(R (R Z7752 u98 98) u104 104),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5201 u86 86) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2806,Z6060,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z225 65),Z3829,Z7080,(R u65 Z225 65)⟩,⟨Z1025,Z4740,Z1025,Z1025⟩,⟨Z2109,(R Z5341 u86 86),Z2109,Z2109⟩,⟨(R u63 Z3019 63),(R Z6194 u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z455,Z4072,Z7230,Z455⟩,⟨(R u24 Z1201 24),Z4877,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2358,Z5500,Z2358,Z2358⟩,⟨Z3218,(R Z6410 u98 98),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z657 79),(R Z4272 u86 86),Z7440,(R u79 Z657 79)⟩,⟨Z1447,(R Z5038 u106 106),Z1447,Z1447⟩,⟨(R u49 Z2543 49),Z5729,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3375,(R Z6579 u99 99),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3688,Z6935,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4622 u106 106),(R Z7822 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1885,(R (R Z5223 u26 26) u90 90),Z1885,Z1885⟩,⟨Z2860,(R Z6092 u116 116),Z2860,Z2860⟩⟩,⟨⟨Z275,Z3876,(R Z7131 u98 98),Z275⟩,⟨Z1081,(R Z4777 u106 106),Z1081,Z1081⟩,⟨Z2153,(R Z5369 u86 86),Z2153,Z2153⟩,⟨Z3082,Z6220,Z3082,Z3082⟩⟩,⟨⟨Z512,(R (R Z4134 u26 26) u90 90),(R Z7251 u98 98),Z512⟩,⟨(R Z1283 u90 90),(R Z4905 u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u102 Z2394 102),(R (R Z5529 u26 26) u90 90),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3248 127),(R Z6456 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z696,(R (R Z4316 u26 26) u90 90),Z7639,Z696⟩,⟨Z1497,Z5072,Z1497,Z1497⟩,⟨(R u49 Z2597 49),(R Z5819 u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,(R Z6620 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3733,(R Z6985 u104 104),(R u1 Z101 1)⟩,⟨Z917,(R Z4658 u106 106),Z917,Z917⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z5260,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u49 Z2920 49),(R Z6132 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3988 u86 86),Z7162,(R u79 Z331 79)⟩,⟨Z1129,(R Z4798 u86 86),Z1129,Z1129⟩,⟨(R u108 Z2275 108),(R Z5406 u86 86),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3128 63),(R Z6256 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z565,Z4188,Z7282,Z565⟩,⟨Z1376,(R Z4939 u86 86),Z1376,Z1376⟩,⟨Z2478,(R (R Z5565 u26 26) u90 90),Z2478,Z2478⟩,⟨Z3264,Z6520,Z3264,Z3264⟩⟩,⟨⟨Z722,(R (R Z4390 u26 26) u90 90),(R Z7682 u116 116),Z722⟩,⟨Z1530,Z5098,Z1530,Z1530⟩,⟨(R Z2672 u36 36),(R Z5847 u106 106),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3505,(R Z6663 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3765,Z7042,(R u68 Z184 68)⟩,⟨(R u24 Z971 24),Z4705,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2039,(R Z5316 u86 86),Z2039,Z2039⟩,⟨Z2965,Z6165,Z2965,Z2965⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4028,Z7190,(R (R Z403 u88 88) u104 104)⟩,⟨(R u24 Z1185 24),(R (R Z4822 u26 26) u90 90),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2319,(R (R Z5427 u26 26) u90 90),Z2319,Z2319⟩,⟨Z3191,(R Z6310 u98 98),Z3191,Z3191⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4232,(R (R Z7359 u98 98) u116 116),(R u108 (R u68 Z606 68) 108)⟩,⟨Z1413,(R (R Z4974 u26 26) u90 90),Z1413,Z1413⟩,⟨(R u113 Z2527 113),(R (R Z5582 u26 26) u90 90),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3297 127),(R Z6548 u98 98),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4420 u26 26) u90 90),(R Z7714 u104 104),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5167,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2753,(R Z5942 u116 116),Z2753,Z2753⟩,⟨Z3578,(R Z6706 u116 116),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,Z6909,(R u65 Z20 65)⟩,⟨(R u79 Z787 79),Z4496,(R Z7758 u98 98),(R u79 Z787 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5206 u86 86),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u63 Z2826 63),(R Z6066 u99 99),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3854,Z7106,(R u65 Z233 65)⟩,⟨Z1048,Z4751,Z1048,Z1048⟩,⟨Z2128,(R Z5348 u86 86),Z2128,Z2128⟩,⟨(R u63 Z3036 63),(R Z6199 u99 99),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4096 u106 106),Z7236,(R Z480 u26 26)⟩,⟨(R u24 Z1207 24),(R Z4885 u106 106),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2367,Z5506,Z2367,Z2367⟩,⟨Z3222,(R Z6423 u104 104),Z3222,Z3222⟩⟩,⟨⟨Z671,(R (R Z4288 u86 86) u106 106),(R (R Z7446 u98 98) u104 104),Z671⟩,⟨Z1468,Z5043,Z1468,Z1468⟩,⟨(R u49 Z2547 49),(R Z5735 u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3417,(R (R Z6591 u99 99) u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3694,Z6944,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4630,Z7839,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1894 u38 38),(R (R Z5229 u26 26) u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2873,Z6098,Z2873,Z2873⟩⟩,⟨⟨(R u102 Z286 102),Z3881,(R (R Z7138 u99 99) u104 104),(R u102 Z286 102)⟩,⟨Z1085,Z4783,Z1085,Z1085⟩,⟨(R Z2157 u44 44),(R (R Z5390 u86 86) u106 106),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3096 u44 44),Z6226,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z519 15),Z4142,(R (R Z7258 u99 99) u104 104),(R u15 Z519 15)⟩,⟨Z1341,Z4918,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5536 u26 26) u90 90),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3252 127),Z6472,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z708,(R Z4344 u106 106),(R (R Z7643 u98 98) u99 99),Z708⟩,⟨Z1503,(R Z5077 u86 86),Z1503,Z1503⟩,⟨(R u49 Z2610 49),Z5824,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3464,Z6628,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3741,(R (R Z6992 u98 98) u99 99),(R u68 (R u65 Z115 65) 68)⟩,⟨Z940,(R Z4664 u106 106),Z940,Z940⟩,⟨Z1978,Z5264,Z1978,Z1978⟩,⟨(R u49 Z2930 49),Z6140,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z3995 u26 26) u90 90),(R Z7171 u116 116),(R u79 Z341 79)⟩,⟨Z1155,(R Z4806 u106 106),Z1155,Z1155⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z5412 u86 86),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u63 Z3139 63),Z6272,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4194,Z7296,(R Z588 u44 44)⟩,⟨Z1390,(R Z4946 u86 86),Z1390,Z1390⟩,⟨(R u49 Z2509 49),(R (R (R Z5569 u26 26) u90 90) u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3268 63),Z6532,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4396 u26 26) u90 90) u106 106),(R Z7686 u116 116),(R u15 Z730 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5103 u26 26) u90 90),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2707 49),Z5855,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3538,Z6669,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z188 68),Z3773,Z7047,(R u68 Z188 68)⟩,⟨(R u24 Z977 24),Z4716,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5326 u86 86),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2986,Z6170,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z423 1),Z4036,Z7194,(R u1 Z423 1)⟩,⟨(R u24 Z1189 24),Z4827,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2338,Z5439,Z2338,Z2338⟩,⟨Z3197,(R Z6323 u104 104),Z3197,Z3197⟩⟩,⟨⟨Z618,Z4244,(R Z7381 u104 104),Z618⟩,⟨Z1427,Z4980,Z1427,Z1427⟩,⟨(R u113 Z2531 113),(R (R Z5586 u26 26) u90 90),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3316,(R (R Z6559 u98 98) u116 116),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z753 79),Z4438,Z7729,(R u79 Z753 79)⟩,⟨Z1629,(R Z5177 u106 106),Z1629,Z1629⟩,⟨(R Z2776 u38 38),Z6034,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3595,Z6712,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,Z6915,(R u65 Z24 65)⟩,⟨(R u79 Z791 79),Z4510,(R (R Z7767 u98 98) u116 116),(R u79 Z791 79)⟩,⟨Z1782,Z5211,Z1782,Z1782⟩,⟨(R u127 Z2841 127),Z6072,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z244,Z3861,(R Z7115 u116 116),Z244⟩,⟨(R Z1071 u86 86),Z4757,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2134 u106 106),(R Z5352 u86 86),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3051 127),(R Z6205 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z486,Z4110,Z7240,Z486⟩,⟨(R Z1256 u26 26),Z4891,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u102 Z2376 102),(R (R (R Z5514 u26 26) u90 90) u106 106),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3226,Z6434,Z3226,Z3226⟩⟩,⟨⟨Z683,(R Z4298 u86 86),Z7485,Z683⟩,⟨Z1480,Z5050,Z1480,Z1480⟩,⟨(R u49 Z2551 49),Z5747,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3433,(R Z6597 u99 99),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3708,(R Z6973 u99 99),(R u68 (R u65 Z62 65) 68)⟩,⟨Z887,Z4637,Z7851,Z887⟩,⟨(R u102 Z1906 102),(R (R Z5233 u26 26) u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2880,Z6106,Z2880,Z2880⟩⟩,⟨⟨Z300,Z3886,Z7151,Z300⟩,⟨(R u24 Z1089 24),(R Z4787 u86 86),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2203,(R Z5394 u86 86),Z2203,Z2203⟩,⟨(R u108 Z3109 108),Z6234,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4164 u106 106),(R Z7263 u99 99),(R u79 Z544 79)⟩,⟨Z1356,Z4924,Z1356,Z1356⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5540 u26 26) u90 90),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3256 127),Z6486,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z714,Z4360,(R Z7648 u98 98),Z714⟩,⟨Z1510,(R Z5085 u86 86),Z1510,Z1510⟩,⟨Z2652,Z5828,Z2652,Z2652⟩,⟨Z3489,(R Z6640 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R Z7007 u99 99),(R u65 Z128 65)⟩,⟨Z960,Z4680,Z960,Z960⟩,⟨Z2001,Z5289,Z2001,Z2001⟩,⟨(R u113 Z2946 113),Z6148,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z349,Z4002,Z7177,Z349⟩,⟨Z1174,Z4812,Z1174,Z1174⟩,⟨Z2300,(R Z5416 u86 86),Z2300,Z2300⟩,⟨(R u127 Z3153 127),Z6286,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u68 Z593 68),(R (R Z4199 u26 26) u90 90),(R Z7340 u116 116),(R u68 Z593 68)⟩,⟨Z1399,(R Z4950 u86 86),Z1399,Z1399⟩,⟨(R u49 Z2515 49),(R (R Z5573 u26 26) u90 90),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3272 63),(R Z6538 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4404 u26 26) u90 90),(R (R Z7690 u98 98) u104 104),(R u15 Z737 15)⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5113 u26 26) u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2727 113),Z5863,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3551,(R Z6691 u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3795,Z7052,(R u1 Z200 1)⟩,⟨Z985,Z4726,Z985,Z985⟩,⟨Z2084,(R (R (R Z5332 u26 26) u86 86) u90 90),Z2084,Z2084⟩,⟨Z3002,Z6182,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z437 65),Z4048,Z7200,(R u65 Z437 65)⟩,⟨(R u24 Z1193 24),Z4851,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2345,Z5460,Z2345,Z2345⟩,⟨Z3203,Z6336,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z631 15),(R Z4256 u86 86),Z7423,(R u15 Z631 15)⟩,⟨Z1438,Z5009,Z1438,Z1438⟩,⟨(R u113 Z2535 113),Z5640,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,(R Z6564 u98 98),Z3320,Z3320⟩⟩,⟨⟨Z758,Z4452,(R (R Z7737 u98 98) u99 99),Z758⟩,⟨(R Z1654 u88 88),Z5189,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2781,Z6040,Z2781,Z2781⟩,⟨Z3614,(R Z6891 u98 98),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3620,Z6900,(R u1 Z7 1)⟩,⟨(R u15 Z763 15),Z4470,(R (R Z7748 u98 98) u104 104),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5196 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u102 Z2793 102),Z6054,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u1 Z212 1),Z3813,Z7067,(R u1 Z212 1)⟩,⟨(R u68 Z1010 68),Z4736,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2104,(R (R (R Z5337 u26 26) u86 86) u90 90),Z2104,Z2104⟩,⟨(R (R Z3016 u90 90) u106 106),Z6190,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z449 65),Z4064,Z7227,(R u65 Z449 65)⟩,⟨(R u24 Z1198 24),Z4856,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2352,(R Z5490 u106 106),Z2352,Z2352⟩,⟨Z3213,Z6348,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z647 79),(R Z4262 u86 86),(R Z7435 u99 99),(R u79 Z647 79)⟩,⟨(R Z1444 u90 90),Z5033,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u113 Z2540 113),Z5704,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3345,(R Z6572 u99 99),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,(R Z6929 u116 116),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4548,Z7804,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1788 u36 36),Z5220,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2852 127),Z6086,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z271 u38 38),Z3873,Z7127,(R Z271 u38 38)⟩,⟨(R u24 Z1078 24),(R (R Z4770 u26 26) u90 90),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2144,(R Z5365 u86 86),Z2144,Z2144⟩,⟨(R u127 Z3063 127),Z6212,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4128 u86 86),Z7247,(R (R Z509 u90 90) u106 106)⟩,⟨Z1277,Z4900,Z1277,Z1277⟩,⟨(R u102 Z2388 102),(R (R Z5520 u26 26) u90 90),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3237 63),Z6446,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z693,(R Z4312 u86 86),Z7629,Z693⟩,⟨Z1494,(R (R Z5059 u26 26) u90 90),Z1494,Z1494⟩,⟨Z2594,Z5752,Z2594,Z2594⟩,⟨Z3452,Z6608,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R Z6982 u98 98),(R u65 Z69 65)⟩,⟨(R Z913 u86 86),(R Z4652 u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u102 Z1970 102),Z5244,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6122,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z318 15),Z3980,(R Z7157 u104 104),(R u15 Z318 15)⟩,⟨Z1094,(R Z4795 u86 86),Z1094,Z1094⟩,⟨(R u108 Z2219 108),(R (R Z5401 u86 86) u106 106),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3125 63),Z6248,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4178,(R Z7276 u104 104),(R u79 Z556 79)⟩,⟨Z1369,Z4935,Z1369,Z1369⟩,⟨(R Z2475 u44 44),(R (R Z5562 u26 26) u90 90),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3261 127),Z6504,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z719,(R (R Z4376 u26 26) u90 90),(R (R Z7670 u104 104) u116 116),Z719⟩,⟨(R Z1522 u26 26),Z5091,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨Z2669,(R Z5843 u106 106),Z2669,Z2669⟩,⟨Z3498,(R Z6651 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z180 68) 100),Z3762,Z7036,(R u100 (R u68 Z180 68) 100)⟩,⟨Z967,Z4696,Z967,Z967⟩,⟨(R Z2027 u104 104),Z5310,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2956 113),(R Z6160 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z375 u4 4),(R Z4022 u106 106),Z7184,(R Z375 u4 4)⟩,⟨Z1181,(R (R (R Z4819 u26 26) u90 90) u106 106),Z1181,Z1181⟩,⟨Z2315,(R (R Z5423 u26 26) u90 90),Z2315,Z2315⟩,⟨Z3177,Z6304,Z3177,Z3177⟩⟩,⟨⟨Z603,Z4212,Z7351,Z603⟩,⟨Z1404,(R (R Z4968 u26 26) u90 90),Z1404,Z1404⟩,⟨(R u49 Z2524 49),(R (R Z5579 u26 26) u90 90),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3294 127),(R (R Z6543 u98 98) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4411 u26 26) u90 90),(R Z7704 u99 99),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5144,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2743 113),Z5886,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3561,Z6700,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,Z6906,(R u1 Z12 1)⟩,⟨(R u15 Z768 15),(R Z4488 u106 106),(R (R Z7753 u98 98) u104 104),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5202 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2814 63),(R Z6062 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,Z7081,(R u65 Z226 65)⟩,⟨Z1044,Z4748,Z1044,Z1044⟩,⟨Z2121,(R Z5344 u86 86),Z2121,Z2121⟩,⟨(R u63 Z3023 63),(R Z6195 u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z459,Z4076,(R Z7231 u104 104),Z459⟩,⟨(R u24 Z1202 24),Z4880,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2360,Z5502,Z2360,Z2360⟩,⟨Z3219,(R Z6412 u98 98),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z658 79),(R Z4282 u86 86),(R Z7441 u116 116),(R u79 Z658 79)⟩,⟨Z1452,(R Z5039 u106 106),Z1452,Z1452⟩,⟨(R u49 Z2544 49),Z5731,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3378,(R Z6580 u99 99),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3689,(R Z6936 u98 98),Z35⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4624 u106 106),(R Z7829 u104 104),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1886,(R (R Z5224 u26 26) u90 90),Z1886,Z1886⟩,⟨(R u24 Z2866 24),Z6094,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u102 Z277 102),Z3878,(R Z7133 u98 98),(R u102 Z277 102)⟩,⟨Z1082,Z4780,Z1082,Z1082⟩,⟨Z2154,(R Z5370 u86 86),Z2154,Z2154⟩,⟨Z3086,(R Z6222 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4136 u26 26) u90 90),(R Z7253 u98 98),(R u15 Z513 15)⟩,⟨(R Z1285 u90 90),Z4910,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2397 u106 106),(R (R Z5530 u26 26) u90 90),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3249 127),(R Z6460 u99 99),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z697,Z4320,(R Z7640 u116 116),Z697⟩,⟨Z1499,(R Z5073 u86 86),Z1499,Z1499⟩,⟨(R u49 Z2598 49),(R Z5820 u106 106),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,Z6623,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3735,Z6988,(R u1 Z103 1)⟩,⟨Z922,(R Z4660 u106 106),Z922,Z922⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z5261 u106 106),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u49 Z2921 49),(R Z6135 u99 99),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3992,(R Z7167 u116 116),(R u79 Z334 79)⟩,⟨(R u24 Z1130 24),(R (R Z4799 u26 26) u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5409 u86 86),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u63 Z3136 63),(R Z6260 u99 99),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z568,(R Z4190 u86 86),(R Z7290 u116 116),Z568⟩,⟨Z1381,(R Z4941 u86 86),Z1381,Z1381⟩,⟨(R Z2479 u44 44),(R (R (R Z5566 u26 26) u90 90) u106 106),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3265 63),(R Z6524 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z723,(R (R Z4392 u26 26) u90 90),Z7683,Z723⟩,⟨Z1536,Z5099,Z1536,Z1536⟩,⟨(R Z2673 u36 36),(R Z5849 u106 106),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3517,(R Z6664 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z185 68) 100),Z3767,(R Z7043 u98 98),(R u100 (R u68 Z185 68) 100)⟩,⟨Z972,Z4708,Z972,Z972⟩,⟨Z2040,(R (R Z5320 u86 86) u106 106),Z2040,Z2040⟩,⟨Z2966,Z6166,Z2966,Z2966⟩⟩,⟨⟨Z406,Z4030,Z7191,Z406⟩,⟨(R u24 Z1186 24),(R (R Z4823 u26 26) u90 90),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2326,(R (R Z5428 u26 26) u90 90),Z2326,Z2326⟩,⟨Z3194,(R Z6311 u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u108 Z607 108),Z4236,(R Z7361 u98 98),(R u108 Z607 108)⟩,⟨Z1414,(R (R Z4975 u26 26) u90 90),Z1414,Z1414⟩,⟨(R u113 Z2528 113),(R (R Z5583 u26 26) u90 90),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3298 127),(R Z6554 u98 98),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4422,(R (R Z7715 u104 104) u116 116),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5168,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2768,(R Z5943 u116 116),Z2768,Z2768⟩,⟨Z3579,(R Z6707 u116 116),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R Z6910 u104 104),(R u65 Z21 65)⟩,⟨(R u79 Z788 79),Z4500,(R (R Z7763 u98 98) u116 116),(R u79 Z788 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5207 u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z2834 127),(R Z6067 u99 99),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3858,(R Z7108 u98 98),(R u65 Z237 65)⟩,⟨Z1063,(R Z4752 u86 86),Z1063,Z1063⟩,⟨(R Z2130 u106 106),(R Z5349 u86 86),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3037 63),(R Z6200 u99 99),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z481,Z4098,Z7237,Z481⟩,⟨(R u24 Z1208 24),(R Z4886 u106 106),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R Z2369 u38 38),Z5507,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3223,(R Z6424 u104 104),Z3223,Z3223⟩⟩,⟨⟨Z676,(R Z4292 u86 86),(R Z7451 u98 98),Z676⟩,⟨Z1470,Z5044,Z1470,Z1470⟩,⟨(R u49 Z2548 49),Z5738,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3418,(R (R Z6592 u99 99) u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3697,Z6945,(R u1 Z43 1)⟩,⟨Z864,Z4632,(R Z7840 u116 116),Z864⟩,⟨(R Z1896 u38 38),(R (R Z5230 u26 26) u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u24 Z2875 24),Z6100,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u102 Z288 102),Z3882,(R Z7139 u99 99),(R u102 Z288 102)⟩,⟨Z1086,(R Z4784 u86 86),Z1086,Z1086⟩,⟨(R Z2158 u44 44),(R Z5391 u86 86),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3097 u44 44),Z6228,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),Z4146,(R Z7259 u99 99),(R u15 Z531 15)⟩,⟨Z1343,(R Z4921 u86 86),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5537 u26 26) u90 90),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3253 127),Z6478,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z709,Z4348,(R Z7644 u98 98),Z709⟩,⟨Z1504,(R Z5080 u86 86),Z1504,Z1504⟩,⟨(R u113 Z2633 113),Z5825,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3465,(R Z6631 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3742,(R (R Z6994 u98 98) u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨Z941,(R Z4669 u106 106),Z941,Z941⟩,⟨Z1980,Z5265,Z1980,Z1980⟩,⟨(R u49 Z2932 49),(R Z6143 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z3996 u26 26) u90 90),Z7172,(R u79 Z343 79)⟩,⟨Z1167,Z4809,Z1167,Z1167⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z5413 u86 86),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u63 Z3140 63),Z6280,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4196,Z7305,(R (R Z589 u4 4) u44 44)⟩,⟨Z1392,(R Z4947 u86 86),Z1392,Z1392⟩,⟨(R u49 Z2510 49),(R (R (R Z5570 u26 26) u90 90) u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),(R (R Z6534 u98 98) u99 99),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4398 u26 26) u90 90),Z7687,(R u15 Z731 15)⟩,⟨(R Z1549 u90 90),(R (R Z5104 u26 26) u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2713 49),Z5856,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3542,Z6670,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z194,Z3774,Z7049,Z194⟩,⟨Z979,Z4718,Z979,Z979⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R (R Z5327 u26 26) u86 86) u90 90),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z2989 u26 26),Z6172,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z424 1),Z4038,(R Z7195 u104 104),(R u1 Z424 1)⟩,⟨(R u24 Z1190 24),Z4835,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2342,Z5456,Z2342,Z2342⟩,⟨Z3198,Z6326,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z619 15),Z4248,(R Z7382 u104 104),(R u15 Z619 15)⟩,⟨Z1428,Z4988,Z1428,Z1428⟩,⟨(R u113 Z2532 113),(R Z5601 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,(R (R Z6560 u98 98) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z754 79),Z4440,(R Z7730 u116 116),(R u79 Z754 79)⟩,⟨Z1644,Z5178,Z1644,Z1644⟩,⟨(R Z2777 u38 38),Z6035,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3596,Z6884,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,Z6916,(R u65 Z25 65)⟩,⟨(R u79 Z792 79),Z4512,(R Z7775 u99 99),(R u79 Z792 79)⟩,⟨Z1783,Z5214,Z1783,Z1783⟩,⟨(R u127 Z2846 127),(R Z6075 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z247,Z3863,Z7116,Z247⟩,⟨(R Z1072 u86 86),(R Z4761 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2135,(R (R Z5356 u86 86) u106 106),Z2135,Z2135⟩,⟨(R u127 Z3056 127),(R Z6206 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z496,Z4112,(R Z7241 u104 104),Z496⟩,⟨(R Z1259 u26 26),Z4894,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2377,(R (R Z5515 u26 26) u90 90),Z2377,Z2377⟩,⟨Z3227,(R Z6438 u116 116),Z3227,Z3227⟩⟩,⟨⟨Z688,(R Z4300 u86 86),(R Z7486 u116 116),Z688⟩,⟨Z1481,Z5053,Z1481,Z1481⟩,⟨(R u113 Z2572 113),Z5748,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3434,(R Z6599 u99 99),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3710,(R Z6975 u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z888 u26 26),Z4638,(R Z7852 u116 116),(R Z888 u26 26)⟩,⟨Z1923,(R (R Z5234 u26 26) u90 90),Z1923,Z1923⟩,⟨(R (R Z2906 u104 104) u116 116),Z6110,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z3918 u26 26) u90 90),(R Z7152 u104 104),(R u15 Z305 15)⟩,⟨(R u24 Z1090 24),(R Z4788 u86 86),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2209,(R Z5395 u86 86),Z2209,Z2209⟩,⟨(R u108 Z3113 108),Z6236,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z545 79),Z4168,(R Z7269 u116 116),(R u79 Z545 79)⟩,⟨Z1362,Z4926,Z1362,Z1362⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5541 u26 26) u90 90),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),Z6488,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z715,Z4368,(R (R Z7649 u98 98) u116 116),Z715⟩,⟨Z1514,(R Z5086 u86 86),Z1514,Z1514⟩,⟨Z2656,Z5831,Z2656,Z2656⟩,⟨Z3491,(R (R Z6643 u104 104) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3758,(R Z7018 u104 104),(R u68 Z173 68)⟩,⟨Z961,Z4681,Z961,Z961⟩,⟨Z2002,(R Z5295 u106 106),Z2002,Z2002⟩,⟨(R u113 Z2947 113),Z6154,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z353,Z4004,(R Z7178 u98 98),Z353⟩,⟨(R Z1176 u88 88),(R (R Z4813 u26 26) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2301,(R Z5417 u86 86),Z2301,Z2301⟩,⟨(R u127 Z3154 127),Z6288,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z594,(R (R Z4200 u26 26) u90 90),Z7341,Z594⟩,⟨Z1400,(R Z4951 u86 86),Z1400,Z1400⟩,⟨(R u49 Z2516 49),(R (R Z5574 u26 26) u90 90),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3273 63),(R Z6539 u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4406 u26 26) u90 90),(R (R Z7694 u98 98) u116 116),(R u15 Z741 15)⟩,⟨Z1553,(R (R Z5114 u26 26) u90 90),Z1553,Z1553⟩,⟨(R u113 Z2732 113),Z5865,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3553,(R Z6692 u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3799,Z7056,(R u1 Z201 1)⟩,⟨(R u24 Z988 24),Z4728,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2086,(R (R (R (R Z5333 u26 26) u86 86) u90 90) u106 106),Z2086,Z2086⟩,⟨(R Z3012 u106 106),Z6184,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z440 65),Z4052,Z7201,(R u65 Z440 65)⟩,⟨(R u24 Z1194 24),(R Z4852 u106 106),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2347,Z5461,Z2347,Z2347⟩,⟨Z3208,(R Z6338 u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z633 15),(R (R (R Z4257 u26 26) u86 86) u90 90),(R Z7431 u116 116),(R u15 Z633 15)⟩,⟨Z1439,Z5010,Z1439,Z1439⟩,⟨(R u113 Z2536 113),Z5650,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3324,(R Z6566 u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z759 15),Z4456,(R (R Z7740 u98 98) u99 99),(R u15 Z759 15)⟩,⟨Z1655,Z5191,Z1655,Z1655⟩,⟨(R u102 Z2782 102),Z6042,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3615,(R Z6892 u99 99),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33252 ok33252)
