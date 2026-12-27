import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s35589 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 747678904554258444) (lf 57349)) (node (lf 10773348927598900822020) (lf 927847087293972544) (lf 9003002001051137835064) (lf 10773348927598900822020)) (node (lf 129206509461643) (lf 9298239976024551850036) (lf 129206509461643) (lf 129206509461643)) (node (lf 8255266891) (lf 122608834625572) (lf 8255266891) (lf 8255266891))) (node (node (lf 1122437) (lf 3244381) (lf 747678906030800916) (lf 1122437)) (node (lf 102816619585683) (lf 1135026965952036954) (lf 9003056064037875679324) (lf 102816619585683)) (node (lf 8929206034056095482002) (lf 1008926176989364300) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676557187077582389300) (lf 882810542271004722) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10182981059645553156100) (lf 123158389719056) (lf 127550328487972) (lf 10182981059645553156100)) (node (lf 66524816023607) (lf 1008905283046899740) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357895706) (lf 860268901815189512) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615707) (lf 972885278027612228) (lf 8389615707) (lf 8389615707))) (node (node (lf 51131384569877) (lf 918841538044854318) (lf 972868784883204134) (lf 51131384569877)) (node (lf 581699) (lf 1116998268757737512) (lf 581699) (lf 581699)) (node (lf 942187) (lf 115461539381260) (lf 942187) (lf 942187)) (node (lf 17249018081) (lf 1098999263142862940) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1204363) (lf 3506497) (lf 91262283989004) (lf 1204363)) (node (lf 8486322024707295297670) (lf 927853686511222860) (lf 1098989367538040892) (lf 8486322024707295297670)) (node (lf 6241755149) (lf 8855301948771138011194) (lf 6241755149) (lf 6241755149)) (node (lf 2072805) (lf 134153237332004) (lf 2072805) (lf 2072805))) (node (node (lf 9887797112474236461060) (lf 3482023) (lf 9002812830075578630164) (lf 9887797112474236461060)) (node (lf 29140480991253) (lf 9297861653864642740240) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327403610133) (lf 9150566958536455831630) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121147479) (lf 122607895019576) (lf 8121147479) (lf 8121147479))) (node (node (lf 1761431) (lf 864780749122306076) (lf 107756703416356) (lf 1761431)) (node (lf 16711688377) (lf 9150449837458353291292) (lf 16711688377) (lf 16711688377)) (node (lf 51133398294605) (lf 882780300131205128) (lf 51133398294605) (lf 51133398294605)) (node (lf 14020102025499227619420) (lf 1004418178912763974) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 270359) (lf 819754099167117364) (lf 9003001991155533185062) (lf 270359)) (node (lf 1026932878448541828) (lf 123159932780584) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8929278100447367282850) (lf 81370236092436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 7748299118475156291592) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630814725) (lf 3195211) (lf 107756703416332) (lf 4630814725)) (node (lf 10994736874783047434250) (lf 123159128072270) (lf 8117477227315245695044) (lf 10994736874783047434250)) (node (lf 131405532717199) (lf 1008918479602548800) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911023) (lf 1004413778718703654) (lf 16040911023) (lf 16040911023))) (node (node (lf 9346855575561) (lf 3391869) (lf 7748515297854340235284) (lf 9346855575561)) (node (lf 134702322573461) (lf 927820693713305616) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215052822) (lf 1117024657037197396) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440393833) (lf 1099000916973879352) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14563844233) (lf 1116999920441557020) (lf 1044946171204288548) (lf 14563844233)) (node (lf 33539064504349) (lf 123155771981852) (lf 33539064504349) (lf 33539064504349)) (node (lf 121510733389981) (lf 1044940126038065160) (lf 121510733389981) (lf 121510733389981)) (node (lf 1007711) (lf 972888583004946506) (lf 1007711) (lf 1007711))) (node (node (lf 1826971) (lf 878307492667850806) (lf 990889780730888242) (lf 1826971)) (node (lf 13356277897) (lf 7084387492795500675124) (lf 13356277897) (lf 13356277897)) (node (lf 7047274567) (lf 1004411578487455764) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 6789149491433807593480) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3490133) (lf 1098993765584617484) (lf 11208351879)) (node (lf 1581201) (lf 138549404860500) (lf 9002956972751445442630) (lf 1581201)) (node (lf 47834460741651) (lf 1135030264285593664) (lf 47834460741651) (lf 47834460741651)) (node (lf 16443662547) (lf 107764957872170) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013707411) (lf 810737552788455440) (lf 8560280123490093989908) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 837755296490520604) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 189124053770324) (lf 12818571276) (lf 189124053770324) (lf 189124053770324)) (node (lf 141303956283625) (lf 120952655151164) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537361555) (lf 117660831105064) (lf 1044926379994726438) (lf 10537361555)) (node (lf 1564859) (lf 864790088797028392) (lf 1564859) (lf 1564859)) (node (lf 1843423) (lf 14965620748) (lf 1843423) (lf 1843423)) (node (lf 1958111) (lf 1044957723190165586) (lf 1958111) (lf 1958111))) (node (node (lf 1843361) (lf 878307492936286266) (lf 1098979471933276216) (lf 1843361)) (node (lf 58829174317131) (lf 927840484922605620) (lf 58829174317131) (lf 58829174317131)) (node (lf 66527500754985) (lf 1099000914557960212) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162411) (lf 990866690986704904) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 90119) (lf 3277113) (lf 990873288056143884) (lf 90119)) (node (lf 30239724199943) (lf 963877535526600768) (lf 945863679390810172) (lf 30239724199943)) (node (lf 8634004080183119200394) (lf 9150449851752004452406) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2056427) (lf 115461539381284) (lf 2056427) (lf 2056427))) (node (node (lf 2885787659) (lf 3162467) (lf 8117315071340380995604) (lf 2885787659)) (node (lf 8929061901273753084066) (lf 136354475827320) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48933972369429) (lf 9298276018015710412876) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905641320629) (lf 1004411580500721714) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10537312389) (lf 1116999919636250640) (lf 891810587452260388) (lf 10537312389)) (node (lf 66524279119913) (lf 6863008536317934354460) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510733439131) (lf 74773166325768) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599019) (lf 1004423676336767044) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736280076) (lf 107214061338670) (lf 7453367402570055188518) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 123158993141800) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 118753631862796) (lf 1990885) (lf 1990885)) (node (lf 17248821441) (lf 1099005867393450088) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597587) (lf 3195205) (lf 882796790993436684) (lf 1597587)) (node (lf 31338833174537) (lf 981896882039767116) (lf 1098993765584617532) (lf 31338833174537)) (node (lf 14832738507) (lf 1008918479199895610) (lf 14832738507) (lf 14832738507)) (node (lf 1957999) (lf 860285396503117862) (lf 1957999) (lf 1957999))) (node (node (lf 5301985295) (lf 3309941) (lf 7969822183543728963604) (lf 5301985295)) (node (lf 33538930286613) (lf 7084360451406527102992) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327135043605) (lf 1135030265225117774) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 891817741928415288) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642887) (lf 927831143905607708) (lf 120952453562404) (lf 14429642887)) (node (lf 33539064422427) (lf 8043699236229295472668) (lf 33539064422427) (lf 33539064422427)) (node (lf 51133398229021) (lf 1004411577682149384) (lf 51133398229021) (lf 51133398229021)) (node (lf 14020088513050675216444) (lf 990900782491205702) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 188431) (lf 918841538447507508) (lf 107756703416362) (lf 188431)) (node (lf 12027664488512300269574) (lf 1135043453861691432) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047258149) (lf 122605478952980) (lf 7047258149) (lf 7047258149)) (node (lf 3178765) (lf 747672307484622856) (lf 3178765) (lf 3178765)))) (node (node (node (lf 107762072748165) (lf 3490127) (lf 134148203708428) (lf 107762072748165)) (node (lf 61026049810471) (lf 1117005968225271886) (lf 8117513256112264724548) (lf 61026049810471)) (node (lf 1071978770998050958) (lf 7896134310629814681664) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1657395039200723048) (lf 972868785353195558) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731956873) (lf 3539325) (lf 9002893894868871446548) (lf 9731956873)) (node (lf 1098979476296319124) (lf 963849490866536464) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804250415255) (lf 9298140915524447191126) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528305946681) (lf 108864469516348) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14564139169) (lf 98966985670696) (lf 1098993765584617508) (lf 14564139169)) (node (lf 68723839311925) (lf 1008923974744850460) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103322218653) (lf 1098953083654496264) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105595) (lf 1004423676739420234) (lf 2105595) (lf 2105595))) (node (node (lf 1564815) (lf 107214598209590) (lf 9002893911361545863218) (lf 1564815)) (node (lf 15638143173) (lf 9150422829054728552500) (lf 15638143173) (lf 15638143173)) (node (lf 16040927463) (lf 1004418175557320724) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 8560036922513145774088) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3178841) (lf 747678904554389524) (lf 13356032135)) (node (lf 131954281660560) (lf 123159665205334) (lf 9002956974950468698186) (lf 131954281660560)) (node (lf 102157552558725185994768402) (lf 8043708269816829296716) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315731) (lf 122608834625578) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013756563) (lf 878304191582781456) (lf 801731996492808228) (lf 12013756563)) (node (lf 135802102669463) (lf 123155771621404) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711885015) (lf 105015306608690) (lf 16711885015) (lf 16711885015)) (node (lf 136905641238713) (lf 134155384815676) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12550627475) (lf 15033983016) (lf 7453286337776762372134) (lf 12550627475)) (node (lf 35738222010401) (lf 837769590141796392) (lf 35738222010401) (lf 35738222010401)) (node (lf 141302345474265) (lf 122607894986764) (lf 141302345474265) (lf 141302345474265)) (node (lf 2105473) (lf 990910678095855704) (lf 2105473) (lf 2105473))) (node (node (lf 303139) (lf 927848738104918074) (lf 8117450199120411656248) (lf 303139)) (node (lf 99740291233317385855918146) (lf 123157382594612) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 108807751488355205487820840) (lf 14965620772) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326251) (lf 8117450172732132589576) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 4026826764) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 123158390112320) (lf 1098986069003108412) (lf 88859811120685952352403462)) (node (lf 5167996997) (lf 123157516812342) (lf 5167996997) (lf 5167996997)) (node (lf 16980467917) (lf 118753631862820) (lf 16980467917) (lf 16980467917))) (node (node (lf 13624369291) (lf 3178857) (lf 882786895388819476) (lf 13624369291)) (node (lf 1482805) (lf 1135039058432458864) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 1080977167783460942) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641205941) (lf 972882534818578482) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 810733704834072708) (lf 783715955829489692) (lf 1044932977064558628) (lf 810733704834072708)) (node (lf 12416639157) (lf 1008908581581832220) (lf 12416639157) (lf 12416639157)) (node (lf 120410684874907) (lf 105012487602184) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 1098986074036666436) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506840682645) (lf 981891932828155950) (lf 8560172046994641551398) (lf 121506840682645)) (node (lf 55531042086981) (lf 1135020364117164072) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 122610311200780) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 828737101985054728) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 1098969576328445964) (lf 1409359877)) (node (lf 57728185999397) (lf 1080976073842098252) (lf 1044956066809086012) (lf 57728185999397)) (node (lf 5302214727) (lf 1135009369000935482) (lf 5302214727) (lf 5302214727)) (node (lf 7449960495) (lf 1004403883113906214) (lf 7449960495) (lf 7449960495))) (node (node (lf 13892722831) (lf 3408249) (lf 909808493555843092) (lf 13892722831)) (node (lf 64325255864341) (lf 9150395787665754980368) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 981902372551442516) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 972882535221231672) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563860629) (lf 963877533110681628) (lf 945863679390810148) (lf 14563860629)) (node (lf 138001260109979) (lf 9298077833243826683932) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718556701) (lf 945830694914506760) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050869) (lf 1044943972181205062) (lf 17249050869) (lf 17249050869))) (node (node (lf 1319067) (lf 981891933230809140) (lf 134148203708458) (lf 1319067)) (node (lf 15503843527) (lf 9297969756748374245422) (lf 15503843527) (lf 15503843527)) (node (lf 1908965) (lf 105013293056020) (lf 1908965) (lf 1908965)) (node (lf 3408145) (lf 74770817515528) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617319431) (lf 3293521) (lf 990899676335603724) (lf 2617319431)) (node (lf 11745419407) (lf 117660831105108) (lf 8560262135479863541828) (lf 11745419407)) (node (lf 5302231057) (lf 9298086860234290741312) (lf 5302231057) (lf 5302231057)) (node (lf 2105585) (lf 1044940128051331110) (lf 2105585) (lf 2105585))) (node (node (lf 3422724115) (lf 3506559) (lf 7969903248337021779988) (lf 3422724115)) (node (lf 31339772796967) (lf 1008923973939544080) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571222) (lf 9150666042126304673878) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445950812216) (lf 122609103093820) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 972878685320429716) (lf 107214866432040) (lf 1044956066809085988) (lf 972878685320429716)) (node (lf 11658900736126696767540) (lf 1117015863360159772) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1135030266232520860) (lf 122605478772748) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105535) (lf 1098989367538212938) (lf 2105535) (lf 2105535))) (node (node (lf 4362346525) (lf 123157517459510) (lf 9002983983354093436978) (lf 4362346525)) (node (lf 127557845958852) (lf 1008911881727377460) (lf 127557845958852) (lf 127557845958852)) (node (lf 16040911047) (lf 990896931314827284) (lf 16040911047) (lf 16040911047)) (node (lf 3260709) (lf 9002812823478508863496) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1188959098322862084) (lf 3293529) (lf 81367887282196) (lf 1188959098322862084)) (node (lf 92487031319406406334308386) (lf 1135024764781297750) (lf 8117540285406610391122) (lf 92487031319406406334308386)) (node (lf 133605361377491) (lf 963882476215369804) (lf 133605361377491) (lf 133605361377491)) (node (lf 2007157) (lf 122610042732586) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 918841536031588368) (lf 909818389160312868) (lf 1220629)) (node (lf 9076653869361651925142) (lf 6862972507520915324956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843417) (lf 108864469721158) (lf 1843417) (lf 1843417)) (node (lf 136904835801273) (lf 909834889686761540) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14698373275) (lf 136352529055784) (lf 7231952430489609371686) (lf 14698373275)) (node (lf 96718788228421268288241696) (lf 1116992771199516712) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9445746397716005191840) (lf 107764957872140) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658034801) (lf 1044953867785855064) (lf 8658034801) (lf 8658034801))) (node (node (lf 1368227) (lf 123157785894970) (lf 7969903268128231079992) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 1008923976355463220) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175145191) (lf 122607894986788) (lf 16175145191) (lf 16175145191)) (node (lf 3506479) (lf 8117513223126915891208) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 118753161674764) (lf 1597573)) (node (lf 819750800901554310) (lf 1116999922857476160) (lf 945866977925742652) (lf 819750800901554310)) (node (lf 42336231399437) (lf 1008926175512969270) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980517069) (lf 122610311200804) (lf 16980517069) (lf 16980517069))) (node (node (lf 81000833945388945089052676) (lf 3285391) (lf 7305712375291212873748) (lf 81000833945388945089052676)) (node (lf 64325255864371) (lf 6641530507245635469328) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672078421) (lf 1008923978100293710) (lf 64327672078421) (lf 64327672078421)) (node (lf 1117027414004498612) (lf 1044957721042681906) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5838921751) (lf 819744752848519196) (lf 972878680487821348) (lf 5838921751)) (node (lf 16711622839) (lf 7600923335263932383260) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675162) (lf 105012487749640) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298289549712696230074) (lf 909835982755938374) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 120957017759898) (lf 1080971124630487086) (lf 9002956955159259398182) (lf 120957017759898)) (node (lf 11953940565910645915652) (lf 136347495596072) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925315) (lf 134153237331980) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 1044909887320064008) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483134469) (lf 3260743) (lf 945857082320945164) (lf 2483134469)) (node (lf 10920940896786378440712) (lf 113260637093966) (lf 8117459212916736180292) (lf 10920940896786378440712)) (node (lf 43435743043599) (lf 9298239979323086733370) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194319) (lf 882796792805621798) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706439) (lf 3539321) (lf 1044916484390223892) (lf 13892706439)) (node (lf 64324987297813) (lf 9298023783451228373008) (lf 64324987297813) (lf 64324987297813)) (node (lf 47834326425623) (lf 1117012562409111636) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781943) (lf 1044940129259290680) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805747849) (lf 123158389817372) (lf 972886377069330468) (lf 10805747849)) (node (lf 137451705688218) (lf 1008919576698273820) (lf 137451705688218) (lf 137451705688218)) (node (lf 123709890977997) (lf 1004421473286946824) (lf 123709890977997) (lf 123709890977997)) (node (lf 1153060609606975708) (lf 1098987168514957382) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1826977) (lf 1116999922052169780) (lf 9002839868166017318962) (lf 1826977)) (node (lf 127008023109831) (lf 6863008549512073887796) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876165) (lf 882786897200971796) (lf 1876165) (lf 1876165)) (node (lf 3195157) (lf 990866690986508296) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9597689991) (lf 3227987) (lf 972888576092618764) (lf 9597689991)) (node (lf 1581231) (lf 15033983060) (lf 9003056050843736145988) (lf 1581231)) (node (lf 184723188580368) (lf 8043744292016778559552) (lf 184723188580368) (lf 184723188580368)) (node (lf 7986896947) (lf 1098969576328912934) (lf 7986896947) (lf 7986896947))) (node (node (lf 5570256915) (lf 878287698908119056) (lf 8560235087493820203028) (lf 5570256915)) (node (lf 65424633258023) (lf 1080987065535823888) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526426882133) (lf 1135030266030424154) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775554793) (lf 118760074313788) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1269787) (lf 112163272884264) (lf 91263491981350) (lf 1269787)) (node (lf 516155) (lf 864786790262095912) (lf 516155) (lf 516155)) (node (lf 1826911) (lf 105014500835340) (lf 1826911) (lf 1826911)) (node (lf 2056383) (lf 1004421478253002834) (lf 2056383) (lf 2056383))) (node (node (lf 12953329821) (lf 1116992774085738550) (lf 909828284765143096) (lf 12953329821)) (node (lf 127557845958792) (lf 918833285667848244) (lf 127557845958792) (lf 127557845958792)) (node (lf 15503777959) (lf 1044916484390510612) (lf 15503777959) (lf 15503777959)) (node (lf 3309863) (lf 8117396129536604045320) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188972292932182020) (lf 3440987) (lf 990873288056274964) (lf 1188972292932182020)) (node (lf 100617462112403) (lf 1080983768276009050) (lf 9003056058540317540434) (lf 100617462112403)) (node (lf 1089990970954113218) (lf 8043744298613848326220) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867093) (lf 860288695843356722) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182836931262867980292) (lf 107212048072720) (lf 1098969576328445988) (lf 10182836931262867980292)) (node (lf 35737953558581) (lf 7527082315773431414812) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398278219) (lf 127556167467103) (lf 51133398278219) (lf 51133398278219)) (node (lf 9187586568371679461560) (lf 945863680263340100) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 33537319477261) (lf 837765199141748782) (lf 882796790993616934) (lf 33537319477261)) (node (lf 17248559289) (lf 1135009369000722472) (lf 17248559289) (lf 17248559289)) (node (lf 876645) (lf 108858027065356) (lf 876645) (lf 876645)) (node (lf 17249050865) (lf 1099000919121363032) (lf 17249050865) (lf 17249050865))) (node (node (lf 10773132748219717271556) (lf 1135009371618508858) (lf 9002956965054864048184) (lf 10773132748219717271556)) (node (lf 129207314784459) (lf 1080987067951743028) (lf 129207314784459) (lf 129207314784459)) (node (lf 1117024664621465828) (lf 107758515421220) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3277107) (lf 8560280116893024223240) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 90117) (lf 3473719) (lf 81367887151116) (lf 90117)) (node (lf 1368103) (lf 927848738507571264) (lf 9003056044246666379320) (lf 1368103)) (node (lf 129207314768011) (lf 9298276004821570879540) (lf 129207314768011) (lf 129207314768011)) (node (lf 8255266859) (lf 111063492804644) (lf 8255266859) (lf 8255266859))) (node (node (lf 1187977) (lf 3277149) (lf 7231871355800711905300) (lf 1187977)) (node (lf 133603213631667) (lf 131956429054064) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133264076883) (lf 1080987069562355788) (lf 51133264076883) (lf 51133264076883)) (node (lf 112434528969722038816768052) (lf 882803389875388466) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10537312403) (lf 1080953530431176720) (lf 828760191729549348) (lf 10537312403)) (node (lf 66524279136297) (lf 8855247889082935050268) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825607806998102042) (lf 666607518017028104) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389615675) (lf 1004421477313478724) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569869) (lf 927837191689322542) (lf 990883183661121574) (lf 51131384569869)) (node (lf 614467) (lf 1135012667535654952) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 115455096930316) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018049) (lf 1099000919389798492) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1335435) (lf 3522881) (lf 801731996492808204) (lf 1335435)) (node (lf 31338833174565) (lf 112155823800355) (lf 972892974139195452) (lf 31338833174565)) (node (lf 51132458639373) (lf 9150449853951027707962) (lf 51132458639373) (lf 51132458639373)) (node (lf 1876173) (lf 134148203995172) (lf 1876173) (lf 1876173))) (node (node (lf 1171471) (lf 3539313) (lf 828743699323617300) (lf 1171471)) (node (lf 64324987412517) (lf 918813493921382416) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327672045637) (lf 9298140911126400680014) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147447) (lf 882810542673657912) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 878307490923020316) (lf 108856349261860) (lf 12282159251)) (node (lf 1116998273120780468) (lf 9298023790048298139676) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 68725718605909) (lf 1004410478170505224) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020102025499227619388) (lf 972886383981690950) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 778273) (lf 878304193998700596) (lf 9003056034351061729318) (lf 778273)) (node (lf 1630279) (lf 131956428636200) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 122605478903828) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 8117233999950018412552) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000343173) (lf 3244363) (lf 108856349261836) (lf 10000343173)) (node (lf 10994736881380117200906) (lf 123159128334414) (lf 8560199085085080240196) (lf 10994736881380117200906)) (node (lf 131405532684431) (lf 9150503900445091135552) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040714415) (lf 945860936248999974) (lf 16040714415) (lf 16040714415))) (node (node (lf 18143082815497) (lf 3416479) (lf 7969876226739257507860) (lf 18143082815497)) (node (lf 134702591025301) (lf 7896134284241535614992) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748167) (lf 1135039055815114836) (lf 119311441748167) (lf 119311441748167)) (node (lf 70926621122665) (lf 107764957872188) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14564139157) (lf 1134996726765027356) (lf 1098989367538040868) (lf 14564139157)) (node (lf 68723570860085) (lf 1080949679992766492) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053766813) (lf 1044909887320743944) (lf 139103053766813) (lf 139103053766813)) (node (lf 974943) (lf 972888576562495562) (lf 974943) (lf 974943))) (node (node (lf 1237135) (lf 918834390481076278) (lf 1044932977064640562) (lf 1237135)) (node (lf 15638143175) (lf 7527109350565335220276) (lf 15638143175) (lf 15638143175)) (node (lf 7047274535) (lf 909808494965243924) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 747672308961034248) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355835527) (lf 3408215) (lf 990910671452045324) (lf 13355835527)) (node (lf 1974465) (lf 138551552344148) (lf 9003002008747719229510) (lf 1974465)) (node (lf 63228026216531) (lf 9298239982621621616704) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662515) (lf 107758515421226) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161191059) (lf 878300893047848976) (lf 9003001981259928535060) (lf 14161191059)) (node (lf 101717107957927) (lf 864776894657396764) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272279) (lf 122605479125012) (lf 15101272279) (lf 15101272279)) (node (lf 141303956283609) (lf 127556167467068) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10537361547) (lf 119857706909736) (lf 1098969576328478758) (lf 10537361547)) (node (lf 1564855) (lf 918833285130780712) (lf 1564855) (lf 1564855)) (node (lf 1827035) (lf 105015306240012) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 1098993770618060882) (lf 1958079) (lf 1958079))) (node (node (lf 15100813457) (lf 918836589504331834) (lf 7453367412465659838520) (lf 15100813457)) (node (lf 58829979623499) (lf 8043708256622689763380) (lf 58829979623499) (lf 58829979623499)) (node (lf 66528037642341) (lf 105014500835364) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244331) (lf 1044909887320457224) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155655) (lf 3359035) (lf 1098959680723648524) (lf 155655)) (node (lf 56628540203047) (lf 981890282822516800) (lf 972885277557686332) (lf 56628540203047)) (node (lf 8634058123378647646346) (lf 927841584434233398) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1925323) (lf 115455096930340) (lf 1925323) (lf 1925323))) (node (node (lf 5033271307) (lf 3260771) (lf 8560036929110215540756) (lf 5033271307)) (node (lf 8929043885775664726162) (lf 138553498820732) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51132995625029) (lf 963883575726997582) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664576181) (lf 1004413779524010034) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12147990677) (lf 1134996725959720976) (lf 945853783786012708) (lf 12147990677)) (node (lf 66524816023593) (lf 7084387479601361141788) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733373595) (lf 122604673597448) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599003) (lf 1044942878508122180) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663780156267462668) (lf 963865988708352046) (lf 7748515307749944885286) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 1117004865827602472) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 122610042732556) (lf 1876163) (lf 1876163)) (node (lf 9482761497348356702400) (lf 666607512983797768) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 909818389160312844) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 123158993854540) (lf 990910671452045372) (lf 57728185999399)) (node (lf 14832738501) (lf 9298077849736501100602) (lf 14832738501) (lf 14832738501)) (node (lf 7584211051) (lf 801731999512805414) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731956875) (lf 3342709) (lf 9002839851673342902292) (lf 9731956875)) (node (lf 64325524332597) (lf 810727103401459728) (lf 64325524332597) (lf 64325524332597)) (node (lf 102762974726248130400632900) (lf 9150666037728258162766) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130803) (lf 1004411580903374904) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429905047) (lf 927848736091652124) (lf 127550328635428) (lf 14429905047)) (node (lf 67624059232299) (lf 1008918477186629660) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725718605853) (lf 909832137216704520) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025498824769596) (lf 990900776048754758) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 778263) (lf 107214463991860) (lf 111055640952874) (lf 778263)) (node (lf 12027736546106338197510) (lf 6862999539014284247086) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852564549) (lf 860285395295158292) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 74769609555976) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3178833) (lf 909834881834975244) (lf 1105927)) (node (lf 11142328850567594852390) (lf 1117005970372755534) (lf 8560235113882099269700) (lf 11142328850567594852390)) (node (lf 1071978770998018190) (lf 8043708263219759530048) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194345) (lf 1004421475300212774) (lf 16175194345) (lf 16175194345))) (node (node (lf 87970662170760) (lf 3359103) (lf 7969885233938512265236) (lf 87970662170760)) (node (lf 134152566751380) (lf 123154966675472) (lf 134152566751380) (lf 134152566751380)) (node (lf 135804116164807) (lf 1080987070233444438) (lf 135804116164807) (lf 135804116164807)) (node (lf 66527500640313) (lf 108858027065404) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14564139145) (lf 100066497314856) (lf 990910671452045348) (lf 14564139145)) (node (lf 68723839311901) (lf 1008926173768138780) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053652125) (lf 1099000913752653832) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105591) (lf 1044946177043005514) (lf 2105591) (lf 2105591))) (node (node (lf 1826959) (lf 963877534855512118) (lf 7748542335944778924082) (lf 1826959)) (node (lf 14564237449) (lf 9297996781644673400884) (lf 14564237449) (lf 14564237449)) (node (lf 16577798375) (lf 972882532805312532) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 9002758780282980319240) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7305658333200028598407) (lf 3211609) (lf 81366679322644) (lf 7305658333200028598407)) (node (lf 1466419) (lf 1080981569252753494) (lf 8117540281008563880010) (lf 1466419)) (node (lf 102158438002440724053245970) (lf 1008919579919499340) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 122609640030250) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161240211) (lf 864780748316999696) (lf 828753594659684388) (lf 14161240211)) (node (lf 135801968418983) (lf 1116978477548240924) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777879) (lf 12818571324) (lf 1777879) (lf 1777879)) (node (lf 136905641107641) (lf 891820491177246788) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14698111123) (lf 131952334995496) (lf 8560090982201348735014) (lf 14698111123)) (node (lf 70922862567481) (lf 864791188308672552) (lf 70922862567481) (lf 70922862567481)) (node (lf 123709890961569) (lf 12818284556) (lf 123709890961569) (lf 123709890961569)) (node (lf 8658067577) (lf 990910671653404760) (lf 8658067577) (lf 8658067577))) (node (node (lf 319523) (lf 963877535123947578) (lf 8560172056890246201400) (lf 319523)) (node (lf 99739700883462732043010058) (lf 1080962874132299828) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282160193960349040680) (lf 105015306240036) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3359023) (lf 8560172030501967134728) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 107756703219724) (lf 1138821)) (node (lf 100617059360903) (lf 1080969474624847936) (lf 909835981346619452) (lf 100617059360903)) (node (lf 6241755211) (lf 1116992771199762486) (lf 6241755211) (lf 6241755211)) (node (lf 2072811) (lf 122610042732580) (lf 2072811) (lf 2072811))) (node (node (lf 111061010333835) (lf 3211625) (lf 1098959680723828756) (lf 111061010333835)) (node (lf 33538930286643) (lf 1135039060579942512) (lf 33538930286643) (lf 33538930286643)) (node (lf 46734814781461) (lf 1117005965339295822) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982863588) (lf 990896933328093234) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1237015) (lf 878297595318222876) (lf 1098976173398310948) (lf 1237015)) (node (lf 136901614297269) (lf 8855274910680699322396) (lf 136901614297269) (lf 136901614297269)) (node (lf 138003407855771) (lf 860285394489851912) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250203) (lf 1098986069003329604) (lf 16846250203) (lf 16846250203))) (node (node (lf 87971467575444) (lf 123156980588590) (lf 9002893904764476096550) (lf 87971467575444)) (node (lf 11953940565911115702338) (lf 117653516222504) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1892547) (lf 127556167467020) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 74770817318920) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 97860561813516) (lf 2483101701)) (node (lf 57727112224777) (lf 1117004870861127756) (lf 1098999263142838332) (lf 57727112224777)) (node (lf 7449731147) (lf 8043744288718243676218) (lf 7449731147) (lf 7449731147)) (node (lf 7449731119) (lf 105014501015590) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222795) (lf 3424633) (lf 945837291111677972) (lf 11745222795)) (node (lf 33538661720085) (lf 9297969740255699828752) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106587207) (lf 123159664312404) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 1004421476508172344) (lf 16577880279) (lf 16577880279))) (node (node (lf 12416376969) (lf 981874339434151964) (lf 972885277557686308) (lf 12416376969)) (node (lf 104466155454618) (lf 927827290783072284) (lf 104466155454618) (lf 104466155454618)) (node (lf 68725718491165) (lf 1004418174752014344) (lf 68725718491165) (lf 68725718491165)) (node (lf 141304224719069) (lf 1044957722384859206) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1319063) (lf 123157383241780) (lf 972885277557686314) (lf 1319063)) (node (lf 13893165191) (lf 123156979941422) (lf 13893165191) (lf 13893165191)) (node (lf 16443580645) (lf 81370236289044) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 882780298319003656) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764803079) (lf 3342673) (lf 1044942872669356044) (lf 4764803079)) (node (lf 16040452263) (lf 119857706909780) (lf 9002983993249698086980) (lf 16040452263)) (node (lf 7583948817) (lf 123158187900992) (lf 7583948817) (lf 7583948817)) (node (lf 1990771) (lf 1044926379995160614) (lf 1990771) (lf 1990771))) (node (node (lf 5570207763) (lf 3539327) (lf 9002920916466635718676) (lf 5570207763)) (node (lf 31339772698647) (lf 9150548910053085855760) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061472918) (lf 9298239994716249522262) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643491687329514818043960) (lf 115461539381308) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 972878684649324680) (lf 105564055535656) (lf 1098999263142838308) (lf 972878684649324680)) (node (lf 11658900734477227950108) (lf 1135030261869674524) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 9298167940976811278492) (lf 12818087948) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2056439) (lf 1099000918181838922) (lf 2056439) (lf 2056439))) (node (node (lf 4362346513) (lf 123158390030390) (lf 9003001997752602951730) (lf 4362346513)) (node (lf 118760544960648) (lf 8855301945472603127860) (lf 118760544960648) (lf 118760544960648)) (node (lf 16040911015) (lf 990873288258060308) (lf 16040911015) (lf 16040911015)) (node (lf 3309861) (lf 828737102253850632) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740061023700435124228) (lf 3342681) (lf 882786895388770324) (lf 9740061023700435124228)) (node (lf 92487031301390908245950482) (lf 1135024766928781398) (lf 9002984000946279481426) (lf 92487031301390908245950482)) (node (lf 120410953375891) (lf 981896874993287244) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528306159701) (lf 122610311200810) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 46731190509587) (lf 927831143100301328) (lf 972868784883023908) (lf 46731190509587)) (node (lf 9076653869361651826838) (lf 6715425576528734748700) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950553) (lf 122609640030271) (lf 16711950553) (lf 16711950553)) (node (lf 9445854497302812360920) (lf 909834883244310596) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8043618171440365453450) (lf 138549404860456) (lf 7969822193439333613606) (lf 8043618171440365453450)) (node (lf 11806492703664705601568) (lf 864793387331960872) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1153045214564941984) (lf 107758515421196) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034753) (lf 1044957723592818776) (lf 8658034753) (lf 8658034753))) (node (node (lf 1466531) (lf 123158390063162) (lf 8117477220718175928376) (lf 1466531)) (node (lf 120410416455883) (lf 9150548929844295155764) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712016103) (lf 12818284580) (lf 16712016103) (lf 16712016103)) (node (lf 3522863) (lf 9002956938666584981512) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 120952453365772) (lf 1138823)) (node (lf 1035927981531652258) (lf 1135012670153392192) (lf 972888576092618812) (lf 1035927981531652258)) (node (lf 51132458688525) (lf 7600923351756606799930) (lf 51132458688525) (lf 51132458688525)) (node (lf 2072817) (lf 127556167467044) (lf 2072817) (lf 2072817))) (node (node (lf 9887797105876965343236) (lf 3375473) (lf 7748434233061047418900) (lf 9887797105876965343236)) (node (lf 33538661834789) (lf 7084252365015470014480) (lf 33538661834789) (lf 33538661834789)) (node (lf 51133264076821) (lf 9150548944137946316878) (lf 51133264076821) (lf 51133264076821)) (node (lf 1135041812513980596) (lf 1098983324385181746) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237139) (lf 878301993364799516) (lf 990893079265738788) (lf 1237139)) (node (lf 12953526453) (lf 864776895999770652) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956933029609626) (lf 74773166522376) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 1004413780866187334) (lf 2072701) (lf 2072701))) (node (node (lf 120956816408724) (lf 1116988376039227438) (lf 8117540261217354580006) (lf 120956816408724)) (node (lf 97926681115943859833552900) (lf 138546787287080) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 134148203995148) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 666607514057605128) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 990893079265738764) (lf 4630618117)) (node (lf 32438747488267) (lf 113262784577614) (lf 9002902928456405270596) (lf 32438747488267)) (node (lf 100949364644899552838074382) (lf 9298276008120105762874) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943823) (lf 1004410480183771174) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892968591) (lf 3187075) (lf 1098959680723976212) (lf 13892968591)) (node (lf 93091568025198314593337364) (lf 7600977371862391160848) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 131956428636244) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577650871) (lf 1044957721445335096) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416458901) (lf 1080953531236483100) (lf 1098987168514752548) (lf 12416458901)) (node (lf 35738222026805) (lf 9150512887853136592924) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218715) (lf 990896930509520904) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056891) (lf 1099000917913403462) (lf 1056891) (lf 1056891))) (node (node (lf 1269911) (lf 1135006073083625524) (lf 882803388063383602) (lf 1269911)) (node (lf 8486466157489704943750) (lf 7084369478396991160372) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443547845) (lf 1004410478975811604) (lf 16443547845) (lf 16443547845)) (node (lf 3277077) (lf 1044909887320260616) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134560903) (lf 3277139) (lf 990902974870536204) (lf 10134560903)) (node (lf 1433745) (lf 131952334995540) (lf 7748542346939895201862) (lf 1433745)) (node (lf 1728595) (lf 1008923977160769600) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 1099000915765919782) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570453523) (lf 89619861667856) (lf 9002956945263654748180) (lf 5570453523)) (node (lf 93694038668630720082395158) (lf 1117015862554853392) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1549304248486510676) (lf 1117024664016584816) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 136905775554745) (lf 118753631862844) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3959660571) (lf 113260637044776) (lf 882796790993469478) (lf 3959660571)) (node (lf 516151) (lf 123156979630120) (lf 516151) (lf 516151)) (node (lf 778331) (lf 122606686879756) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 990907373118521426) (lf 2023663) (lf 2023663))) (node (node (lf 15100813469) (lf 1135007172595253302) (lf 972878680487854136) (lf 15100813469)) (node (lf 127557845942408) (lf 1008918478797242420) (lf 127557845942408) (lf 127557845942408)) (node (lf 9076870068535266164902) (lf 1044957719029415956) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326247) (lf 8560117987306438590472) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9731907719) (lf 3473755) (lf 1044916484390027284) (lf 9731907719)) (node (lf 133602945179827) (lf 1080983770423492698) (lf 8560280160873489334360) (lf 133602945179827)) (node (lf 981902380672499858) (lf 1008923977966075980) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727597867061) (lf 1004403883919212594) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182981046450943836164) (lf 963877532305375248) (lf 4026875940) (lf 10182981046450943836164)) (node (lf 31339772813353) (lf 810733700471226396) (lf 31339772813353) (lf 31339772813353)) (node (lf 67626206978123) (lf 134153237332063) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445854497302006923448) (lf 1004418178778546244) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 51129505521677) (lf 864786796906020910) (lf 891803990382575654) (lf 51129505521677)) (node (lf 1153027620231119008) (lf 918839882200645672) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 942181) (lf 122608834625548) (lf 942181) (lf 942181)) (node (lf 17249050849) (lf 1044956072647655516) (lf 17249050849) (lf 17249050849))) (node (node (lf 10773348927599102173218) (lf 1135014320964337722) (lf 8117540271112959230008) (lf 10773348927599102173218)) (node (lf 120410282221707) (lf 1117015864970772532) (lf 120410282221707) (lf 120410282221707)) (node (lf 1925227) (lf 122608700391460) (lf 1925227) (lf 1925227)) (node (lf 3309875) (lf 9003001974662858768392) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 155653) (lf 3506487) (lf 882786895388639244) (lf 155653)) (node (lf 30239724216359) (lf 105564055699520) (lf 891820483057057852) (lf 30239724216359)) (node (lf 8634058124478226456770) (lf 8855274924974350483510) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7181262891) (lf 111057050353700) (lf 7181262891) (lf 7181262891))) (node (node (lf 1138699) (lf 3318163) (lf 7748380189865518874644) (lf 1138699)) (node (lf 133602945163411) (lf 131956429316208) (lf 133602945163411) (lf 133602945163411)) (node (lf 48933972369477) (lf 1117015866581385292) (lf 48933972369477) (lf 48933972369477)) (node (lf 112434676543674628493180980) (lf 1004410480989077554) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12147925139) (lf 1080971122617221136) (lf 97860561813540) (lf 12147925139)) (node (lf 35737953542185) (lf 9150395794262824747036) (lf 35737953542185) (lf 35737953542185)) (node (lf 121510733439179) (lf 1004384089891045384) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255135803) (lf 990899682979577924) (lf 8255135803) (lf 8255135803))) (node (node (lf 85835946946058649289785356) (lf 927848737299611694) (lf 1044926379994873894) (lf 85835946946058649289785356)) (node (lf 680003) (lf 927853678659469352) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 122609640030220) (lf 1892581) (lf 1892581)) (node (lf 17248952545) (lf 1099005865245966440) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597579) (lf 3547567) (lf 828753594659684364) (lf 1597579)) (node (lf 22542605918217) (lf 112163272949836) (lf 990907372917112892) (lf 22542605918217)) (node (lf 121509793849541) (lf 9298023806540972556346) (lf 121509793849541) (lf 121509793849541)) (node (lf 2072781) (lf 134155384815652) (lf 2072781) (lf 2072781))) (node (node (lf 3154255887) (lf 3195253) (lf 7231952420594004721684) (lf 3154255887)) (node (lf 64324987412501) (lf 79170474672144) (lf 64324987412501) (lf 64324987412501)) (node (lf 51132995510293) (lf 1080987069696573518) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986896951) (lf 882806688410271800) (lf 7986896951) (lf 7986896951))) (node (node (lf 14429642899) (lf 918823944650850332) (lf 111055640952868) (lf 14429642899)) (node (lf 1531963) (lf 918820091528314908) (lf 1531963) (lf 1531963)) (node (lf 51133398294557) (lf 891817738707189768) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658288700) (lf 972886377539240006) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 221207) (lf 864790095440904244) (lf 97860561813546) (lf 221207)) (node (lf 47834057990151) (lf 136354475212840) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852597349) (lf 860278798225293332) (lf 7852597349) (lf 7852597349)) (node (lf 3293449) (lf 8559955857719852957704) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3260747) (lf 115454224334860) (lf 13221568645)) (node (lf 1433647) (lf 1080977171206242382) (lf 9002920942854914785348) (lf 1433647)) (node (lf 1071978770998051014) (lf 9298077853035035983936) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8855513644349823500462) (lf 1004418176765280294) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140957193) (lf 3441021) (lf 8117450179329202356244) (lf 1140957193)) (node (lf 101167217918100) (lf 8043708236831480463376) (lf 101167217918100) (lf 101167217918100)) (node (lf 135804250415315) (lf 1008926177660452950) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528306077785) (lf 107758515421244) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12416458889) (lf 1135014318951071772) (lf 972892974139195428) (lf 12416458889)) (node (lf 68723570860061) (lf 1134992876326518812) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218701) (lf 1044957718224109576) (lf 139103322218701) (lf 139103322218701)) (node (lf 909407) (lf 1004421477716131914) (lf 909407) (lf 909407))) (node (node (lf 1564823) (lf 918841538581725238) (lf 1098976173398392882) (lf 1564823)) (node (lf 14564253833) (lf 1008908583192444980) (lf 14564253833) (lf 14564253833)) (node (lf 7986798631) (lf 1004413777510744084) (lf 7986798631) (lf 7986798631)) (node (lf 3359007) (lf 7969741112153366380552) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 1098999263142838284) (lf 11208417415)) (node (lf 1974417) (lf 981902379597906006) (lf 7969939306820854759498) (lf 1974417)) (node (lf 50033618214931) (lf 9298276011418640646208) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880275) (lf 122608700391466) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 819744752043212816) (lf 9003056024455457079316) (lf 12013723795)) (node (lf 135802102669491) (lf 918820090991149084) (lf 135802102669491) (lf 135802102669491)) (node (lf 136904298930391) (lf 122606687084582) (lf 136904298930391) (lf 136904298930391)) (node (lf 141303956283577) (lf 127558314950716) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12550643867) (lf 119859854393384) (lf 801731997163995174) (lf 12550643867)) (node (lf 1564847) (lf 98961684070440) (lf 1564847) (lf 1564847)) (node (lf 1827031) (lf 122607492284428) (lf 1827031) (lf 1827031)) (node (lf 1827007) (lf 1098993765584724050) (lf 1827007) (lf 1827007))) (node (node (lf 15101075617) (lf 918841538850160698) (lf 7748515317645549535288) (lf 15101075617)) (node (lf 58829979639883) (lf 1008919578308886580) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129454227497) (lf 122606686879780) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260715) (lf 1098953083654209544) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 155659) (lf 3391803) (lf 91262015537164) (lf 155659)) (node (lf 56628540137479) (lf 981891934036115520) (lf 990899676335603772) (lf 56628540137479)) (node (lf 8634058124478159274122) (lf 7896134305132256542774) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943819) (lf 122609640030244) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033517067) (lf 3309923) (lf 9002758786880050085908) (lf 5033517067)) (node (lf 8929061900174174208146) (lf 138553499082876) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327672045651) (lf 981897974504915022) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028069) (lf 945860937054306354) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12147925125) (lf 1135014318145765392) (lf 972875381952888868) (lf 12147925125)) (node (lf 94300641436780481776877608) (lf 7527109337371195686940) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 138003542139035) (lf 860278797419986952) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980598971) (lf 1044942872669577284) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663781805736230924) (lf 963877534318641198) (lf 7969876236634862157862) (lf 85837127663781805736230924)) (node (lf 1728707) (lf 1135019264605519912) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 120959097602060) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 74769206706184) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3260741) (lf 990883183660941324) (lf 1089541)) (node (lf 57727112241161) (lf 123158994116684) (lf 1044953867785797692) (lf 57727112241161)) (node (lf 120960038027460) (lf 1008919578711539770) (lf 120960038027460) (lf 120960038027460)) (node (lf 7584211023) (lf 1004400584578973734) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956871) (lf 3252619) (lf 882786895388966932) (lf 9731956871)) (node (lf 31339638464533) (lf 7896017190651223769104) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 9298239990318203011150) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130791) (lf 1004413779926663224) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659209) (lf 89620667334684) (lf 134148203708452) (lf 10134659209)) (node (lf 94905178124558541550665754) (lf 8855355975473992138780) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556749) (lf 909801897895477256) (lf 68725718556749) (lf 68725718556749)) (node (lf 16980599029) (lf 1004423676470984774) (lf 16980599029) (lf 16980599029))) (node (node (lf 778255) (lf 963877534721294388) (lf 120952453562410) (lf 778255)) (node (lf 12027736550504384708614) (lf 1008905284254859310) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564517) (lf 1004400583371014164) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 801715503818375176) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1006706695) (lf 3211601) (lf 945863679390810124) (lf 1006706695)) (node (lf 11142328850567594852366) (lf 1135020366734786638) (lf 9002956971651933814852) (lf 11142328850567594852366)) (node (lf 8781650092016033906830) (lf 1008919579114192960) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974511) (lf 990896932522786854) (lf 1974511) (lf 1974511))) (node (node (lf 1204243) (lf 3383707) (lf 9002902902068126203924) (lf 1204243)) (node (lf 134152768102548) (lf 1134986279256752144) (lf 134152768102548) (lf 134152768102548)) (node (lf 9076798002144061571270) (lf 1117015867252473942) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445950943320) (lf 122608834625596) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 828750302433935496) (lf 107214597963816) (lf 1044953867785797668) (lf 828750302433935496)) (node (lf 68723570810909) (lf 9298140883638609985564) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135030266232520908) (lf 105013292728332) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2105583) (lf 1044946171204460618) (lf 2105583) (lf 2105583))) (node (node (lf 8191210140627507527822) (lf 981884785264377910) (lf 8117477217419641045042) (lf 8191210140627507527822)) (node (lf 15637979273) (lf 7527136372163099492404) (lf 15637979273) (lf 15637979273)) (node (lf 15638257863) (lf 972858889748545556) (lf 15638257863) (lf 15638257863)) (node (lf 3195173) (lf 882780298319052808) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3227993) (lf 801722100888141844) (lf 1122313)) (node (lf 32439284441139) (lf 1080981571400237142) (lf 9002983996548232970314) (lf 32439284441139)) (node (lf 102158438020455122562727954) (lf 9150512914241415659596) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 118760074313770) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161436819) (lf 878307490117713936) (lf 91263491948580) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 1134992876326158364) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885015) (lf 107764958093380) (lf 16711885015) (lf 16711885015)) (node (lf 141303956185273) (lf 891820484734795844) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550627467) (lf 131954482479144) (lf 9002812839971183280166) (lf 12550627467)) (node (lf 11806208975238779568160) (lf 100061195714600) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1153045214564942040) (lf 6375833612) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8658067569) (lf 1004423677678944344) (lf 8658067569) (lf 8658067569))) (node (node (lf 352291) (lf 981886984287633466) (lf 9002893914660080746552) (lf 352291)) (node (lf 99740291179273090748661770) (lf 1116991671688134708) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196222757368004648) (lf 122607492284452) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3440943) (lf 9002893888271801679880) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204357) (lf 3277117) (lf 111055640756236) (lf 1204357)) (node (lf 127005875364007) (lf 1080971125838446656) (lf 990900775847247932) (lf 127005875364007)) (node (lf 5167996941) (lf 8043744286519220420662) (lf 5167996941) (lf 5167996941)) (node (lf 1925325) (lf 120959097602084) (lf 1925325) (lf 1925325))) (node (node (lf 42333143965709) (lf 3309929) (lf 801722101559345172) (lf 42333143965709)) (node (lf 31339638579237) (lf 1135043456478969976) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135158293) (lf 1135020364117213262) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298276040563618513076) (lf 1004423675128807474) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3691175955) (lf 810737553593761820) (lf 101159096746020) (lf 3691175955)) (node (lf 12953526455) (lf 9150422815860589019164) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675210) (lf 860288693024784392) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 1099000917779185732) (lf 16846250171) (lf 16846250171))) (node (node (lf 990879889489084564) (lf 123158389964846) (lf 8117477210822571278374) (lf 990879889489084564)) (node (lf 11953868503918561476612) (lf 119852807913512) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1892515) (lf 127550328922124) (lf 1892515) (lf 1892515)) (node (lf 3227907) (lf 882780298318807048) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 882806686598234124) (lf 4630585349)) (node (lf 57728185999369) (lf 1135019267223158860) (lf 1099005860212703292) (lf 57728185999369)) (node (lf 7449731143) (lf 1008923976758116410) (lf 7449731143) (lf 7449731143)) (node (lf 16175194347) (lf 122606687060006) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892706443) (lf 3449251) (lf 972858889278554132) (lf 13892706443)) (node (lf 64325524299813) (lf 6863008529720864587792) (lf 64325524299813) (lf 64325524299813)) (node (lf 48934106587159) (lf 1080981565829988436) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577880247) (lf 990893079467360312) (lf 16577880247) (lf 16577880247))) (node (node (lf 14563860617) (lf 981891931620196380) (lf 990899676335603748) (lf 14563860617)) (node (lf 137451705688242) (lf 7896134290838605381660) (lf 137451705688242) (lf 137451705688242)) (node (lf 12839492372788973043788) (lf 972882532000006152) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 17249050845) (lf 1098987168514752575) (lf 17249050845) (lf 17249050845))) (node (node (lf 1319055) (lf 123158390014004) (lf 1099005860212703274) (lf 1319055)) (node (lf 15503909063) (lf 1008923975952810030) (lf 15503909063) (lf 15503909063)) (node (lf 15638241477) (lf 122605479100436) (lf 15638241477) (lf 15638241477)) (node (lf 3490065) (lf 909801896485879816) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764917767) (lf 3162451) (lf 1098986069003108364) (lf 4764917767)) (node (lf 16040452239) (lf 119859854393428) (lf 8560280149878373056580) (lf 16040452239)) (node (lf 7583932433) (lf 1116998268757901376) (lf 7583932433) (lf 7583932433)) (node (lf 7852679251) (lf 1044957720237375526) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422740499) (lf 10939293736) (lf 7969939277134040809492) (lf 3422740499)) (node (lf 65424767508519) (lf 9298122862643030704144) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798001593970114710) (lf 1080987070501879898) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445145505848) (lf 115455096930364) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 972878685320429704) (lf 107215269134376) (lf 1099005860212703268) (lf 972878685320429704)) (node (lf 1564735) (lf 9298239962830412316700) (lf 1564735) (lf 1564735)) (node (lf 1135028616763637916) (lf 6375637004) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2056431) (lf 972892981051457618) (lf 2056431) (lf 2056431))) (node (node (lf 1319069) (lf 1080963977066709046) (lf 9003056040948131495986) (lf 1319069)) (node (lf 127556637982856) (lf 9150449850652492824628) (lf 127556637982856) (lf 127556637982856)) (node (lf 16577781959) (lf 1004423673115541524) (lf 16577781959) (lf 16577781959)) (node (lf 3326245) (lf 7231952413996934955016) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1188972292462395396) (lf 3359067) (lf 945837291111481364) (lf 1188972292462395396)) (node (lf 92487031319405306755432466) (lf 123159933378650) (lf 8560280157574954451026) (lf 92487031319405306755432466)) (node (lf 133605092909203) (lf 123158993207372) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528306159669) (lf 127556167467050) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 46732801122323) (lf 927848735286345744) (lf 990883183660941348) (lf 46732801122323)) (node (lf 9076653868811560468630) (lf 6862999529118679597084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2040025) (lf 118760074371160) (lf 2040025) (lf 2040025)) (node (lf 9445854497302812360888) (lf 1004413780731969604) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1286173) (lf 810743601377476654) (lf 8117396146029278461990) (lf 1286173)) (node (lf 11806492703664705568800) (lf 102260219002920) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1153045214564909216) (lf 122608700391436) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8657969217) (lf 1098997069152944216) (lf 8657969217) (lf 8657969217))) (node (node (lf 29139809902597) (lf 1080966176089964602) (lf 7969939296925250109496) (lf 29139809902597)) (node (lf 129206509478091) (lf 1008926175378751540) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712016101) (lf 14965768228) (lf 16712016101) (lf 16712016101)) (node (lf 3162419) (lf 8117540244724680163336) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 127550328438796) (lf 1204359)) (node (lf 1035923583015338118) (lf 1135014321366990912) (lf 990902974870536252) (lf 1035923583015338118)) (node (lf 6241755205) (lf 864793388674187322) (lf 6241755205) (lf 6241755205)) (node (lf 1974477) (lf 127550328922148) (lf 1974477) (lf 1974477))) (node (node (lf 9887797112474236461066) (lf 3408241) (lf 7969795161945964691476) (lf 9887797112474236461066)) (node (lf 33538661834773) (lf 702640712344371216) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327403610181) (lf 9298122896727891165262) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135043461982748852) (lf 1099000916571226162) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1237127) (lf 837759151358033948) (lf 1044936275599491108) (lf 1237127)) (node (lf 136902151184565) (lf 1008911880116764700) (lf 136902151184565) (lf 136902151184565)) (node (lf 9224371956382669815962) (lf 122604673794056) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926889558077) (lf 945864786217418822) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 120957017759892) (lf 1135002774548742190) (lf 8560262118987189125158) (lf 120957017759892)) (node (lf 15369609413) (lf 981902372551442472) (lf 15369609413) (lf 15369609413)) (node (lf 1990851) (lf 134155384815628) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 666607515668217864) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 1044936275599491084) (lf 2483200005)) (node (lf 58827831894059) (lf 963883583041880142) (lf 7748542345840383574084) (lf 58827831894059)) (node (lf 131405532717255) (lf 918839882737614912) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943791) (lf 1004411579695415334) (lf 16040943791) (lf 16040943791))) (node (node (lf 7600842263877932630150) (lf 3219847) (lf 7305793440084505690132) (lf 7600842263877932630150)) (node (lf 101716973740181) (lf 918813494458548240) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151174) (lf 136354475212884) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9150697582724241866934) (lf 1098983324787834936) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14563942549) (lf 1080971123422527516) (lf 972888576092618788) (lf 14563942549)) (node (lf 35738222026781) (lf 963856087936303132) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890977949) (lf 990866691188293640) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056887) (lf 945866978798223434) (lf 1056887) (lf 1056887))) (node (node (lf 1269903) (lf 1135014320561684532) (lf 945853783786094642) (lf 1269903)) (node (lf 14564253893) (lf 1008906384169156660) (lf 14564253893) (lf 14564253893)) (node (lf 1892455) (lf 891817739512496148) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 1098953083654012936) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208302727) (lf 3342675) (lf 1098989367538040844) (lf 11208302727)) (node (lf 1974447) (lf 131954482479188) (lf 9002920943954426413126) (lf 1974447)) (node (lf 50033618231379) (lf 1008926176184057920) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577896691) (lf 122607492284458) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 107212047712272) (lf 8117540251321749930004) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 1135030261064368144) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 189121973370964) (lf 1135039062526099568) (lf 189121973370964) (lf 189121973370964)) (node (lf 136905775456441) (lf 122610042732604) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6107144219) (lf 113262784528424) (lf 909818389160345638) (lf 6107144219)) (node (lf 516143) (lf 819754091852234792) (lf 516143) (lf 516143)) (node (lf 778327) (lf 12818137100) (lf 778327) (lf 778327)) (node (lf 2023647) (lf 1004423677276291154) (lf 2023647) (lf 2023647))) (node (node (lf 1319057) (lf 1135014320695902262) (lf 990893079265771576) (lf 1319057)) (node (lf 1663051) (lf 9150503893848021368884) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1098983322371915796) (lf 1908841) (lf 1908841)) (node (lf 3424553) (lf 9002839845076273135624) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1122439) (lf 3490139) (lf 1098959680723779604) (lf 1122439)) (node (lf 102816485367955) (lf 1117012567442522202) (lf 9003002018643323879512) (lf 102816485367955)) (node (lf 1089988771729391762) (lf 9150548943038434689100) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528305913909) (lf 97862910705714) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10182981059645083369476) (lf 981891930814890000) (lf 111055640805412) (lf 10182981059645083369476)) (node (lf 66524279136309) (lf 7896017197248293535772) (lf 66524279136309) (lf 66524279136309)) (node (lf 67626072694859) (lf 74773166129160) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445854496202495295672) (lf 972885277557686335) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 33537050976269) (lf 878307492130979886) (lf 909818389160493094) (lf 33537050976269)) (node (lf 1597507) (lf 105558753935400) (lf 1597507) (lf 1597507)) (node (lf 876647) (lf 111057050353676) (lf 876647) (lf 876647)) (node (lf 17249050817) (lf 1044956066809110620) (lf 17249050817) (lf 17249050817))) (node (node (lf 10773348921001831055364) (lf 918839888039215168) (lf 9002983986652628320312) (lf 10773348921001831055364)) (node (lf 129207314800843) (lf 1135030263480287284) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960523) (lf 108864469516324) (lf 7449960523) (lf 7449960523)) (node (lf 3424565) (lf 9003056017858387312648) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 286725) (lf 3522871) (lf 945837291111350284) (lf 286725)) (node (lf 25841275035655) (lf 107215269298240) (lf 909834881834975292) (lf 25841275035655)) (node (lf 8043708269824413548682) (lf 864791189650931766) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958123) (lf 122609103093796) (lf 1958123) (lf 1958123))) (node (node (lf 1812045835) (lf 3514795) (lf 7969741118750436147220) (lf 1812045835)) (node (lf 6863008549520194945170) (lf 136354475565176) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327403610195) (lf 1135030265090900044) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104933028083) (lf 891817741525762098) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 99516339626131) (lf 1116982327450206224) (lf 882803388063301668) (lf 99516339626131)) (node (lf 66524816023605) (lf 9297969746852769595420) (lf 66524816023605) (lf 66524816023605)) (node (lf 138003542139091) (lf 105012487553032) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599027) (lf 990899676537126980) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736280084) (lf 95668451049518) (lf 1098969576328626214) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 963882476215304232) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 118760074313740) (lf 1925349) (lf 1925349)) (node (lf 17248952513) (lf 1099005860212703327) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1335443) (lf 3178821) (lf 91263491948556) (lf 1335443)) (node (lf 57727112241189) (lf 963882483530252364) (lf 1044950569250865212) (lf 57727112241189)) (node (lf 13758980293) (lf 918836584202731578) (lf 13758980293) (lf 13758980293)) (node (lf 1135039063198040268) (lf 105014500868134) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 5301739535) (lf 3277173) (lf 7748461254658811691028) (lf 5301739535)) (node (lf 33538930286629) (lf 123154966315024) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327672045589) (lf 1117015866715603022) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986798647) (lf 1004410481391730744) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159239) (lf 918841536836894748) (lf 118753161871396) (lf 12282159239)) (node (lf 33539064487979) (lf 7896125283639350624284) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605901) (lf 891787499385962504) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020102025499227422780) (lf 1004421477447696454) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 778267) (lf 918833290969448500) (lf 990893079265738794) (lf 778267)) (node (lf 12027736550504854511682) (lf 138553498501160) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047258181) (lf 1004393986301149204) (lf 7047258181) (lf 7047258181)) (node (lf 3326217) (lf 9002677715489687502856) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3293515) (lf 127550328635404) (lf 13221666949)) (node (lf 25841409253391) (lf 1080977173353726030) (lf 7969939303522319876164) (lf 25841409253391)) (node (lf 999912930287337614) (lf 927847081992372288) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1974385) (lf 972882534013272102) (lf 1974385) (lf 1974385))) (node (node (lf 10035172900632860393480) (lf 3506557) (lf 8560172037099036901396) (lf 10035172900632860393480)) (node (lf 134152768102578) (lf 1008919575892967440) (lf 134152768102578) (lf 134152768102578)) (node (lf 119311441748119) (lf 9150566962934502342742) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528306077753) (lf 122608700391484) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14563942537) (lf 95668450738216) (lf 990907372917112868) (lf 14563942537)) (node (lf 35738221977629) (lf 8043744272225569259548) (lf 35738221977629) (lf 35738221977629)) (node (lf 123709890863261) (lf 1098983321566609416) (lf 123709890863261) (lf 123709890863261)) (node (lf 115457138689183988937637950) (lf 990902975072010314) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826967) (lf 927848737836482614) (lf 7969876243231931924530) (lf 1826967)) (node (lf 15637995657) (lf 8855274923874838855732) (lf 15637995657) (lf 15637995657)) (node (lf 6912794663) (lf 945837291984273428) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 8117315064743311228936) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355901063) (lf 3490135) (lf 1099005860212703244) (lf 13355901063)) (node (lf 16174817425) (lf 123159664943190) (lf 8117513259410799607882) (lf 16174817425)) (node (lf 102158438020456222141603906) (lf 927853679062138956) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 108864469516330) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 837759150552727568) (lf 91262283989028) (lf 14161207443)) (node (lf 101717107859607) (lf 85767544438812) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272279) (lf 12818571306) (lf 15101272279) (lf 15101272279)) (node (lf 136905641238745) (lf 134153237332028) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14698127515) (lf 15033720872) (lf 7231925408891845099558) (lf 14698127515)) (node (lf 1581121) (lf 123157382332456) (lf 1581121) (lf 1581121)) (node (lf 1827023) (lf 105015708942348) (lf 1827023) (lf 1827023)) (node (lf 9445859000902036996286) (lf 1099000918718709842) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1335331) (lf 927843788759089210) (lf 7969876246530466807864) (lf 1335331)) (node (lf 58829174300683) (lf 9150512901047276126260) (lf 58829174300683) (lf 58829174300683)) (node (lf 66528037642281) (lf 12818137124) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309867) (lf 7748515291257270468616) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 101158828146700) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 123158188548160) (lf 1044942872669356092) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 1008919578443104310) (lf 1679437) (lf 1679437)) (node (lf 1974507) (lf 118760074313764) (lf 1974507) (lf 1974507))) (node (node (lf 13624270987) (lf 3342691) (lf 81367887331348) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 1117024662070427760) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995624981) (lf 123159127425102) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028021) (lf 1004418177570586674) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 99516339626117) (lf 89620666974236) (lf 990889780730806308) (lf 99516339626117)) (node (lf 106115288719541) (lf 837755298235498524) (lf 106115288719541) (lf 106115288719541)) (node (lf 138003407855819) (lf 1004393985495842824) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 1044957722250641476) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572230805) (lf 981880387217866798) (lf 8117450189224807006246) (lf 121506572230805)) (node (lf 1613893) (lf 123159127375912) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 120952655151116) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 747672307484426248) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3293509) (lf 1044926379994693644) (lf 872488965)) (node (lf 31338833158153) (lf 1080976071694614604) (lf 1098997064119550012) (lf 31338833158153)) (node (lf 1695823) (lf 123157785247802) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 860288695038050342) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745239183) (lf 3375481) (lf 891794094777925652) (lf 11745239183)) (node (lf 64325255864357) (lf 1008905282241593360) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400518164) (lf 9298276019115222040654) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712130775) (lf 1004418177973239864) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416376981) (lf 107212853379100) (lf 909834881834975268) (lf 12416376981)) (node (lf 94905178124558541550600218) (lf 9150503880653881835548) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51132995575837) (lf 1004413776705437704) (lf 51132995575837) (lf 51132995575837)) (node (lf 16980599005) (lf 1044943978019749958) (lf 16980599005) (lf 16980599005))) (node (node (lf 86441664369572614215221262) (lf 981883685752750132) (lf 127550328635434) (lf 86441664369572614215221262)) (node (lf 14430101703) (lf 9150395804158429397038) (lf 14430101703) (lf 14430101703)) (node (lf 6778560549) (lf 1004403881905946644) (lf 6778560549) (lf 6778560549)) (node (lf 3326221) (lf 828737101985251336) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1543577607) (lf 3244369) (lf 972885277557686284) (lf 1543577607)) (node (lf 11142328850567594819598) (lf 1135020368882270286) (lf 8117540277710028996676) (lf 11142328850567594819598)) (node (lf 7583948877) (lf 9150512907644345892928) (lf 7583948877) (lf 7583948877)) (node (lf 1974505) (lf 1004423674323501094) (lf 1974505) (lf 1974505))) (node (node (lf 1543675923) (lf 3408255) (lf 7748542319452104507412) (lf 1543675923)) (node (lf 1499191) (lf 8043744265628499492880) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 1135030265761988694) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445950943288) (lf 111057050353724) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 972865490509791368) (lf 102265520603176) (lf 1098997064119549988) (lf 972865490509791368)) (node (lf 11658630518499585720348) (lf 1080987066341130268) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1008927827197264028) (lf 81370235961356) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2105567) (lf 1044957722653294666) (lf 2105567) (lf 2105567))) (node (node (lf 2214830097) (lf 981891933365026870) (lf 8117540267814424346674) (lf 2214830097)) (node (lf 15638143113) (lf 864790090139303988) (lf 15638143113) (lf 15638143113)) (node (lf 15638257831) (lf 1004421474092253204) (lf 15638257831) (lf 15638257831)) (node (lf 3227941) (lf 7231925392399170682888) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740061023700435124228) (lf 3277145) (lf 828743699055018004) (lf 9740061023700435124228)) (node (lf 92484965266054652776169490) (lf 1117010368419266646) (lf 9003002010946742485066) (lf 92484965266054652776169490)) (node (lf 102158438020456222074355730) (lf 9298086866831360507980) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9224480056519836713138) (lf 118753631862826) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 918823943845543952) (lf 882796790993436708) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 6641611578635998052380) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950553) (lf 122608834625599) (lf 16711950553) (lf 16711950553)) (node (lf 141303956054201) (lf 1004411581708681284) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14698111115) (lf 136350381572136) (lf 828753594928267302) (lf 14698111115)) (node (lf 11806492703664705601592) (lf 123157516566568) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1013431976714764448) (lf 14965768204) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8658067521) (lf 1044953873624399960) (lf 8658067521) (lf 8658067521))) (node (node (lf 417827) (lf 981891933633462330) (lf 8117459206319666413624) (lf 417827)) (node (lf 99740291233316286277107722) (lf 1135006070466052148) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13282196226605860028456) (lf 105015708942372) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3457327) (lf 9002920909869565952008) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 115454224138252) (lf 1335429)) (node (lf 127005338427527) (lf 1116998271643877440) (lf 1098987168514752572) (lf 127005338427527)) (node (lf 51132458688581) (lf 1008923976489680950) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974501) (lf 120952655151140) (lf 1974501) (lf 1974501))) (node (node (lf 9887580933094851559428) (lf 3342697) (lf 7231925398996240449556) (lf 9887580933094851559428)) (node (lf 31339638579221) (lf 1135043458626453624) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133264076869) (lf 8043744299713359953998) (lf 51133264076869) (lf 51133264076869)) (node (lf 1135043461982863540) (lf 1044940128856637490) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 3691175943) (lf 878300893853155356) (lf 882806686598234148) (lf 3691175943)) (node (lf 136902151184567) (lf 9297996768450533867548) (lf 136902151184567) (lf 136902151184567)) (node (lf 8191345281055680184474) (lf 1004403881100640264) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 909835989198389318) (lf 16846119099) (lf 16846119099))) (node (node (lf 990879889489084564) (lf 1080959579020197934) (lf 8117513239619590307878) (lf 990879889489084564)) (node (lf 11953940561512599404548) (lf 15033073704) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990891) (lf 127558314950668) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 990866690986311688) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 909828284765110284) (lf 1409392645)) (node (lf 10920940896786378440740) (lf 1135019269370642508) (lf 7969885260326791331908) (lf 10920940896786378440740)) (node (lf 61028197556295) (lf 1135030263882940474) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194343) (lf 882810541465698342) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222791) (lf 3506553) (lf 990873288056471572) (lf 11745222791)) (node (lf 64325524299797) (lf 1008906381753237520) (lf 64325524299797) (lf 64325524299797)) (node (lf 65426781003847) (lf 123159932780628) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781975) (lf 1004423675531460664) (lf 16577781975) (lf 16577781975))) (node (node (lf 14564139159) (lf 123156242333724) (lf 1098986069003108388) (lf 14564139159)) (node (lf 1126004372998078618) (lf 8043708243428550230044) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12839352759550854397980) (lf 972852292678778888) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 16980549853) (lf 1098987173548294214) (lf 16980549853) (lf 16980549853))) (node (node (lf 1564833) (lf 1080962877555081268) (lf 828760191998033970) (lf 1564833)) (node (lf 14430036103) (lf 1008926174976098350) (lf 14430036103) (lf 14430036103)) (node (lf 2007269) (lf 882810540257738772) (lf 2007269) (lf 2007269)) (node (lf 3178773) (lf 972852292208590856) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4765048839) (lf 3195219) (lf 945866977925742604) (lf 4765048839)) (node (lf 1071961176664227982) (lf 15033720916) (lf 9003002007648207601732) (lf 1071961176664227982)) (node (lf 184725470298188) (lf 1135012667535818816) (lf 184725470298188) (lf 184725470298188)) (node (lf 7852679219) (lf 1098983323579875366) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422773267) (lf 734172510832263184) (lf 8117513229723985657876) (lf 3422773267)) (node (lf 30239992635415) (lf 1008926172962832400) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 1117015867520909402) (lf 1777753) (lf 1777753)) (node (lf 113643749955257345633878072) (lf 122609640030268) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 972878685320413320) (lf 112161125400616) (lf 801731996492840998) (lf 972878685320413320)) (node (lf 532543) (lf 9298275991627431346204) (lf 532543) (lf 532543)) (node (lf 1135030266232406172) (lf 14965571596) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2056415) (lf 972892974609006674) (lf 2056415) (lf 2056415))) (node (node (lf 10805813393) (lf 1080971125167358006) (lf 882806686598266936) (lf 10805813393)) (node (lf 1044953874094915720) (lf 9298023803242437673012) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16577781927) (lf 1044940126843371540) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 7969822176946659196936) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188972292932182022) (lf 3391835) (lf 972858889278357524) (lf 1188972292932182022)) (node (lf 102816619602099) (lf 123159933640794) (lf 9003002015344788996178) (lf 102816619602099)) (node (lf 133605361344659) (lf 1080976068271833164) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727597867109) (lf 127558314950698) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 46732801187861) (lf 89619862028304) (lf 1044926379994693668) (lf 46732801187861)) (node (lf 1515577) (lf 7084360458003596869660) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 120959097626716) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812229816) (lf 945863686705791044) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 51129237069837) (lf 819750800632234030) (lf 8560118003799113007142) (lf 51129237069837)) (node (lf 12953526433) (lf 123157785034792) (lf 12953526433) (lf 12953526433)) (node (lf 843877) (lf 108864469516300) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 1098997064119607384) (lf 17249050873) (lf 17249050873))) (node (node (lf 55528894308389) (lf 1116994973108994106) (lf 8117513249515194957880) (lf 55528894308389)) (node (lf 113813212455051) (lf 9150566944242804670516) (lf 113813212455051) (lf 113813212455051)) (node (lf 16712081641) (lf 107764957872164) (lf 16712081641) (lf 16712081641)) (node (lf 3227955) (lf 8560262102494514708488) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1597575) (lf 3473729) (lf 134148203511820) (lf 1597575)) (node (lf 1035927981061849222) (lf 927853684363739212) (lf 1044946171204288572) (lf 1035927981061849222)) (node (lf 5167947789) (lf 1008911882130030650) (lf 5167947789) (lf 5167947789)) (node (lf 16980418765) (lf 127558314950692) (lf 16980418765) (lf 16980418765))) (node (node (lf 9887797112474035109892) (lf 3457393) (lf 8560090972305744085012) (lf 9887797112474035109892)) (node (lf 64325524299827) (lf 1008892088101863440) (lf 64325524299827) (lf 64325524299827)) (node (lf 48933972254741) (lf 1008926177123582030) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 105015708975160) (lf 2023543) (lf 2023543))) (node (node (lf 1499287) (lf 878304192388087836) (lf 1098979471933243428) (lf 1499287)) (node (lf 16711622837) (lf 8855301932278463594524) (lf 16711622837) (lf 16711622837)) (node (lf 1810525) (lf 882810539452432392) (lf 1810525) (lf 1810525)) (node (lf 68727329235005) (lf 945864779774967878) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270363) (lf 1135014320159031342) (lf 8560280133385698639910) (lf 270363)) (node (lf 13758931077) (lf 123159664312360) (lf 13758931077) (lf 13758931077)) (node (lf 1990819) (lf 105013292859412) (lf 1990819) (lf 1990819)) (node (lf 3178761) (lf 7231790284410349322248) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 1098979471933243404) (lf 4630683653)) (node (lf 10994520702000933650442) (lf 981897981551394894) (lf 7969903274725300846660) (lf 10994520702000933650442)) (node (lf 113813078204559) (lf 7896125303430559924288) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 909832139229970470) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 3375485) (lf 7453367392674450538516) (lf 1187857)) (node (lf 134702591025331) (lf 1008918476381323280) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215151126) (lf 138553498501204) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 1098979471933562936) (lf 2039929) (lf 2039929))) (node (node (lf 12416360585) (lf 1116982328255512604) (lf 990902974870536228) (lf 12416360585)) (node (lf 68723839311931) (lf 981870486714220572) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053766861) (lf 1004423672310235144) (lf 139103053766861) (lf 139103053766861)) (node (lf 1056863) (lf 1004418179181199434) (lf 1056863) (lf 1056863))) (node (node (lf 1564827) (lf 864791194952532022) (lf 972875381952970802) (lf 1564827)) (node (lf 15637995717) (lf 9297978767246163886132) (lf 15637995717) (lf 15637995717)) (node (lf 7986815079) (lf 891794096455729172) (lf 7986815079) (lf 7986815079)) (node (lf 3326229) (lf 6567788562548890320904) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355786375) (lf 3424597) (lf 990907372917112844) (lf 13355786375)) (node (lf 16174669969) (lf 136352529055828) (lf 8117513257211776352326) (lf 16174669969)) (node (lf 63227757764691) (lf 1080987068757049408) (lf 63227757764691) (lf 63227757764691)) (node (lf 16846332147) (lf 6375833642) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403094675) (lf 783715955024183312) (lf 9002983966861419020308) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 810733698323644444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 189124053770326) (lf 1135043460572610680) (lf 189124053770326) (lf 189124053770326)) (node (lf 136905775325369) (lf 120959097602108) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6107389979) (lf 117658683621416) (lf 990883183660974118) (lf 6107389979)) (node (lf 1581247) (lf 837768490630152232) (lf 1581247) (lf 1581247)) (node (lf 778319) (lf 6375686156) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 1044950569250971730) (lf 2023615) (lf 2023615))) (node (node (lf 1581217) (lf 864793393975787578) (lf 1044936275599523896) (lf 1581217)) (node (lf 50033081294923) (lf 9298077846437966217268) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129454243881) (lf 1098959680724262932) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522857) (lf 882780298319200264) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9731907717) (lf 3539291) (lf 6567788569145960087572) (lf 9731907717)) (node (lf 133603213615283) (lf 1135026963804553306) (lf 9003056061838852423768) (lf 133603213615283)) (node (lf 1089990970752647314) (lf 9298122895628379537484) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727329169461) (lf 122607492366386) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83418980840616371454885892) (lf 123156242235408) (lf 118753161723940) (lf 83418980840616371454885892)) (node (lf 35737953558569) (lf 8043591149838238384156) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608357357961242) (lf 122604673400840) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 972885284470063172) (lf 2056315) (lf 2056315))) (node (node (lf 51129237020685) (lf 918829992434565166) (lf 945847186716327974) (lf 51129237020685)) (node (lf 565315) (lf 123158187737128) (lf 565315) (lf 565315)) (node (lf 942183) (lf 122609103093772) (lf 942183) (lf 942183)) (node (lf 17249018097) (lf 1044957723861254236) (lf 17249018097) (lf 17249018097))) (node (node (lf 88255274414891845003001860) (lf 918841539252813888) (lf 8560280143281303289912) (lf 88255274414891845003001860)) (node (lf 120410416439435) (lf 9150666023434607001652) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449960491) (lf 108858027065380) (lf 7449960491) (lf 7449960491)) (node (lf 3359031) (lf 81366276538380) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p35589 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46342549086a757128424e9082a10b4eac84284a923154eae24a849121054ea6090938ca74f074419e93a582b6061a9d1c49524914e86254849524951f0e41287c2a73f057c382845d09fd4e76041939b83ba05329b0c70d06693e969b0913120e6123c89a4fa389b22e7a31bc6370c6a16827cbc363023e0bb2459c8b511653e4e7f18f9902fa3e927c5cf931f2e06040c18f8a9f2f3e8c0be8f96a733173c2fc4f939f3a3e4c0bf8fe0a72f16842fc92f325c54e568649253091249329c9d0e324ae124c93b539186fe00fc07e9329073111f6336847ca71f058c0c9538d8aca1adc1da84d2a33342348cc849323254e2e6f08f6709263c529c4d0bb2452124c908538783c213c40a8447d81da11f29c2cb510a5e3212844d089205a05f48c153838ac213c40f0877b0ae10cde1b08336a70306c40dd814ca6ff11fc23c812509d6134a9bec4f103c215c23f4c8170fd14dee0dc81c702994de69b381d50376065a9bbc0e308fd4dd69b4936ca6e74dcc245848322654dce8a2849722614dc6147802b26df05b419c536d80ba087a9b5c5630aca11e29b4c5d70ba61d9a139c1ef04e54d9e0ea814ca6cb0e34071847ca6c71c3419b5361a6c241d42459078a6c312942499146a5c71de4971437b8efa0dea9afc38d08f94d762e0805326b717b403a88950f4b22143d2535983ba05529abc11f05e54d5691d843124894d4e0f885cf04354d461af81df06f51966052824e8b8b171432c82d90b06083c3ce888e86730d8419c534f86c21c3419c534d82ca06629a5c76b0cf61c929a4d33b268108460f5805104214d1e2d385eca68b07b4044823ea687190431e85a0872b0dfc1ca534183da022412145758f0a15d299fc5a707314cf6210841f082a490299dc7e10f514ce63a987490df54cde09084d0a54f0e0c30292a726614cd60d881bb029d4cce1b0865f0cc60cd2998c1ed011a090a417c885105d4cbe0d881bb02a94cb6069803d0572125495f932b8f7603f23dec8850f7904760f9811d01ca087c2c8828aa65320c43dfc8170f7d4c9e0ed87570e92151c2b953259fe23fec2488fe8a647163c2c887189813176460444498ac202c4224532186be1e240f2837aa63f1e242b9424d8c5e0d74052824c913b2304461889ca63b1dbc1b8531b883e031455f53198fc21f2a98bc6570942034407e82730fea1eda98ad2f30eee1d9a989c3890ace15941dd530b8f124c2a988c6dd0dda1d9a987c257011e02ec204530d811a09023fac8bb0fe94c2e2b081e50ae94c260ee81578162032a0a9c1530366055a983c0ed09010b7e1ad82dea60b00d41cb807126071e844145301806a0e5a97fc38900c602ec1dd421d83e201a4129821ca5fb0b8c60452fb82ce058c20347eb919a1faa97cc1b70392032a97bc1df25eb04840aa41a98d4606a2979c7090e0e1682978c1f1043930260f88c08a5df0d7c1bd52ed8b661ba42fc52eb82ba1402974c62f040a093a958c56701764ac20d4c35b040a18bc12781a905c14b9e08f81df062a0552972c70502be0cb2971c6350ecd4b862b183610e2e1d9a96fc66d01da0a2a0cec65d0b421ab434c419b833606c40ce52dd8b5207fa96dc5c700ae0eb296cc22503fa01cc96bc7cd0f4322f43d052d580a601d237ec1e90f96209c44881ff073219f42f646f98dfa1d2c37c52d3846601ca968c23303f94b3e062809a83f707a40fd420183d200e410052cd83d20ad410052cb8d7604ac17852c983d2080241fc83f1176209a963c139025a0732962c5ab007e12a41cd52c38cd61c5c14652c1892a034c07f52bf8b5a0ae410052bd8d7604ac26852bb81fe1eee3e886e191321eea36cc6d90dc21d9a95cc70b0a314ade2b085748f3704ec09781cc8f2716943d087a50f261e6c45288950d0615fc2f652b58e2a0cd2959c5a10c8a197c3b340dd81be03740e652b18c861122955c5670c86113294cc1f305824a623edc56708911e763ce87da9077221441d4833917620fa1d0c38707411e3e3c78832800f001c002829f25554a961c392a48fc322ec3f0485b906a21023cbc79710b54abe2e083aaa55b10ac1d048938f26224a955c3270cae09d23fcc7970ff120d63c98834a553210c4568858a54f0fb43fb87e6a54b16ec1d0484781c204423fbc79b108d1f5e45d87d68fc71fdc45687e2a547170c2f647b391421eca950c125025200aa091c127024600aa94fc11d023600aa94ec70b02ce1462604c069043d2e062b183f308912dc640588cd117d0dce1ab83728d3b0af4070828a8d2f1a742c4869696d72dac18382f9060a2dc25b5cb6b18120bec5c04b6b85fa0c245b5529ba536120c24b91e4a537479c24591f4a5330384331828aa52f06cc0dd8198a52b4a548f4841923e54a5620d842323c54a4e0ea811f02a94a460b1816708154a3e0f8801f0b2608828dbc1b5037a0662881d201056a446a0fec1e903f90a668818299236d40ce81990110546412214cc299225a0a548e2528d8ea21d2419c5103a2060aac14982a722254a2e514845d144d4a263a8874902ca0cda14cc299055e44128dcc4f9145146de8db9103a3720a7c15a9102a373447c14d91b8a36f44548db82a323c14a1e030806503994a16242849721ad4a0e1bf849f07293e6e9418f9b005e00cc7ff4f9ba5063e6c01c8f8aa50700c401b803d1f19) (ReplayFast.packedGroup 6 0xaaa16c345285950e60b38198a86f19849b2543582ca4d3aa19c6b30ecd199e3338766a86317b444987cca85f1fdc3e347158e2a0ce2a00c34b280150b6381832ea8571e142b954298ede509e1b98727284b229c40d540f8212503a9f6c16727d9508e3bd854527ad50860ff941f8faa20c2a0ec1c30299506e38283df0a01506638b851ca82f185c2d05415823e0bc2a09c72728231f0c464540f820600aaa06c3dd07e622845fb540b836a070c0a754098b9e5012a03c3b10b41501602e92f0a807173c97854018ede0dca9ffc51f0a722fdc5f6815d0e0213fc0c384950e494ff63c29356a7f7059c28d53f98a8e076c9f853f7837a032a9fac1e10add4fce3808500a7e313c42b753ef902e231a9f6c3f30a354fae2a2937ca7d30fdc04953e787e64ac29f2c3a307a54f8e5f393df83ba4f7a9f0c75b09a54f7e0418156a7bb07449edc77506e54f562a493d4a7b3047c19148a39046228a9ebc1e30ae54f560ed8572a79f099455853bb82ba1c0422e84fea73f14c45f653958c66093a9bfc5cf26d94dd63cb882ca6e3070c0aa535789e21fa60f092b68f93076c95b405b8fd21f2202cc05900b6073299fc00f0f8d4cb62d885f8a63f03c40a6531d835e223298bc63908954c3e2d593c0a61b16c49cc5305875e134a450c70111414c06076866d05194bae008801d02214b8e0f993708dfb16ac37e52dd871a4dfa96cc1f1279d4b361b193568b8b07ac2e252bf83e24dd2957c1ef262d4a9e1bf9304a5070e2c98741a9860606a2469c03325b123460f893ba919f4eb49ca48cd8ab64e7a465c035267d1c2638492e291870234953465986ba1962460c561263d047608f811c917b0d5c98e48bb83d24cb245ac37f260122b6302930c9143156c975488787024aba442c03d257d21f62d692cc87e307a496e426f83de09ba0fcc1e903f10dd61ab8374848707b4121424183da09021d6c38307e10e9e1c083a686b70e041d642e186b60b82107c1eb041d093e1ae824e87db0e0c1f642dd86b60b7216dc35b05b5092e1ae824a83ff07a40ff423f83da08fa13ac1ef04e909c60f7827086e30d5c1b8436f86ae0dba1b6c35706d90e5e1bf8396904b00fc941439386fe0e4a1cdc37f073511ae1c2846a87530e041d443ab87020eaa233c38508cd11be1c2846e88d30e1423445018ab61402411c8251045204e4128812900f209440347f3904a1fca3efc8250fbd06be44381ae90c3221c43047c1910e1f02424c8871091205e443887c8f6b221c3da47d5902e1f523d7c8170f5d1e9e40b87a6801f22140074871910a21c2428c88510a11eb644287ac913f228444f47ef91421fba42fc8b510bd1ff645a87fc90cb22d443248a79186230243bc8c310ed2036461880c911723344454799919a1e6243ac8cd10e9202e466880a8fff23343ff48999132229a441c899110521be44c886e902b226440a480991322022440c8ad1101213e456884e908722b442147ab915a1eaa435c8bd10d5213645e884c911322ec444478d91761e3242ac8bb10a91d1e4698746911f233c3a3488d91a21d1a445c8cb0e8d160e4458582911322242c147c9911e160a3e3c88d0b0506be3e481ae8f8b1f1c0d747998f8a06ba007c799001d1e563ca800e8f231e44007478d8f1a003a9e9c04707410cb61ac832c865f0d6419745038ab6140a27fc55b09fd12f62ae84bc897f157425f44c18aba130221dc55f08750fae1c183ea87df0e0c1f743e987060fa2236c38508d94a1624f9284a55b0e1c956536186c24d8295cc563257115d62b0857486f70d7c1bd537d8ac24df29b6c1f126d94cde2b29336a6c70d849b15377871a4dda9e8c31b26a14bf62ec92fca663181499852fb87164bea983c66d260d4b161bf92c4a58707cc96152e586b24b9296dc38125b54ad61b092b4a53b150c94e425786ca095a226c567089914562b18514881b0e2c20644078716101a202c38b08091a760f9869c888f159c22344458ace1112225c56708950bbe1b182ee85e70d8c17942f586c60bd223cc38d08f10cd61b0833486670d84199421f83e2087a10dc1f1043508860f88220850f07cc143428b83e60a2a240c38d090111ee1c6847a843307c410c44d58aca1352269c56509a513462b284d085db0d8c17642f186c60bc2147c1f3051d0a260f98288851b07cc14643bb87120eea204c38b0811102e1c5840a88ff0e3423f44cd8aca1332267c565099d15c62b08570970318e45c0451d8ac6147228cc5630a31145e2b185168a37158c28d529187164a422b7c5610add15b62b0856c8ae715842b953b587124ed29d7c319275d4ea627593a8a6d70e349b552bd8aca4af296fc1f325bd4b2e1b192caa54b011c95253cf9812087c2e783d6843b176410e532981fe4ca41cc53cd81a64e429e5c5910d291f7645a87dca7932014433c88710cd200645a8800a78f13c45fd53c582ca064a9e1c13f02860f6a9e0c683277f0e6441788a8a33303449c85085a10a46629dec19302ce15329ddc061016e4bc2956c5b925594ee60f084f102a94ede02e806907ad4ed603485d907754ece0f9870d0e0e0a3a05bc0b7016600aa1ccc37f07314ec62c9801f25e14ebe1b186b1023e0bc2946c16d25194eb69d684870942127486053ada75a125424890c2a75b4354254924688fb0e3423e53aba756)) (q (ReplayFast.packedGroup 6 0x3694a6ac0472559534e6f185ef052253462d78041299f4b24a66c7d3105e0e5aa65c5b527a553263e987ad013d531e2d48041090a5316a1e92c8a98717041d354bf818a01caa5ec08d0c0a0fba714ce290bde0a446f1803d297e1f4c3de94bd01f130c619e834b186152fe6f1803d0bde0a4496485af0b5238dc72883cd1bc600f407881c5036e530c2d494bf1ca1530e6f185ef05224b22a60c6c509421a0aa5fc3c9029d52f6719817d1ab1390e33086929c53034c0688e43296638a2a5bc03d01f952ce1b08363295f03b4336828ea957182c31354a383f21f3c04d549f8006001412187e304e94f26331828897970cf45e552af8112027a3e7c7ab0f9d395e39b86969c8f4f24a364af78cc21cdc34d4af595ee2bd419f8b069c5f1b144614e278b82014c1ad4d0d807a1eee07e87bb03fd2ade2e093468ecb130c9b245ef86c20d8c6f185ef1c520a2496f942b0cc6390c6d288bb1cad17be6f187650ea20d8c3af835f0bde395c1518bbb16ba2adc717822f061608c468688c31ca20f3c37b4ab786c61d941af8de30bde395c1518b5d06462adc3788e47296e04fc6d2803d255d2ade3a8875f1ca21bcc119814b1a1917be6f18ab706c60d7c71382a1052a36947178323027e1afc3748d0d1ca200cca5181fd06ca0d7c2f74e278eca38cc1b1836117720c9c7135441a9520c8a55bcab71cae16b46f14ab7a88239443b28751036e0d8c6f185af293e38dc6d292a508560f242b88d59079a343497c80c5156d527ea4f94411ca216bc71b94ab0792391aa55c0f1038a06dca50c4d7029d527ea208e511bc616bc1e68e36a88316a46f14765a956378ca5994af1c8e510409f8da50eca527c2d485ad29411d963b2875f093e126c24484a11c6e39347218e570b76011433083a10d360f0429f92dca93f52cca20813f1b4a52f46f1803d293e03f437087d1259152f61b08363019a03441438e28a88352ac6869441296e3942a5dc683115652e63ea92c8a96f0d941af92f90bee09a2a20cde300660d7ca5586bf293e0d942d4823307e217be3e987cd0f4a224c03c85ef017e5102a59d4ab0ea21d7ca5994b589ea1bdaa59ce2f1bc652aca4f8751036e0d7ca5982ff0462394437392b717a152cea4f8751036e52bc95b8b66a96319849bb54af89ea52aaa56c1c5036e5292a55d49f06c60d7c46183231c5e0c041818b60a9531d443af94a7a94e1bd2a4fd49f1c52378c14d8e32a94f050c37954a58dd6053aa4fc36106c6527aa51c2330546528672886e91cad527e144942b0cc6369472b82b91bc552761b183652937017410c549986b21c0c4455497836a06f40c9541fa83e07f2a4ac47509a9199e3358666a9271c0c3935491807a07e2a47c78527ad52360f18574a9171edc07e54078fb6112c1fe9406a91304840a7548783ae0662a42c033045e16b4157948380ea520696b81fea8ff014401a807526060e52a3ec1710e2e1462a3dc7810ded51e605580ad005551de3c09470a8eb056c381832c9183079446054738d720bd2a38c1db0ae151be0f192b6a8db1aa408c82e097ef16bc1cc4279868a2fda091c123005609e4178546b8a56149465f546982561352a33c6a10da105860b0819281cf03ac07381cca8cb0c6c0a6546386c205940e6546182ca0ce266dccdb15b6114c653545f8c8602ec22553e9816a4fa29f1c11927c52036148942b05310cbe197880d1035321656d8cdb08aa3212a2ec6630d31201608c86a9035e201416f5455a8aa05ac143545b8b6e1a52a2cc051041d515696f94550511515e3808726902320440c354558cd61462a28c75325860bc2972c26d25c950ae0708286a82704ac269540d8242134a9f8c38d0716145a9f1c6a905bd4f3e1fd816f0a354e7e1f98bfea64f19fc07b90e2980705ac0e64bff8e921d3428d8bfb837a1f6a408c7c110212fde0ad8703282606225f9c12126092fb60ae84fe97bb06f428d4bd581362f263d788309373224c41448c391864e7c4dc8bfb1563076ca1549b993724e7c4618bfb03b64f542b98c030f122f5419f934d179126e65ff89b91562230c0eb939f27e22fea4dcd39f118626e422a845317ba2fec5f381db27aa4c9c2b9856f18061da43c484e317aa2fcc5f681d306e6208440b93ed17ee1c0422e8523244a13fc466930702b20cdc5e4539fa7c64e7c9e753e3a81a2f745ff939f1562113c9f1539fa73e5036461854717f50166021805900554f1e1d78444960b48bc85a84a92415230e4618b0517f6078c9e3856ea7ff3f848c1822522512c16582944d17f52c16582945117aa0744601876f0696147ca1386ff0e061c045e48bf7175f05c419c48c391862ebc9c18bfa975f230c5588baf273f2f74a2a8bfa975f15145fd48c39562300c5fd945715624ffc5fd88c317fe1e149be48c3960a4e7c2298be7081e4ffc582945117aa0744a0088190fd6208440b876f06965034958921d175e0934a13870311854ffe5fd8b0528a22f540e894011036229c41087c1102e1dbc1a593ff28af2f74a2ac45527fa2ffa25ac81702ba1c040d784b509fd514e60483d8a8a350fc5fd544f823e0542a26c77b26ad512e1d783d0a89316cc34c544783aa0662a22c3730312510e3e08820a7d71dec9f554418c8e09a2a1fc78926ad50f6a0f8398a7ab1dec9ea542d82b650b2a1dc16102c6) (ReplayFast.packedGroup 6 0x1a4c6eec5970c4d375e01994e8912317bc71984b11a563464714804103fe1f4c3e8882f102a0e641cb88911e6e399c6eb8dbd0582380c7438ec91e520c9c297852d06a5375e2db8493094a3c7479486611bcd22462f78e331a3212c402081ff0fa620bc1cb87a525aa52744484d9f86c20d8c683c0e1051d22466a38e03083a34ea258cdf71a3212c46cf8d071c2a12944484d079a5637dc6eb836306ca341c71085b71f09341e2588d9f1bee3464254889186c60d9410d85911bb912c66958df71a32375c70d84b11c5237f44488e151a0e37bc7018e210d8e2adc11a94e09a0f38a4a4e94de912338a46fe88911a0e38842518399105a22647048def057a37ac6f986570e3e1a12704c36306be1b1c55b8c5518270bfc6094d07912238a46fe82c31c1237bc41887a7293a341c11a92d48963225441784b11c2a382644883970846354a448c03529c112c670d8895105e3c8c6cf889109623884701c5b7288112c67148dfd0b820dfc25888cb29c112c63c7837f092212747048e0f296637ac0f78657111212c445a8e9a896338a46fe836306ca5294110859126ca4ddc2588505074e0f8470154a58bf6012c00d83ab085e0f842048e02a8830d8c1b28f858e6e53c43494f23807e0e6424984a9094a38247108e151e2f1984769c5b71bcf1cdc3494ddd86c20d8c9c880cd01a20a3c6f54dd78d7e38a46fe8e1b063e37bca4e8d07006a08d49ae4d2b9a321d443af8d2b1bee375c6f38ddd09ea1bea74dc1411a0d37766f38df7038a06dca4e8ddd2949379e68c88c30b6e38a46fb8e1b29de37ac74d8d9f1bba37bc3658e0f028237cc78b8de69d3703449c884930d3219847044dd79c3653bc6f58e211d36230c36286c71c1e37bc0a18dd69d3753bc6f58e212952375e7b78d9e9a57346471487510ebe34ac6eb8f2f1dd63cdc1bf80411d361bcc37a949d1a4a08cc0ff87d3105e232c25481431b793a6e71494ef1d0e230c36286c71e463aa40a18f6f1b79375e1b1836506be3a6c7698f851bae0864a4e832300963504a428eb89baf3b4ca778e970ea21d7c37a8f852882375c7b7c4a923313b4e3a8875f1da63dbc27a86f29ef70104a7b81fe9edf0d8c1af83229a6b1b142548d3502863402769c0410ea21d7c37a88c3293a3a3475ec05329fd3a366a386c71a2934ae68c8e291d7a3b4c01e86711a3238a41bf8e8d1a563cbc7b7806d046607fc3e9882f1196127c2528e671e463ca4a7e94fa9edf38a4a714d2b8ce23a34078836306be3dbca7c8d2b0462527468a94ad06453dbe06880532a0253b475c9391093e12947b78f7b29fb1bac72b54ed807a08bca414ed38ce234647148ed31d1a53b403694fd2a02375c1eb81431d7239d40368f171dc55406029804129ff08cca4154fd80da19c47468d191c5236f473394df29f738a47548ec91e2f0d841b1835f064e2f045dc830107ae13d44614d779aee106478b54ed9c5253e4a7694e2a9f352746a054ed9da638a46958231293a345468094df82860f5a695d4e500820dfc2db81e90eb206fc1b1836503fe1f2c3e987cd0f1e20bc4498397156e1afc34b86990e6e164432985970cc2088444485190096006c02e83ab08160f846954ed39c523af67758e9b9e1653a4119803300a6520a6d5c5970d29346614894ef1a3237dc740829b1d85346614894ef1a3237ac6d58def1d36388415294411b3d3a6e68c829129de37ac6d58def1bba367c14e8df29d271e343d480969bbb16dc7148dfd293a341c02980351c3617040e2875f0286134c7078ebd0e6e385424b8399104e1e3c1ad84b3286e38226d5c2931be534661488dab1d1a0a6c15082951d2637742db8e9b1a313af61b1836529e21a6a68cc0411d3e36c40a18ed9293a3464a6f8399090a1a6c3308ed29d37010439b8e9f1b623b7c0a18ed9092e0e64a6f949d1a3137766ee94411d793a4ea4e8ee304663462746d4ef1c523a6ca768e971d1a08cca4e8d129d1b01040fe85b70fa61f34417889307322adc35f86990d2e198439b8e8d09163a4a6d5c29129de19c415182b9055e39e46d5944186c60d7ca2054f78f9a224c55b54f5a87a07faa79c36106c60d9410c801d051e53c62c8821aa9df0d841b1836505120a1c2c8801d04414f261b083631e224f2474054ed86c20d8c74393c91e6d53ae044809aa9d3527468f54e79c520d8c1b2821904365274025801b0b1e34946958409085e221aa72ce2906c60d942de85c10442017469254e3a93a3492a70d49d1a0d507ea0f8396a9bf00cca0f54dd8fa61e9403a4e338bde0d8c1b28e330b0a086a1f8c03305460fc2a6dc60507d9535e00883a09c6738cc2f74e378b4a0a9471b54d38f2e20e2728c5a928620fc2726d2d703f938fe2af80a9035d38de32b94c09c670d8c1b283a100220862714c36306ca176403482209bc7378c7148f750d8e3dba714c6cb0d923e126f1ceb11d721b1475e4da586c60d949a94d598b720e822f7ce291b4a534c71b85ef008e0e84a6985b91c6d17be6f185ef007235622f7c40f29a638dca6b8e4d084e356471f808b0bde1f4c3d6809f030638ca2f7d4d31c6e378c2f7829106ca0d7c96485a91ca2193c13483cd25f1534ea6b8e4d083a534aa6cc39b297352e441854d79bc617bc14894d71c6e16bc02092c90fa620bc1cb94d71c6e107c6ac54d79c52))) (q (q (ReplayFast.packedGroup 6 0x198c6c88d851aca0604069829d01fd53b6a418d9729da527ca728d8529ba169ca5687a71062225c1cc8ab709161afc72b8d90a9db53946c28d9729ba169c6ce949f09220e6441887a7295953962b2856329c1520ea418035007e33fc0a08d50a9070a446cb94dd0b4e520ca72839910621f540ff8d56a9cb365c2d394e51aad53a625484931b3a3614a73c66126d55396148856503fe1f4c3d294ad1aa20b14249847d1b09520e14894dd0b4e15840dc81c10ac6355c0ff87d3105e0e5c20794852906050c6c894e38326153aa70c0e308f5537e1c69306a9bb53346b48d570466052c67f54cd8462355aa52d4a51af552b62b28567028233fc96a94a980ea35ec02894a5a76a356aa4fc0411aad52162b185672547182c2024ab78b4e15942b38ab71af64ed49518d5aa907105c2118d7ea8e31dec2a49470975f1c5c5d754278ede1c04a1354698efe1bea4dcc9b90bd54fde0d893f6a8bb1e049eb54458b4a5302a20c5cf1e090fbe045841b07dd50c62188ac0a68f0b8c143532b8d8a136a95dc2b702fa4b02947c70b0a293e5627c8c729f0b0acc0be92bb25913dee30584089ec707a444240d98e161d9a043c38501b2021c3c64f4b829204dc0e64f378a9a059c2ab4f2f82ce1472794c77326393c8e0ba85549e3b170402983aa8bdf17042f74f0585c6087a778c5c328b13b26171828a9d531efc07e4e9b8242133a74bc09106713a3635d94689d0f0eec02f83da9ceb00e40198f949c2b05b41994d8d81b60a6c13a8d8d259115ee73a857b03f61f2c3f087f51c2939d6138949f0ff21f440fc4e67807a0c9c06882430fca1f843fc87cb04ea15ec9644e3385825172714d43d0b5e01040fe4e218a0a4dda70ac27104de160400682429c1316bc6fec0412591364e1b88bab0da136363fa87ca9ad7130c2254d6383a251126a6cd4d1ad5357639b8d538b6e1a6a6a6cd531ace03540db81bf1ae2358c6a68193008216bc14d80d125921f2c3e887cd0fea20544498dfd058a0b2c6ae82750afe194c6c686bf0dd2364c11393469b1b16dc76986931b1a1c6c0c083529bfb2bcc6fe8d5d864e35726fec0d506c237f25dcc7d30f7a03e257bc5b715ed2eae41188b896bf2eac5af8bb89bfb0d945d58b5f840a2d7a584cb09040a2b826dec82306e92bce1b0836306be2ee45dd833d15e51e763ce88309b330d1460e4d679aa652cc13580d51ace168c25885af0b5a3bdc9e48f1105220afc16086631d4636dc111803d19e252443e987bd01fa123c2448f051b323bfa6c0c051044a520a6b3cdbd1ace3532469c05111a5359e6b38d811ae133c60668cf09b0303540208223055a07fc3e987bd29663604069849301f9359e6b88dbd1acd366639b86e70d25359e6a680d5008252cc0f58d811ace380c6cc82b91bfa2212701c36106c6198c15f82889bfb1254069932a9b7b36f46b84deb89e2155a6ebc33f0d0136f6020836306c250ac15e8291253252cc06a8d811b32359c248822329e9340601994dc87df13e41f745ef80a6340206ac0d50bde527497c836506be369630e82689aef10c41f64d4790b60fb26a0c3651a6b0d7c695d2f904d1349696b94909a3319849af4d1581a603f2689d4cd03fd03562f78da501a9344633085a099e3034c1b0836329660a3c3318f628ce70224730462b806a0e6498180728bd308d401a88310f4e01d206ace3301aa12c625885a90b4e37da258cf0b0b5e386a06ace330bde346425880d5293a38a47978f0b1a82014c020836306ca086410d94f30036163c2de8e971cea4b2477187cb064e1f843c7933107563d2c217840885c3034c0c080fe81ab17bc71984b11a5634643a8875f01aa1afc31586f50b6e1a3c34486731bd619cc714836306ca4a3c0f8804103fe3dec3e987cd105e224c2f488b505c216f42d0860b1aed17a6714836306ca539469285e900ba191c11088918b1e189a339c2310466527468a462b8bde38cc31586bf1c520d8c1b2949d043616f433982e10466351c37583d685c30104170467386ca17bc1b1821b0b0a52747198f111a3e1a3c1198dea8c571afc1b18365293a086ca7985bd0c56347c740823328620fc2315c0411a220b860ff87cd11264d1a06ac5ef1c6612c40f48d2b1a3222446eb837f008234440ff87cb0fa61f343c787f50f4a20bc4498d13116a232c2548d351bfa4d1c2f586c10d8619cc444862b25aa0bdc2f78e2906aa33c46de8e67057a180c7438ec90e8e0c9c403827504e203541704dfd86c60d942de821a9a6b38a41b183651a6a16f42e082211d52012ca424d35a68e17ac3638ea900a6113c1d54d139a3212c4688949d008207fc3e9882f0ce238a46928f7b073234d47464d1180820dfc0f48233293a53cca728d130cae344496487cb0f1e222430294e69baf38cc2f78dfd0bde38cc7018dd703fd380e71987d30f4a17bc7148eeb293a347c01992d49bfb08cca744deb8bde38a47198eeb0b820d8c1b281fb0f961f343c788930bd6191c313858f0c160884778804b1a0310c41d548918bde38cc2588d2b1a3234044484d3b8faa07ea680c36306ca08c4119821b293a53cc68a8d470b0a164468f8d1305861a4c680873701a234ec2529390912317bc71984b1112237f468f80331bd537f6a4e85ee9bd717bc71984b11a3207ec3e987a51c524b547754de78b6e) (ReplayFast.packedGroup 6 0x4ed479647a382023c3c3d18f731d763c242168a22874b20cc1c183a507d9288e20c803b0202169ca738f5d01160e0c2b285630ace3dfc6388c7318ce288c1cd846308ca0f9441383a58f1a222402583a51d313dfe20c8f7ea73b20cc41383969eff539c7ae85610ac63dfc22e8c809eff15842b28c7a9d773dcc045841b085a3dfc2d3803b1d760e5c41887af013e3e262b085630a4a320275dc41b1d753dfe20d94e70ac2158c77d84f919013dcea738f3f1e923bd47b0c423091610b475dc56118e91e8ea7385610aca159c75d8f610f463db47ae8d451ee60f0479684b3086232627b9c1cb0ac215940dc8563019634fc0628f7315ad35160e585610aca06e465984b31e5a0f040658d451a7d1e8e952840f29ce04040e585610372159c7c487a3191e10c479083c10196351469947a38116072c2b281b90ace4e742188f21276a0f0472280cb1a660144116802f018a01cc7bf87a30a4a1eac04c539d8ac206e40e085630ace327c292819916713e262b085630ace13e4a868483273a03147c48d38a73b072c2b081b90ac6159c7bf80cb1f130f047938431193d3dfe2b0856315ad3d860e585610aca06e479f8f451e92120c65984b31e360f040658d451a5d3aeea7381cb0ac206e41e580cb1ec23cfc7a48d2f1d76031456585610aca3dce22e8ad09ec3072c0dc83cb01960ef4a7385671ec23d746cbcd3f1b2e3cb27b0c1cb03720f2c06583bd29ce15842b38ebb09f23d3e6998f21018a3cce2188ac69d7706e495281c11e66066475d4f338ac2158c65b85610ac614c43128cd89e1f539c0dc81c11baa37140ca8dc909f23aec772c1831b693aee2b08563169508062d482009d3316f49898f2c9cef198c07082c105193956768829b1c823ab474582e32531387e21494849bb715840dc81c10ac64a94a714d97818a10c45628ac09a8b03145654be780ae171c1d54b4d8aca158c23d936b003a16449894ac58aca158c2b38ac308ba2b123e2c8650f892cfe02f931288c30a949c841019b2e541c7a7856308c204047bf841b167e3c3ca738f6109f2122c2168c72967f04047bf95071e9e072c0dc85630ace539c7b084f9052e376ca8784831ee605041de8d4501963ccc59ec0c508622b1214bc1b90382158c078817f032a13e42478b3e820315842b1873702023c3c215854c82032d346ed8737167a0e3c08082910d2e35742c886610cc63d8474c939d052e1bac75d4101969a376c73b8737006e15842b1855129ba05d4a828100969b1cdc59e85610ac65354a7285511ec2042c34b8d5d0b2213d49ce4461aa0e3d3c045874f0eba3e245a68f7f1dca53947b0846129aa3c3c2488e1f007616aca8582911caa209c75d81431ee61bcc5f34e1fa9ca3d84a6a8f0f0922541c7a78e1f0b5a00e4a5c950b88320e6aa5cc0390b5a52e2230d4e51ec22cf423084652a1539561578e1e97cf159c2b28b3d09663ccc9da8e5503d6215432a95071e9e0e0c236878d009601449898d450b7a04fc4448ebb07ca387c36482af17cd3b967c48e771bb600dc2b081b90382158ca898f611dca1b8441692c51e1e10aca714ee5806e4aec7725513aa2615942b1838d260e11ec74c8015019a0a9495680fd1e1e1b8441692c4aa2715942b184a9092a3c3c7b09511a55a005423d4e77aa0e10547a74b4d969a39daa87cf4f2a1b13e4a85c5610ac632da5a6d5071e9e147c7c487570e9e15840dc81c10ac63b9419c81990e72060c38f8c37169a0c9c27c8e9929fe3d82203c5650ac6159c20384050042165c24055078aca158ca838f610ace542c206802108f53aa67548830aa17541c7b0859726d5541ea838d96a73b15942b38f731d0e4e72a84c561197d541e2b18567290a182c213840f085210347878f7f010a00ec245839510621ebc04f81831dc95416370882d0729540e21295008973031454e44b78e36154221cc4b9096e10e421b931caa03158c2b38407080a004c2c383a0a9ff15942b194dea9fb108c1cd54f18cc61a6a9cec4b31e652cf659e85610aca158ca7c939d1efe33142908c7b29e253947b084f909163d3c2138f0ea9e3071c0dc8ddb02a24dec25283cb1e1d53b60dc81c103314e769ce861d29514e76a7c8b3d038e53c478794ed273a53ee2dc93d2a9e353c42b185610a9a53947b084910e6e3e22a7cc5650ac232caa78d4dd1bb553be4358828967b53c42b085651b2e2cf46a280c515a12cf6a77840f029604fc7b98ddb167a3c3ca7bc49f104a20b443784dc967b376c6cb8565037207042158f7f032a126c0bf8b3ca9e30994a5454efa9520994a76c5610aca2b442b085650ace32642288c7aa9bb12a42498f8929ce3d82a66c07101321eac3d154a9839615842b281b90ace3264665845315a2527e04180ca9bfb01449534d658eea0dba5b2d4250e4922562b285671b2e169c5b28d8b1aca37f4a4188950d9635a4a4f839910621e9c09f8cff295220c43d392d4912b2d946c58d65290637f46cb85a71129520e24294e51b0937f66fe8d96956f038c2404895956e2254417949f073137f6a668d691aae08cc09f8cfe9acb35446cb8b651b16127c01f85a7073220c43ea8d6f1aae0acc6fe4b659b2e169c6b794dd290653b46a8803f29d20e644148893156e1afc01f94e9073220c43df8d651b3a0adc5b24d658b6e1a5c34c87370cc2)) (q (ReplayFast.packedGroup 6 0x2b1615a8200956f0f2c68546c388622f9a300c7f504e112de0ba84b6874b16a496840c18b4e0e5a04cc0c10132535408086010bfa0e942d38dfa8bfb00ec6fd43a58182026430083a5106204043d786c329aa53942fe46c38ac2158c39b87a30aa2103c0ba809f0116381a1d2c60129aa53946fd83a50f46103c36148cb85a238ea3d1c5610ac61cdc2a646c3872e37ea300c60129aa539408085610ac616a401c86c30e6e15342a8840f02ea1e8c41883971dea3a14763808b0536027c3e782008f4700e42d487af0faa027c0fe8201011608c41138e548d8700e408085a929aa1b0c78a83a510621f540fe823104663b0409f8d4a8d8700e408085a90c021b0c1d288310faa0804232c2b508c91b0e08085a903d21804a6a8ef51df652e474283830cb60a8c10087cb11121b063028e648c0353540808757038253fc07083ef067217f40f485a9007218043e587d3105e0e9477a8f151df652e473283830caa181444443a58d820e9479f84911ea5180601c85a903fa08043008231044e0a4476093471cb51b0620f839a8c0300e42d481fd040208c41138291056a0a1c75082e31c6917f62b285671bf638947068e071bd20dfc2d3803b0caa1244a8581ed0c0a209c44484fb8b86170425ecde5276a38021f7c663058235721d2c419072d05de5e48396813303040808dc5011602640bb8dbb0b4e00ec20c8397104e20cc21883ed0c0a36a20f7c561037207042b194e282ef1054218842b0ac2159c6354099838e06e46e080991b760f041de814e813303046e28dc10116040420c803b0b4e0e5c414889310621ebc2b38565276a369c2f785610ac605dc2f685eb03de15440ba809908a6031464c8c8f1a0a13641e28dce83df169c01d83971052224c2f785670aca4ed46d381770bda1cdc6f086c51b9e0f1468280c51bf905de1138da2818304042b285670f4603046ea8dc51bc216940bb8dbb0076128ca7e88310f4e0e940f78dc1276a0f146d38d0500a208b403a41ef9bc237546dd84a30b4a00eca7e88271066106c04584d703de10c41f541ef8bde128c2d2803b29fa20b444c88270f1e0e0c67185650ab2158c27c84fb1b920e349838dad03de195c1f786c10d8622242fe83e5111a219c30084bd097e01541d546018ac215942b38c988bdf15942b385c30b82369c9da8dc087df195c34182a31b450e966f08dd51b76128c080874f0ac21d746e7817b8de61b1465e41779bc204043a785610eba05dc6e786f30d8a17ba0bbc1771b9213e40e581b90ac6159c1de83cb1b8234140658b3c82ef0e1c04583830aca158c9838dad26d611ec0f78591019a00741e593131a0a3704017843100a61e4441a8f1c81831e8c0e585610372159c1d280c129ca05dc0bd83ef077a0f2c0658f4f0f460e94060817702f60fbc300848d039606e41de83cb1e76032c6a5862b8862031456246018f460e940bb84f902f62adc1f7d4e50e9e1d742b186f307de180427c8483197118062b08f670bdf126465e43ef8ac63de47ac848d1d3105ee1d287a3018205dca72817b0ac2158c1f78f791ece120c7b943ef82021b147ac848d2a1905eea728101039606e42b18567028605041de80cb02f63d9c6a58f3b09f22cf20bdc5630ace1b1c7578eab091a13e42188c8c82ef04047a9817b02ee1b1c3628ead02863d120bdc74f0eba529a0bbcf5329ca3cfc24680c38ac232f2060c3a50f4604042f794e51b2e0dfc2d3803b084603040618f3f1ea6122c32a839b104e05dc44481e91c0d05de2b285670b86170472093b51e35030e211803b0202169c1bf94e50aca159c04581771ece030c25188cb10621e9c0bd92d51e424ed4a3f8e4482f708cc7064177884600ec24583ef107e0e6a061c1010b4e53947b38d3309460f141cd8f21104e20cc6bb40c1874a1e8c2f78d97020253942be817b1e7e3d9c04585fd0c0203040a08d328183539406284230946030401d85a7073620c43d780c31052224c6798559013205dc70682332a0e18ac36086c3009e4c72060c03b0b4e0e6c41887af018105ee1d287a30bde3d846cb40c18182026a061c423007605ec0618098aa0f169c11985eca9bb050c6f84d9782023bd478a8d970d8e050c75354b98aca159c2e185c11e1f38ec9da8eee9b2f3c54a728efb091a13e455bc74f0eba365c55b45ef874a1e8c080874f0eba1bcc2f78ef51e2a3c0c3628499156e13e46a2d4e51df52ade2b18cb88bdf1d743d1874f0de60e9408085a700763c3ca7e88270f1e2adc6a286c70d8a3acc2f7813f1a7208b402880c50c5517be0808f7f1e8a04fc2f78d389eff15942b38e4b276a3c9a55bc1011ef200ec2d38f0f29fa3d4c41887a70eba1d3c3798d450d963b047bf8ab70b2252e4712813f1a9608cc96a54b98aca159c7438f3a9eff15842b18f671ee713e465b4f0f8946125c7bc4ebb8aca159c72d93b51e7535166a28f531ef2125ca7285631ece3a6627c8cb8956f15942b18ab69a8b15842518cbc98e703841464465854639fa1d2c7a3074a00e470c43a59f0653947ae8655020216947a4808b1a8a3a64a7d8f09092210642b285630ace31c46398c67073611941f283a5104d35166a28f829b2f050c37a4d45a9ca3d747a481cb0372159c75d8f091a8a3db41e583bd0196365a6a2c4871a893aee1c7842c9d3307a470c4a239c9e) (q (ReplayFast.packedGroup 6 0x34c2408f94818715942b393b51bca030ca7385dd08d60f8c7ca80d30ace15949da83c11c760f147bf849f0b4e00fc6d38f851c6911ae06185dd059303c444340c388da164c3a785650eba159c2ee8ebb08d60b249da83c507823dfc3798e3b0d8a1274061446b8aca158c32a86571f2a4c1c02742c98bba3a647008ebb0b4a1d3c3ae85dd01e200f415c846b1caa1bd43638231118607fc16487d129fe22642f08f9488d73aec70082b90b4a052c7bf94c111561f540f48e3d0b4a11b42c885dd110a0f8c23581fb05460abc0278e5505c61a72235c5dd07c608c4235446d967e3804260804f08da395459f84fb054e3b3227dcda7167e13ec77784c1009e11b472a82310b5253fc7ca85dd167a00e43e244fb8982013c2368e55046216a4a7f8f95167e177402081ff0fa620bc6d38b3d092613eca7e8f1b1c3e3cb23e2c1ff0fa61ef42f783cb1efd17be069848901f9178624a868289f7124ca8544c1967e38f402e81c70eba09ac26082f1043d130659f8e3d26da501470084c1007a0a842d482451c7a369c734808925921f2c3f087f50482160475644c18bba52b2235c13f1ca901362de85c30b8201346948b3f08d63dca236cb3f296d11ae2e185c1009a34a467785bd1c7a13ec15082ad009e3c1472a404d809a135c03681c703723dcc07dc0f1029d01362e085c30bba3dfc7b08f4f0b82170c0268e2f1d75013e2b28567268d01362e085c31efe3d840a185ef0dd63b94a5c803519de0a4467285bf0aee15fc2ac94e70d2e3e5424980d30732209c41888550f7e1e9c235846d01f6057402685df0bc2186c660404d80f201d40e7804f009a1f142604f619ee601b47b04ee599de17042e18ee51caa3dcc15684fa9dcb17747a783bd19de0a442e085c31c5e3aec37585bb0d32198c74482a109f538be67782b909f533be2e085c30bba3b947178f7f19de3d3a8ccc23303fd33be2e08cef2972170c7178f7f079634a4968823309f533be2e085c326b633bc2548493294a3aea677d35b0b82170c2bb85650ace33bc9da91991c5a53fc9e68f9499df4d6c01f85771dca17042e18cef1d760e6441387f50afe16f471e8ead23323a2433182bf0516007410f4ead859e0b8c74480d104e533be9ad803f1d5a13ea672c5650ace33bc9da8ce49d5b15dc2bf8eaca6b717042e18e2f1efe3b942ee8f4f82860f8a756d3c107321784a104e2f8b82170ca3f8ead1d7638bca5c935b09f538be2e085c31d5a3aec36284d70eba17743a786f328fe3b9471783e309f604fc5cc82331a5138be2e085c31d5a3aec26b8e2f1dca16f407881c70372053c18883c11e9d52de71e8f0580ba3c129adc6c50aee15fc9ad4ead8b82170c75694a5a9ce3e52756d4a528fe52dc75684fa8f731e843dc4ead8b86170469484d70aee16f42ee8033046607fc3e987a51d5a0f62a5bcee50b82170c2bf85bd0bba0f0471e936d00ba3c141678e8909f6036c13987fb0f7a52dca56c13f07c5529e76693b51c695296a5c947f1dca15dc2ee84d7279a0f8c09f83daa8ff17042e1947f294a3aeaa3fc5c10b86177424384a128fe3e52a52c5c10b861774a738f9509123a62772c5c10b8617747728e98a8ff53941f1535b80824f029a3ce89276a38b2772c1c703723b940788150a5a30ef42e185c11a5200c42bb84fb03fe35ec3e980c50f4a01e27cac5650ace39149da8f209ee7170c2e085dd1d313b962e185c10bba3a647728f6181e24dea772cee529fe17041e28f21028217bc7b98f6101a615dc07e86e1105a0f2c1cc94b89ee7124c1e594b89ec300f427d4ee59dca071c3ae82f10b82170c2de937b078a3d3e9b68e3c9dcb071c3ae82f10b86170472a85770b7a13ec11881411a5200cc0ff87d30f4a3ab471e80750096087a756d3131d57012c03a4d298aca159c69493b51a1d38be33885c10b861d3c3ae85dd0de638bc7bf4e998132369a72ac5650ace3aac9da8e309b4f15942b394a49b3b026408085650ace36742e185c12949367644380991b4e3672726c03300a2393403a4da79b4e0f8c17182bd28561d5c0e083389b4f36a41f180990202050c09f8da69bfb1f5c3cf4de9844e08cc6874da78b52356c6c58cff044e1b146d34dc5808253d26d4c0991aad13ee2b2856709f5221e04c8d57110e17f61f180990bfa36426d3c03300a24d6a443c099110e22525f1cbe3052a0a9c73f4be39d420a6c73d488787c6539404c8101254a109c6bf8d8517c60f2c1de8cff1af600cc02984310466221ca568d978f4e20f2671c48b082e3e525f1cd8b0906543244ac8951ae90f8e04c8d5087c3158c2b383e307c22f8a2fec89529aa35d204cc099167a52142138da30bfa37a46719485084e103c70f81011bf60304416886f1c32342c0a08e13092e04fc27086cb1be1338ea428427081e040467187af106203046fd4ce3818a338a679c183013d338ea42840f29d532e62958cb697931f4c3d294be967b0264a42840f007204042d48bc910620e5c59e4bc98ac602642b3860b081a00840428013290a103c70f8039020216a43d787d5013e07f410083a502ea08c41488bc9197204fc69f81831a3932e67728dd4979304446d74b3d8ac602642b3860b081a0214a4284271c3e00e408085a91b763c2459e87ad0fa607f41d282311a4604fc7534b3d881e00e404f81831d8d) (ReplayFast.packedGroup 6 0x22166ed85610aca158c2b38c7b193233141ef94851e9121860278861090612cca7c48618a3e539c2b081b9038217746c2809902fe03c407a819516811aa62b285630cc21202315d4e71df511861f8804f074617741e843f18bba221c23083f11bf616a4a738efb01ea034c01e8d751f0a3b1a25cc6630d29118631586a90796118407a804f039606e4065879f08621f1425c8d7e8f3f15842b38c8e8d530f2c2ee86a9013233fa354d4e7079634cc67f879f1bb65404354479f8856109c67f86a99a7e0a5c69744b9818a2a92230c3f108c212e42ee809907c6050c6b444b987e203d425c85a9046600f4a7386a907963bec7638d7501a63e12354cd3301a622da25cc1b9038203c40c981cb1bf637d46ab83cb02fa342c06584b888c308c411a8ab71bf50fc62ee85a708c20fc435482311bea355c04c803702fa03d406982a926511aa61f884610c56169c07a803f01a60e6441887bf0faa1b046fa8d5705521e7a315c5dd110d0fc62ee886102860f8c01f85a701ea0e6441887bf08c2034c35483f10c562214119814b116f34747c28cfe910b034c01f8d571bea12ac3cf48619be217746b48099006e169c07a846101a63e1475046a98b4e17743548041110a35a44308098910b1aa402085a70bba050c1f1886181ea38a2354cd570d5237c23cfc17d01fd1aa602785a70bba026401b80f5073220c43d3814b25aa342a230c5a729ce0fc42ee8d85013200dc07a839910621f543cf8eaf0d5238342ee8099006e11840ff46a9a9ce383411986a88f3f177404c80370b4e03d41cc88310faa1e7c1188e0c8f3f00dc70686c1855a07fa230c2910542118474746a9829634ca315c2bf08c112ae2558ded056639fa255c2a1053a37d2230c7570382198c171833905110fc62ee83f10132356a1f8c3f11c96013c07a862b08c238ec2d384ab073220c43d393911bca0ab4718814b1a1e37a496a446188c2391407a80f107e2392c02785630ace0f2c3548e410862323427c85831c9d1aa668780f1039606e40e095031c9e06546ad80cb02fe12e2230c0f501e20fc4725804f038e15943ae85630ace0e3422d930705ea118471d83cb26d611ec9bd859700420bdc2068e410862322c60586a90232391c25f44618aca158c1c693071c5a18ac07a85a729ce118472d4435886a2232315c5650ac6034c0688e4529be38b2255c0411bc90fc66ad84ab1c82013c2ee809901ea0fc22c1c42b03dd12ae02784d707461774255950307a112ae2ee8d5b013203d40788e4f0ac206e40e08d5b032a05fc5a043f18ac2159c2188c8e87cf07a4442931911590f8615c82b31dd20ab41f083cb02963a9a1f0c3e129ce013c15980f529f212cc76b43e185663b7207ac0f507e20f841f382b31d8e539c2498ed687cf0f841f8803d0b5203d402783e709563af469144aba9ce00f42d484931d7a34ca1f3c3e129ce0fc401e85a9009a15842b383e7093e124c7ac814b1d5e08c40ff87d30f9a20bc44983970bd6117e2278b8e87cf0f84a7383f1007a16a407a81c70eba38ec77d848f09123c24781814b1d4e08c40ff845f0d7e0f9c17886631da5117e3e688930b5201342f643e780ba087c2c88ed287c30fc401e85a903d203d40278381009a15942b1856707c238ec78a82b9092a3bec1c6930708f64dac74280cd004216443298597081a3bd41f38d2326da0b3c13987f90d82160a1f0c3f1007a16a40f480f501e2013c1c0804d0aca158c2b384a92716396c1c6930708f64dac74e80cd004200742c886530b2e0a842068f5307c209cc167821e87cf16a40f4838100a646643e5878f0f1a22241f38f1c87c31fec3fc882f0b060e5c16583e087e303d41f88dfb095238921f8c3f129ce38321f8c0f5092637ea07ac0f5079601149568b3e81eb013c2b2856307e2544407a435b802a4ab207ac0f51a6612542358d4a81eb03c47cd9503071e072c0dc80f51aae381c2f08e0c81eb014c28f8381009a07a42d4823325aa4d743cf87a70f421e3c44b87cd1e3a0d6c2f5919909b21a843b882b905660ab407a86d10f1a22dc43084ab08be22241f38ed087e30fc4315848f1c1a34cc119803300a601d43cf878f1e3a10c479f87c5884e5402315c04d0ac2158c70c8f5d1a7e16a411980530f8a1e7c3d3878f112e3c741ad85eb08ba113c3158c8087e30e1c2b285630ace4c1ca73847b26d600842cb840d07e2129c7128d4b1d3a3d4c2d4823300660a842188ce503fd0fc670c8f831a7e3d2474a823308620fc4672cf1d198320ec3e94b3f967e539c6608f8309423db2660c4a709363de259fcb3f0936123c7ac4b3f9eba12247b64b3d832615423e2cd3f0f7700c496a462b839606e469f8f5d084e36447a485e1819618aa027c04f08d9130607884bd838e06e40a7446d8aca159c25e404f8bba013c74c40c38aca159c787404f8aca159c2368f7f009e030c7ca84950926123c75d84c1276a0ef471d44c19dde3cb4235c42b1bb5030e2b2856329ce11ec9b58ebb002a00742c884a709524c4c79692ad1ddd013e02780c31a5200cc11985a909821eea027c0d301a211ac7ca866d009d130615984c0874b00cc1d244fb85c60c8a260c5650ace529a236c0c301e206e40e394a08187030c76680c31b4e380423685910bba16a459e846b056600f40be8bb9259111ae2b28563019a))))) (q (q (q (ReplayFast.packedGroup 6 0x12548f24f9f9fda3e7c7d084911f4d3fb67f684a909263fca7f6cfed092a3f9aab6c493229155a61129568a94355b4a50854eaaeb19543424fc3aaea3f8c7d882271f8555d6aba912b045a43b2abac2250466461241fc83f07d955ce842822d22aa4e8483d5131a26241cc24a9136aae30b0c0a7556f846601ba469c5a911a555b639b854f0a3a038c8b9c0ed05953f5e7eb9119044a45caa6cc33d29b155ae5bf8ae9067a2dda8b0c68f0c554406880822d0466439a880d101044a4582ab4c05100df00cc0375549807e12a498754a38cda5522a21c08929454f6e0c3944327b54bd627592f4a9b3056c6b14107820e5362aacd559169d559e3828500aacb039c23d5563a1ae124486255618eea0dd29e0c5af2781557e3ba8648aabb1dd432488a327b5556e0d981c30195556665d852f190555361c4838707a55046a08833f06962c42a08cc37067a2d4a61dc70302b650443934b578c821a2caa64b1596ae0cfc1a58b1496af2d5c19e8c3aa827139c95b44b98b6e12e2196c5d128250b7e0dd81c301264a7a0d2c2df034a0cb29f7c76f067e42749f794929573206c453949295532ae41a68aa8aaaf015c1075555a71a1682591c34106862c8a401c7ef1005554e29094f4aaa31144652554f8c0e189aaa6c6072a9718842d04bf389d62fcaaa4c0ed08fd2ace08593669543042c1664a9995420d241a58a9895432a841a38ab2aa8f0ecc0355545820e064aa4ec7550eb65272aa1c68b04f60b1aa00c7630ec20394a005541808200f4861553f8b2a166c322553d8ee60dc2610c389184154ee58e8c1f068a3182a9cc5d1077554d63eb8ef098430e2ca868bd38162111a58fd53517a630841a08b1eaa6f113c59c46d58ee61b52a90c0652a55318e6318b1f068a308258bc33b068e0d2458b4c5f98be31342278c40830b07441a3952128860612a9ad53516060cf45e35535868e0cec589550d8b265432a95c7630eaa1d843a6952aaa671834204553184da4f8aa97c3d507b613ac1dd552d89d65032a95d3690441547e94f951f005554a635094f8825704aca5f82f4aa4f0e34a3e8a80a64f09fc99355259d0e0f42a91c4f3291954860e8834706e1547e082814ca9730c44a5c551d88e219baa8dcbaf0a9d54660e8834b117a2eaca6055178ed619e4a7c55158b22165c32254f58abe427438294f4aa2706cc26855119c660bc2093c2f105de049c978550f8eaa1d6c141950705e952562989494aa1b1664322550b89de51baa83c1bb066d54062e883d4a9fb07c40f982eea9f352643818345117e1c927c4c55d1f121c04a7ac877111d538e2e485f8a9b31d8c3b0818f021e51e40e648119e360d140ad8810965318fc59454c18ed619e436854bf83e60e3433685a0a97309eca0a54b7856e453aa56c74d0eb61a2418986f68e7b09ac33746d78cc21a62369c6d70e7a1b4aa53c33f0e0619e439254a58cfa19ec5cd54a1a6be1472a4ec51d03761352a4ac725282350440c354818cfe230aa3fc52d0cfe1caa9fdc54327f551d62718574897f04ac17a4119823212fa6cbc0531c4e365c039546583760bd23c8c7a10f21508628d851502d64d7aa0fd377266d01bea40806ea83701041cd5413875e1912a00c0e903990fc62c6858b07e14fb60b8816908fd4f4609582f2a79b01040ff53c18082507a0cfc1d1031b0d2c45e418b8316067c0c653bb807a07f29c5c065043d4d7603492f08dab0dc45d586d4a6b7431c69490e4a68f30241e9532981c20a2a050c6a30da90276050800301394c9e0b283369373075c0c946fd93720e5a1bfc37f0df9363632d8d8c9ccf0a7473348058aba201296ed36b25b939a63598e6899e702246794f8580723e12989c531264d4afea4e92bea5070d949415307893a3ab26d3c5c91b4d33960748ce48f6f16bc3db51998b524662360c03d0d814ba601d950aa5a3152ca7d52bb806e4aea94ec03b29f938fe1ae8e3ea1c3077ca32509d82be506a7c4c52527753dce1ae92e89d7b16bc75e4f618a5e3e22778c22d1de139d60208e749e3b1acca4a4f1b868a51d2787c1d128013c162a093ec915b07b44564ee58efa4f42768c56325393af60208396923b3af448e89f9067a250a48ec33f0696247275ec9df14360d144904eb98b4e22d2756c5ab07313a66282840a9cd3167c2ce92a100560edc26940dd81ba0442725c3f7016a111a723c6bb282539062e485cb0ecd38f633182bf0d310b7e35182de9c5f059c28c4e2d83b615ba6d3c6070b6216826c2c0630399356e6ad909d053641da6adc2b3053a4432694c4a309524382677c0d5044e088c75c4ce5838206fc605c6670519300e2ae8ccc967f0cec19e8b00965318ec2d04ab78a720fcc9cf8573036206d428d87550fb522de0f287890ae12216331869290c30244285840a8f6f0104a6c462b8eee1bca235c563180511860ec92ee87e34a7c0a643e38912128424f862b1e290f8632b827285930ae41528dec852f06e40e085630bba0fc423094e70592362c7ac809901e211ac0ca8f6d02fe0a5c1f094851e890f8627c841b16510a5e2ee80991eda0a5c2138f4485931184a738861059211ac7ae42c98bba0b242ee804f08c22184259888507c6034c21585dd07c603d4026804f07e211844308885071e364425e8e1907c200dc07e87b7084e1e3c7a48431074d) (ReplayFast.packedGroup 6 0x23446ef855d07960f047118f771e7217041d3883d10721f5443793bb0bce136c24d92ad1f014eee2d493baa9ef23446ef855d2bd653dc7bb55ebabd63af471155eb8abe157441388290f1e213422c95eb1f0e0f0c1e795eeabd7157c2ae95e31a920f14afc46c184621b02af3c08b07d511a62ad855d01a611a2468d5e72bd63d44afb884b0abe1164afd8f8711a23c4c1e695e31a9157b61df95ecabf7234478995e72bd63d44afb884b0abe156c2ae8d9b08b2022c06283eb1a9221041e088352bf3530c79c55f78abe156c41983eb0116366aafac55d07960ef46a48e271e7157ce071802aaaab0e1c1ce9554abe313c49fa55ef9a9257b679c8053075157ae4688f132bd3011c2dc84270741579e6cd88d11e261084a6a8f80abcb157caf248d199f6388c4688d490abe3af4414884d281b578c22c48d191a233ee20f8d9a91a3010c7118cfb0abe15642ae8ebd104e20b43c7886f027e04b40a081391d7e3ddc26f84dd0d96121424b8f871eca3e041c680e3078e3ce4a0692db074e073472c85bd11a1579675e882b08b1578e0628d9a9c9b089472655e18cb609caa06c50908fe11ec359940cabbf20f43ea83a48bd301442f447df877e10945e9460189da56ca2bdc22305a207e42bd87cb0b02180211bc45317c9016e0f6805a8143081405082370fbe22e2a0bc3630d621d9a943c60f282d08869438220abbb1adc26955db8cce0a22a5dc5ad29755766aec8a63152e19f44de55d9a902297c33d89aaa90319e4a4055d78cd219943b355d58d661d9c33484d4aba7128cae8c491228d573e25184a920f1338e82e906520aa338c8304b718ed61c0ca168b710e4920ae427882aab9b197c32e8766ab971c042918720ab93333c19f8c34a72b0cdc07787170e2211e2759c0a927293ac67598eb103991ab635686ab0b41552e309954aab8f077c19092ee88c31e0c18e8460ab8b47d48fe849123cd570e08f81e10d624ebc18c81511cee51eaae0c319259956fe1d793052b7b070c22555bb8bee51a2adcc4e3075e0f62adbc5f30bea4bca011c023081556d6343862aab671abc269407988ee147203bc079000201daad8c78109de15b2ad7c60b081956ae2ea8766a94b5294ad54195a66a065293cc48b094649e2ad6c10902060d9405b81cd02c6503aad5c8c3173219fc5d455a983e2095aad3c1d306e55696085819aaa8b148c22e9276a1cb047c0a649b9a1ca4962087c1b5037a26e4aa2810f28f1568e18d8460ab43077c1bd559f823e0bd2acec2970201566e0f084f32b271e0495b553b86420c6c34c4be197d62aac2298be0983716c42c78609262217e2570c33f15c12e0e1c4959296332c6460d834518a12dce5718b83068a2dca5aac33f16a95046a08953aab332e845d3852b15d1565e2549140a60f00d4983519980664662a85c7812a1552e635a94b8a64f1c4499353fb8e164fea9e8c6bb27a14d762ec935c9e3b049478e44398abe10e225ac55b096956568c682232265564e2e885a0a4d7493c831841924d556468ba91ff044e446aac7c50902e556362278a40ab1729b453d845d14b904ae09592bcab13089c87255878bce50f2ac2c41f0f6d560e1d78e46820f020c0835581919e4eb424f848521b546069169181044e449aabfc045255955f62948cb6aae702442888172aadb414c0be90729a2716bc0208d12aab31254826553f88224052872d279092643921f3d1a9240e0f9c8564ff99ff24042a62c041298941d624884a920ea089c86c54dba0e6089c9d09258a94341d4ab6907ca0eb12442549074a68f48d48c382272259429e8bc9121044e483a845d259044e464a839d0732106089c8635067a062407c1139066a0a740a4809822720a53e9e9409153044e46827c9d18f226a089c92a410784ca041a5b6c30116d9041e083874d26ad1d867c58761030608cc9c84c2183c6055a3b0cfc31f263e640be907b044a422a083c25b29b61d8c3aa87610e9a181c08393df18421914a8a953f1b4e4da44aa41078c420c7ca71860704b64f7c32285d107b2096c61084eb27be188418f94e30c4a536c130875527ee096c08390a71f86317c19c8fa71f8e5564abb844f2ae630a619e8c289f8f3f1c9a38233044a467a2e9c5d3043550f6a1e95609f4f1d547d3951507425284abcc0131ef5016e302805b115955de59c833d185955ceabc8b2aaa1b09dc9b054db8c4a4c2422fcba308be2e22853c6250c42429ca6b957a9fef3fdc7e282271f6d041e0eb955b27ee032c0ab89b9033202bca86953f020d4d8e15f82c3266a4d8aa1ec8a32abd2dfe5bf8b6f06022e9286bc08d29b540be244849b24ed40762508499090e435a7fcd121083244927e3cfc71f72089c7fc4f99a03a08948174f8f9f1e089c7cc5391a03a08b48065347a2a208b487a5177a10a0894ab951419c1216bc020943ca1ef16ac8aa50a78ba645dc2fc86f106264d1a852d141045a43c27e4d0a5215612448534faf81a6124c9c84fa989224c3a4aac9551f923eec7d4822b1f5d3f2687b823104463f2287bd5771fb525564aa8235045208bc87b5177843a0f524aac95521d608b488e4955846608948bb494d92e225341808954aaf7174c9785579889e2d3aabbc2271f8154061138e509fdb00d49874fa78c0e5454322953f1b4e54027d0cfa10952124c8fc4fa1a3da)) (q (ReplayFast.packedGroup 6 0x35f42d2841f00760e5c41887d51c0a2b1476740739af233f41e28d88805f35cc018802f1dda530c41e87d51bf23b1401c887c805f35cc01885dd08d20f6c6b98d21005e03142af855b0aba37e47628e63056a0e94119944300e610542108ef91de63c1c2618505192e33146108ace88d30f147808df91d8a398c2348ac51b721f2c3e9883310e20eb426d8ef30932121c3058f071df2038c282847b075e10121d6c55f0ab6023430283ac914b157c2ad855d198a0ebc64f40738fa61e943e588550ab6157432a846f001601cc435c0c51ae511a62d284a1007a0ae426d886910e621ac3c787d5114a530c36081ff1c6e3bb4752822708d133ee35786f299f3530c79247b3a986168e1de8d2689bf21bc26f437f8ab60dfa26dc55d26550dfe24c8536809716e4018804b06fe1ecc20785890b623c346fc8d73082a3bcc7628ac50f961f4c3c787bd10e2530c26d8eed1e0233ec77c92bb1b72168c42cc0c5028234822d1c55d0caa37e42d88f0d1d8a2b143e588550ab611bc06d8e830fa61ef495d8db9019a00343dd87d111321eb43f082b5007216242d188590e3619e404b8175068a15547318baf26820a342be82bd1ca208c475248598caa4aec3408db90d8e050c75247b386fe012c0188d731d8a37e42d88f0d0b12157c56287cb0fa61e3c419885110e2530c5c284591dda3bcc06284db1a420f1478047b18d9252ea26dc55d0d8a136c25084871b72388477c437f80960dfc2d88f0c86ff012c018837f00963c1c233c4211ae50dfe783855b0aba0dfc78086c50932136c3d8886c86ff3c1c2ad855d06fe3be432a848d08ce21643d8c8810a6a1c7c762437f9e0e37e43d98cf91ae61ec41bf4cc19982530a3d8c5890abe15743d894c31dda130c2e084788f6335cc2ad8839110614dc0bf87b086ff377c2618eed298620f43ea837e9b37377c2718c7499f31ecc7798d73085a2e146ef8841098620d45c3d4c31dd91ece78384a70f6336e42c487651dda37e4a61883d0faa35cc1bfcac51d89012e018804b0f620dfa2e0c3f319150dfe2d18b87083a385c020837f0f6617047b547b38aba127436287b3073117062d1804111a23d6c2c487651ba612a415c839910621f5436091991d6a052c69e437f80823cac2e094c30f1e209c1bf8399046608c424e8d3d1d6a052c7b54b878b12168c2af855b188a366c41388310f1e20cc3ea94c319f22e141f5800311a235547b18b869b373af41c984a31c2d33e62ad8cf91bfe3cac75e84a3105a220c29a871f1d9533e62d18c451b3635f46c48cf91c3a01044688d829c3b574c70587bb26ea0e4a67cc45b0b4631142c48cf9116a20c43ea8d55170e384615c91989bbf15746384d9b8b4631142af855d007623441cb883110521f544268459018a35246ac8cf909863d1c21684a318e135667058ac51da935267088ac51db533e626185890b0a157423c935f003a0eec1f983c518e2128c69e47b1809600c42c485a30f6233e420f803b188a23441cb88270f1e20cca618b851c1637fc7028e1119f71414261847899f31ec46aa4c458aba127436283930f6753bc26d47b1809600c42c485a30082234467d87b108221ecc15c8cf88f67168c02088d10b123824a6287cb093a12a43c794c3170d1ec628f95e50c46168c020839710621f543a081a3035a1cfc2ae8621074a382406382b50f621ecc453881f0e4e0dcc6438c4518fe138c9854cfb8b460104468841f072e209c418878f10661f54a618ac5170a3b3c214855f0ab6157476a8ecb0a0a31a41d78c78970b157c2ad95e6809700c402585b1170933e66c18d4f1c4235f25c3cd831a9e35e43b28d88970b168c6a18b851efa107425184dd018a36525c2c5a3006a23447af858910564ddc6ec84a9010920ae2af855b0a0a3d3420888b5104e20cc1f5808b1b29012e0258030810b157c2ad855d191a32c465b83af09c60f42025c82b0b622e1475e88270f1e20c43ea855f0aba3d8c6ec80850096017c1d48f30810b168c02088d11ebe038c0218cf91d7a209c419858d0b16157c2ad8559005602141f58f4d0122023c96348d1892223425c2c5b11c3920ae20f882a91a30e649ba87ba905716c46ca47bb8ab6157432a846689bb157c22c882b072511a674192fd1c7100c6018846919f63c4a234c8d11bbe13742da8d9b170a3d941e484691eed13763dd8d491f0e23446ef8b871eca11a47bb95f52bbe388a234c55d09121374234885510d12e1e2dc8d9b170b00c4207841508423d447c0860b1d32004c1d048538c163a623ddc031081e01146ac403180621eec7c34031a9ee3c4c01883cd1a911eee01893bb1a9100c60188ebf29ee3c4c4688ddf10a63e1c71182ad045e34943dd83bf1e71214e2af940d00623afc11a88530f4e578c03b4031a9ee3c4c2af855b2bd635240188f871cb2212c3c7883329863ce46cd8b85084e579c7a84b85970a08cc7114b858abe15745c283af170d3966af58d490abe5032018d4f71e2616d44688ddf2bd63524018855f2bda20f441c88370f4e21bc42795ef08ae191c9cc83bf1cb23ce4711822525a957b6af58d4929ee3c4c2af855d2bd957be2ae86bf0de2137c7bb55eba9ee3c4caf593bba776212c3c794f71e26530c1e08f38a987157c2ae94c2a77753dc78993bb2bd70f347c353bb8abe115ca7b8f13008a) (q (ReplayFast.packedGroup 6 0x131c251844b1ba633dc6c781b501624c6c02c8d3c8aef31d424884a31eb514d6018800107d6119c26f8f070abe31ac2ad8c811d8a1c7c643870b0e721d346b98183165638bc8db8d6a89bf137c20e84210a6914de2d6848d0e3e0ad4aba4535879235ca26fc3c9000214d2233c3eb000215742788c7b09be0f2423385359e0e107c6c74467883a119a26fc0031efa10846ca44dd8e161ce21f5c3eb07e6136e2ae84eb0abe13c464c44c78952129c78343eb89d615742ad803107d6331c658855b0aba331433c93eb19910fae2ad855d09de3312000c0310ab61574275800107d633142a28cb1199219e422cd59b198d0fae2af855d0a720fcc64c40639916326c33c8c9c800300c4025800307d6141403183cf079211a42af855d00023be46988f1f0b5600d402983a90f1e209c1cb841f1b050006018800307d61414234804b00c60f3c1e4855b0aba195422c8001107a20e43d387970f7611bc248800500163484435807088b33bb422c8d268003157c2ae83a7075215dc000805311a23482031c4690abe15747988f5f00c60f2c78685ab092223443dd8001098d018e7af84691e62157c2ae83d51a86018c02987bb098f534c1d44469877a0f141e18d431e1a3d7c22cc0350b5623421f5c4eb0ab615742788cc486ff2b5433c8ad2810b1d6c21e84d480e7107c01d839a80c74f4c1e48f5f092a3762017c5cb0d661682016cca10cf2328a001c37f005e00b4207806300e600c40018469006101ce6b98ef3170a210441a884d00e634841e28b8680c70dfc017802d081e00c42d2855b0852018c0428393104e20b43c7888329860fac7958d790a6e060c76543eb8062169420783931052213421483eb078a1e4a1f5c40f006216941c9882d1106156c29a871f1ada103c2d284dd018a0f1468d4085806200b4017837f00c610a420785dd0abe15746b98f0707d63bb41e28d2100e6212c42a87bb1df2130c2e0808487d7156ca6188391106131c29b4063881e10a41f58f07091a3be42538db901c635cc2af855d10b21164425878f29863bb4261876508f616441f983c5158632640f180cb00c60eea1f5c5a5094612a46c78dd300760e5c414884d02821e4a1bfc02f005a103c01883eb08520dfc26d8f0109463daa26dc5a5188a126478343eb881e16942ae83eb0d8a31146b98ef3170a137c422437f805e00b420780310b4a0dfc7808d89072620c43ea8d4886ff00b4214802f081e00c42d28c4509b635cc783886d11020dfc263c1831d890fae7808d8910e23d0a017c02d081e0fac213802f1b123d0c5c28841106a21340398d37078233e2017c02f10961e3c41985a3170a131a2d1c3cb0aba168c696402f879600bc4208835098e01cc3d9402f879600ba3c9cd8f00e634f2017c02f00e62e1469645a39c4e0ef478c40738abe01ca1f5c02d081e10ac21380310abe0fac24c8d8f1e8e2e144208835109a530c22c8f2b018a0f0469e43eb8062157c26d886910da1e3c419884f298611640178b85018a3c641e08d2c805f357c6be402d80621694025802f07d6168c1d094fb005a01146aa8d891a9e33f415c82330d8a12843c9807500163432439c7810ad9168e01785a30096217602283a08b4700bca7d85dd005e0fac2d1885d009600c41d08013164e10545678c21018a34dc6818d0909b63d8c3ea88729843157463483af196630845644c698abe323c5608f7b2a163d0c3628c92959f10540098c3f018a2b3c7bd8f430942370a567cac50aba0ebc56793df15a12b3e2ad855d18422b3c2ae853b15aa157433c959b15a530fe69b84a11a052c9e01887410ab6068c2ae8c6918f631c463c930b158a30fc29e853b164e31fc636c34b285131a62af855b075e31ac6338c69158a14ec637867918da1e0467d4ac59ba612847b5485d8062157c2ae842110a631d463895b918cd214e24c84a71b99214630585a08b470fac2ee83d887d7012c01883eb074253ec1e5802d077a214442e8495094e168a428cd4f19fa35e46aa8cc11c21168e1de804b0742004c1e594fb0062157c42985a31a1237fc06294c308b2213c41b45a3a9f6012c1e583a1005a0ef442e80310abe0ae456294c30b46384406287d310a21162562c83d0faa2b148cc8d1a90bb15746818da11b7e08cc0628d9690a733846ac8415298620f43ea8f631ba6371c4298dc287d7012c01883eb0742004c0168047008a366c1de885d0f763384a61883d0f4e1f546ac8f631a9e340c062805325a535666aa8e0b1c2e10544298e0499c33cac6bc8f1f082a214c78c485d90ba215c3ea88352986168c6df8e111bfd0fae02583a10062011c02283eb1b3610846aa8cfd1c221f2c3c784c7877a530c6bc43eb9a9e10846cd4073818a1162017c02f006201cc20f841d000611a430585a51b1e0fac6c188d1008235521f5c5dd0a0a3a64010808f01220fac6c4849d01090fae6708559010a11ec25484c71a9e04f40e6407380e6010401d8d5480e700c42d28c45000611a4305804b0abe23441cb8827106220a43c787d5109a530c22b86470c4e0fac6c48d8300e635e21f5c3eb1a923564039c4c300e50fae6ff8ac51d9501ce2ad855d18f231ec38585050ef61ce2001c5a5082221c4622855f0ab6377c1cb88b500060fac4208073106a530a6efc8271066357e1d68d5e90e300ec9ce8b8488d3) (ReplayFast.packedGroup 6 0x38c1d085fb107a0ebc1d98a6700560fac9e745fb81c6011c2ae853f0a8204442fd935f199e199433c8c03063e1be437b83bf0c031d3422245fb875e2fcc3ad844487f3157447f8ad1075e11c443443e98062012c000802d075217c4001855d07f220e49e983e90c02121c7af85fb1a6118061d48001000615747b88d370bf70efc3ef80c508b22b422f8c3f30742011c4298ac50a0a0fe61fc84a1092a3d5a1fccdcd090e371a1f4cd83090e36221d6c387075200b4000804b0aba16442ca83b10c7e21a4222844b07e602c463d83a115a2011422a83d90be2332a1d4cad510da2e1c1df855f0002157430083f907d23c9469b8f4300a60ea441b8843075a39ba1f4c55f009600b4018800110da18046478b8709320fa461f8ac31a790fa62af804b00060004016855d19322904521886d07f2323c01884a109320fac59384710b4217ec5c383bf0ab6216c7a38f2b158a014c1d48047106e0e84421840f07d1216e2af804b0aba00b4018800110da0fe43008b87077e2b0c6a78dbf1b8610545c2805310b60ea2561c55f27a614fc5618ca8970f157c001800110da323c0188f71093212847be94d51bb12c9e28e81bb099e0efc567cf71090e3d7a1fcc55f07f2323a468c16b00550fe643686010abe290c520855d193200b40008003009600c41fc8f7107b2121c1db83b511a23d7a1fcc04b10da157c5218a410aba3264016800100622b3c2388ad50b4223441fc94d695ab15742af93a919312b3e43683bf0abe157464c80011d35234623984710a0a1684201802b008e214c562486d8abe00b40008031191e21b4452c8a5093a12642438f070a0a3be2452cf010922128c7ab85051ed521b62af803100021804647886d11a232a433c867f194e2f94441c31f02a521b62af8a43000218041e983db0b9a2904025855d193200b445284cb08e600c41f58883002605bc28d8ac319524fec0888acf10d91c262af855902aa4d640db8ac70e1211546524acf8eee0c7c37b4ac38a3e03c42af8c8f0aba32640d381a30cf219fc6538be50bee3294085831f16724bdc626834b27b5220e2af8a43000218041e98a410aba326401688a508e600c41db8c8f00562344654867f110523462ae855f193200b44528a411486000430083d307b6173402584710c261682452c55f0062012c000802d0c020f6c1e985cd0aba32641db8c8f1482290c1f585a30a3a06ec0b7816b09a200ac3578ca70cfa220e0868be48c0300c40258003000200b4300855f191e18341e388828c1b18347b848838abe323c2ae8c99024200c40258003000200b430083d10aba157c64c95b3271a329c33c8ca910db186c2fc46018abe157464c83c1079a01147b88c8f074212647be853f195204843008679194d21a6594844508960ff40e195dd0b4104a60de843f0a3900b6000855f0ab61574094802d198a327c4528459899e13340e1875b08950fd60eb8156805b156c2ae802d08b215742ad8883005a33244688030805b220c094800100620fd44368869075e00b2434d5930d5e544a1fac883000204a401883f509a213340d99593075e21a21fac0010abe156c3a5875b256e06d41fa87db19190fd600081290e964adc0d984cf071215b43e486b70d5e1acc441804b07ea00c2011c0230b410fd62ad88690aaa294c1fa488380022202094c55b0aba04a44418ac3289a3322561c1290aba156c441803126ae1e0466388d18cf232c2441c001025200c443683af1106566c4344883800204a4440c77b0fd121b60f09593256e1d2c3a6877b09a656f4434486b812a358a434c55f0ab600b4646460d893a3c32094c55b196e156c2af8c9f114a517c5db80010aba33147238c19009600c40948c8110d2335422a8ad717a602c4225875b0c1a134c205952100260e845d082051c92127471c4869914a157c2ad8c9f0c724c5c222808f10b3182c20541298ab6157c64f88a528be2edc2ae8cc51c8e306453a838d1c9621040e192a10252112c1cf952b07a6010c5d08855840a4eaa420d5dd260a1d6c359844507eb0fd42d040018ab61574278800109d633122d1c5a31df212a46e345a38922210226dc445088e1d6c234c1c309a9000600080030062136c2d18469109711142238755037a14722d1c4db0002168c222800109b6168c41e8bd3071a13c40258639109614fc415847116522a0c47f8455145520ae2ae88551995168e2d1800300620f0c1de83c51e1a350c2d584a310563df242ac55d17a620f4427cad10a7e115463d484b89b6168c278804b006215744258ccf0cf213d4601484b871a11c42748b29150e19e454548458e161472420c4951b7120f622284470eaa2f7241cc5150a2e1d545fd47b382e250623cbc55d0f2713ac64c45c18ab632da2d1c04b000213c42d1855f0ab6323c52b8cb714b20ebc263949d08e22ca22d1c4f10aef157465940638abe157403145359592115465a44df98fa31fc33c8c70805b157c2ad802c898f11143ed84c3077206f41f5851c88cf527422243eb8e1e1c4c2d0400188ce139c1f58001000600c42638f7d09be3c3420e84a318e9137e26380031b2a000400184c71efa0fac0258031084231d41d084a7008e3762263c3c907d6137c00080310a6a15dc2af83eb18d6156c64083ff1456119c000838b009600c42ac84c308e614442388c751652)))) (q (q (ReplayFast.packedGroup 6 0x15742208ccf0ab6331401886bf000219c43a1874103461cfc28f8ed30e42194c32f8661118a22fc459880b08922d242ab840f07e610ac28e87b3037a30d45c0834504f230ec78d8ccb075a127c24986cd1e7a178c43844498cbe1a5c2ad855d198a156478293271bce18e4ae68ceb06be572462d4441800600c435f80010e6e156c2ae8cc50e16299c5348559088216dc1f983fd18f611245a4852f1dc21444a3e8c3506820cf422c8bf08a233b842ad855d198a1c2c330847d0a221a6419b8c35067a11667728c5a88931c2c2db81671da21984a1b85a11652065c0da81b72b56112a220d4210cc220e20c2c1a70e7e0bdc0a28185018a340a018d3570aba000c0188b4908922fc407b8c030ab63314000855908b233ac6d994370e7a11040ee813915a2346c0628d6c8e7b156c2ae8cc5182e4a6473e826d186a18360b885f18e2e0cda220c6b1275e047c3318c7302e21ecc9708441039911661a68347199e316c343868d2a764d42224d3570aba000c0188b4918060004347831f199e11241a5935118b511260019357180615740188b4900021a3c667853114d21a24533869116520c7c2ad8cc50ce21d0439f87251dc223242ab882307e61f6c0da80b125de2b44ad38c5a80634d5c001855d1806299c534855b198a0004338874103461cfc0ea8459199e17c4348868908c22ca462d8031089217ee464837390460dca2f8d35700061574000855b198a300c0ea8459199e059c5f885f10b461a6a2f8c55d0cc6197c9d78337182e30d41a1826d1cf9168e2db80008a6b19846a9445982ce3b442a19437032d11265338a690e4a14b463d83f31e0a11141d883ea806315742ad8cc5175e5722001c031036a070c00184492826156c66b86af09d24c12224c0030062070c0da80010ce21d0c2ad81a30e7e1afc2248a7714ea0ebc262853509ae4c1442084590cba137ca5886930d3217740a88ee505ee168c62e45358ab600c40018449075e02ec5db81c9036a06f42ac84eb2752391c1108c191c9208145d044df87a221741ec44c58b7616cc27583d0889300c40da9412800700c40da94130062000c224846f09be131423b84450d6e1abc35d81c90ab20004ae680010ce21d0c0d1873f0a6a005c2c68a8707f227441d086991dca0f4450785dd0602168e1ba8bab0d9d14d6025800089bf000c018846f08ee13ac22c44778ea6132c094446f8392070c2ac8767075e135428784448893000c1f993c687f316342cf869287d32a9c22a8ba2877318fc1dc844a875b156c2ae8ef31df235cc06d846f25522e121d4c661266d0166214802280970e2c2db88508063000c1d7844a805b5734330865d038a1342001c75b17e5000602c80010fd2016400093f5000200b402c804b0ef61e1498580030e8a157c0d1853d0062311c64a8c9107522cca018c55f006201643c0877b00961e141f480012616000c1d68c51195e2e443a281a3061650f21d6c55f006201643c0877b009600b43c283e90a7a0004985800307590fa6656867919550eb63a2855f034619e46278b3b07530d2caae404b809600041bfc74d0e9656fa031c5910b2a0ee4434404b80b200b4025855f0aba018c1bf874d0f021e143bd8c9b19a22adc63e845507522b4a1bfc0010fd20162031c059005a000402580310abe157403183ad0cf20dfc2b692b70a7606d464e83e90fb50dfe01883ad0cf2018c02c802d0002012c2af855d0f0a1dec64e8ab718fe0dfc22483e98be222921d6c55f0aba322c0168059156e018c000804b0aba31c43f487850ef632d422a8ac9075352ac22440638d7e01640168001006215743a6856d28de14e429d84df00c618e429a837f8d7e19e41bf845519a501660168001009600c42ae83a9075a0fa445285a3071a01641d784770fb618e466585fb199a19e433e8ccf17e2041c1fc84550c4a31ea2fdc74d0eb6229495886f70c724f7c190826888ef15741d48059075e299c1d885a3071a0fa402580310ab20724221847726ca19942fd8bf10cfa19fc6019315199d17ee23b83a9016a157402c83af14ce168c1c683b301c6043401544778002070c0da83e900b200c400183ad0c1a0f1c0a740598b460e341d48031000200b41d683e9114a4ac4001860d009615642ae83d3107a111422385090eb61d8c31c81b5038602d4982882b14ce2ed46678b290cf219fc23b8c0317e20164a568b9f26fe215460b45a38062000401683ad07d222941d4884b0062000401683ad07d222941d488390a3e168c07880030c1a012c2ae8389075e0ec41e38a6707d604a428e8f2f0fb62d2431c873d1996333c9fb884e87d30ea42ae85fb07d11cf62ae8a6703461ecc3ed8c350eb62ca439e881087d30fa41d480010aba1f7a1f4c3a9005a0004025855d071a1eec1d4855d0bf50eb61d4802d0002012c2ae83ad07d217ec1c3855d0f7732cc2388a5710d10fa62ae80010752000c1d6803107d21eec1df87df88b232ca3ddc55d07b217ee1d78cb287d3157c2ae83c1079a517c7988f5f0f76215c41a83a725b616f4a028e52875b00040018031075a0fa41e68ace875b00c40258001005a0ea42f883ad070e000c2fd87df077e11145e984470eb60fe40e180b501724c141d48639070e00b4025855d14ce2ca46658477005611541cf8c7a8fbf3dc42508dd88bf717c41c3855d008e) (ReplayFast.packedGroup 6 0x327c5218a41035a0ed41f583b7018e2ce400086710e82069c0d1873f266e11cc0c280f108060f6c023845902221a3c18f82c119524bdc1d6440381e2323c59c8a43148219c4021813f08b2044437d868f05821e0c1d68ca8830b15742af80031932156c64f806309d21abc99b8473148206b41da85a31486168464783eb076e031c59c80010ce21d0439f8409030a020401584030a36147c233868f063e32a437d8783189a3c3c1a58b6488cf357400041858aba157c0018c99024213a40638b391106053c0a98be503be077407b8c4d030a2b1a204c45901024cd2031c1ad0aba157c0018c99076e168c5218a410ab6327c0008063036206ec22c846708121a64040810d2911119e330865d09d61342031c55f0006168c2ad8c9f148629042ae8c99035a0ed41f5800100c61464233853f0d261974275933688cf168c001855f0ab6327c5218a410aba32640d683b507d6018c28e957908cd018e2af80030b46156c64f8a431482157464c81ad076a000433080631e2e0002233c5a30006157c2ad8c9f148629042ae8c99035a0ed41f583b70002119c33084730b4200ac2018ed30a35119e0d6855d0abe000c64c84eb0b46156c64f8a4314820ed41f580010a324cdc32e8ed288b305bc4684449863e1a6a0d6c0030abe157464c8001035a1974a9641ad8006157c06385a3148629042ae8c99000206b420481212b661a4c34c844927520e8430885a0889315742af8c9902422ce41cf8047008a31ac0a7815303be07746268ac726c60254abb8d6c881315742af8792835b000c2af855d193213ac001855f0b46157464c80010ce21d0c0d1873f07a2391c2ee8c0f024256cc5c78ca70d261a6418186cf1dca22e46de8c4c818f15742af80031932031c2c883b50359031e06384590abe000c2d18a431482157464c80010b420366330865d266d031e001855f081211642ad8c9f01b2150c654851f0b46000433887450e821cfc2cb86930d36118462680c707b617742fb8ca50e422274aaf41ad8abe000c000855b193e03642a185a30d26157464c86af2a59031e036855f000600042ad8c9f01b2150c2a08c6b1952147c33887410e7e112420f8721118e1ed40638083158d031e0d181ad018d11262af80030002156c64f80d90a86168c2cb86930aba3264357871308121504635855919da020c5638455194a18d4224876688b3157c00187968813000c2af855b193e03642a085430b46157464c80010742004c22c84e90d26165c32f866108123cba22cc5a30006157c2ad8c9f01b215041d0804500024a942ae8c99077304840ea814e81b30004001855f0ab6327c22c81670b46290c520855d193215641dc8c6b00c61adc0cc9297036e075c5638455271a329427486370892036434943b98002000c2af855b193e168c1dc8c2d03361c5c22c8167066e0b041f8c6250d350ee62af80030ab6327c0b3819903b231341dc862519510ee600086710e82068c39f833f0bf61c8a031c3eb0096146a001c00307e20dfc03143ada92a0cdca08406387e20eb403180030e9a1d2400085a308ce4e7c1f987330fb60ee434981b5038650dc372815088cf168c2ae846714ce29a41d6806300061d340008c7b0892332c22a8ad10162501a224c77f0ef21a4a1f8c467075a018c001874d0e9200043a1855d09ae1b8c224939f07e63c143998697088a1f6c1dc8693036a070c05a84c30eca32cc5a48ccd199e4d7c1e2801507e2438417b951918b5112600080030dc6018c2378779089111be00080030dc6018c76983ad000600045ff85b70e6252aa233c3ad156e000c3bd87850f020ff66f38000875b000c233878908ee0ff4031855b0aba0eb417b846e88cf000c2ad855d08ce331223bc3fd0d7e018c00180010ce21d0c2ad81a30e7e157423b8cc5075e0dfc26b86d1098a22e4349882306ea1df462e4477800216dc001877b07fa1afc0318693000111be3a584e702420784a0f815087fb000c1fe84678e962fca1fec55b0aba33143c08cc680c7000c00086710cc60ff403187810ef61e2423384d709ce1d2c3a1855b03461cfc2ae8cc918b2331c2378d930aba156c23b8c5888cf000c03187890ef61e041fe80010cc61d2c33887410ab6068c39f855d08ce332462c8cc727ea147c237846908ef0bdc1809415182911be2ad855d06960cfc5a39289186511a639294252a79119e00180010cc21d2c99b406387fa156c001874b0e9a0004330855d198a0ebc03143fd80061d243a680010cc20ee41f985970e62194422043b9888a04a43ed40858b123772031c4690895000e000851100c6198400183af09b5000e9ab80030ab632dc00080630cc214449ab80030772048404243b98cba198c2ac95cd25c2339c6748c2f064e33aa031c51126ae000c2bb846700c6295c2d18b29098e0ff42d086b708de0ee2031c5110002018c2dd85b32895018e288857708ce4d5c001855914ae018a233c38d07160e2423340639652018c43483eb0b420ff43ed81c908ee1d9a2bbd35700061702288d357000615da220c5b70c4d0eb662c830b173909e6462803191665302001d35700621afc00180010ab61574662844104f20eb45a4844908b3197c3308e2e875b157466785590a6233dc1d686392b9a11262db8692875b15742ad8cc51bce0fcc41c86610d2616ec21642798006)) (q (ReplayFast.packedGroup 6 0x7ac32b80d111121e3410683e08d5300fc75446738922128c7aa85051ed118d62b294328c23199c14745fb940625741858a4a8bc7010caf9456d836e07140a7432f867a4f740ad832e849718bc102856d049517062c285910d35168e1a181848aef059c2a181988adb200c16e42718cae0c9c13845599f423f2228dc9ff13fa00aa288c40f04dd13a606d95e0898f40a4208902a898b105490f44c3882a107c89744b1896240d420890368963107c20a91e288ef56bc216447387f20b1a04ec41f013911be2d390f687fb121424e9060870300e496487cf012d05de2d8830d0c4d02760bb809c861b163c2c385f885ab164c2c585f885a716542c685f88577166c2c6862684df16642c58626847f4af4604420b9c8e4d749e84209860e0d2433d82ba810f1ac4178400fa876064a002cec31cc211cc1488df701aa0d841b18005064e3a04a578d671dee00e40078f111c0639dc7518db7044605f40698bb903f1003e00283271d02359c6fb803906c60d84a578ef708e60a4406a85ad10fa19543e587d30fa21f5c3de889910124aec6db82bd01c23a8c11183fd1dfe003c04386c71e160f3c1e18d1f1dd6171ca2c40879bae0c32007cdf7000a0c9c7408d6706c60d84a578ef7007221f43e987bd257636dc2398291057a3a8c06a82230fa222643e587e10caa16b41c2867303d611bc007888904160902007c36506be08f45ac400588e637dc1b08363000a3a04a578d671dee00e400782bd1c0609bc6db8f110fa61ef495d400f86c60d840028e81295e3bdc1c28df71ace00e43398473052203540f58ced06aa3a8c11181f90f961f4c3e887e10f5a205411f82430492091c301838104120b54169800f010e033414786631e220d3c0bc81af111a0dac38e8350869f0d4c04b834f0e3a074c98e43819bee0354751822306c20d8c5b44005800a37dc13780391ae109be23982911bee03541b2835f03f24b2411284b11a3e193c0418268800b11cc1488df701aa1f2c3fa800507023a8a002c2d10af6001413743818f960e042bc847687031fd43f0847305224d041218d4d001a0b0c1c0827488ef1f2c3fa84730522160413a80d11b6e11dc09f8d1e88ef37dc72680d488e737dc06a836106c60d9423984771d860a6c5af44779d8611cc1938e6088e737dc1b083631d024f24a57942b1dee22ec6db446f867e0c04340446781aa0d841b18b08881300dc0be809e87fb0d841b194af050e0b046cf8ef71e22194c24387b087370d841b182bd050d0e0632b8f1085fb010c06e818f258d06b608f83630ece4b3417a8311066233920d3ce190ac2159c6c8803907fa34fc0d381ad078e3cb41c08f09083e0bf47a4842d086231aa17ecd910072069c0d683fd1a7e0e0478482fd079e3db48a08567078e3cb42b195af00420e6c7ae84b30c9e52a21cdc6a929fe3e0c1518e9487030ff469f8d910072069c1e681ac834f0e6c78481a70f8a3d220d3c3fd1a7e0e6c78481a70b5211ca0d3cd9101160ff469f839b1e120f047968381007207a40fe87d30812069c007805708ee119c2378f8288ef03d4239c3cd020111be0d382b91a19119e3e983c11e5a0e0420481a7001e015c1e6959c88130f3404c439b87fa34fc6c880390b5e07f43e9882f05fa4ba41cd8f4885fb0bf47c194e71eba124c2428099079e3db217ec4a909220bf46ea439b88120e6a1fecd9107fa3e0c2338f4908de1f14784446f9ce602242d68039018a10245ea88b488cf0ff47c185ad1b2215942b38467044a393c9da8f2d00da36440e585610372159c06280cb1e65119e2338039179207f21fec3fd08cf15942b3805100a6288a1fecd9107fa102420a8f488813103ca4243fd9b221d5c0e08e730112539c7ae838507fa069c06d8dd51d2a100e19c8e7687fb00e40f487950f564b3a1d6c8b510621ebc96743a9882220fc75e42fda9ca3d720d3c0d301a2069a0d6c101046208cc1138eb71a7e56747c181ad05fa03d415c94bb0d8a052c7b642fd827e37520d6c6570caa069e74a94ff1eb906962dc94aa834705ac077418585fa09b4381876b0cf6061445f8722830b1ffc40581a481b3148c46640c78a4a2fb2031c87710c5000e1b286410ecd000600084f100c50006031930b0006000433887410abe156c0d381a30e7e15740638c971896036428f818519460784ac99475194232341fe8547166e0d2ca4a846901e20bdc0909386830b1cdc00040d9a7ea018a063c0010b6e018c1d481852616000c00087410abe068c39f855d018e036462481ad16690ea629e8e2c835b327464586710a620d2cacd8697193652e423483011819036606c8000818f018c00081e1018d06163bd853b0ad9031e95b856f2b261ccc3494063800600042af855b0aba327c64c8a41148606b41db8063078e0f0c09080c709a219743579449030a11640869334830b157c00180010b46157464c81ad076a018c1e18121018e134432e8a411486156c64f83eb00961472063c55d0abe000c64c80010b4606b41da806307860f1c0908a431482156433084cb0b42031ca2486930c2231ac38482c3029e06dc9cb40c78aba157c0018c990002168c0d683b500c60f1c2ad8c9f148629041f585590dd24bd40db86070db1018e2ae855f0006326403184e90d5e00041d4855f0006323c2ae8c9900c613a435785a30ab6) (q (ReplayFast.packedGroup 6 0x280a436ca1127fa21b449193f913fe0e241c58adf142921b643688a512fa0d741c3838b117223b450c88b50ed62bbc50889e1068a281c44588bf085a147c3934a078ab6157c5068ab71405278650889e11412133e09084ce93c323b450c876b15de22944be835d116a0e341c589e10f6628347c48a0690db0e2c1c6870310d92bbe452897d07120e2c3148633088a280a476d59b142122e638d826f142222e44768aef2a462862577ca110e3609bc31c8a0315de281c1c6838b0f662784452897d0c66157c4ff8533116a545a45cc71b04de18e445c8a0295df27fc0ba871b08a2113c4768a150aaa523a31cc389071618e256fc45511da113c5e98a02914b096c45249c193822a3229dc53b14cd0d561aa835295ab0e241c6855d0abe290c51e84e71d35133e1c4838d09ce133a569d39104663e62567c9d31d1a29a24e2ce8d13892b16544877115092b0e0ec837a914b09644524ab192363a344984a6787160e349474a2388a2290a4e0c9390a5629da468c9390a62296245dc8ed117311444ff48b587120e3435186a113823a3450448a584ba229233fc0f70cfe525229ec53d10ad22a61c4838d024213ac26748a590d2280c50a845311d922761a2949291070e1c1c4954d07aa13d416a4877870e0e24438c2d507a121a6321886890db278438087b3141921a61c4838b01761132431c387071a2176938924f092249f242dc6e72891215e0b393f090ab14b42908a8090a729645588a5927aa0e1c1c5842d04dd18e631c844490a302ec955484f93923a34528484b856a4432421c66908f1210618c944e907f0754a3148398696035a41bc0d7162e2f2a41ac835056a0d4a41ac83520fa0a7c8364835853a0adc889482b8e6a1cbc3b34815862a3e5a408c16d0125202619f94928fff1ffc80a803b225d1ffe01c804120951f7e0f195928f930e241da8d110e811f1630386090ecd1e5620e8421209d1aee2d7879482570ed435d812a8f7b0abc153922e8f77188c30a85a08f6b4ac411f47b198c61ec4589834b18711ec619e8b548b0f161c6d547ab897e03b495e47978f021f2237dd133228a124c83b468d8eb61d3437d4401816a1002343c6870d1a1682043c51d08fa021a3cac0411c511e4e0ea95ad02a11e0e5828783215a127485d4783893e1284908477f86ca02cc04881cc8ef30d346124765a3ca121c8f64745a192126486246af8baa1abc1dd4397883e00ec1cb4743920611445224685a77e1a123a0c6af09a11cfe44282c488eb11445c7412587120ed409284d108ea168239ec41f20791cce20f900e8e3b00ec2d385c30df91c4e88e86c5223d1c262088708898b13148234709883e4162200c4010fb51b8e21494aa8dc316bc6e246cf8af20e5a339c1210d5e13b4268460386062eea2ffc7210af722743244537823e4e2a25fc6bb097d142e0ef90e4847f08fc9da446786ee09a21f0d5d708fd0d6e285818f0a9d0d5615182b5057242521a9c35305420acc8e24353a1760a6c8504351852252921a7d2330952483216bc6b12b8109c6ae18277275d065e3c195c682f3161c2cb869a800b3b640db81bf000a372c0c9817902fa361a0bcc179032e2bcc06a836515de081456f4197800a372c1598e0e830305f406bcaf5162e2c8c58540059c1e035c002827101ae00140c092a50b760d840bc836328563a4414d8759036e06fc28f81970d3619847aa8519084e361c0cc8f41030613e457f419781ae00140c08625254906060bc80d7000a011c0db81bf03023d540718111032e06620c0cf7506c205e41b1942b1d220a6c06b800501aa1d643a88365030209c6a6a8f68830316b428f871f0a6e1ce45df8bb11156081469d417981aa07140e481b7037e0a440bc8e9129663d541388f691db206046e582bd0582383c7588f75044614dc2d68d3b1155060670781791d2252cc7aa82711ed2123c76c818101a60a4406a81c5039206dc0df803d01fe1b843de87d1115214dc7ba8e031d62088ca4842719db209c47ba81791d2252cc7aa80d7000a361ca6a8dcb006e4aec37087d110fa383a138c1791d22035c002836106c6198c1ad828e82f3383c76c826b1cda05e40cb8dcb059600f46c3808904e215e4733419781ae5354002417982f20b5c01c8d8682f33da40db8ed91cda0c9c1b081bf06ca372c0cb818102f10b5e7b481b70ea215c476c8e6d064e0a4406a81c50eb20d840e481bf0af63ac41618f750e721c7c61b417988ce2bc206bc0d71c1e0f8474880410b5e3b646c381791cda09c614d92c90f961fd43f08089064e090c6c693310b023d547a082750cc21414066847e82f33da470783e11d220a6c02085af08464b243e987ad19e639b206bce0f07c23a4402085af19ea03541aa8f750546195c6c38ed910fa1f2c3e887e10fea226440a834f0e361a047368657064e09c49a0934504ea0d4c1a882d705b217fc301824701ae05e4794434f87c23a4415195851cda16bc020887d0fa620bc3678f690fa220543d687cb0fea1f841f08e910cae0a8c67a80d506aa0224193827126824d14998827505ae0b642ff8603048e3d0406b834f085219cc79146cf89464a721f0c36106c60f847ba86cf05220ae4a158dca8d9f52cc7aa83e11eea12441c795851acd0f86a598f55071e359c2d783610ce239dc6e58cf109263e1476c420d8fea) (ReplayFast.packedGroup 6 0xda63e383fd07160e3420788ed06d2245c26c854d15122a343d9819707de27ca48bc7c707fa29621f7c33f0a350da63e383fd122e0e2c3e383fd12724fec26b8a59151229dc22e8369150a0fbc1ef8a4310da250622a890087df0e1c1c5838d239648f482b849f093a433c1f78a0886d30e1c1c4836887fb51341fe8a6309b2566c54b43fd89ae0ff426c892f03b6151c2ba826e87fb0ff4acd87979282151c51943fd8b3a162c1c3838d0f2e250452f869311720ff44de8a09021652023cbc8ed081e0e2c1c687970aaa065c3d9851b067e247a3cbc4d70f2d26b608593c492e30c6c99047c792e21f1c35f84d710e30e1c1c493fd10e125c63e38971122f136452c48ed91da245c20c894c92e322245348971289a29ca4b8c17509ae29443eb834b2616146a3e3c88912e21f1cacd8a6e9347065c28d47d780520e1c00c838d12a2268c90491bb215a121c08882c124211f1e4b889ad0f8e0784acd87d694130e1c1c5838d24d2106492649bd870e0e242428487096648ea1fec387071a0ff4826848720a91f5e28d834b09ae2a5c3bd92b68f8f05d42ce802900324c844de829102221f1c18a828a8f8f1f1c15987d6937b065c4d8c31b118526b64d6897093530e241c689a8935b05d44a689a32b36297a4d4d0af096642ca4d1c02900320e344d1497182ea22240148019071a29a44b8894d14b2268e4a88485093a46f48599229058204424b8c17507160e3454481970a360cf41a589f3151a1ecc4b0c6250a9d25461c3838d0912127c904494d870e0e241c692090966481248bc389071a410c2599044896b0d5c25a88211e1d23b61c4838b071a484c25992189113135c36748398c5e291a41bc31506ce22949d88f968fef07440ae81868fc71c043b787248487022c30282428fb316bc97447d787120e3488584b322111f1e1c4838d213612cc84c46cf87120e3474d45c783821d9a231c5af279909d606d832704ea1f8c998441b82ca0cca20bc53b099e1514945424184820e1c1c58709247e105482743f1856a0acc86f43e584c6146a177c839106d0afe9358417247e106c8274241857e09041c382ef24163af441887d507ca118c2ce858b07e1118e1c3920b1c12553491782af1ec6476c09f90b487cb0e1c905838d24460f94917849114490f962ce858b0d360e34911838b24361cdc9158a6723710bbe15f824105de0f9423182b50566171c15982b50b3a00a42c5801902221a6c86f45c780520064088873721bd118e4d48625122e0e2c1c689bd068a0d2c4d1851b0f664c2c2a843e585de0afc120838707160e341f289a9122e18944de83450696268c28d87b3116e2704a68924e87cb0bbc15f82b3056a0a9c120859d0052162c1f28d5b2152437c34c831905150f96014801902210bbe15f954d070e0e2c1f282ef247e3af441887d51c120a9c15991f1027e43421f2d54d070e0e349238ebd10621f5470482a7056647d409f90d485df0afc12082ef07ca26a42a089ab1362117445489ac87cb07a42ce802906fa0e1c1c4838b071a0a9c15a82b30d9e1f5c8618d5b2152432c2d78ebd051a0a2c413882f0f663a34171878f1452289c84384630b8e2f9c1f287c68faf1b3caa6859d0b160e2c09f88a9144a47f4513869b08ba4fec51446cfaa9a16742c5854b0d36437c09f91fc85df0e1c1c5885705de10e627c842d14510bbeaa68387249e3af441887d51c120a9c15991fb027e437215fd0ff057e0e2c89e82410b3a00a417787e726620c94146910d064e449a177c38b227a1814046838922721fdc6bb42bf871644f41c3841122650906120829107160afc70487d3105e1c2475e42bf870e0e241e8838922720e2c89e84310482104415f80bf203200ec045809b0f521ebc41988310d9e0fb215fc38922720e2c89e84310482104415f8a210c3a0e2489c838b227a10c4521959b05a90afe1c4838b10d218e4222874d04d2571c16a4241870e2824899829105de09043e582bf259200e482742bf870e44cc1c5923f071248dc2c985a90b5a4944929864f25da0b548f395952b364ec42188869148509061c3838b247e10e489985930fc20afc2d485ad24a2494c327904f23664bb4045824123ce09149d89594857f0e1c1c5923f087244cc0f4838d248e0e2491b837d0fae4ec48c695950b8e479c44486550cb6494c15f91c68faf1f8412288ad23650bbe1c3838b247e0e2491b82ef10d210c44ae42ef870e0a449d8918d05de479c90591b30fae1f2c0fc81fb2a8216b416192528faf0e1c1c5923f071248dc2ce80290fc21f5c99888ed064a0c9c167828f238d10e630291b285df0bbc1b5c0832a990bbe1c3838904d222a44b082ef06d317dc1e842ef8a360e1c905836b06d20bdc9d8918d071a491c1c5923f071248dc77e8971129a0c0417788ed12a21f648d9883b06560ca421c8be694130e1c1c48263032e21c220bc41708464162177c27705de0bb43a99506940f4674112914c940708cc11690f293ff18bc31689e1930221a4510497d870e0e2c1c6923f09224992491c7530e921bda476c5c72aad22ee86f849324e522d64ee8e8d14e5146e28d8a108a7f14fc533486d87120e2c5e9451b8a3621b450e877b09e251ba28dc8a504d221b450e801f003200a401288b50c32146a422c38b071a211245cc4d72b0122d620786391176)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28da053c01f018e029a133c01f018e029c39d851107ca0ff4a6c40c7818e14cc2978a62818f28dc2988a24814f007c2a28389071a099c51b8a250ed60d1433c8725117e23243f588231e1e229428d898104c2098c4788a3112b2029c4ff8f73138a031a133c545003e14441f2877329b2099c1fec09504ca2432133c01f068a23ec28d81e583a250a2063c01f0a8a28dc5128a270ed619e42ae9528803f15141b4801f0a76031c0f2826704ca098428d81d1067a0c2c4d18a8505d3179c36a4267803e14ec4b441e5803e0e34768853b1271031e00f853f0a7628b400f8845037a14ec1c4838b088e288c480401f87fa1dec9be83fd27aa189433f85450a3e031c46e801f1462249c1f281d1067a0ba4012c4cf144d007e063851f07fa19fc382855b06b215141c4838b071a007c43488a50ee6009452384cf07be4274536958b102e1a8421a925a804b097400fc0c7003e186c4cc401f818e147c012832500520ff49ea81730cfe0d642a281e5127a1f5c31c892b0c6653d4228877311b2146c00f948c83cb031c28f8025064a00a41fe93d502e619fc3bd854503ca4ff413342e98ee623341b9887e84cf146c19e877302be0d641c4838b04ce51bc5e98a470c6653d435084e314d9099e28d886b120907961c3838b26164c8400f8261120a25b49d88095098e081418a89d6803f4c840f2835f0ac2167400f80250b2618e4133864d017a20ac0e682e909921af246ec0c70a3e189433f87050ab60d642a28a5d144a213c31c8a3b213a205c12e89890c6622342288773135a23e2063c51f0c4a19fc2a2838907161dc4063884f11ba18a431684451475213e2a28389071a213a46eca2506b20e241c594f5098b28ec5e9845511f1031e2a287710a3e0ff431293d50cfe1c142ad835907120e2c1c680c7124e1f5c20b888d29ea205c49588cd09b624c220bc389071618a431684451255031e32383fd0cfe15144a0851b018e098416a84170682115447144178716115446e85e70989031e31287050ab60d64063877107120e344ff888d0d421a8c4e28a26818f205c20b80c692830cf428f867f0e0a16741c3838d1da64f7441087c1102e4e9c06380f1092a4e223cbc62d29e919fe30d8a7b0c4a28a41c4838b0cfe2f4c2278a3e8cff28a422a88fc87fb29dc4a08797145a0ff42a287730c72290c33f863304ba26521feca2d0a3626a41fe49418c321e5a471cee511c51e5e31287968233117408c484f8d421a8c42747978f2e28b44a08a848f2f21b45218a2d04b61e5c484c62d0c6626623cbcac50cfe29da2a5c389071a1a84351854a8cff0d642a289a32aa629622b5c38b071a147479b85148a8b2a249fe854514662a3c1c4838b0ad62f4c2278a4a8ad7151451989bd151d15162a2851b04c215aa2a2c9c7081e1e5c0e88545152e0d2c29c8a7d0e02147ca14456b938e103c3cb853914fa05742a28a970e02254428f83691212073c120856b0ad219fc636851a8cff297c97789e10cfe26c24f0c34d1361271e1c3838b085a2a3c519826f0ef64f5c4dec4551211214e1c4838d0d42214a4dacb651e1d26b6133851a935318e451149a387120e3435086a3159d25463b6876b151d25362ae855b14c9245e131862691f7098c28848ed868a4e9245ac389071a271c7468a3c91371ecc4fd48538d4622d23ebc389071a1a843518ab08d9f1d24977454b94ca3a344e7436989ae1b3c1b443fd84ce24021b4c4d706d2226c439854b07fa2a322a5c4d706d2226c4398a590fae24e42a58029070e00641c68a6714ee1174292924910a61274088868f24ed0ff626b8369113621cc52c87d71272152c1c688d107fa2534242922491370da426b93f5122e152a429c369070e0e3444d47d786d2135c3eb947710a629a244dd285218a2226244924890a7135c1b4947710ae2224085885306d2135c1c3838d14ee26d422e896911360c6416b93b1114a0c1494d91f6913725a41b4801f0b260e344e9821f05f6226c8fb9147232e04fc1128ff09137135c1c3838d092e4dcc94d918b027e08947f3488989ae0da4a3b8857070e0e34429928514ee1174860849b2491214e26b836928ee29623ebc36909ae1f5c429888927ea2962444c3690b3a162c1c3838d09b222e454493830d25214e1b488570b3a162c1c6810b0d32214c26c8a8914fa4e0c54b95d92a891f5e1b48a6927064fe49fe826e8ecb120c860465b8eca127424291f884eb196c13a460183aa064c0dd815086d718a4222436989ae0e1c1c4860109ae0e1c1c4836b06d20f421fec34b13450d5e1ab835d114a26521b5c3fd15090da61fe87d7132a0da4135836b0f8e17741c4838b1202114c5218447088a070c3ad888911361924aaf89a31589222605287c70fd6093c10182f513a63dcc4b447d787fa21a452187d708a624023ebc0af03ba527a3e3c62d0c5e290c434899486d7135c1b543fd89ae0ff2053c0a7014a2782300c64f07a1152e53484d707120e2c9fe8a6d06d623ec2298a3d0c024d5a1fed3fd070e164c1c4959b265a0f421b4c8890f8e0da449883fd14d24ff42a3826e87fb135ca388a6886d31f1c1fe83690b3a162c1c6854b151a23b44a68a590fae254424e8485135248a4085869a8a9724e42a58a2c91db23b448bca5909b22a22476c1970a360d2419f8939136a27cc1f7c1d51359) (ReplayFast.packedGroup 6 0x12a408590ce805316742c5869306d200a408c84a3018e25f208cc0290b3a162c349836907160e34934926d0916031e06780a789e21542014c59d0b161a4c00f80190a8a0e2c1c687b313f6247c4f286790a6249bc29c89f2803f00a49fe801f018e029c2ce858b0d26103c00c8545070e0e2c1c689f30f66153454680cf0cf2104492b40d9915228f2067c38707160e349209267092249ba063c61b005300a41b4820d150900a62888029003215141c4838b01b2113c22a80c717a6098412d892b0a36033c2fd895d03a2561a063c3890716031c9a781bd088e23d206cc549286a27ca063c45511d100a6207802904dd029e20780c70a5a07b44a24029803e00a408c8521014e036208cc70d14ce046439c877b14ed046600f943514ce24d4297858b0e1a4d849a781b10232146c2a2859d070e0e2c34c8e3d2a1a273c18092952075029e014934f036206f40dd801f08ba029c3bd857282331df41bd8e3d0e71029e1c4838b071a29a426a875b089a113c521402994ce00644f7801f0a4200642ce802907120e3406c845d014e27ac746828e81b30e1c1c5838d24ce492420c905e814f007c2908019070e0e2c22e89eb014e4734920921d227e1ffc1c88d8c814f0e241c5838d07be136c4f44063a41a124491240318ea61ce200fc0310c7228ec132801e806329741c4838b089e131200fc45111f1006603180a70062006406c801f125e14f452a8527081e162c2cc8627035618e428d93ef1475036652c80318a8a029c031852d02320364018851b003e23ea018c9a30ed60da4a5389d3118a0c0401841ab8b16166448b40d98a8a007c00c80a700c604640d5853d0b3a162c34981d301b223ec28d41d38a5a19e43b58703070e0e241c5838d0d421a8c2a589cb02be09349aa84db1169036629686790ed60da4a5388c51166530418089cf099e03644e541ab8a5a1dac1b487d7123623ec28d830104f2529a08cc063014e14b42a286790b3a162c00f869306d20e1c1c681d30356215c9c9886327e206ec0a08143277204620d5c24f03a60e241c68e8d00c6029c29685450ed61c0c00c8359035614f4498855d06d6222c31483890716111420b892b127a18cc12e89128357074c1c4838d1d1a018c053852d0a8a19e4207876b003e0da401485570ad606ac28d94a714d223144599467061625a2127c1d30a8a00643eb853d134506ae3a481aa83a70b3c03180a70a5a151433c840f0ed61c0c2ce858b003e1a4c1c3838b03a61a842a5815f049a49141ef88b50c7209ba126c411049e4fca0e9c38d00c6029c29685450cf2103c2ce858b003e1a4c1c3838b03a649bc92b841919c5074e1c4838d1d1a029c2a28063081e007c2a68511129a14b43b5870306b218e416a8a3f14ca0dac44586331322229412f833f11fa074c126830b12c90dae33c876b06d222bc45f9467294e0bdc990851a85ab14b433c876b06b2036451e909d29ea18cc43a898d117e529c45240d98a5a1c0c06c824f90ea22fc390424d8cf21dac1b4837108d2207429188b30a965302031c06306d20836278824080c7018c08cc0191271018e08c885700c5046608c8a2c8357047cad1831528a104662a08062819f242441c898480c722a406780a70a8a0da452c8a69134629dc4e9811900c60362067ca5907120e34746894d0a8a029c3b587030b3a162c00f869306b20e2c33c8a69134629dc06c845d102e49a4930888d086e1f1c52186391509029e00c801f128a029c0d58a36814f007c1c4838d019e3a34539855d00322514053854510a6298c1ac838b03da093454088cd151a205c9fe8a930ee20834446836b149d093600f8019128a14f454641ed8a3e215c42a40cf8032007c4a28a63151a14f40f68a3710aa007c00c8945151a14f4540854506b2298c05389dd019e293c0f68a3703b6214c1b4909d10f2219408c8a73041a51d4549420d86b21dc43cb41ed803e00644a281aba7f22a32067c55b10a60da41c4838b071a21a431c899f1526033c3b8888d10ce046426d8a72831722a45394189885a28da053c38b071a1bfc3828f2f1501006600f8019014e2a32067c6330c5e293c31c8a92814f007c0538019019e18745494185899e29ca067c64709e221da00cc17507160e3400c851f11a214ac2988a5527e214540d887490ae500661a285450ed61c0c00f832506d216740148019109e033caec828d13561c940c288c5139222cc3688307106e146a067c0190522033c0e88a59287e146a067c0cf15aa006451d884f068a15143b58189131222941b985450ed6232444e41898e060d64319888f114e2272067c019109e0d142a2876b0e06029c0ad835906fa21a44368639131223e452e81cf014a18bc0c581ab0e8e53e43e187f3102619dc0c488ed049a093c78d8089006e033c11e820d2915062e1c4838b071a296455b84db088a2534314931c803316742c5801f0d2615141a28679070e0e349c4859d0b16007c349815b014e1c0c2a2876b068a19e45b88725117e202c78d88c70f822314459885f06d205d4014801901e20444a4a84af095a062c9d38291039e036c452851b06360da40f68141048107b601d808903da103c1be838905aa510c7de913b00a61e4403842d58a8a0da49d889550bba0b54366878726ae268a1f2c4db149d099e2788862814f007c053870304ce)) (q (ReplayFast.packedGroup 6 0x7c40ae852b0e020e1c9a5818709fe266c152845b05ae19cc4bb93e3131506364ce827912f60dac488834b03a209bc4cb81f306e6063441087c1059603c44c9827112f203e44c7852b0fed09c613c897b274e14cc295897f131e2adc4c1845304e2237a1b9c26f03e60bdc163436b84de07cc1b982f706d60be613c897b03e20c1c17c899b05ae25da1b9c3891036229c4cb899d06e625d413c897b06f625e419f8775071625fca3f898687174fe44c94389933a09e44bd837b12f20cfc6b2899686e709bc0f9810b059509be13c897b06e62674137834b067e24441bd897884df265c1b98389133a19c413c897b0eea09bc488837b12f21c0c39188c9104635940f982f702160b12137c373133a19c413c897b04de263c1c5838684df09e44bd899706e62674338877501f225e4381826f13690e2e46488231e1d0e262cf858d0d350e1e29587e286fb09e44bd834903e607c445e82f705f23e5c4bb437b83e6106a1b9c3730e6e1cc42b9899286e7264c13c81e304d10da60f9858d0b2a470c32785f884f307cc0f88279102a25da13cc19704f2251c4cd83690606098c4cb82d30bce477a13cc31b12ea09e4131899684f309e44bc899b04da251c1b481f30c8e179c16991c286d30da413c89790b3e07cc2c6837306f625d41318997128e065c18a899b05a625dc2f3826d0d3247521bdc31b06e709e44bc81f306e625d41638ee5133a0d14488846107f10dce13c897906820d0c4888ac313390da60f9867106d20a641b5c2c712e90da61b4831b12e90da60cb89870cfa266a1acc2d306af04fc7e1427983e609e419981b1066a1d2418d92ee84f307cc20d89110b3e16344ba936106660cd44ce81b10e920d34977827906ae1a6c1a9c1f306a644b21abc99d04f224444ba834d0b3e16340f8813f032e1a544a382d5a30e44b41128fe484f325d433d8321133503e60b880f884e3508c4ce826f8a62261a133c58d0b3e11241fc425f8c7a095a127c32106361a5a126c00b03ba0424a3c80ca84731cac39d872880db4fdc03682388483190ca99420d9f462e5a0f6c5c30b52089c2f641dba75a233c45c88ba83a7127424392488317126424b848324990626292853119b106161a28bd6823345f420a902681f307cc2f840d98a3a145c3858556819f033c1a483471689033e5f7834b15f5031e2d8862680170da412084f50015029e8bb8f9e805313cc138401f9066435a00cc7550e71002e00c86250015006600c801f1459002e005801914b100962a8842c8017002c00cc4f110e1002e012800b00320e2c1c68118804b007c2a283870716033c00580a70b3a162c34980c700520e340129276805300641c5838d1382234444d4025814e00a42ce858b0d260094218801907160e3424580f913d21ecc06c40f9870e0e349c9836910c6050431c8882818f16742c5869306d2031c07c848b04cd03e61b4838d09e249ca063c59d0b161a4c1b484a304cd00961c4838d004a128c248925e804b0e241c681848017029c014859d0b161a4c1c4838b071a002c01280c703b615cc3a6844501f210c40c2d2610916498a07cc019269a27a2063c01f0016031c0128857005216742c586930a8a0e241c5838d06ae29dc291954524ee29a40c584db01b3036422e8a3e818f0e1c1c58188804b0614005c0190a8a002c33c95d907de27ea005c0a7005216742c58693003e0094063803f01e20e241c6926106d249cc0ba838703a63fcc0a5855920c2022c8a4803f08623af41d482ad104e20c42be878f0f7e0eac00580f883a70e241c6926100a6418404581ab818a5332063c0a7071216742c58693071a0094930836924e605d4014801f21b64184045803b02823fcc06280532999009606380250a8e00a42ce858b0d2615140d581d308ba07b20d5c547071210c479a8a77031710cc27e845d031600043b595cb117e268c44540258b3a162c349801f0a8a28dc2a68a290cf206ac22e802483570da41c692730ad24d5a063c01f00320e2c1c680c6814f007c00c838b071a029c0d580c70356029c00f8545041a19e451b8547151908360d580a70b3a162c349801f070e0e241c5838d26aa49340e9845d041a288426d8a26841b16742c58693070e0e3492680a703560e2c1c4935503a611742a381ed81b20e241c5838d09b629a20e9c01f1452151c53b41ab814e00a42ce858b0d26007c1c3838b071a215c0c29257087249320c2c01f0a8a0e1c1c580cf8cf20622053c0290b3a162c3498545070e0e241c5838d014e033c0c281ab0cf22514a938525249248e422e843107ca29ca0d5c387071a495c92684f9126a14c4a9341858b3a162c34980190a8a0e1c4fd89ef0cf2148c92b40cf8b3a162c34980190a8a0e1c1c4838b071a1ecc41e89fb13d219e49aa40a78b3a162c34980190a8a0da41c3838b071a033c92692470cf227ec3d980a6819f00641c5838d019e04662a887b313e5033e2ce858b0d26033c1b4838709e2494a067c0190a8a0e2c1c6867913f61ecc540855108ba0612014c59d0b161a4c00c8545070e0e2c1c68029247a491433c848d2bb212544fd80cf217e1ecc540845d14e6042c2678550818f15043d989e4805316742c58693071600a41c692690926434c82e838924ba0da4936801f02823fbc0628053254e16bc8a1402980520e2c1c695d90922) (ReplayFast.packedGroup 6 0x1e043c284d7024e2a5454882f70d420ba202cc371143607444b980f703e2081417f917d06da20643f58eb3149a016453f83f3146a14bc53040598a4a2982003c37101ee07cc07c833506660e2c37f874902b206c40b28059143625cc4ed8a7f12860bfc0e88205000e090c04d8500848721e443f8801104651b41ba956114e22a2c3b98a910aea139454a409b8a3e15cc5454007864a01644b9838b13b607cc199816512860f7407b820506e207c4003915921da409c998933b0135001e02c89730716276c0f9833302ca250c1ee80f7040a0dc450d81f1068e001c87390210306026c8af87ad07fa1f4c704915a800f01641b88a1b03e60ccc0b28943068e26ec19289730716276c1ee80f7040a0bfc0f893310c0a02343f387ad000e090c04d9023204a40c473382c32001026e2c6859b0072026c3138a3504ca0254485424383e2403487590f902fa0b0c8344007864a4cc43f087cb0fca1fe43f387ad00b20dc450d81f3066605944a1834712e60e2c4ed83dd01ee081407c81f1048643a480680070306026c2aa83de848707cc0f8887d000e00e4811405986e207cc199816505f60d5c1c583910486248417f80f701f208140d88159066a1d2437f8325075201642b98936875324841a4891503e607c41d4900d2046408481583e5204a181404687e50fc2399c3fc87cb20020b0c818800710f90ea6490834901ee24cc0f981f107de105c01c83a922ba45a404493410af218c46c683810a0619643f9887e875300e40f8933101160ea48af83fd22b6382420c94c887530ea4499441783e2439c99890f087df24cc0f887e70fc21eb43e583ef07fa105c1d490f4882f16342cd81f10072080404d8627124a193c293919e87df1f843e587e70f5a16342cd81f107de00e4704820101364644327862687df07c487390f107de43ba1fec01725590fbe20c803b255d090e07b837103e60ccc0b282fb06ae0e2c1c88205066a1bfc07c832503e20d2c505852b048601641fe90e721e2403499883ef0fce10ac3d690ef0076026a1fec34d03e607c41fe9023204240ac1f28605011a1f8473387cb20023824a6a902887fb0d2c1a680f700720fbc30e809b14261eb4317876d0fa6080443e85fe87df16342cd89fd0c4e025413288ea87cb07c481093312055026e07b824503e2103c30e8269017e53ac04d808b22b90166005859f0b1a166c2ca80588487002c1a580f9141614ac1a680f703e60ccc0b2835707160e4410283250b3e16342cd81f10b2a457c87a902d011200e41ef87cb0fa61f843d68243268222848ca863110f6008c3f7840f0cb2026a1efc1f121ea40b40de81b101ee09147048201231e467c32783cd019609a2133c26705890e464df834b12310d5e4a9834b121d0bee1b880f706ae0bec10283e486af07cc1998165066a1bfc1c580f9137e27341ef891885f707c487681f322ca0e2c1b883e507220a4417d82a3054245bc8c3908106461ba41ab43e583e60ccc0b283350dfe03e44a98963121e0f7e0e8852b28510e461b880f903e60cd437f833302ca0e4449089330ede0bfc1b7881b114e1c9c1d4c52312590e4600581f121da45640f98333037a0cd43aa86ff01f20c941b8859f0b1a166c2ca83912306079450583a913fa008c8be83df0fb628021d4c429085645f48bc9331263238221c8c0f90a6214ac529438d84da45921c5c1f303e20cd4199875328c90dc6a1f8370871315eca2b438783b250e21bec1f303e220521bdc45512ad0dc6545837b06fa26cc0cb837086fb07cc1a1834d13e2106c49b437b92ce07c41318a8306f6065c54382d30bce46121bdc96701ee07cc0f88205102a27421b9c2ff1f2e2742114c22921e50dc60f9831b1dca11ca0aec94905fe268207bc0f704ba05721b5c76f2926509c4f880f914e9063649b833d13e105761b5815d01ee06341b88a4108a623fa1b8c15d15050dae12d80f684e3557c4518d6482bb03dc12d815c84df1394a38415d83e64d5c3a481f101ee1d3412b81bd066e1e243bd826f04e224740ae42718a8e46da0aec1f326ae1d240f880f70e9a095c0de83370f021e243bd876904ba06341fc827106d6057452d845314710dae49484531275057607b825d031a05745488453149905762ca858d01ee09bc12e85f9031a14c40ae836b08a628021b5c53127ba206c453836b08a629221b5c1f1294e19e44a78fa70fc614e44f64271920623ac46b890b11ee241c47393dd0a625094a53415d923a03dc12e8a1312762a440ae89f484df03dc137825d04b60634138874286a72b4c7c78f8c84cf099c16542f98386095a13cc33f2b4d09c6227845511e509be07b825b11de09bc9fe8a2e84df03dc0c68453143d063605d86432b5103de4c993fd01ed057638181e481ef057407b891127aa264a0c3d23322520a8c8e040f782ba09c44bc826f04f225ec4cb877503e6074407b833d05960b1c07882f7030d03de4ba818d01ee261a0c6c15d04e206344bc427183e64d820c6c27912f625d41a381d1132e1dd417c818786e220843e093a70a3e0574137862512fe14a44c9898f0ef613720aec26f132e09e44bd899d06d624440e8834b031a25d41be882110321f04405815d131e03e44bc8f1b030e09c44c9418781e20a941a9415d84f225ec0e8837d1036229c41088170f82207440082f90696))) (q (q (ReplayFast.packedGroup 6 0x1c03686250b3e16342cd85952522008c2a1948680ab01b402a8006814b139ca384055a7aa259a000c055000207cc003936111ce27d4312845513c50006003806d01361df4ad1800700da026c5618113000225ac052837d13a9029607b81f303e21654136820521d20ad4159916d20fe4bb48b58233027e3efa000c09b000e01b4561811301ee07cc0f885950002236c1be88e504da081487482b522da4bb407c916a800301b4003809b03b215dc089862500020df422a89c28003002c07b80a50b3e16542c6859b0046001c0368ac305ee0d74136800102b204544b7896302be20144b3826f12bd045613680f706ba07cc0f381f1040a3dcc715915721d245a43f687f1047a08ec19481f703ea0e0c40081af05ba045c08a86a70d4a4cfa0acc0f7014a001c0368ac305ee06840ac82051ee6200c16d4159832e25ba000c6a302b600040ac415b81ee1c14195824b12c50566351877101ee18bc1ae8747100e1fcc0d4837a822723844db80070c4a02a622a89a680db001ca26806c813703dc122826880db07cc0039361013602a44f8806d126d03e62f38197120d02a6507809b03e6001c9b0818c8137026c4e880a901ee07c4813820512cd02a600380f70b1a07c400b86251456259c102841f013b0e848bc409b81ee16340f8801706fa283c49b81d100b228ac04d88ff04ca2a0c3178775013a259caae841f0bba0e84853409d80b228ac0f9800726c227c4a6c852f14ad026e02c8a2b000e186c22a8a8280db0d0477289b280b3189400340558c36001e02a800706e203dc0f38059081e0274036895312e6253c089876f04ca1c0c4b5862f01523c3c0e8809b1032206caae80011016526445385bf0e4616940ad40a992e605744b3409b8a56026a036c09d00b20154003837100da05d448e80a904ca03e4509815909ee14ac13c85e7142e542c507415987ba282c50781f103c6056429c8fc3085a0f2c2b740f9881e03e40f289f5013614c452d41e59e1e206c4538819101607443b780f703ce18bcaae85e50bbe179c0f2809b0a56056a0f2d50b13ed056e1c187031e3650b439186570c0a50bca5e40f99e1e206c4538819101607443b7838301ee079c4f88a8306d61c0c78d942d0c5e557429587230cae1814a5e85e50bbe50ba054c371000e01b40ba891d013a03dc0f88a1b03a20994548862f2aba1774121406d813a01b44a181e5151501b604e800706e207cc036891d03ca056c4ef8343134a042c133406d80b2027402a83dd000e0dc407c81e513e201b413282470bba092428f82790ede2ae4054427981ee284c505862f06490926a43842d079a4fda123c1f10487020c7e140f982ba24da04ec05906e203dc1228da480b301641b880f7048a027413493fd141d02762c6859b04ca189a02cc58d0b36189c003805504ca01642c681f1002e193c04e841508220e84829409da7fa28aa02cc973129e255c46d876f04f2206c453841310110156003805500b203e41b8891d03ca027207cc24306e203dc122894301f207962c6859b04ca0792121c24302bb16342cd826502ba07969fc862682bb056448781f12a1624fc1fc82e912590566132858d0b2a0bfa04ec15901ed01660038059013a2a2c0adc33f13e1044e4b9833f129d02761b88a0e80db059c2a0948680b30dc45078a8b00aa24dc02a876f0152206c453805912ce147c40e87dd03e616342cd81f1252e066c0898265290e189c03682ed05ea1ac41ac406d817e147c0cd80f703e2056c4e8820521da45f48138039084e01b48bc85a90139056e182810b02b9044e0cd837101ee09142cf81f30b1a166c0f882690c3a193c7e181d52b4a04fc0cc869b1f2e4a4414c815d23b102a60f981f106de0bdc1b9896680b31dbc00387270e0627c202ac371000e016402a8a0f13e2026c2988a5680ab01641b8800702ea247407b93fd03ca015415d81130a5602a44f689df13ea2adc0e8862f2aba279c22985e711ce51744fb411381ee09142c681f10b2a460c8948227246209a4a2e85f8815314c4502852b0a62056c38180f70ede074478788211032206c40f880b114e227c78d942d0e460bec1028249048e044c0548ab714f10bee20781f121da45f415184270f6e45e2089c8490ede03dc0f981f1040a092412380a913aa291425f855f1c7e10ec53584bb293102a607b876f06ba09140f981f10c9200042f394990f3209a434f811328ba0bd44ec405581ee23544a9894f12d61dbc0e88f0f0e06056c317832f0136208440c881b047a14cc29588490fd6202c453895712c63c6c55b895b0abe02a471f843b1d665574391949900aa16942e241e5a7fa0dc40ba891d0a3e0bec38181e50136254a0f2c51f06e203dc2c681f1057614e437181e522fa44948d58a131416092411383258eda0e2217fd50b0bf10bee28f837102ea24744ef89f527ba208440b88a113da14e415d42e98cf24d1a04dcf0f1036229c3b7880880b30dc40038175123a27e454580590136090c132815b06e2286c2c6859b15224f7441088170c4e2adcab38a7e848703dc1b88159848a03e69fe8268813725cc5268a8b0136242c22993fd1521026e07b837114362934545863303a20994548950b152a0c2cac340598a3e01644ed8a8b06e2286c0e88371143607840f981f1097e29c44b980f7048a16542b9856f0e96) (ReplayFast.packedGroup 6 0x3b5a164c45b29ce539416443ef85260fbc7608ea1056a37c21f7c293053a39ec0e3875d07de567410182f3253210ca1f7c1c703720fbc1c0815087df0a4c14e8e7b0eae0704201429d85260a441f7829f053a0a6c7128df108b2050c6d144599b520da40d394e7039606e46d18e0d027e342c22c846d07460f4ca818e071aae1784212445984d61d740e3820305ea1ba42d986990b220c8c13192ec87df09ac255826b07dd114602880c500e110966858d5706d2069c0e581b90ace532c21283bf0196381c70080c528611126149837287df11241f78df488931124226c0991add11261498ea107fb0da40d382910dd2395a177c5610aca08361068ba485270bbc2268293020208acace429385ee0a4c1c083fd09ae0bdc0e381b902a20a4e22682f70eae071c0e0875d0526100c178443b9c1a12cc23642ef85de112421d82ef88a20bdc0e3875d2b3a16cc17786e70702544414942ef85ee0bbc078843285df0bdc3ae81c708b20bc43ab81c105de100c6d142ef8aca159c17b875d038e116417993b5054e539c2b28edd1d9a3b5c25982ee88b30bdc0e381b905260542228c2f708660bdc3ae81c704060bcc149844d8876112671282ab1be910ee15782a71dd10a4e17b929917c637b41498df488734edc10f42a5854a3dba21bcea7038e1d741788e8526fe232c2744435818a35a2219c433086a36bc1538db4886b0ab41598ea0886737c46d182a91be9105e7068d151b4510062e683ba87fb384c1568dce87f3537c79043ef88ca3ba414d8e9c87d7193c99640ff807e541407f436f89664b6a164c5630aca0b24a6f836f1b910f9632a865707bb0f7470643df8aca158c74594df1e7d0f76a7f8dec87531aa4962437b8616304a1b4c37b0c4a0da21d2c2031bd208b4685439b9d1610c4744438b8bd23ae21bdc37b07360e2ca84439b8ac2158c0c4839b0a462d4a1cdc5630ac20e460c48b4a871b148c2928b530c322d3a1c5c37b0ac22d042b0856319710e2601e95008703071c0dc83cf02990dfe32986550cae4dac747437d88a6323a1b4c36906f7147ca76437598d6114c64143739c2653746d1437181e202621b7cf6705723832164c2c91bc2368c1518dac85930b2474e82a11c490db60288053009d0dae32a86571df653fc74243698ac2158c1b48b41165614845a543698ac2158c7b0805518e909c618585e704e1045e677811686cf035477182271be50d76348868902bd0d662d7804109221a121abcbaf051d0cde5ed852717e90cbe580852b17e90cae68083a48653437494290c4864b019c6c242ff8bea17cc0af42fb8eda19ec1838723284a35920b8c1710e2e51f423e833685df15845cf42e983aa4e040c942dfa25a0a9488242dd817200aa16dc453154d0b662ca85cf0b9a01ac01541fb854e07ea126c10304990b4e2e895aa8017002c3c942d180161a1a15dc00b0f7509e6005954a84df002c5ab42678016178a125c00b07d500be005802e8493002c22c400f8016003a123c00b2875043e005810e8487002cadb423d80161ab211dc00b2b5908e60059286840f002c16f41e78016547a0f2c00b1651078e0058da683a7002ca3c41238016048a0e8c00b281d06be00593428353002c31b41a580164b8a0d0c00b26290676005819c833f002c979418d80164aca0b5c00b253d00ae005802a82bf002c2d0415d8696067ca12823882b70dfc9ab415988524a8a08cc51908ed045e06a8e1b045637ba08ad025044e40f2089c64d0ca203e60df85c681b712640e940b786ce0bba016c565005902c62d7846e81530c5428540a58b521b0204ec427034901e60b5807881371aacada40978c761002036c0e107350166005824501ee02da02ac52f2af9008e250902e802f0cec59140078172551a000c0070c360154003806d0136008c9fd8017017e02c4000817501ee167c0f9802703e202948ac916521da409c11d8039012e1ea43fa8059097e027424082d322fe3f0c8c284e904620a848b7813f2101016604d8023000207c40528059002e04644e140a58002029404d8023224a01b48088059000e4f5420a8a2a814b03dc103806d0136001c01193fb002e029405f80b1000205d42cf81f3004e079c0f88223044e02a425f809d09020b4c1b49227235e411c1c280db047600e474940a981ee26fc4ea862f04e102760f882d6802f02c407b80a90476026c05f800100da05d40f9858d03e2005c02c8055040a4594876902704da0e042d7809c8153029404d80b1000201b400380f706ba07cc0f89159234a397c10282d905a2254c4b58d65004618bc3ba881927f6222c3828962814b098404dc0a5000e01b404d8ac30162000407b81f303e225ac18d89b7015203e44ea40a986fa026a052c09b06fa001c036809b158602944a589d128e20c8400081f105a6052c7e140a580da001c04d877d00b2044c08a95a3000e01b456180a905ee02c4000806d000e03dc0f981f104da4b948b2880f040a2004a98895f014a259a08ac06d000e026c0ec8577158602c400080f703e607c44b1831b040a0e344d74113816201b4003809b1586000407b81f303e2236c18d837d11c2239407cc205071902c603681f3000e4d849ea89f080030004011800700da1894132826103e64d849ea8a0f13e20cec4d9810701622a0cac68a2a816302c43ed40238016)) (q (ReplayFast.packedGroup 6 0x16a40f688970faa07ea037c6bf006603cc17b82930e9e1d746a586f50792348c03794e529fe34141bf954880df00cc6a58d33089219541f7403381e60bdc1b481a70ac2158c037854d0a9e00cc968937a806707a407980fb045e00cc14980c308c61f4c3d281ff25aa10ca0ffc29301e603ec11786e10ac615840378369034e153438d835909520a4c23187d30f4a16bc019845b25aa3e54a728b4d1b81030e2b1856100de0da40d3854d0e3606ac0f480f301f608bc01982931e2a0dac2d681ff0fa61f443d288990d021b1c1d2406f81f603cc1178293081e344c1b681e91e2a16b403780c51ae901be149806f2ad2014c06143a582020f0c96a8eee86db0da421581a686b319541ac41e981e603ec117829306d2069c0f4836d084a0a747818d13081e1e8a14ec36d01e203cc17b8369034e071c2b08563110e1cdc373829c86db06e40e380f305ee05320f4c4d7035503ee07982f7038e06e407d8154835703cc17b843a81f703cc17b81c703724c7c0d586bf1a160a4c6d1829701f6040437383c91c4a37ec1f284911fd906ae68580f305ee0da40d381c70ac2158c0d581010786380402983c91bf607a47128737053b395c559855083d316ac0f48d56835703cc17b81c70372053407dc5dd01e236a2079c0fb01e6355c0d58dfb07920264078846c835703cc6ab8d0b01f60a741b481a70ac206e40e08563028606ac08083c31c02014c0f485ab1c4a072e39b8b3c8357050c6d1838f08d103ce07d829d05260e9407981ab03960404119841f1a25072e0a185af0786072c02981e9818a107c95341cb889a370425484931e76539c79041ab853a03ec07981431aa253a422640f381f60a740798f4f0792050c6dd40f381f603c41d2846d1aea159c2b18369034e056477a808b070600cc0f481cb037207bc06580c506da04041e18eef00a610c456081ab00e203cc3c8436d8b520db21d2c47301e20e94691846d86d2160c0d343a588e633fc149846d074a11ba239c0fb053a050c682446f86d2069c3ec8e1f1a5d11b625484931a96539c6994469852637ec2d38faf1c1a539ca7f8e2508cb0a946f644618526533a1d2c8310faa38221b6c2931a4637ec1b6956e81f7072c0dc80fb01960e947818d391c260da40d38d8b08c2387c7a24461818a11841498369034e159c2158ddb15763de421885ad2ad23dfa230cd8b06d2069c2b18567082a05647a243a59a72384c149838f0b5e0f4c1d18f7f2ad203146c543898526382207dc29d01f60e946a584611a160a4c35f86e902025674177804d1ca20e240208d05084a348a230c1c7037255c423243a5838e06e41d2814e884b0da4a6a81a687df342c691804107dd0e961b481a729ca34cc24386551a160a4c2b0856308c2042c2a8871b06b2535469142ef82020e94ace40fb853a03ec212846506d2069c0e385610372158c0a7810b05860bbc2a8854f1c4a08cc11286190c3e04049cc8e5a88cb0a4c4618461052615842b2845d89b22fc2212c42508ba19c421a8461852615845f4445d853a03ec1b481a70ac2158c25e810b0a9e1544a6a86190c3e4f0c22cc3d30b9a17e2228c5890bf10a5e70694e51b4503ee35f829301f61ba414b8033084a10d422885ad089a0dac34188ab0faa07fc11293e50185114614991411e2910d61f184351e2a378424294e51ecd10d61f1849d090e35146dd443385263aec78a85af08b510961b481a729aa12f214bc2931c4a0f942608da329ca38342438fed084a37ea07dc6bf0526071c3a781b90eba0404379804d052e0e9421980fb1b5110ce0198e50853b071c0dc931f1be2345c14981cb038e06e40e0875d1b5e10cc758845108b23a9c2d784351d820a742d98e3305e2116c718939904ba4d4a22dc0331b010a7614981012b3a0a748cc4459879202646b44435a9ca3abc01984911d5a0b244188e550f4e014c21a807088a336bca728eaf00660a4c35f84510dce0f247608ea70caa3ea2228c0330526040402682331ca111361499140854b16ac15244499a9634cc2488d228877071c0dc81548867071c0dc84d702a9003600684088357159c2b18369034e056477a808b081e06aa201c5cd07a50ff62c8869887df0a4c691930f1a950dcea7f8e5c859300cc5fb930300e90a7696b807485270a74149829106d2069c39b88870956198c6a9429d85260ff41f7429387de0da40d384030526389477482b31bc20dcc7bc813f1a960a7416494d51e290b2624286ba853b0a4c7128ee90566378414e8e9d07de0a443ab81c1044a0b2472d43739bc2050c1f7429387de0a4c6fa82b91b6a0dcc0a18edc86e70a4c6fa82b91b6a0fbc09f8403090e0a4c1b981cb0aca06e468e84331d8e0efc7668d6f019612cc0628ac888670a4c6fa82b91b6a347498388310f4e37d414e8e7f07de0a443ab81c100ea0b2471a407580660144112807486e737d415c844c85270fbc14e82b5056e37b46ce8403056a10cc6fd82b71b460a746f683ef089210ec413878f06e637942e782e326da0a4a21dc3ef260e04fc6854373856a0adc224840305260f1c1b78e0085270ad4685829308050b26171833928550a4e15a84331bf600d424882b705920a4c2b085651aae0dcc98388310f4e114421d8cb288670ad415b8da307de0a4c6ab813f06e60264243842488070b247068f67056a) (q (ReplayFast.packedGroup 6 0x3dc36d840780060b421fdc0ef00b10fe60da81c305fa05321f1c3e307f248d4364922c87f31b1c365922e87df07540c943ed847a1bd21f2c131027a00ca1f1d1e123be1b148ed43e18bb6067a1efc699074a1a5a175c20301aa039c17581ed02bd0f7610b802a875b09f401543aba3c20ae485143a798120f5204cc23d01310e96398817a83c7169c37e4147aa2a078a09ac135028e00ca158c2b122590e8ea3486f90b6e08f21cdc0e100550e669a494ea871f06f40e180ee8713024c0154385849614521c0c2b9245d0dfe073828a86e7144c07c41738e1605ca1b8c24907f6024a1b7c09108150db62d886e286d74bfc9ae436983a6032a1aac1b528390c961b1811f00650c065d794a285fb0414086805885df03147f240af83ba02bc01942df86aa0b7c83842d3835e019602c825680c301940308032854b06f497d92910c76112a14ec035083e0eb214bc297053a436c25190c0853b122c24690c8852f558c87142938e1a1ce2139c1d9278908ee15c959684432dac5ae88c306022d82004c009064907fe00482d283f70024aed41ef80121dfa0f6c0090f8907ae00483e083d3002441f41cd801220aa005c0090015072e0048f4a838f002430840038012000a0d6c0090359070600482fc83730024ab241ab801257520d3c00918150686004823a831b0024aeb417b801257320acc009044104060048c1a81f70024a0b40dd8012037207ac009258d03ce0048e4081cf002433340d38012039a068c00926d1030600492be814b0024988409980120682037c0090db1015e004879a809f00240c6404d80121d9a019c0090399007e0b38543288d002603780a5009e159c0198009009a02641e3801f083e00ec1b481a70ac6056402b8e011c260a5c70383950966022c21888270f1e20cc1d3857d07d901be037804f803e16bc026841f00761182026c009003e00cc0268d512906013a037c0091b45015e004801f052e1214709404d809a355a027c1411b150136004801f00660da40d385630ace16bc0ac85fd1afe0f1c2088d7b283610c4413883321ae3582004c04d001100de75483948013007c004841f082235fa004c04f003e0024249803f05260e5441887bf006e17bc7a240378526007c01f800909260e5441887bf0bde007c0048493007e0e544138833009e00dc01983c71e4e10c486b8e70809f00dc07880f3006500260278369034e002470f806e8013013c060801f00ae3d9ca7f8e9d0012209c75e8e24801303440278033006e0f1c79d843105261e3c3fa88330d86002472d80d304e5015e02780c1006600dc1e394e71e4210c407d88270f1e20cc004805701ea3a3a004c5810afe002207dd4e7009e030400f8ebd1c1903d60688033006e0f1c79082930f1e1fd436182731c8a034e167937e8183007c208804d00df01bca738f3e80af20cc2b38033006e0f1c1b481a70ac609ac0ac80570aca158c1ef90d7073610c41fc404f803e0a94027400987da00241d5404f809e007c2d5803f09520e6441887d5003e0a4c70483dc809f007c2d5804e80af0dcc735403786d2069c70f8036809f0a4c7d7403781ea05ec00f803f020203ec06088270f1e0e3c0198293009e1b0c70083c51c260f8c02b8e25006e034c07f889502fa37d202bc01f007e040407d80c1105a226414983e52889013e00f803f020203ec0608829109a015c149804f2b3a10c471283e52a92179c22b417b803e00fc08080fb018220c43ea838881eb040402b8e07044e040407a801f01f60a4c3db40fb803e040402b838f0066107c07d804f02f60e8c1e88231029635a207dc22702f501be1b481a70ac6159c0ac8f5280af007c01f805700de04042d3839729d20e62037c057003e00fc07d8395104a4b14249806f1ef2539c7ac417b803e10441b481a70ac6159c0ac8e0681f700cc2b085670106030e23a8aa680af015c41887bf0186007c01f80f105263894a738e0d0926105a079c14b0701015e00f80c30b5620b444c88310f7e015c70694ff08c9030e149801f08c61f4c41785af072e53a437040a5828200ca02bc01f095200fc1498369034e15842b192c1096e55d201bc10129ce5674706801f0526089c370401f80660da40d3957f00ae35d405281011bf6103c01980371e060f14777804d1dea10c414982011cca007c3e540a5806600dc1e78f0280af00dc781803306d2069c1e785fd01e207ba026c3691c3e069a01bc037086a135c78a874f0ac21d74026817b0201013601983c7006e0da40d38eef086a1e7c2188e1f1de900de0268d7529ce013477d80330526071c3ae80371e06015c6dd8099078e16cc77780a51c6604fc21b82f10ff64dfc41d836f1c7502960268f0329ce3bec01983c71dde12cc374875d2b7652a202bc369034e03c42b081b90382158c0e54037809a02940378099006e015a052c0891cc9015ea73804d1df6034c01983c51dde01bcace805702963a9c08081eb070a1e343e580a51bf501be1e78032809b0da40d3957f006706ac0198cff009a040401980fb00de03cc06182231a1e173c1f540c3806607a4691829d01f60a4c68986e1081e106422484071a5d01360618033053a352c07d80f30526013436382311ca107a601980f305ee33fc1e4837126f5030e01980fb007233fa037c03301f603cc35f806f0dce0404ace82ef1a3a) (ReplayFast.packedGroup 6 0x5344902920722f202348d4420fa24643ec89090ed041e44922e8d08f210242bc04690b08b4f44a484482272461149e2d385d10a4d17f60ed8be88bf70a6c8e444cf8c26133a2f8d19324b2089c89b42df906a0b7a20ad1c7248e48fc13a91b2847308e420a84c28bdf319c55e845318ed17b658a8b208bd345041f3c3e7242100e601c92c88bcb3e4c2109052883b10748a0841f2035178e3219538882b414c1138415248506ce0dd81b28bc34ac49da45dfa56254922e7c75f0ea21bca2acc7b526b9115e2c293ca889b0a34a8a81a681cb03942ac4297889a0a5c253845686e71e043bd869683d70dcc0f54595842a0aea252d35b094a1652168c2d10aa1146e3be851a8b8f54540bd45058a0a11ea2c3c58708811716958823797f208dc557417982f2110204dc09b035e149a0d5c585112101069f081aa8073010401c44a5a6b634a425292808b7f1ddc39c446986c611a22d9c713228247ac36291ec8b4f026c13c44cf8c42149a091c3610a9500f6358812280771edc01d84ce807300e401e900486eb0dd455f44518b221142245c48b24e516965ba8b7d067e2e6a2d1d4d10946453a230d20b29a2449a01fc03f29a2573c230907c8a4f1ddc29345a1961e2d1419f8b1a8b3f32ec1be8aca88eb1b9423a459da49e53448a5459b88a630b216dcba305b62e3a2ccc1e50895143e28785070859165692c84a724a9164e59685e7165d1636a6894a08b173224621834b165d160e2c182b30536427a2c1d1c3054242e20d4c2e301ce06a20d9c1b303250566a048158801f000400741a183aa0682060c74b0181124e0e2849286d717641b541478c96051a271c0ab019509be000826e84ff1c4413f44b78ee212da149c77d0525056e271815a89d319ac27440798e1e01e2068c20301a112d629584b487071f24ad940a1860602820b4c169272904ae0958e4680b70e0c02d419583aa0652080c6070201048ea7e81228473462420a90288353185c00082390352176a2c0c533168115fe39e91ea8aef0acc15a90aa884b05a419c403f8aee10943a24037807e00da2bbd24f24a6129c861437b86f6301c1818c548aeb15d42bb834906962c022bec2b5053e443a178c00103a20fba176c2f103e20bb224fc421083a41021c8c391093d0c1e2be857f060e0c145c5457f96f60c24621457d96c60c145e64457891e115c926457b8e66445a2bbcbd1069a2c722bacb5318c20d1c5fe456b819e15a662b834d1635159e7bd92a300424b0a2b0d3650a39131e2638561084240d22b2c18d09a1158e5cc8b6d16f91566074803284ff09fc19a454b8ab2152a2b0c4c723d1156e2ad856117a20d0460f4561967e0d1c5e2455b963a2cfc588455996e60d2c19e8b788a972bb45708ae28a6714bc2998cbe8a8b2dbc5d38b67174a168c5bb453fa16a449c15091be8a7b1354165453ba41a41040bf90ac830b06145e04529802e1de20c0cd4d1dbe37441b081808a0714a499b444da72611349d1829683d7034c0f5449f8a064cf424f443b8876013229bd401050d02be29b81dd00c202bc97840c183e21d4c20b80c08a531d4c21d4527847a12ac396804c849b018497840f98cc20b2a064d1270f6e482a03fc16701f101ee06493f703ba01ec03f8141001d03260ee8325019209341f7430ba6ba0f52182c3050616230a292d35d12a9146e385804c89073fdc5018a0681f306fc07c81650905144e0eb80ca8a033ec4a688fde845708ac280912b045e3f8a280c231046a3ec2115d1df222a08cc7e9422384464454876822b2255088e280823104464612288cf9d21020894838450d845e088c7e240d181aa0342285c3d900ce053a281d33d20a114068b7822723bd13fe00081990336010c12344fd8492145a27cd1291fc208cc918416f8b2205bc286802b02d24c8a27bc2cb09e711f40ed44758db611d2274c33101d20a3a264c33902d20dfc19a416f82de05b438c436f84920dba261c4c30992404a273c2cb278a0a3a26dcfd923fe08cc88d447583da0d72209d3f725f2055c23a43918842104c20e904a871b136c1c6839089b732fc26d8cb689cb320463a8525165513761ea81ff2a5d136e295838d168113560bd8692835706acaee815e899f00fc7ff44c9898654fa263c41d083e40ea08ac115201d10c62a8847684432dac110406780ce04841dd4411a14a3ed2206c5850b221a4a048c09104921032107c411011b18140464077841e37f403b408d811a10c46a386c280a7014c028917a824f0d8c0af841701ce049a110c22111860c2c30141e783ba079c9cd44c582f6039c16542f1882e0bc2260c417282912a60e181b506aa0f3c0a8415983be0d7c973932f02b10ea625483a8897b132c02641259cd2049478e44bb81e64bb225bc76b19b912cea358189196d05662e7815883cf04340f344af8eb61d3437b44ad8b9a5772255c23d0de5127e208905a892703941bf448383da1c62240c17b28b511d600483ba88e706349af43f787ee1f6a237c021017911b6030821887730ee435e4469882e01321dcc4eb07711196188941488c7034410f4461894a12a48a94457894a0a5a226c29709524e4a224c6090e22057a21dc6350d6e057a21bc24b2a3910d624984a920c110ce802900b0922401a212c49f0942126c92b44178d721ad40af440b82d600ca07bc777048a))))) (q (q (q (ReplayFast.packedGroup 6 0x86134869b001e0c8c1e8802106ea034c312878a80431a6c2078383034603e401080ed1ef6123c165839100f23b4a0d1c40f03b6379c309826f0e6e4a0c19482be81a709a434d832305220dd4312862301a603e4721917281a7003c134869b19b60b6c1ba86250c6a034c1b2800103b60e3426a82550815034e6298b41197619f41a585e729a244aa05ec13f02960964a4d837904c20ddc1af80910266020418d807d001e034c1e385b107d61144a7186990b9603cc9d480bd03b613cc96e82df0a1e046608c8bda817b16c434c835f17d22d0416f828b051200840728baf0e1a102405e8551085e32fc1a68321034614ea190d12920e205fc80841a39d7a209c3c781a30572461c5f39216834742045f390ae81a70c6c12c837904c20ddc1af83d103464b7c069811905be16dc36b40d3a5be0004069832127520ebc265823706ea07b416f8623009d0c8601080011a324d7c239847b01ee5454221837081a7000401580d3017a110c1d8818d057609e46f380f683470f4418d825906f209841bb835f00020c8420783e90232068c1bf83fb27524cdc1d786b3070609e46f381da87f7103c64286bf08aa32ec26c8cca86ff008420791810cb2356c384837f050e3a5c21e85668347003c000802b091e2ebc23581a303f6110c05e432186ee003c18d825906f209841af8001089a0fec9d49337075e1acc190444d889a008414582870cd64dba226c00108fe00aa1fdc31b07f6117416f824f1cae18941948c7487f711345b3846107f6196223fc00101ca02f422183b101ce0aec13c817901ed10261af840f091e146c31b40f9800203e45d794af059616dc3308e431a320ed413c43fb87f62e5c5a0865929a2102480c40f9a94603e423f448f881e21642a78390871b379c2a886031f4a5344839956d1f262d441c6848f0bce492a190c2bb06e9024619080908c332c0c6008345178d11366ad920b224e46049e043fba9a21bea152c2a52a360a1a08cc44d17f103de5ed8c7505be4b7c0ed4091800204fc099808109ea0514041807d001e09a41b284350d3603dc37686dd0dd2040417f811904aa00cc04882490ca625842a8411986ca095c30c80e7037a0fea07bc13f026613d4041831f010201f40a2800f086a0f44134869b0d5e09a434d8365046e04641ba83830c7607b437981790e5a03da31dc7770dca15d43c143838c7632ea08cc69b00021894311861502321bcc1c185c12a49046634d87490e9a1b9412b82df037a02cc96f8431023210a428e4435a6fe30241e8422f854e08c411783a3a9a23faa00ec213003905ce6208c291655007608f81a126cd006e10d80d10e1a080c06a821b043211b4068801b003a05ca11ac22f046a454201ac435006a00041d1464793724e8486c8491218d0e8e30784f5074517de125851c886b17dc01a4433886610d4aac90548ac7040c084818f00b20f921bdc37b0ac500d630e864f0002098c30786170bd6255401a93fd16fd107e33d841e8bd7105c96645c382160ba22bdc57b1d3d0fe61fc8256883f40fc20f91ec8aff407ca6890548af737bc14d8e78872f2a645548a9a806b255432380350afe15ec2d483971cea07f201ac2650c8e00d455141e38aae0e4201ac5c3006a03147ea871d1f8100d67c89035006a078c81245c39fb6031481e43978fa61f3441788930bd6170c8b883972049078e2e181e28dab016401941e3a07a078c81a412382461352061c0c317111b468f48d1322351b3688a8d1323ad1b26327860f07450eb69b783ad06691b0e9b7833504fa0ce401581bb037a01aa19ecb25187a0cf461345658cb65712017c4ad02be00bc2b246c1831a11e235fcacb15a2136456d46b7858e341c166445d918611745f446ad843e095a355c0e505151aa635d91d68bcb105c10a92cc898717942614503831a140a353c1b526e11a9688c94d123cd08a61148fd68d3f16d49cc469b8c861a5605d82568d234f440e192ff0d720bca343c21505d51a1602681ff0d791a0e00d801d2b1e00222acc403265914362ac83d884531434114468180c2500a114c2291f6d17963de91270556453a1d5c3ab2229130e88c91db056a47f220ec41d0bc9113622a8aae847308e426142a586be09cc0c9844d037a0a94223467f8c72155a33ed56d214d19de0f284448c734ef40cd45698a961ec431c85e70ad1102e1248371081517b65a08c53067a30ba19fcbc5067e2ff22b4c5ed18460d1463240cf819e15a45e74671869232fa24dd1cf21ba0a848a54329a50a0ca424d876486534a1444483288ccf02dc3c145f1892e12642f84659a31a44cc11392508c93094c17a45a18c9216846cc8c56847708ec31e4657983e0d0c63046558b6e186c326865109a918e62a587b10bce2c52204c17d20ed00e6a6880390f9e414c83984090116490c11391888c073e94a68920d215a123c904423ba10a180c31c420f97c2005c10785d107ce08ec90b91b1244202348c34017802e02dc60e4653885a031c12187388c971154aa8464998621682303c6070c7b52848984607a10a181c31c4239a28208e231dc44f08aa2b0231cd4db210918de0f680c68c6b337456e84531951141606985048c6732f465d85e7172d18c602a8b408c53113c647461f889e2f9230cc6f3031a0bfa308c58f26da097a303cd130c0741d4ac445ff841e) (ReplayFast.packedGroup 6 0x1c1c0cf870b023605741c6837282bb17349d492dd08ba217208dc52117e901fe0bb807f06e5032612c80d3062a2fa40cb8b67007e0de41bb80210002050c14b92df02ba03243108739033e1c2c9d48842819305dc06440d3832e00fc12c837906ee0084000831501a6046c310873905261c1c0cf828905be100c9e141d18332058c0e8411b81a60c54042817702364f0c16f411b8d3a0a2c08d814e81a70c541af81430642034c16f40ff83364d3463940c98356086c7e38fc3019206640b3833717f903260648533160100fe12c837906ee0d7c010840f0c4a0c540cb80ff17d20b8403f8b6706e611441f593a9007e11749b2830086e70acc24142e1832e230c5f4837906be050c5b3829717f2179c252845107d613ac23c850f01e503fe0cb83150c46189412c837906ee0d7c010832101fe01fc170845107d6538c9d48393017a0a8c0c3936503150b8630a86230c4a103c000837306a20b84106812100820ed4196850305750dce159837280ff086c23682190ba6175c2c8933500fe4baa159c5f11f8d03fe010837706f209643128315032e188c5cb80ff26a611441f594e30b9632fc1598b41197a0d3433d8fe5225a461c164921087274ca4249814e81ff00841af837706f209643128315064203fc1c6d35d07ad03fe312840f01fe32fa1b9c2a303ea120a190c14303360b7c07c81f5052e2d047c58b97197e0d342888321057208948c3430186022172170d14f2782494a159c07f03310a169ae930d07a909d607382ba81ff3f1c7e180ff0e3e056a0c3c3fb030d07d610d846d039f13a4068416f975e5152075c0eb2ae5057619a833302861c449f6829682b73ef48aa822d21f1016e7de829f1f59008602d8021028a052c0ad87370e6215c20adc05b0042052c0ad831f12e216dc20686931c864bb432e9337010657c4a9282690dc64ac20adc3730fd103265ef8af9068a2f0a02dc14b0042220401080c912e2016c041813f02960c4416580f903b609a40ad85ef048a0a440a2808100fa003c09981ab26da02440ae85a10bd23fe20aec001175e0eb42aa87490ae1056e21a869a8193016c09f8145010201f40078083029604cc0108001019209a40e781f50f06076c0b7815b041e057431086130ef64e0c39784170c9211a20aec20f010a0e5c13a8b1f016e057213ad3ed0665083ea518baf2601056e1b2815b01764ac428293f483eb2f64555845517d5073e04180c900b604fc0a2808100fa003c0a5813300420b7c0b7831905c6220413480910d360b7c12281770ade15540fa8baf0f5602f42f780171ff20f9c35d81cf05724d1a0e7d003083242c20b7d59b064503260a5930b0041028e05182892a2a07ea051c339099206f4a8a86aa80b704fc0a2808100fa003c041814b00420004207862526ae50fcaf8853908521d2c3a4874d04d2016c148831105960eb421a80f904ae076c99b80a300b2168406680c90bfe0f1c0b78ae7172a2a945be8b931736073c25a416fa68e429c22683a920e1016e0108083287e09a4af88429256214e430a86230c4a04fc0a2808100fa003c0a5805b17c21e0c0ed8397294605bc30c866702bb114c58c405b804250fc9ab87810646020c13482452be210a4958851f0e9a1d2429c8625081e04fc0a2808100fa003c0a5800105ee0b7c27d94a304ae076c0de805906720a1400b820f05760f1c2de805b06a22b9c5be815d1735016e9a390a7230216ac1c9882d10de13843628675243e016c8d741f7a28a43fc89e8275221901ce058807283eb02141c6855481ff0ad47d381f503ee422c1c988310f5e419c6799163044e46d201dc2b50566424c86690d3011a4232006c03b072a20c43df800d1ffe405c170901a801b0e5441887af091e05f400680fe891f41ac679907888ff420c84890bf011a42f2226d4d12116429c2d6803885431134150446b8202031a150c583054211aa226c58305661132217d0a705b505be0008335066605bc224409fa55e027c04590fc85430a848dd842f22c911ae8409071085e42b2226c29b20fe425c217c2272781102e8a794d124a50fee2be91530536474a151c2a307bf0f7c14f884a87bf474414d914e854748bc8df82a3224d0dfe5a78a9f08a62ce20f5c7530eb61d7c21d412ba8be302434d402180420c44010836300020fec09f813301020c640a2814b010601f4134800f025607ac171825304a20c94124854f08160dfc2db83de86ff0b7c1bf440b872207bc247437f807e2f620f5c13f028a020403e800f010609a40a5831902661a6c048823703d616dc34c8e3d0d6a0bd20f5c37f07220e0c2a78783175e156a095c31906c6000417b86250c46185434b878b082e04ac171825304a20b7c19281eb0bf904ae00084170d2e1a6c17a812b09e6102611b817f8d2e18d466d8c530aea2d0433d815d217605fc82443fb862a00821c6cbaf05190dfe63a83752b0602f21bec69b18122142180c5a324a6090624692468347450480c8423229503e618094ae81db015484440d38e720a4c3358288817b13cc16f40918c164a0c0f78240804302f4041826906ca052c21a869b027e051403e8081001e04cc0488323004216c41f5810129c612b4069840f070605dc94184f70e6e0e42069c2690b62538c12b80b30d360a441ba8625086210345d7941109ee118465d837d0d7d)) (q (ReplayFast.packedGroup 6 0xace000862105650b265a18a9d08a62cca159c7390eaa0f82006c7b7001902c605885ad0b52496214dccc3192a114c5664293a25a4f0490840ff8b420c8407f426b85360ad47e8823323a9018e992806304660182120c7611f8d082640883dc834f03148084173831a4d9207fc4f922521aec906406da4f201b2078c0f10a6214bc5c640f195da14b457240db8482036a01fd5f1007d01fe07880ff0ad201fc24b849924b103c6169856924f64a0424e925480ff49fc251925080db492c246925880c7454cae8913480c34a0492a849124e90156031923280a744a4a68920c80830df4134403f804200fc0298041052605cc107805503364a5c078806104d60bdc6298cbb17d232fc1598d65103a1ff44008209197a1d0465993e3059101860cd806d01c246dc94b820f000250d40d3942b18e613ec95e85910cd60754084873903321d34123825700d6104c134405580820a4c030803f17d20c041498061007e18945a0807f00aa31d20b9c293008200fc0b9841b03aa06640b382d901d70bdc6298cbb17d203ac65f8c2f196e3594381881905c2202c65e92e505910b660008173033604240ea8199048e058c08191b7252e0104029803f00421884309833b047a16fc31582d9033d0cee191841705ea4c349db417385260104030803f17d205cc180c57504db0bdc6298cbb197e2d046b2852b103232dc4058baf185e1c0c78d82e104da32f4164c319182105ce0308293007e05ca149c04100c2014c01f8293041e09060c582c909460902164c18b0916494a149c0ff05260e3420d81d50332059c164862501d50b2608d8bda85270f7c24b84990bf644da0d3c7770b7e50d43aa81a681d703ac138c65706920cec61b404180c2014c01f802106220c7cad2804105260af499a82710c4a4d3c03f42938082569418f831100c200fc0b98271997a2e5c1908c531976080c5a0827128d618b43178cb7191e2ecc1f9837c82e718949b0807f8bda127c63a4041ab4a0c7c188806100a600fc010833701fe01fc09780fd01fe000431086250c264d849c2956b02e601042978b4909b21e52092c63109c903fe07f84970932484207fd22f0946482a030c053007e0084030812517d2061c14980ff1fc244a4919920d05721aec85b82c909f203848c1944105c63b24975942b057f19aca3040ff8ad6066c94b91b701fe07a4a1585a506320b8c2288fc685272fa40c3820f067e0a4c27d82bf041a0c049ff40ff83aa03fa149c3190eee0a4c2df433f8ce64af4191430198a60c0419d9435185d04960308053007e008414895a5024a0cfc15e9335040656949a785ec81930484268874b01910cfe0308291024a569401f820300c20a4409295a5007e4d842f642bf9fea452c5cb822523350ace3388c528407314c5a0834b197d0496894914124190186029800101b601840cd80e303aa04240cc816302ce4ddc23d85970b12199409240eb867e2f4206ad4d1231e08947f4406180a6036c169803f00c20d3ca0840618c261894310805301b60d3c169803f004200042ad956b02e60c4418f8337025e04ec030804126ca11441598c0907ad01060208373095a0faa020c20318120354269874b008101860028ff522960afc11280eb2336018496c434f975e528c1a740db90ba036c92b848524ed0b4e9159233093a4832029c0530286066c14b8337041e0b7c169838d960214c42978bfd0c4a2f6a169c05302860a5c19b819b007e008416982fa869f0cd4199866927d90b4e1698574866f0c4403f82ca85f70d3c85b42d3826e050c310861305a61bbc2df84ed0eaa1d6438586c085a70b4c07c82cb06450b4e0008311082e083c16f936105ea2d9c2ad930d09f1081627285210a5e2d2a0e9c523039f2b5c64f845319a903f6a088baf031203b65a985231695014e01082fb00a618945cb81490622050cad282cb01f203f412d80ed29e64fdc23640ed839e31d46088b411766081407641cfa7ee4ae202acbaf00a903f617d803f00a61894188813702920cdc010826918ea03f498683a681fb02441c840cd98ea18a465d4053866e0bec148803f02865694165803702ee0e3201bcb970042050c7cd804902921e2c1488001081e188c0e7939929c60f0c01b80bf2612138c065843103a62ebc06685a10a22140407e80530f7201c201bcb9700920a441348acb04ae0164066827d0b4214442808037018a41020e7c3110292073c13482d303eb53cc0fa42d3862200047e185a106c209fc13e82bb03a6072c27481ff0d85073e3118143062200041b282d304a6094426281cb039e0aea169c0011f86168413f827d05a50e36319832124aa45048a84337863e0bea190c58118e90bee01f802109ea050c02482fb0c4218943098be905be13ec1078b970642538c19b826918ea4a0c1c84337a7ee4f7c95c8405072231d2190cbe90286066c7e1830198a60d1c5a042fb97d20bdc0a1819b197a1e2c65d8b9706460d8c00082df09f60b940ae85b107d6538c07981ad0dfe072c00b82690d3605fa00bc1d30502005c170cc5305f632fa149c7550eb21c340fd415d8aea3f0a01fc31b007d034e66d8635096e19e42bf86d31162229c391872103060dfa064c7530eb610ea03fc2bd01f20a5a01fc25906f20ddc1af8021000200fc0cb80d316ce0c545ed8be9019201fc31087390ea6) (q (ReplayFast.packedGroup 6 0x1cb40108d4109760122028c26904a6019a024c0090e621cb439b86130c4a16dc71e802100020f54083805704f21a2c32e866100ce0d7c02883a5087a0e4428a88c1028631d402482a11f49019eacf832280af17540ff80031a6901461af82590b8d01265ed8b6717d2046c7e3403f81a209e201bcfc304d6056a017c1eb09a1006e11c8556802f022c14e4009802e00dc01f80210036096419184f500920f4cacd8c090d3613d412d8365000200bc0ea83db0be6019c004402f8002155c2a886230c2a10a45d793e7047a0f6c1e985f305fe00bc03c828705be08da024c01b002e00dc12c832309ea096c1b2803f0042000431086250c261cbc39a809b05fe08f400180a504aa190c02481d507a6019c03a814e809313d4acd80010a9e0f4c5d7802f046e0b7c10780f703b60e0a017d42b25d610dc200401b8042006c017959b032500be00d8017006e008400080a307b60f4c2d886ed0be634d4080815f009200bc16980e70cd6525ca30851308ce14da017c03f0146006c01083db07a634d42d885f3000204040af8049006e005c37686dd00a211ac2a0802f0eaa0cb40a384430cde0fd423381b8805f00041ed8d350be61bb41e9802f032e09a2017c1d72ab600bc20940519a6a000404c8051065a0fd42338088809317cc36e85b1002e00dc01f8021000201ec2ab855106da2ebc1258079014a0a1c0a384430cde0ecc28493e90056015c024407b807e18942a78baf000217cc13c872f0c261b743768017006e0084052805100f6110c00a8049050e04ec097866f0a1200ca051c2d9003713c427a801a811307b400086210e5e150c0e68051286a2e0c2218537037219ba03dc1ed0002188431281cd00a2153c221843d03ca0ecc03c82490711006e00b803700420c8c1af8377028613ac00d816104e60fbc14381bd02ce0b7c0dc8b6717d218f47cf8233044a191c9a990848037005c01b814306460de4130837706be135c01f802100020bdc00d867f0aa2188c30a8429175e01ec2ee83c3265a1144079867705120b7c0448be880f72ebc207804900020f549ae807b03fe028c0af83b300f20924173407b8eaa141c0fd82df00f5028e1ea80a309ba0b7c341807b96ce181c5f4401b806e005c191837906be00fc39781f9007e18942a7872f0c26008400b803702860124275832306f20ddc1af800107aa07fc13c801b076609240e5843f0252110c03c84728037006c39780a300a20b7c3328b67014e2fa2004c14f031e00240d040758322063c01940518e5e07340ff8644802f008400b83db07a6173418c932c802f0c6400b825b04b209141b182cf006e00fc010800105ee050c0a4813709e213ac02480510b620f0c0809399265a538ca2f8417050a16f403281cd02c210248428f9f0c7a08446fe807480a3005c12d8037007e00841ea807b017e1a6c02840bf84a6094410993b50fb610a4100407b80420f5400b825b06c600dc01f80010c42184c3978735082e0134083864300a30a142cf823b00a1005e18c801705b101de10792bc802f0c6400b4051a10a191c7cf863d00a20caa00bc10f06c60b3c01b803f0042000418a8143029204dc27884eb04d2012405f8285019a16c4080932d29c6032c03d84170b7a51cc0e6878b01e61bfc03b8be9197a005c65d4077a10a3e7c31e8051044a01da066c03f006e050c0a4813709e213ac14280bf00420c5400082f5172e3f0c03d80cf0c4a033217ad0850c8e3e7c469863c850b0d8c000820f28e60bd43a5875b0d6a11cc13c82bb02c2155a087c021050900de18d803681a7034c19391011f99034e7e79167044a441a048d3770a0e12f40b94089881e1bfc069407180e22b4c88080c501120e642bc8605053a490a038c3a31f7500de01b802107b60f4c2e6831f07d500de038803f006e024408784290a8e09a4958859e821f00fc048810f09e208e679b814307dd043e048803700e200fc01080010c421894309854918ea1cd4397826906ca043c37881f8821f0f54083869b0705024601f8071006e02442148269256213c42cf4091863e00fc6f5803704d20d940388291007e008439787350622052409b84f1172e31d40fc83d51812024411c4037804200040878071007e00840668625006e0c4c37884ef07aa2e5c2a88c091f862ebc2d0403780e20334312814309e200dc16540cd89e24f7c0664071863e01c2087c1d7021e032a173d3e900550b8616580f903b501c603882d98042064e2ac83da820f302410e846880e3064c03882910042050c7cd82cb0622075427883ef01f20584273878b037e13a47cf843308a2041a0c9c03f00421cbc39a8193265a172c07980031a55064e01f87350e5e01c41488021062207540a184eb03263e6c165847d037e3e7c083843280e30a4401f802100e2050c27884eb0596155c23e840f0c4610a47cf863d0b1a0b641e19399210a11fc1128d2500e90b6631e8f9f07aa02c497e845b210908061b181ab07764bfc34d92b105ce182c430803280e30a4401f80210c42184c397873500e209a41b2831102863e6c16580f91f3e10cc08381f981e64cb2083c63d0c8e02c4119820108b61f4c84287a51d56118a038c291000202fc12d810708d2050c0a48f9b0596006c07c8f9f210a014403887a10f9a18f411281f8833f0004310819f0e710b4ea1582bf0d39) (ReplayFast.packedGroup 6 0x13ec00187550a2a0f2c0cd840f0ba2034c0cf81950526129c13640d3a42a48748d6808d2305000e004809d000216e422280d301ce057c00185db0ea61ae426440d38336034c6d88ee71be60ae411b40e9801200e407b809b013a0b7c11b92b104d1008e01c80f700120b541cf8615056a026c3c5809d000216e417b820702fa083c017802302be03a4097c3b10c7e1112074c19b025e1174051817f0aea42ec2449228800700040af828d051203a420b851704d24c8c0014023841e13ec3c58591265a080407380232a1e0c8a011c009013a00042dc8385033602dc0e5845d03d242ec919802304d907a680e80ea8397066c9158243033d05f600080090b720b7c0be845d03d62fcc11b417d83360b7c0cf821d20c643740be8b00828f066c16f819f043a42dc2509232825f15d4121823680730ad407b819b00120b541cf861501361e2c04e80010b7204bc1e583c9062201041348d41007206bc129827f028d00e6134831100820b2c00084c502be00e413e806500b2034419881ca807309a401c8251028f0b6416d412f81ee0b2c15a819b0012026c3c5809d000216e40a387550ec607e418880f9008209a428a81af04a609fc097414781ee0b2c15a819b00120b541cf861501361e2c04e80010b720c441348365098a057c0a3827d00ca0164104414784d20d9402080f90f160a3c07485170e3207e4068812f85b6336ca0893472302407436280a7246103f607e820281ef050c00485b900020b5430a839f028e04bc09f82b501361e2c04e80f70eb61d543b181f9044a0f645c1866f09f603840888269236e07a49588271846e0b6c1388fc281ef002416a8615073e051c097813b027e0ad404d878b013a03dc8db81e903321f6c0b38ce519b618d411b867b030e0654138829281ef002400085b9022204fc07080df01c60ccc07b80b7043a117435f818705261264136421d8546067c91541478286002415a809b028e56943c587630eaa07e404e82bd0eaa0cd409f831107b2010416d821d05b350447e140c5818a06520a3c00905aa0e7c30a809b0f16027400085b905b2057c09f810527523504134814700ca1a7c28642d98b224cb409f8311020a0f641348c0900c90b5604d878b001216e4aa78627010a0a1416a82c9053e0a86150828885ab0a1400485b90136189c30480852a9e1e2c04e82cb0542029410287db075e072434242c98c120d8495a82a109910ad604d800929aa10ac2ab8f3707dd0a861b182e503d9026e04d826885375184a8d429385de4122121d0b50702449a04dc613000200242dc836505260a6c2df824309ea026a14dc0090b72184c0008293047a0d94312827303990a4e14d82930c4a0a7419182e3053f0b7c08c429b8c4a00242dc826b06220a6c14ec69b01490a6e34f8c0909bd0a4e3128285a9f60022139c643014909ae1de945f0149029e16480a70535079605c87db2a1e079212ac1bd06de111a05cd2b126ba02e2122c08903ca1f6a11dd28d005508e60f084f1029d08b686e927d092a49c2113c0b5236e01aa112c04701c604fc09d814302220f640cc80b502ce0edca7042118032553a102c001010a52ac33b80a480cf019c191420186c6173c19141fd8b3e18d433c8cda83f7067c22e859c83ef022422541e3849217da0ebc02b01120fda0e8c6130c42000429341cf96ce0b7c0a182a2834f103ca5581e283471cb425d40a1977a2fe45d685e70141067e1c68be8832b2b2c56e852315ad064e65e8b510a62337a05ac00103a2065204fc09f016906462f384a4831b3fa48a08fb8830b1cdc9c1417589e20f6a048d2eb01ba11bc088406d831a0242031c54b0ad201b403141738bc20f520a4c2910d2e0d44149414788fa05cc165403986220c7c0a181490f1600e429e41299e6e0bc42ab4125835611d46f3411b852e0bec1a7854a807f1cb4398868b007d043e39885c70d31041e102812480cf105c03340b9888e111405c957a814b02941ba4101819e02dc1a7829680af155c190805718e903de99b875f0191035e0478f7a80f72bf404a8aac80b7016c03d40d386be0d8405b40bf97520d3457540b1856e41ea03dc2b51ffa08948d1405b856a08cc1138fca806f00dc135829f00b643a4116911080e744ac8a0920e806300c403d912b21da44847d88ef10f3a01ca03dce75016201ea05bc0bf01ae02dc29440cd85aa0a4a05fc0b7030a035a05acb3106862c32053c52b039d02963258ac7089e2b62051c6350cf6336a04fc34d068230aa04cc3e91711022e56e845519b9022605a82dc80f707f435d87cb241e45e4a9a8fde80eb189400c819f0a360ec4222844b016a2162038d399061500663a6801880af068c927403981ca071a018d0110d764102010c74b0061002600480390dd6008437483da809f11840fb94d108290126103814e807300840c9800900921a5c18d8001001216dc02486930cbe379c30a8021081a4cb41ea8e3d081e1a5c161933300ae041c02786e309e20f547cd829106220524275841304d209141be8075282205d401c82db06a6104404f87a90fc222b48808faa80730b6ca688f9b0072034c2d4807080eb3f0c2178501154e4f040d3404f9a821a4c721840d081e1a5c14882c300ae05ec00083d50cba10b421e804f04b613c42cf819b2822180a02bc37909e21e2a024c0090e62)))) (q (q (ReplayFast.packedGroup 6 0x66084810306ca00042b18141026200640d0806500d24e641ea405583aa0ba49c78161010201f4015401d8002015440685eb023e007402ec05d0341015600082e907de1804052808100fa0f1412a402180062b0c1344003814e000c12c8055190a0464010808502ee01cc004828506f216e416f86272a9e0b2415040738356026405280730b72027410280b907822552039c099061202f4a02811500e6107c04540738446027c5d785532b22060c59540218006029c01095a080ab000c1af80a700aa0024010830f06f216e40d580850c4e07b435e80a5075e081202ac00304b2029c00082cd058e038403981ab010a05dc052809900aa16e4023809d0489015605e80c100aa077c36740c182820b3205ec30b12a9015600083db03be01543a592ee817714941eb4055859a0434096807d280a0152039cee50005018e0c6823509b501561d682f30d6d000e053800300aa0b3403980630532029413480bb03ca16e42ab820f03d101ce03986210c26029c0018055000209a41b280a501761a6c9cc80bd059a4e049a780e480c7029c001805500c502f61e2808100fa095409a407384d20154053800302a602043108613059a0d940398299014a190c34d811d01824c140a881cd03624d3c98092b90742041c05e80e903c207ac19e40738006018e166811880ab018c0bb8073014e0154001814101fe05fe2ba822a81ff029c04c406384d2188403180010c26015403980a70006050426085eb038e4e64141800301cb02642ad822a80c70394031826881cb015405381f880c70154053800325d6046414c880d01c24ca49d981cb053616440de80190d59015613480a700060b1c03994fb02fe09ec13b80e502ee155c0a084eb26ca03fc0318055045603c20bfc0a700e6000c163836505fa13ac1f284e902fe06ac042878b0d7a09cc026417f814e000c163836500e60bf41f284e9026204340a080e129f618840bf81a504220e9c1fc41a586b60df4052417f8bf24e6422885cd00d6069203fd39929c60fe2039d4fb04d201cc0538003046205fc03f8557175e0d3c0838565019e47720bfc17f00e6029c0018001041108c60bf8073014e000c0008209010a05dc2ab807726ca036c0678b97064248c410ec231225108263098621038e130422880e1022202041ed417f84d201cc053817f03f1080e22c83da83f3000c0429329053204620bfc71b014e000c039822100024bac0bf932904f20a649d4845d26ca06520bfc591043e0a72039c0a70006000416380e102fe09ec03985b9008e07e41344073814e05fc0398003058e09dc03f80e502fd01fe0bb855700fe0c842d091dc80e709a40538003058e05fc13d80e1000201cc2dc804703f306bc02c81f903561e2c31382eb04bd01ce039817e83f3188413c81af042a0192039c0a700060b1c13b829101ca05dc2ab807f172e0c842d09129046201ca0e3c6130c42179413c417f84d253ec0fc8291014e000c0bf808502ee155c35b8baf069e041c8fb91fb223647a4a6391fe82ff0d94a7d81f9014e000c163829100021c6c3098621038e03e40bf819501921afc5a0809518e907e6134837b29f6029c00181c7010a155c35b834f01b5071e1b294fb058e038400086130c424ecc07c80c901b61cd414d81c703f2190c320952484031aa488a41eb85560a9c8a991370846407a0f4c101052e0c8407441e5aa9e52ac3ed41e1a20647720e9c4490671072e994942b269e02120e4c2ad054e0abc85d4195a23247f48f3835923e905fe807903f206a0d6481c4147a40247ec36291fe814f13c4985944d02ee13c40f080850072065404080a702fe15ba053c039059a0004a26817700724d5c3a88195010201f427881e1020a051c053419589e2054ca7d817482ff00040ca81510386071408f816b0d560a6470a817e832b04442aa80e10c1a0a640bfc0b707c6230a0a3c24901ea0164134413ba70e054c040820680ef01dc96540e5807218843098001082e550c13c8269035e085417c82f2804301d401c877d050a00242dc8119014a008416f80e5077a517c1d0801506ee0c5415240e5850a01d408c82df0072008418a872f06be00240ef957f266a502c19c80e5050d03de12183f1296e41da03ac31b00710086010877d06be01d40524041865a133201bc0371f8500e60018009007210acaf840398006566c00180090b7200e49e983a1008a4f6411c4039800613c40048039013a000c18f831103c24fd4020842b29aa06ac0bb957f0a1503ae24684992445029e2aa856e81374bfc9da82568073000c27888810005008e0e487630fb5000e00184f50046002404d809d007210ac053819b04d24ac42ba8635046e03a41bf9313060103a685b9129057248ca053c00900720e7c0118003014e0384088831905a5029e004809b013a008c01c842b014e106c13492b1027606640b382370c6a061c0e980ea814f002401c839f0856008c001809b013a044409f831901be038c02083330a2e02dc10e8237030e40cc0ca80a709320bba01cc0230012026c04e80010b72189c04293d30742005401c80e9051a0a2c38a81bd03ca0292074c19b256a0b7c05b814717d100e600485b90742004c008809b0251008e18f800381360ad407b819b007215d4074800905aa008c01c83bd09d611f404d809d056a1e2c30a80f70792) (ReplayFast.packedGroup 6 0x45c110857b16cd016600c85b7010a161c0c280590d31021600c85b7000202143098731047a00d2042c179003101de958952507b61d0495e81c30c2101b600c85b709ea13c434c86970c36568402cc73104d20d94139817a806b00040bc82690c261cb420340198002006432886170c36183c131864f07da00d49fe8059003e180403688c280b30064328861704ba186c30782630c9a193c01a93fd00020162010c1e100420aac153915280db15d41f1405987da137ca7d935d07b617ac03e822100b2022c09a829906c2039a02cc13929f6230c6f18059028e13fc0cf4059827204a40e0806d011e159402c40558762166201ac0190c1e000430b86510c9e0fb4131861b04ba4ff4039801f00aa230c2ab819f006a0f2c080923323ba1b1c918403580324ff412e864f00e6007c0008055033e186c2ab860f0c2e19441f6826306aa00d41de931717a2030c18284da80e753ec0a0803480b312c45ec403587aa4d7401a40198032065c00c800100b2184c3108777047a52d202cc059003201cc00f95b1023101ce02c808504d2006400095b109ea12bc4918073026a0462039c6b105ae50540398c7300864cbc19c405980b209a2039c6b1282a03ec10980a518e5016600c84f50df20db4000808505fe016403b81530952184202cc4f50df20db42fa808503560004acd85570a9a3cdc039805880ef248c358807728f6155c2a68f370366021a052c28104750286312932f021a170c05040a38c4a1a5a044c0890b3d028621482070bee4ee42a8408b901a007a01fc1f1007d022626b8328807b0c4c01e40718166095a035c1f3073501861af818080b3092c2b0403380060164213839f07920ef41e5842b09e2000431282070066050c01c819b0152438403082370b3e0dfc989863480c3066c00080b901ca20f422380890eaa10942a28fc71f860904031403380b20f2c0018d41084e0e7c00082070c2a18941e483bd085616e427584f100c20964a2f878b00d601c416682c7027a0bf40d2803309d2034403a407182fe0b6a035d45f09e200040ea805515424d340d091b700d6084c04540619a8209a40ef92ef029a1d243a6844500c20244163847d0a2a0b6c2cf837f19b618d40c4867909b608d47fd406381da2d02030caa1070e0b6c11b8cdb01460c24052920304663f7202cc06303be13c400180010c2a188c004825925de1d243a68059059a0b1c082810d0282045407f85eb00c211441e186c30d6d018605e82da80b3002427880c500b205041e7801f16ce230c5fc819117d1016606680c503be002497787690006188c30a862509e2135c207800100e217ac02c8451026a2d9c461819f01aa028202cc42d081e02f45b382db06a2052414c8b9707e6016405f820f2b320182066c1df00124bbc3a687490006188c30a80cc818b077c00492ef0e9a1d2400186230c2a18942788429019a15445d7816305b6047400080710bd602f422880c482c7077c977874d09e2000405c84450fb617ac1e283c306aa203405e8b66819b13c400080550212040ca308141022a01c42f5808b901a08da031c4f10006000431282690f161854311800906ca022c0668063059a0b1c0a082fd07ca069403f84e901a2255434d82da81a30d9412980d104e9018e00480030c46185427886250f1609a4000805d02c60474031416380024e6422885eb018b04d411b4063800209a4312878b0c2a188c004805d081e0314031807480bb04ac321869500ba1302031c36504a6039c03140c5853213040cf822109b61b42031c40f00020aec10a8221026a03145b3819f00c5033600081d503360664084810302c6059c0b2847681170024001862309e2000421492b1011615445d780cd059a0b1c0a080ff00fe01d2066c00308524ac427880b7019a04760a08174819b000c21492b109d613c4207811d03fa0332045c3650ac60152030c08b00c106869bc92970341072e9869452839310ac10141af88fa082c07c41a580ba04c20cac19f0459063626186a482ef0b340bac01f046d05ceaaa866d005d03ae91580eb245d05963218115822a075a0b0c2a3009d04d600f9329053104c613d841705e606bc17c40ffa61a0f542ec80ff181104769868172811b47cc8f791a7011a45d208ac3b303ed03fe13d82ba81cb10b41de8444813f30142cd8ab480c7136c031822f046a027a045c6c70115031611586cc81830dfc2988634814f4024832849520bd02967de9153018a407a04fcfb91f7a128c7d9408ba4ae3fec1c591a080eb255416d4069848e066202ec2530d0d00760709329057e0a1a001c00300ea0062001c0191542000a00cc003003206ac042805d001200e414285b906be189c18a801d0f124df40f6957f0771017600c80030002017402a94fb00020154084932100d204b403e81a104d101a69dc8175252e0db4103405d80060064042811903aa000414c801f18e60384994810902ca0c9404480a480b3447c9e091ec804344a41579232803f007c0e48021056241c2010c2ab055241f200fc3ab0aee447c15b906e803b076431c40198006006401c828503b250d40cd81610a920c54143829e8033000c9ea81d5004250d41b28ac30c42184c38d8001003e007402a8109020653ec02c801900e601a411085eb023e0174949407383aa048497a807d034101a622e81b90329)) (q (ReplayFast.packedGroup 6 0x390c214842b01920fac2ef4019803e00a400586230c3a189420780190002009420686931c8622141f5865d266652e499b82c5021a0414085803d04b2077c977821b0e9a0454a92842b084e0e1416d804304460f042cf8cdb0c6a0dfc1a28189013e0c0c046403d8032002c3118625003e009444282c5021600a4349865d1c864cdc999840d07d6187400082690f160d9426a86432a4a10ac21383850079009600f80290016188c30a861d0c4a0064000819706ba1a2413485f32752190499c802500aa095c2ec821707a210ac213839f2b4a50841d6803d85b6167c1bf9411031201649184025836a070c17e8150803f00a400586230c3a006400082cd058e0434082803d004a4c849ab95f104d21d3421581c9003e10d40324025807a00641668105021a2a8416380290016188c30a861d0c4a0004012842b084e081c025825903be4bbc0d781550e921d341e68515022a167c66d863506fe19e40c4920125021b2c93e404b8032002c312861d0c2a188c014803d004a09a402583cd00fd012e00c82c70002002c30e8269003e189430a8623005200f416682fd0f1601741b28105021a2a84025807d01ea00ac274816d01a20b6ca0882228097072c03a4025859a04140868aa1058e0004101807d027204b4015802504d206bc1af92ef01921d3494681150096056422885eb0d6d012e1e8935d0bd61adc2c89524804b0414086802b05fa07bc1b88024807b00641668105021a2a8416380290016188c30a861d0c4a00040cb959b0df212bc49182690be60bfc08a8065003e52fc13f936d265e028428c94110b3e0dfc07581892466121c91240298016188c30a861d0c4a006400084f509e200cc2068693110a0faca5c82c5027a0434082814100520964977821b0e9a255408a82da8053350427a840d07d613c400082690f16017426a825300e9002e0278019000200a4005803d0ca2185c12e861b0c1e098c326864f27fa0f449ae85eb00961a4c26a802d022e0834002404b85220b1c55080f90aae036c02b837b010a16cc263858a807b013c014800b003200040018de70e5a5684398868b04d209e41b280f303fe0f42014c5b929f60e8404081528017000402786c9032e09a41b28019001600a42db868f088206acaa794ab0c1201bc1e883db087201dc02f807101f2099c162402982560b3416384af021a041407c8065047e10d41e9400b8002013c364819704d2006435882d708ca52e408f8029038e094410a8213001601a4160804b02a6210404081b1012600f2034c2cd0df2043403585b1018e025c0d38374809f006402784f50c2e097430d864f00e61cfc166404f89e213d400c80031bce568401f829d04d1010e29283d8804307fc26f401f8c461854098827b0b29006603680432642096400c86230c2a1874312840f00021a5c019801f07d6056422893a90bd604d45f488c316ce117411483cd031a102c1818679177d007e021806d00321874312869703be00cc990825906be103c000802102a6007c0a8808100fa2d9c0dd81c3023e05ac090820708da0dc45f481b9013a181a010c04300da006430e86250d2e077c977874d006609641af800100420274a6a804700d2081c048815507821112010c04300da006430e86250d2e077c977874d0e9200cc990825906be0004010820f01c60a645b380bb0102045411b40218c4a1a5c31186150c3a103c064804f00d207ec06d8021168232fc0c9834d07c5013e064840f085207240e083d1037a0dac19c85eb011650ac22e804e80db065c021c0190c3a18941348079014600cc021806d07d64c342e484a904ad01b600f88c30c0200041f180b7019e0d3c0ed809d256204ec0bb404380f2006430e803304d2188c30a800100860fac98684510b924ea434d85eb04ae4d9409a82210d4e2f841e68564808701e400c861d0066188c30a800100da57c4034808901c20444021839f0405022614c84c11186067c110814680db09a41b2840f000210a421581c907a24ac40368081011e0444128869101c60384110829902c2196c5f040858446080203cc00100321874134808500f2026c27a815300fa0204300959b0c4a354c29a85c10cc64ccc9d780b7043e1a6c052868d046e0f34044853e814b095c1c78064813713d40a9807d0102188c3128af70852081c0a881b1036a024c01594f101dd01e600084f50032189430a86230c3a09a4042807900d2566c6a985c125d6198c99993af016e087c34d8237010e03042cf408f810204e406e4087a252470414a91dc80f314d433984f52b3610a4215806d1aa6170497582d10cbe01e42f181e300860f4a042c4f50032566c30e82690df202140a983c728be05d2042c00109ea0064312861d0c2a09a4acd84af12461be42f982ff010a01a404384c30532008410780e10222010c1cf932f03161464031946b196d021e00084f50032189430e86150c4609a411e959b095e248c37c85f305fe0214043809d0b89021e27a959b085a08dc5f4812b07e6036ca51941480d30754084929700d201f40aa4085800210a421592b102ea01e6958806d0aa201e40888043265e0f4c28e8471013501b61b2810303aa04240c782070da9016610e91dc8033006402c8263032e56842c3405980da00642db800100b2194412e861b0c1e193432793fd0d9212e422b8481024e) (q (ReplayFast.packedGroup 6 0xeea002c08325f2001c1e48005000213d4278808303ba099412d81570196556c9fb80ab015a0d5400581e7008e0e74423802112aa00340878696801b0a645b3400780260014130800109d613d4278808303ba09940ab80cb2ab64fdc05580ad06aa079c0069365002a103c23b862502e21a5c05b8c730532067c003401581ae03641c88107060e446c7ec903b23d247cc2d7801680270014130800109d613d4278808303ba099412d81570196556c9fb80ab015a0d540f3800d26ca004c2078015017a0c341e1868110b6188c31284290bd615445d78135016e17fa00ac4f103ba020c0ab80cb27ee02b400283552ab602ac00081e709d6099427a800d26ca004c12d8015061a1a0442d86230c4a2d9c2f58551175e022a00ac00d00020f54a9793b50b0a163c00f85eb026a2d9a009c54f01ae0362006c59108a254ba005c3c9000a13c404181dd04ca032c1aa93d30b0a02bc4aa845e800b09840008009077a0f2409b814309d613d4278808309ae0774132801326120e7c1ce825b27ee002c1b48005062211b4012862505b20032002c323000a0934171801f05be05a431292ad033e073c05b84f8800b0c8c207800108561854312842700ce105c3c5847d0502001405b8fc32b32034a009c0090792050c27584f101060774132825b27ee032c0ab8013062211b406b801b0b760e8400a8d190031006e165847d003303642a7801a8027020c00481dd02ae4fdc12d83c9028613d427882650646004c12682e3003e00a2009c0010056117c7e18c5f00320d1c009801d0b2500ae2dd86991c7a165c033401b820e006a006c00d172d00a616f801880130994004402584fa05a2006cb5b16de2ddc5d28ba717462ba431786a3096e19e400640238002074a010c1dd08da02bc2c782ec800b14743aa8004803f16141fe401daa6e2d3a00dcfc708bd00665ed861f17f1004e02d80b102b5003e7e383531f8600dc1978183160d003629894f8801715742af8c98800f021c0294005809a176c12540038016000c312861d0c4600242158427000a001c20683eb049e57c413492b10d2e0b0c0cd86932666103416d800f06224db42cf863506fe5044006400f84d24ac46a0869326661e2c16d84d504a60b62003c00b063e000c005861d001210ac3128427000a001c37588730dd21b941278d532666066c13480b706ca4ac40bd837f0b3e0b6c31a8253001b14c42d340078586354c12782c326661bac43986e90dca09a41b292b102f6094c09f8270800b000c005861d00120e7c213842b0c4a1854311840f000200e41af825906ee0de4460800500660c6c18a8207000e066c0be8049041e05bc0fa8173079a0f0400680f7041a003c008c4b300c5003e0748fa700760adc83c400d97d211740ca40078002081c09f81cb000e0fac1df812f044e0242003c13f0002081c11280c9001a001c08880e1006e08341514007803a02d401b800705b5003622e848316cd001600580030c3a065c01c40038016006c002826306f20024001800d254a16e412c835f00020e846f38011008a1cdc309872d0346066c45b800f0d16008413c400f9bce1cdc71e80010d3206742c88661074a4bc4020800f020e4cd495c400f9f8e2d9c106849a801b16e41af831d0dd205e40e884de8007001413181970005001600d800b001a16dc00780130ca2186c32786551c861a5c3af81bf036e0d840e2800509a20b0c1f792b7041a50441b340138b6e00241348de729f60e84309872d0e620114a058013007e09bc12b401384d20d9471e8001033a0144026400f801a16dc00d800b00021b9437486db001e186c32684df063e4ff46a985350b82197c331933302f600b4089801329f60f042b64013838a4f0c1ed8e8701de0fbc040807d004600ac2ab80b700c20ffc1b39598801f1b6c37486e5000209a401a836522c20492006c01b0016000401c86510c2e097430d860f0c9a193c26f84ab26ba4ff400f8323001a53ec1d083c1266a15b41658011002600541f784c502520d5c0af810707620062006c29109564f0c1ed82e105960514040807d026603e4007802f0aae015c190820d16823e4c20e800d0b4d007e00084ab09be0d8c1888417035a019c10780e702be0ec400f94fb07820fbc0ae80c2803f4f0c0ed83ef019e155c19080e917d1006e005801b04c600241e594fb0b720f241bc837704b20e84008801f0dd6379c39b819b0ae60c5410c809906a63f1c7e1876108422caa00fc00b0036098c00485b90742005400883bd079653ec1e4837906ee09641af8003063a1b7c277831703da086431382b30132046415280368037002c0a1814b09ea13c400f85b7004a194412e861b0c9a193c32a801b081a390c1b181bf0eb2066c10d8519020e3b7c7e38122804b002c278800904d609a200fc4f109d613d4005814b0286135c01c86510c2e097430d864d0c9e006c0cd801f077a0e840088015004a0c8c10c82cb01f200a47e380fd1f8500a65cb8b89154e03c4053809515d100960cd80390c1e186c30b82f700020d8c1888417035211cc16f88c3033e2fa45ed80a717a201ec3508b012a322ff200fc3d526ba007c1918291066e2e5c20e8c74803f066c16783110202057401880f1023500667e380c2801700a400586230c2a18743128001003e006499093572b3657c41348751081a) (ReplayFast.packedGroup 3 0xc041800103ba032c9fb80ab015a0bc2000c08325f2096c0038009079a00140ee955b02aa001c00483cd000a0774aad814f008e000400380090b6a0f3400281dd2ab6053c9e9840f008e099413083bf108e4bac08880e301be500c013800b0fbe17cca6a95e9004618941c280b70022034a005c30d00cd0026041800503ba00240054007810600140ee80070017556c0aa4007800a0f6c0ee955b029e011c0038001820a00041b44007800a0f6412d935d2ab6077406580ad02ae0f6c0a78047015601ac003826102220c8c01380e30fbe0cfc20995390b225354af484cf09fa354c0079599030e2d9a003c4bf28e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35589 : (runProg 6 (evenMask 217) (s35589,get4 s35589 0) p35589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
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
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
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
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h40 h48 h76 h82 h84 h86 h88 h100 h104 h106 h118
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u88 (R u86 Z1106 86) 88) 118)
  have u94 := (R u118 (R u88 (R u86 Z1117 86) 88) 118)
  have u70 := (R u118 (R u88 (R u86 Z1118 86) 88) 118)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35589 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R Z6885 u70 70),(R u1 Z3 1)⟩,⟨(R Z889 u22 22),Z4522,Z7684,(R Z889 u22 22)⟩,⟨Z1913,Z5585,Z1913,Z1913⟩,⟨(R u49 Z2717 49),(R Z6200 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3745,(R Z7057 u94 94),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1273,Z4708,Z7850,Z1273⟩,⟨Z2135,(R Z5807 u48 48),Z2135,Z2135⟩,⟨Z2987,Z6410,Z2987,Z2987⟩⟩,⟨⟨(R Z485 u12 12),(R Z4036 u48 48),(R (R Z7199 u82 82) u85 85),(R Z485 u12 12)⟩,⟨Z1401,(R Z5111 u48 48),Z1401,Z1401⟩,⟨Z2319,Z5958,Z2319,Z2319⟩,⟨(R u63 Z3127 63),Z6551,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z690,Z4336,(R Z7348 u94 94),Z690⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5266 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2518 49),(R Z6078 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3296 127),Z6699,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3618,(R (R Z6917 u70 70) u85 85),(R u65 Z28 65)⟩,⟨Z969,Z4592,(R Z7711 u94 94),Z969⟩,⟨(R u40 Z1939 40),Z5660,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u118 (R u86 Z2797 86) 118),(R Z6230 u82 82),(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩⟩,⟨⟨(R Z273 u22 22),Z3830,Z7106,(R Z273 u22 22)⟩,⟨Z1296,Z4767,Z1296,Z1296⟩,⟨Z2152,Z5830,Z2152,Z2152⟩,⟨(R u63 Z3024 63),(R Z6452 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4146,(R (R Z7238 u82 82) u94 94),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1439 76),Z5146,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2353,Z5991,Z2353,Z2353⟩,⟨(R Z3198 u54 54),Z6580,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z727 15),Z4370,Z7394,(R u15 Z727 15)⟩,⟨(R Z1763 u106 106),(R (R Z5303 u48 48) u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2540 113),(R Z6103 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3352,Z6742,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,(R (R Z6982 u70 70) u94 94),(R u1 Z45 1)⟩,⟨(R Z1046 u22 22),(R Z4634 u48 48),Z7744,(R Z1046 u22 22)⟩,⟨Z2019,(R Z5721 u48 48),Z2019,Z2019⟩,⟨(R u127 Z2850 127),Z6264,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z354,Z3874,Z7131,Z354⟩,⟨Z1324,(R Z4876 u106 106),Z1324,Z1324⟩,⟨Z2214,(R Z5850 u106 106),Z2214,Z2214⟩,⟨Z3073,Z6492,Z3073,Z3073⟩⟩,⟨⟨(R u76 Z606 76),Z4184,(R Z7269 u82 82),(R u76 Z606 76)⟩,⟨Z1506,(R (R Z5174 u48 48) u106 106),Z1506,Z1506⟩,⟨Z2383,Z6018,Z2383,Z2383⟩,⟨(R u63 Z3239 63),Z6610,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4428,(R Z7584 u94 94),(R u79 Z750 79)⟩,⟨(R u100 Z1848 100),Z5521,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2597 49),Z6136,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3456,Z6767,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3713,(R Z7026 u70 70),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4670 u106 106),Z7786,(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2087,(R Z5749 u48 48),Z2087,Z2087⟩,⟨(R u113 Z2946 113),(R Z6310 u85 85),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3994,Z7167,(R u65 Z440 65)⟩,⟨Z1366,(R Z5061 u84 84),Z1366,Z1366⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),(R Z5879 u70 70),(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,⟨Z3108,(R Z6519 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z645 79),(R Z4232 u84 84),(R Z7304 u85 85),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5224 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6044 u70 70) u85 85),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3260 127),Z6664,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4472,(R Z7642 u94 94),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1874,(R Z5559 u106 106),Z1874,Z1874⟩,⟨Z2656,Z6168,Z2656,Z2656⟩,⟨Z3517,(R Z6835 u94 94),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3585,(R Z6897 u70 70),(R u1 Z8 1)⟩,⟨Z934,Z4532,(R Z7691 u94 94),Z934⟩,⟨Z1920,Z5606,Z1920,Z1920⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6210 u82 82),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u1 Z200 1),Z3765,Z7064,(R u1 Z200 1)⟩,⟨Z1283,(R Z4716 u48 48),Z1283,Z1283⟩,⟨Z2140,Z5816,Z2140,Z2140⟩,⟨Z2995,Z6416,Z2995,Z2995⟩⟩,⟨⟨(R u76 Z496 76),Z4044,(R Z7218 u82 82),(R u76 Z496 76)⟩,⟨Z1409,Z5115,Z1409,Z1409⟩,⟨Z2328,(R Z5963 u82 82),Z2328,Z2328⟩,⟨(R u127 Z3152 127),Z6556,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z695,(R Z4344 u106 106),Z7354,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5281 u48 48) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2527 113),(R Z6083 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3300 127),Z6708,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R Z6922 u70 70),(R u65 Z32 65)⟩,⟨Z978,Z4604,(R Z7722 u94 94),Z978⟩,⟨(R u118 Z1958 118),(R Z5676 u48 48),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2806,Z6242,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z320 15),Z3848,Z7113,(R u15 Z320 15)⟩,⟨Z1300,Z4815,Z1300,Z1300⟩,⟨Z2156,(R Z5834 u48 48),Z2156,Z2156⟩,⟨(R u63 Z3037 63),Z6458,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4158,(R (R Z7244 u82 82) u94 94),(R u79 Z556 79)⟩,⟨Z1455,Z5160,Z1455,Z1455⟩,⟨Z2357,Z5996,Z2357,Z2357⟩,⟨(R Z3202 u54 54),Z6586,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u15 Z735 15),Z4388,(R (R Z7434 u85 85) u94 94),(R u15 Z735 15)⟩,⟨(R Z1787 u36 36),(R Z5312 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2545 49),(R Z6112 u85 85),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3372,(R Z6748 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3686,(R (R Z6991 u70 70) u94 94),(R (R Z87 u70 70) u82 82)⟩,⟨Z1142,Z4642,Z7755,Z1142⟩,⟨(R Z2027 u104 104),Z5726,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2881 u24 24) u54 54),Z6275,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u88 Z385 88),Z3879,Z7136,(R u88 Z385 88)⟩,⟨(R Z1338 u82 82),(R Z4883 u106 106),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2225,Z5856,Z2225,Z2225⟩,⟨Z3087,(R Z6498 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u76 Z610 76),(R Z4198 u84 84),(R Z7282 u82 82),(R u76 Z610 76)⟩,⟨Z1513,(R Z5179 u48 48),Z1513,Z1513⟩,⟨Z2390,Z6027,Z2390,Z2390⟩,⟨(R u127 Z3248 127),Z6616,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4444 u106 106),Z7596,(R u79 Z754 79)⟩,⟨(R u100 Z1858 100),Z5530,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2621 113),Z6148,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3465,Z6776,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3725,(R Z7037 u82 82),(R u65 Z130 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4680 u48 48),Z7807,(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2105,Z5791,Z2105,Z2105⟩,⟨(R u113 Z2955 113),(R Z6316 u85 85),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4004,(R Z7175 u82 82),(R u65 Z449 65)⟩,⟨Z1377,(R (R Z5069 u48 48) u84 84),Z1377,Z1377⟩,⟨(R u100 Z2276 100),Z5903,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3112,(R Z6532 u94 94),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4240 u48 48) u84 84),Z7324,(R u79 Z656 79)⟩,⟨Z1618,(R Z5235 u84 84),Z1618,Z1618⟩,⟨Z2492,(R Z6056 u70 70),Z2492,Z2492⟩,⟨Z3264,Z6674,Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4484,Z7648,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1892,(R (R Z5568 u48 48) u106 106),Z1892,Z1892⟩,⟨Z2669,(R (R Z6176 u82 82) u85 85),Z2669,Z2669⟩,⟨Z3525,Z6844,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,(R (R (R Z6906 u70 70) u82 82) u94 94),(R u65 Z19 65)⟩,⟨Z943,(R Z4540 u48 48),(R Z7696 u94 94),Z943⟩,⟨(R u40 Z1925 40),(R (R Z5634 u48 48) u106 106),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u118 Z2787 118),(R Z6215 u82 82),(R u118 Z2787 118),(R u118 Z2787 118)⟩⟩,⟨⟨(R u65 Z238 65),Z3793,(R Z7072 u85 85),(R u65 Z238 65)⟩,⟨Z1288,Z4726,Z1288,Z1288⟩,⟨Z2144,(R Z5820 u106 106),Z2144,Z2144⟩,⟨Z3006,Z6430,Z3006,Z3006⟩⟩,⟨⟨(R Z510 u106 106),Z4130,(R Z7224 u82 82),(R Z510 u106 106)⟩,⟨(R u76 Z1423 76),(R Z5134 u48 48),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2339,(R Z5970 u85 85),Z2339,Z2339⟩,⟨(R u127 Z3163 127),Z6566,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z710,Z4352,Z7359,Z710⟩,⟨Z1729,(R Z5291 u84 84),Z1729,Z1729⟩,⟨(R u113 Z2531 113),(R Z6088 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3319,(R Z6719 u70 70),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R Z6931 u70 70),(R u1 Z37 1)⟩,⟨Z985,Z4612,(R Z7727 u94 94),Z985⟩,⟨(R u40 Z1978 40),(R Z5692 u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z2821 63),Z6248,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3859,(R Z7120 u94 94),(R u79 Z335 79)⟩,⟨Z1304,Z4824,Z1304,Z1304⟩,⟨Z2189,(R Z5838 u106 106),Z2189,Z2189⟩,⟨(R u127 Z3051 127),Z6474,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4168,(R Z7251 u82 82),(R u76 Z595 76)⟩,⟨Z1492,Z5164,Z1492,Z1492⟩,⟨Z2367,Z6007,Z2367,Z2367⟩,⟨(R u118 Z3214 118),Z6591,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u79 Z742 79),Z4404,(R (R Z7443 u85 85) u94 94),(R u79 Z742 79)⟩,⟨(R u100 Z1797 100),Z5430,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6126 u94 94),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3393,(R (R Z6753 u82 82) u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3694,(R Z6997 u70 70),(R u1 Z91 1)⟩,⟨(R u88 Z1161 88),(R Z4652 u106 106),Z7760,(R u88 Z1161 88)⟩,⟨(R u40 Z2034 40),Z5731,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6282,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u1 Z414 1),Z3885,Z7147,(R u1 Z414 1)⟩,⟨Z1343,(R Z4890 u48 48),Z1343,Z1343⟩,⟨Z2238,Z5860,Z2238,Z2238⟩,⟨Z3094,(R Z6504 u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u76 Z614 76),(R Z4208 u84 84),(R Z7287 u82 82),(R u76 Z614 76)⟩,⟨(R Z1522 u22 22),(R Z5188 u48 48),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R Z2397 u106 106),(R Z6032 u70 70),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3252 127),Z6627,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4454 u48 48),Z7626,(R u15 Z761 15)⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z5538 u48 48),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u113 Z2632 113),Z6154,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3493,Z6817,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3730,(R (R Z7042 u82 82) u94 94),(R (R Z163 u12 12) u36 36)⟩,⟨Z1257,Z4690,Z7833,Z1257⟩,⟨Z2121,(R Z5796 u106 106),Z2121,Z2121⟩,⟨Z2965,(R Z6332 u85 85),Z2965,Z2965⟩⟩,⟨⟨Z459,Z4016,(R Z7180 u82 82),Z459⟩,⟨Z1390,Z5090,Z1390,Z1390⟩,⟨(R u100 (R u76 Z2286 76) 100),Z5919,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3117,Z6538,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z660 79),(R Z4248 u84 84),Z7333,(R u79 Z660 79)⟩,⟨Z1629,(R Z5245 u84 84),Z1629,Z1629⟩,⟨Z2503,(R Z6062 u70 70),Z2503,Z2503⟩,⟨(R u63 Z3269 63),Z6679,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4498 u48 48),Z7662,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1897,(R Z5573 u48 48),Z1897,Z1897⟩,⟨(R u100 Z2679 100),(R Z6188 u82 82),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3542,Z6870,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R (R Z6912 u70 70) u82 82),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),Z4548,(R Z7706 u94 94),(R Z964 u84 84)⟩,⟨Z1931,(R Z5643 u48 48),Z1931,Z1931⟩,⟨(R u118 Z2793 118),(R Z6220 u82 82),(R u118 Z2793 118),(R u118 Z2793 118)⟩⟩,⟨⟨Z269,Z3823,Z7098,Z269⟩,⟨Z1292,Z4754,Z1292,Z1292⟩,⟨Z2148,(R Z5824 u48 48),Z2148,Z2148⟩,⟨(R Z3015 u106 106),Z6440,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z531 15),Z4138,(R Z7233 u82 82),(R u15 Z531 15)⟩,⟨(R u76 Z1430 76),Z5140,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2344,(R Z5986 u94 94),Z2344,Z2344⟩,⟨Z3175,Z6571,Z3175,Z3175⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4360,Z7387,(R (R Z721 u70 70) u94 94)⟩,⟨(R Z1736 u36 36),(R (R Z5296 u84 84) u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2535 113),(R Z6098 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3325,(R Z6728 u70 70),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,(R Z6976 u70 70),(R u1 Z41 1)⟩,⟨(R Z995 u24 24),(R Z4622 u106 106),Z7737,(R Z995 u24 24)⟩,⟨Z1990,Z5706,Z1990,Z1990⟩,⟨(R u127 Z2840 127),Z6255,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3864,(R Z7125 u94 94),(R u79 Z344 79)⟩,⟨Z1308,Z4858,Z1308,Z1308⟩,⟨Z2204,(R Z5845 u106 106),Z2204,Z2204⟩,⟨(R u127 Z3062 127),Z6482,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4176 u48 48),(R Z7260 u82 82),(R u76 Z602 76)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5168 u48 48),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2376,Z6012,Z2376,Z2376⟩,⟨(R Z3226 u94 94),Z6599,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z746 79),Z4416,Z7577,(R u79 Z746 79)⟩,⟨Z1808,Z5509,Z1808,Z1808⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6131,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3413,(R Z6760 u82 82),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3701,(R Z7011 u70 70),(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z4660 u48 48) u106 106),Z7767,(R u88 (R u86 Z1210 86) 88)⟩,⟨(R (R u40 (R Z2052 u36 36) 40) u48 48),Z5738,(R (R u40 (R Z2052 u36 36) 40) u48 48),(R (R u40 (R Z2052 u36 36) 40) u48 48)⟩,⟨(R u49 Z2927 49),Z6291,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3980,Z7160,(R u1 Z424 1)⟩,⟨Z1356,(R Z4898 u48 48),Z1356,Z1356⟩,⟨Z2245,(R Z5865 u48 48),Z2245,Z2245⟩,⟨Z3099,(R Z6514 u94 94),Z3099,Z3099⟩⟩,⟨⟨Z618,(R Z4220 u84 84),(R (R Z7296 u85 85) u94 94),Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5211 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2401,(R Z6038 u70 70),Z2401,Z2401⟩,⟨(R u127 Z3256 127),Z6656,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4462,(R Z7635 u94 94),(R u79 Z787 79)⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z5552 u106 106),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u113 Z2636 113),Z6159,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3505,Z6825,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3737,(R Z7049 u82 82),(R (R Z167 u12 12) u36 36)⟩,⟨Z1264,Z4698,Z7841,Z1264⟩,⟨(R Z2130 u106 106),Z5802,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2977,Z6402,Z2977,Z2977⟩⟩,⟨⟨(R Z480 u12 12),(R Z4024 u106 106),(R Z7187 u82 82),(R Z480 u12 12)⟩,⟨Z1395,Z5106,Z1395,Z1395⟩,⟨Z2300,Z5943,Z2300,Z2300⟩,⟨Z3121,Z6547,Z3121,Z3121⟩⟩,⟨⟨Z685,Z4322,(R Z7343 u94 94),Z685⟩,⟨(R u88 Z1650 88),(R Z5257 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2510 49),(R Z6067 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3292 127),Z6688,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z885 u22 22),Z4510,Z7677,(R Z885 u22 22)⟩,⟨Z1905,(R Z5581 u48 48),Z1905,Z1905⟩,⟨(R Z2695 u84 84),(R Z6195 u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3559,Z6878,Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3577,(R (R Z6890 u70 70) u94 94),(R u1 Z4 1)⟩,⟨Z917,Z4524,Z7686,Z917⟩,⟨Z1917,Z5586,Z1917,Z1917⟩,⟨(R u49 Z2718 49),(R Z6202 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3746,Z7058,(R u100 (R u76 Z185 76) 100)⟩,⟨Z1274,(R Z4710 u48 48),Z1274,Z1274⟩,⟨Z2137,(R Z5811 u48 48),Z2137,Z2137⟩,⟨Z2989,Z6411,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z486 76),Z4038,(R Z7215 u82 82),(R u76 Z486 76)⟩,⟨Z1403,Z5112,Z1403,Z1403⟩,⟨Z2321,Z5959,Z2321,Z2321⟩,⟨(R u63 Z3128 63),Z6552,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z691,Z4338,(R Z7349 u94 94),Z691⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5267 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6079 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3297 127),Z6700,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,(R Z6919 u70 70),(R u65 Z29 65)⟩,⟨Z972,(R Z4593 u106 106),(R Z7718 u94 94),Z972⟩,⟨Z1942,Z5661,Z1942,Z1942⟩,⟨(R u118 (R u86 Z2798 86) 118),(R Z6231 u82 82),(R u118 (R u86 Z2798 86) 118),(R u118 (R u86 Z2798 86) 118)⟩⟩,⟨⟨Z300,Z3832,(R Z7107 u94 94),Z300⟩,⟨Z1297,(R Z4775 u84 84),Z1297,Z1297⟩,⟨Z2153,Z5831,Z2153,Z2153⟩,⟨(R u63 Z3025 63),Z6454,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4148,(R (R Z7239 u82 82) u94 94),(R u79 Z550 79)⟩,⟨(R Z1442 u84 84),Z5147,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2354,Z5992,Z2354,Z2354⟩,⟨(R Z3199 u54 54),Z6582,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u15 Z730 15),Z4376,Z7396,(R u15 Z730 15)⟩,⟨Z1765,(R (R Z5307 u48 48) u84 84),Z1765,Z1765⟩,⟨Z2541,(R Z6104 u82 82),Z2541,Z2541⟩,⟨Z3353,Z6744,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,(R (R Z6983 u70 70) u94 94),(R u65 Z63 65)⟩,⟨(R Z1048 u22 22),(R Z4636 u48 48),Z7745,(R Z1048 u22 22)⟩,⟨Z2022,Z5723,Z2022,Z2022⟩,⟨(R u127 Z2852 127),Z6270,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z364,Z3875,Z7132,Z364⟩,⟨Z1330,Z4877,Z1330,Z1330⟩,⟨Z2217,(R Z5851 u106 106),Z2217,Z2217⟩,⟨Z3082,(R Z6494 u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u76 Z607 76),Z4186,(R Z7271 u82 82),(R u76 Z607 76)⟩,⟨Z1507,(R Z5175 u106 106),Z1507,Z1507⟩,⟨Z2384,Z6019,Z2384,Z2384⟩,⟨(R u63 Z3242 63),Z6611,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4434,(R Z7585 u94 94),(R u79 Z751 79)⟩,⟨(R u100 Z1852 100),Z5523,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u49 Z2598 49),Z6139,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3458,(R Z6768 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,(R Z7027 u70 70),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4672 u106 106),Z7793,(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2095,Z5751,Z2095,Z2095⟩,⟨(R u113 Z2947 113),(R Z6311 u85 85),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3996,Z7169,(R u65 Z441 65)⟩,⟨Z1369,(R Z5062 u84 84),Z1369,Z1369⟩,⟨(R u100 Z2273 100),Z5882,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3109,(R Z6522 u94 94),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z646 79),(R Z4234 u84 84),(R Z7306 u85 85),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5226 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6050 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),Z6670,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4478,Z7644,(R u79 Z793 79)⟩,⟨Z1879,Z5561,Z1879,Z1879⟩,⟨Z2658,(R Z6170 u82 82),Z2658,Z2658⟩,⟨Z3521,(R Z6836 u94 94),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R Z6900 u70 70),(R u1 Z9 1)⟩,⟨Z935,Z4534,(R Z7692 u94 94),Z935⟩,⟨Z1922,(R Z5625 u106 106),Z1922,Z1922⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6211 u82 82),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u1 Z201 1),Z3771,Z7065,(R u1 Z201 1)⟩,⟨Z1285,(R Z4718 u48 48),Z1285,Z1285⟩,⟨Z2141,(R Z5817 u106 106),Z2141,Z2141⟩,⟨Z2998,Z6420,Z2998,Z2998⟩⟩,⟨⟨(R u76 Z497 76),Z4046,(R Z7221 u82 82),(R u76 Z497 76)⟩,⟨Z1412,Z5127,Z1412,Z1412⟩,⟨Z2330,(R Z5964 u82 82),Z2330,Z2330⟩,⟨(R u127 Z3153 127),Z6558,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z696,Z4346,Z7356,Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5283 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2528 113),(R Z6084 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3316,(R Z6713 u70 70),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R Z6924 u70 70),(R u65 Z34 65)⟩,⟨Z979,(R Z4606 u48 48),(R Z7723 u94 94),Z979⟩,⟨(R u118 Z1967 118),Z5679,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u63 Z2808 63),Z6243,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3849,Z7117,(R u79 Z328 79)⟩,⟨Z1301,(R Z4819 u106 106),Z1301,Z1301⟩,⟨Z2157,Z5835,Z2157,Z2157⟩,⟨(R u127 Z3045 127),Z6460,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4160,(R (R Z7245 u82 82) u94 94),(R u79 Z557 79)⟩,⟨Z1456,(R Z5161 u48 48),Z1456,Z1456⟩,⟨Z2358,Z5998,Z2358,Z2358⟩,⟨(R Z3203 u54 54),Z6587,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4396 u106 106),(R (R Z7436 u85 85) u94 94),(R u15 Z737 15)⟩,⟨(R Z1788 u36 36),Z5419,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2549 49),Z6118,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3375,(R (R Z6749 u82 82) u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3689,(R Z6993 u70 70),Z88⟩,⟨(R Z1151 u24 24),Z4644,Z7756,(R Z1151 u24 24)⟩,⟨(R Z2028 u104 104),Z5727,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u118 Z2886 118),Z6276,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3880,Z7140,(R (R Z401 u70 70) u104 104)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z4885 u48 48) u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2229,(R Z5857 u48 48),Z2229,Z2229⟩,⟨Z3091,(R Z6499 u94 94),Z3091,Z3091⟩⟩,⟨⟨(R u76 Z611 76),(R Z4202 u84 84),(R Z7283 u82 82),(R u76 Z611 76)⟩,⟨Z1516,(R Z5183 u48 48),Z1516,Z1516⟩,⟨Z2394,Z6028,Z2394,Z2394⟩,⟨(R u127 Z3249 127),Z6618,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4448,Z7606,(R u79 Z755 79)⟩,⟨(R u100 Z1859 100),Z5531,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2622 113),Z6150,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3488,Z6778,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z139,Z3726,(R (R Z7038 u82 82) u85 85),Z139⟩,⟨Z1235,Z4682,Z7808,Z1235⟩,⟨Z2107,(R Z5792 u48 48),Z2107,Z2107⟩,⟨(R u113 Z2956 113),(R Z6328 u85 85),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4006,(R Z7176 u82 82),(R u65 Z450 65)⟩,⟨Z1382,(R Z5071 u84 84),Z1382,Z1382⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z5911 u94 94),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨Z3113,Z6534,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z657 79),(R Z4242 u84 84),Z7329,(R u79 Z657 79)⟩,⟨Z1619,(R Z5236 u84 84),Z1619,Z1619⟩,⟨Z2493,(R (R Z6058 u70 70) u94 94),Z2493,Z2493⟩,⟨(R u63 Z3265 63),Z6675,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4492,Z7649,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1893,(R Z5569 u106 106),Z1893,Z1893⟩,⟨(R Z2670 u36 36),(R Z6182 u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3536,Z6845,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,(R (R Z6907 u70 70) u82 82),(R u65 Z20 65)⟩,⟨Z960,Z4542,(R Z7697 u94 94),Z960⟩,⟨(R u40 Z1926 40),(R Z5636 u106 106),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u118 (R u86 Z2788 86) 118),(R Z6216 u82 82),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3794,(R Z7081 u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1289,Z4728,Z1289,Z1289⟩,⟨Z2145,(R Z5821 u106 106),Z2145,Z2145⟩,⟨(R Z3012 u106 106),Z6434,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z512,Z4132,(R Z7226 u82 82),Z512⟩,⟨Z1424,Z5135,Z1424,Z1424⟩,⟨Z2340,Z5978,Z2340,Z2340⟩,⟨(R u127 Z3164 127),Z6567,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4354 u48 48),Z7361,(R (R Z718 u70 70) u94 94)⟩,⟨(R Z1733 u36 36),(R (R Z5292 u84 84) u106 106),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2532 113),(R Z6090 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,(R (R Z6720 u70 70) u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R (R Z6960 u70 70) u94 94),(R u1 Z38 1)⟩,⟨Z986,Z4616,(R Z7729 u94 94),Z986⟩,⟨(R u40 Z1980 40),Z5693,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u63 Z2826 63),(R Z6250 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3860,(R Z7122 u94 94),(R u79 Z340 79)⟩,⟨Z1305,Z4825,Z1305,Z1305⟩,⟨Z2191,(R (R Z5839 u48 48) u106 106),Z2191,Z2191⟩,⟨(R u127 Z3056 127),Z6476,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4170,(R Z7252 u82 82),(R u76 Z599 76)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5165 u106 106),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2368,Z6008,Z2368,Z2368⟩,⟨Z3215,Z6592,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z743 79),(R Z4406 u48 48),(R Z7448 u85 85),(R u79 Z743 79)⟩,⟨(R u100 Z1798 100),(R (R Z5490 u48 48) u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2569 113),(R Z6127 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3395,(R Z6754 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3696,(R Z6998 u70 70),(R u1 Z92 1)⟩,⟨(R u88 Z1162 88),(R Z4654 u106 106),Z7762,(R u88 Z1162 88)⟩,⟨(R u40 Z2040 40),(R (R Z5734 u48 48) u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2912,Z6283,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z415 1),Z3886,Z7151,(R u1 Z415 1)⟩,⟨Z1349,Z4892,Z1349,Z1349⟩,⟨Z2240,Z5861,Z2240,Z2240⟩,⟨Z3095,(R Z6510 u94 94),Z3095,Z3095⟩⟩,⟨⟨(R u76 Z615 76),(R Z4210 u84 84),(R Z7289 u82 82),(R u76 Z615 76)⟩,⟨(R Z1525 u22 22),(R Z5189 u48 48),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2398,(R (R Z6034 u70 70) u82 82),Z2398,Z2398⟩,⟨(R u127 Z3253 127),Z6628,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4456 u48 48),Z7629,(R u15 Z766 15)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5539,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u113 Z2633 113),Z6155,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3495,(R Z6818 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3732,(R Z7043 u82 82),(R Z164 u36 36)⟩,⟨Z1259,Z4692,Z7836,Z1259⟩,⟨Z2122,(R Z5797 u106 106),Z2122,Z2122⟩,⟨Z2968,(R Z6336 u85 85),Z2968,Z2968⟩⟩,⟨⟨Z466,Z4018,(R Z7183 u82 82),Z466⟩,⟨Z1392,Z5102,Z1392,Z1392⟩,⟨(R u76 Z2287 76),Z5930,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3118,Z6539,Z3118,Z3118⟩⟩,⟨⟨Z669,(R Z4250 u84 84),Z7338,Z669⟩,⟨(R Z1630 u24 24),(R Z5247 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2504 u104 104),(R Z6063 u70 70),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3271 63),Z6680,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4500 u48 48),Z7663,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1899,Z5575,Z1899,Z1899⟩,⟨(R u100 Z2681 100),(R (R Z6190 u82 82) u94 94),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3543,Z6873,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,(R (R Z6913 u70 70) u82 82),(R u65 Z24 65)⟩,⟨(R Z965 u84 84),Z4550,(R Z7707 u94 94),(R Z965 u84 84)⟩,⟨Z1933,Z5655,Z1933,Z1933⟩,⟨(R u118 (R u86 Z2794 86) 118),(R Z6222 u82 82),(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩⟩,⟨⟨(R Z270 u22 22),Z3826,Z7101,(R Z270 u22 22)⟩,⟨Z1293,Z4757,Z1293,Z1293⟩,⟨Z2149,Z5826,Z2149,Z2149⟩,⟨(R Z3016 u106 106),Z6446,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4140,(R Z7234 u82 82),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1432 76),(R Z5141 u106 106),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2345,(R Z5987 u94 94),Z2345,Z2345⟩,⟨Z3177,Z6572,Z3177,Z3177⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4362,Z7388,(R (R Z722 u70 70) u94 94)⟩,⟨Z1737,(R (R Z5297 u84 84) u106 106),Z1737,Z1737⟩,⟨(R u113 Z2536 113),(R Z6099 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3326,(R Z6731 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R Z6978 u70 70),(R u1 Z42 1)⟩,⟨Z1037,(R Z4624 u106 106),Z7740,Z1037⟩,⟨Z2003,Z5707,Z2003,Z2003⟩,⟨(R u127 Z2846 127),Z6256,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3866,(R Z7127 u94 94),(R u79 Z346 79)⟩,⟨Z1311,Z4868,Z1311,Z1311⟩,⟨Z2209,(R (R Z5847 u48 48) u106 106),Z2209,Z2209⟩,⟨(R u127 Z3063 127),Z6484,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4178,(R Z7264 u82 82),(R u76 Z603 76)⟩,⟨Z1501,Z5170,Z1501,Z1501⟩,⟨Z2377,Z6014,Z2377,Z2377⟩,⟨(R u63 Z3232 63),Z6600,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4418,(R Z7578 u94 94),(R u79 Z747 79)⟩,⟨Z1817,Z5510,Z1817,Z1817⟩,⟨(R u113 Z2575 113),Z6132,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3417,(R Z6761 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3703,(R Z7012 u70 70),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4662 u106 106),Z7770,(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2083,(R Z5739 u48 48),Z2083,Z2083⟩,⟨(R u49 Z2932 49),Z6292,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3982 u84 84),Z7162,(R u1 Z426 1)⟩,⟨Z1362,(R Z4899 u48 48),Z1362,Z1362⟩,⟨(R (R Z2263 u36 36) u48 48),(R Z5869 u48 48),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3101,(R Z6515 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z621 15),(R Z4222 u84 84),(R Z7297 u85 85),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5218 u48 48) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6040 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),Z6659,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4466,(R Z7638 u94 94),(R u79 Z788 79)⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z5555 u48 48),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2645,Z6160,Z2645,Z2645⟩,⟨Z3506,Z6826,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3738,(R Z7050 u82 82),(R u76 Z172 76)⟩,⟨Z1265,Z4700,Z7843,Z1265⟩,⟨(R Z2131 u106 106),(R Z5803 u48 48),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2978,Z6404,Z2978,Z2978⟩⟩,⟨⟨(R Z481 u12 12),Z4028,(R (R (R Z7191 u82 82) u85 85) u94 94),(R Z481 u12 12)⟩,⟨Z1396,(R Z5108 u106 106),Z1396,Z1396⟩,⟨Z2303,Z5951,Z2303,Z2303⟩,⟨Z3122,Z6548,Z3122,Z3122⟩⟩,⟨⟨Z686,Z4326,(R Z7344 u94 94),Z686⟩,⟨(R Z1655 u94 94),(R Z5259 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2511 49),(R Z6068 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3293 127),Z6690,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z886 u22 22),Z4512,Z7678,(R Z886 u22 22)⟩,⟨Z1906,(R Z5582 u48 48),Z1906,Z1906⟩,⟨Z2700,(R Z6196 u82 82),Z2700,Z2700⟩,⟨Z3560,Z6880,Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3578,(R Z6891 u70 70),(R u1 Z5 1)⟩,⟨Z922,(R Z4526 u106 106),(R Z7688 u94 94),Z922⟩,⟨Z1918,Z5595,Z1918,Z1918⟩,⟨(R u49 Z2719 49),(R Z6203 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z194,Z3756,Z7062,Z194⟩,⟨Z1277,(R Z4712 u48 48),Z1277,Z1277⟩,⟨Z2138,(R Z5812 u48 48),Z2138,Z2138⟩,⟨Z2990,Z6412,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z488 76),Z4040,(R (R Z7216 u82 82) u94 94),(R u76 Z488 76)⟩,⟨Z1405,Z5113,Z1405,Z1405⟩,⟨Z2326,Z5960,Z2326,Z2326⟩,⟨(R u63 Z3140 63),Z6554,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z692,Z4340,(R Z7350 u94 94),Z692⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5277 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2525 113),(R Z6080 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3298 127),Z6706,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R Z6920 u70 70),(R u65 Z30 65)⟩,⟨Z973,(R Z4596 u106 106),(R Z7719 u94 94),Z973⟩,⟨Z1955,Z5662,Z1955,Z1955⟩,⟨(R u118 (R u86 Z2799 86) 118),(R Z6232 u82 82),(R u118 (R u86 Z2799 86) 118),(R u118 (R u86 Z2799 86) 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3843,Z7108,(R u15 Z308 15)⟩,⟨Z1298,(R (R Z4777 u84 84) u106 106),Z1298,Z1298⟩,⟨Z2154,(R Z5832 u48 48),Z2154,Z2154⟩,⟨(R u63 Z3031 63),Z6455,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4154,(R (R Z7240 u82 82) u94 94),(R u79 Z551 79)⟩,⟨Z1447,(R Z5158 u106 106),Z1447,Z1447⟩,⟨Z2355,Z5994,Z2355,Z2355⟩,⟨Z3200,Z6583,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z731 15),Z4378,(R (R Z7412 u85 85) u94 94),(R u15 Z731 15)⟩,⟨Z1783,(R (R Z5308 u48 48) u84 84),Z1783,Z1783⟩,⟨(R u49 Z2543 49),Z6106,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3357,Z6745,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3666,(R (R Z6986 u70 70) u94 94),(R u65 Z65 65)⟩,⟨Z1129,Z4638,Z7747,Z1129⟩,⟨(R Z2024 u104 104),Z5724,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2855,Z6272,Z2855,Z2855⟩⟩,⟨⟨(R u40 Z366 40),Z3876,Z7133,(R u40 Z366 40)⟩,⟨(R (R Z1335 u82 82) u94 94),Z4878,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2218,(R Z5853 u48 48),Z2218,Z2218⟩,⟨Z3085,(R Z6495 u94 94),Z3085,Z3085⟩⟩,⟨⟨(R u76 Z608 76),Z4188,(R Z7278 u82 82),(R u76 Z608 76)⟩,⟨Z1510,(R Z5177 u106 106),Z1510,Z1510⟩,⟨Z2388,Z6020,Z2388,Z2388⟩,⟨(R u63 Z3244 63),Z6612,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4436,(R Z7587 u94 94),(R u79 Z752 79)⟩,⟨(R u100 Z1853 100),(R Z5528 u48 48),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2609 49),Z6140,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3460,Z6774,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R Z7033 u70 70),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4676,Z7803,(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2096,Z5752,Z2096,Z2096⟩,⟨(R u113 Z2952 113),(R Z6312 u85 85),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3998,Z7171,(R u65 Z446 65)⟩,⟨Z1371,(R Z5064 u84 84),Z1371,Z1371⟩,⟨Z2274,Z5890,Z2274,Z2274⟩,⟨Z3110,(R Z6524 u94 94),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z647 79),(R Z4236 u84 84),(R Z7321 u94 94),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5228 u84 84) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6052 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3262 127),Z6671,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4480,Z7646,(R u79 Z794 79)⟩,⟨Z1885,(R Z5562 u48 48),Z1885,Z1885⟩,⟨Z2660,(R Z6172 u82 82),Z2660,Z2660⟩,⟨Z3522,(R Z6838 u94 94),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,(R (R Z6901 u70 70) u82 82),(R u1 Z12 1)⟩,⟨Z937,Z4536,(R Z7693 u94 94),Z937⟩,⟨Z1923,Z5626,Z1923,Z1923⟩,⟨(R u113 Z2738 113),(R Z6212 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3773,Z7067,(R u1 Z213 1)⟩,⟨Z1286,(R Z4720 u48 48),Z1286,Z1286⟩,⟨Z2142,(R Z5818 u106 106),Z2142,Z2142⟩,⟨Z3002,Z6426,Z3002,Z3002⟩⟩,⟨⟨(R u76 Z499 76),Z4048,(R Z7222 u82 82),(R u76 Z499 76)⟩,⟨Z1416,Z5129,Z1416,Z1416⟩,⟨Z2331,Z5966,Z2331,Z2331⟩,⟨(R u127 Z3154 127),Z6559,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z697,Z4348,Z7357,Z697⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5284 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2529 113),(R Z6086 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,(R (R Z6714 u70 70) u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3637,(R Z6928 u70 70),Z35⟩,⟨Z980,(R Z4608 u48 48),(R Z7724 u94 94),Z980⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5683 u48 48),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u63 Z2814 63),Z6244,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3854,(R Z7118 u94 94),(R u79 Z331 79)⟩,⟨Z1302,Z4820,Z1302,Z1302⟩,⟨Z2159,Z5836,Z2159,Z2159⟩,⟨(R u127 Z3049 127),Z6464,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4162 u106 106),(R (R Z7247 u82 82) u94 94),(R u76 Z593 76)⟩,⟨Z1470,Z5162,Z1470,Z1470⟩,⟨Z2365,Z5999,Z2365,Z2365⟩,⟨(R u118 Z3208 118),Z6588,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u15 Z739 15),Z4400,(R (R Z7440 u85 85) u94 94),(R u15 Z739 15)⟩,⟨(R Z1789 u36 36),(R Z5427 u48 48),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2550 49),Z6120,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3378,(R Z6751 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3690,(R Z6995 u70 70),(R u1 Z89 1)⟩,⟨(R Z1153 u24 24),Z4646,Z7758,(R Z1153 u24 24)⟩,⟨Z2029,(R Z5728 u48 48),Z2029,Z2029⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6278,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨Z406,Z3881,Z7144,Z406⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z4888 u106 106),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2236,(R Z5858 u48 48),Z2236,Z2236⟩,⟨Z3092,(R Z6500 u94 94),Z3092,Z3092⟩⟩,⟨⟨(R u76 Z612 76),(R Z4204 u84 84),(R Z7284 u82 82),(R u76 Z612 76)⟩,⟨Z1519,Z5186,Z1519,Z1519⟩,⟨(R Z2395 u106 106),(R Z6030 u70 70),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3250 127),Z6619,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4450,Z7608,(R u79 Z757 79)⟩,⟨(R u100 Z1860 100),Z5533,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2623 113),Z6151,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3489,(R Z6783 u85 85),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3727,(R Z7040 u82 82),Z141⟩,⟨Z1236,Z4684,Z7811,Z1236⟩,⟨Z2108,Z5794,Z2108,Z2108⟩,⟨(R u113 Z2958 113),(R Z6330 u85 85),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4008,(R (R Z7177 u82 82) u94 94),(R u65 Z452 65)⟩,⟨Z1388,(R Z5072 u84 84),Z1388,Z1388⟩,⟨(R u76 Z2278 76),Z5915,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3115,Z6535,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z658 79),(R Z4244 u84 84),Z7331,(R u79 Z658 79)⟩,⟨(R Z1627 u24 24),(R (R Z5240 u84 84) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2501 u104 104),(R (R Z6059 u70 70) u94 94),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3266 63),Z6676,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4494,Z7651,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1894,(R Z5570 u106 106),Z1894,Z1894⟩,⟨(R Z2671 u36 36),(R Z6184 u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3539,Z6847,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3602,(R (R Z6909 u70 70) u82 82),(R u65 Z21 65)⟩,⟨Z961,Z4544,(R Z7701 u94 94),Z961⟩,⟨(R u40 Z1928 40),Z5638,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u118 (R u86 Z2789 86) 118),(R Z6218 u82 82),(R u118 (R u86 Z2789 86) 118),(R u118 (R u86 Z2789 86) 118)⟩⟩,⟨⟨Z262,Z3799,(R Z7096 u94 94),Z262⟩,⟨Z1290,Z4730,Z1290,Z1290⟩,⟨Z2146,(R Z5822 u106 106),Z2146,Z2146⟩,⟨Z3013,Z6436,Z3013,Z3013⟩⟩,⟨⟨(R u15 Z524 15),Z4134,(R (R Z7227 u82 82) u94 94),(R u15 Z524 15)⟩,⟨(R u76 Z1426 76),Z5136,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2342,Z5982,Z2342,Z2342⟩,⟨(R u127 Z3165 127),Z6568,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4356 u48 48),Z7373,(R Z719 u70 70)⟩,⟨(R Z1734 u36 36),(R (R Z5293 u84 84) u106 106),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2533 113),(R Z6091 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3321,(R Z6721 u70 70),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R Z6972 u70 70),(R u1 Z39 1)⟩,⟨Z990,Z4618,(R Z7731 u94 94),Z990⟩,⟨(R u40 Z1983 40),(R Z5694 u48 48),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z2834 127),(R Z6252 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3861,(R Z7123 u94 94),(R u79 Z341 79)⟩,⟨Z1306,Z4826,Z1306,Z1306⟩,⟨Z2193,(R Z5840 u106 106),Z2193,Z2193⟩,⟨(R u127 Z3057 127),Z6479,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z600 76),Z4172,(R Z7253 u82 82),(R u76 Z600 76)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5166,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R Z2369 u48 48),Z6010,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u118 Z3217 118),Z6597,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4408 u48 48),(R Z7487 u85 85),(R u79 Z744 79)⟩,⟨(R u100 Z1799 100),(R Z5495 u48 48),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2570 113),(R Z6128 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3397,(R Z6756 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3697,(R Z7000 u70 70),(R u1 Z103 1)⟩,⟨(R u88 Z1165 88),(R Z4656 u106 106),Z7763,(R u88 Z1165 88)⟩,⟨(R u40 Z2046 40),(R Z5736 u106 106),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u49 Z2920 49),Z6284,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z420 1),(R Z3907 u84 84),Z7158,(R u1 Z420 1)⟩,⟨Z1350,Z4893,Z1350,Z1350⟩,⟨Z2241,(R Z5863 u48 48),Z2241,Z2241⟩,⟨Z3096,(R Z6511 u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u76 Z616 76),(R Z4212 u84 84),(R Z7291 u82 82),(R u76 Z616 76)⟩,⟨Z1553,Z5191,Z1553,Z1553⟩,⟨(R Z2399 u106 106),(R (R Z6035 u70 70) u82 82),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3254 127),Z6654,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4458,Z7631,(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5540,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2634 113),Z6156,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3496,Z6819,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3733,(R Z7047 u82 82),(R (R Z165 u12 12) u36 36)⟩,⟨Z1260,(R Z4694 u48 48),Z7837,Z1260⟩,⟨Z2125,(R (R Z5798 u48 48) u106 106),Z2125,Z2125⟩,⟨Z2969,(R Z6338 u85 85),Z2969,Z2969⟩⟩,⟨⟨Z469,Z4020,(R Z7184 u82 82),Z469⟩,⟨Z1393,Z5103,Z1393,Z1393⟩,⟨(R u100 (R u76 Z2288 76) 100),Z5935,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3119,Z6540,Z3119,Z3119⟩⟩,⟨⟨Z671,Z4314,Z7339,Z671⟩,⟨(R Z1631 u24 24),(R (R Z5251 u84 84) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2505 u104 104),(R Z6064 u70 70),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3273 63),Z6686,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z878,Z4502,Z7673,Z878⟩,⟨Z1900,(R Z5577 u48 48),Z1900,Z1900⟩,⟨(R u100 Z2687 100),(R (R Z6192 u82 82) u94 94),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3553,Z6874,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R (R Z6914 u70 70) u82 82),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),Z4552,(R Z7708 u94 94),(R Z966 u84 84)⟩,⟨(R u40 Z1935 40),(R Z5656 u106 106),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u118 (R u86 Z2795 86) 118),(R Z6223 u82 82),(R u118 (R u86 Z2795 86) 118),(R u118 (R u86 Z2795 86) 118)⟩⟩,⟨⟨(R Z271 u22 22),Z3827,Z7102,(R Z271 u22 22)⟩,⟨Z1294,(R Z4761 u106 106),Z1294,Z1294⟩,⟨Z2150,Z5827,Z2150,Z2150⟩,⟨(R Z3017 u106 106),Z6448,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4142,(R Z7235 u82 82),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1433,(R Z5144 u48 48),Z1433,Z1433⟩,⟨Z2347,(R Z5988 u94 94),Z2347,Z2347⟩,⟨Z3190,Z6578,Z3190,Z3190⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4366,Z7389,(R (R Z723 u70 70) u94 94)⟩,⟨(R u100 Z1750 100),(R Z5298 u84 84),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2537 113),(R Z6100 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3328,(R Z6737 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,(R Z6979 u70 70),(R u1 Z43 1)⟩,⟨Z1038,Z4628,Z7742,Z1038⟩,⟨Z2015,(R Z5718 u106 106),Z2015,Z2015⟩,⟨(R u127 Z2847 127),Z6260,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z349,Z3868,Z7128,Z349⟩,⟨Z1317,(R Z4869 u106 106),Z1317,Z1317⟩,⟨Z2210,(R (R Z5848 u48 48) u106 106),Z2210,Z2210⟩,⟨Z3068,Z6490,Z3068,Z3068⟩⟩,⟨⟨(R u76 Z604 76),Z4180,(R Z7267 u82 82),(R u76 Z604 76)⟩,⟨Z1503,(R Z5172 u106 106),Z1503,Z1503⟩,⟨Z2378,Z6015,Z2378,Z2378⟩,⟨(R u63 Z3233 63),Z6607,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4420,(R Z7582 u94 94),(R u79 Z748 79)⟩,⟨(R u100 Z1846 100),(R Z5517 u48 48),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2594,Z6134,Z2594,Z2594⟩,⟨Z3418,(R Z6763 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3706,(R Z7015 u70 70),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4664 u106 106),Z7775,(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2084,(R Z5743 u48 48),Z2084,Z2084⟩,⟨(R u113 Z2940 113),(R Z6300 u85 85),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3984 u84 84),Z7163,(R u65 Z434 65)⟩,⟨Z1363,(R Z4900 u48 48),Z1363,Z1363⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),(R Z5870 u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨Z3106,(R Z6516 u94 94),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z622 15),(R Z4224 u84 84),(R Z7299 u85 85),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5222 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6042 u70 70) u85 85),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3258 127),Z6660,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4468,(R Z7639 u94 94),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1871,Z5557,Z1871,Z1871⟩,⟨Z2647,Z6166,Z2647,Z2647⟩,⟨Z3510,Z6828,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3739,(R Z7052 u82 82),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1267,Z4704,Z7845,Z1267⟩,⟨(R Z2133 u106 106),Z5805,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2981,(R Z6407 u94 94),Z2981,Z2981⟩⟩,⟨⟨(R Z483 u12 12),Z4032,(R (R Z7194 u82 82) u85 85),(R Z483 u12 12)⟩,⟨Z1398,Z5109,Z1398,Z1398⟩,⟨Z2312,(R Z5955 u70 70),Z2312,Z2312⟩,⟨Z3123,Z6549,Z3123,Z3123⟩⟩,⟨⟨Z688,Z4328,(R Z7345 u94 94),Z688⟩,⟨Z1659,(R (R Z5261 u84 84) u106 106),Z1659,Z1659⟩,⟨(R u49 Z2514 49),(R Z6071 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3294 127),Z6691,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z887 u22 22),Z4518,Z7681,(R Z887 u22 22)⟩,⟨Z1911,(R Z5583 u48 48),Z1911,Z1911⟩,⟨(R u49 Z2712 49),(R Z6198 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3566,Z6882,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,(R Z6895 u70 70),(R u1 Z6 1)⟩,⟨Z923,(R Z4528 u106 106),(R Z7689 u94 94),Z923⟩,⟨Z1919,(R Z5601 u106 106),Z1919,Z1919⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6204 u82 82),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u1 Z199 1),Z3763,Z7063,(R u1 Z199 1)⟩,⟨Z1282,(R Z4714 u48 48),Z1282,Z1282⟩,⟨Z2139,(R Z5813 u48 48),Z2139,Z2139⟩,⟨Z2992,Z6414,Z2992,Z2992⟩⟩,⟨⟨Z491,Z4042,(R Z7217 u82 82),Z491⟩,⟨Z1407,Z5114,Z1407,Z1407⟩,⟨Z2327,(R Z5962 u82 82),Z2327,Z2327⟩,⟨(R u127 Z3151 127),Z6555,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z694,(R Z4342 u106 106),(R Z7352 u94 94),Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5279 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2526 113),(R Z6082 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3299 127),Z6707,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R (R Z6921 u70 70) u94 94),(R u65 Z31 65)⟩,⟨Z974,Z4600,(R Z7720 u94 94),Z974⟩,⟨(R u118 Z1956 118),(R Z5673 u106 106),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 Z2800 118),(R Z6234 u85 85),(R u118 Z2800 118),(R u118 Z2800 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3847,Z7112,(R u15 Z309 15)⟩,⟨Z1299,(R (R Z4780 u48 48) u84 84),Z1299,Z1299⟩,⟨Z2155,(R Z5833 u48 48),Z2155,Z2155⟩,⟨(R u63 Z3036 63),Z6456,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4156,(R (R Z7243 u82 82) u94 94),(R u79 Z555 79)⟩,⟨Z1452,Z5159,Z1452,Z1452⟩,⟨Z2356,Z5995,Z2356,Z2356⟩,⟨(R Z3201 u54 54),Z6584,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z734 15),Z4386,(R Z7430 u85 85),(R u15 Z734 15)⟩,⟨(R Z1786 u36 36),(R (R Z5309 u48 48) u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2544 49),Z6108,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3359,Z6747,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3668,(R (R Z6989 u70 70) u94 94),(R u65 Z70 65)⟩,⟨Z1141,Z4640,Z7754,Z1141⟩,⟨(R Z2025 u104 104),(R Z5725 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2859,Z6274,Z2859,Z2859⟩⟩,⟨⟨(R Z374 u24 24),Z3878,Z7134,(R Z374 u24 24)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z4879 u48 48),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2219,Z5855,Z2219,Z2219⟩,⟨Z3086,(R Z6496 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u76 Z609 76),(R Z4194 u84 84),(R Z7279 u82 82),(R u76 Z609 76)⟩,⟨Z1512,Z5178,Z1512,Z1512⟩,⟨Z2389,Z6026,Z2389,Z2389⟩,⟨(R u63 Z3247 63),Z6615,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4440,Z7592,(R u79 Z753 79)⟩,⟨(R u100 Z1854 100),Z5529,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2610 49),Z6147,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3463,Z6775,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,(R Z7035 u70 70),(R u65 Z129 65)⟩,⟨(R u88 Z1228 88),(R Z4678 u48 48),Z7804,(R u88 Z1228 88)⟩,⟨Z2104,(R Z5789 u106 106),Z2104,Z2104⟩,⟨(R u113 Z2953 113),(R Z6314 u85 85),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4002,(R (R Z7173 u82 82) u85 85),(R u65 Z447 65)⟩,⟨Z1375,(R (R Z5066 u84 84) u106 106),Z1375,Z1375⟩,⟨(R u76 Z2275 76),(R Z5895 u85 85),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3111,(R Z6530 u94 94),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4238 u48 48) u84 84),Z7322,(R u79 Z648 79)⟩,⟨Z1606,(R (R Z5231 u48 48) u84 84),Z1606,Z1606⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6054 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3263 127),Z6672,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z811,Z4482,Z7647,Z811⟩,⟨Z1887,Z5564,Z1887,Z1887⟩,⟨Z2665,(R (R Z6174 u82 82) u85 85),Z2665,Z2665⟩,⟨Z3524,Z6842,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R (R Z6905 u70 70) u82 82),(R u1 Z18 1)⟩,⟨Z941,(R Z4538 u48 48),(R Z7694 u94 94),Z941⟩,⟨Z1924,(R Z5628 u48 48),Z1924,Z1924⟩,⟨(R u118 (R u86 Z2783 86) 118),(R Z6214 u82 82),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩⟩,⟨⟨(R u65 Z233 65),Z3774,(R (R Z7071 u85 85) u94 94),(R u65 Z233 65)⟩,⟨Z1287,Z4724,Z1287,Z1287⟩,⟨Z2143,(R (R Z5819 u48 48) u106 106),Z2143,Z2143⟩,⟨Z3004,Z6428,Z3004,Z3004⟩⟩,⟨⟨Z502,(R Z4122 u84 84),(R Z7223 u82 82),Z502⟩,⟨Z1421,(R Z5131 u106 106),Z1421,Z1421⟩,⟨Z2338,Z5968,Z2338,Z2338⟩,⟨(R u127 Z3162 127),Z6560,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z704,Z4350,Z7358,Z704⟩,⟨Z1712,(R (R Z5288 u48 48) u84 84),Z1712,Z1712⟩,⟨(R u113 Z2530 113),(R Z6087 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,(R Z6715 u70 70),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R Z6929 u70 70),(R u1 Z36 1)⟩,⟨Z984,Z4610,(R Z7726 u94 94),Z984⟩,⟨Z1977,(R (R Z5689 u48 48) u106 106),Z1977,Z1977⟩,⟨(R u63 Z2815 63),Z6246,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3858,(R Z7119 u94 94),(R u79 Z334 79)⟩,⟨Z1303,(R Z4822 u48 48),Z1303,Z1303⟩,⟨Z2162,Z5837,Z2162,Z2162⟩,⟨(R u127 Z3050 127),Z6472,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4164 u106 106),(R Z7249 u82 82),(R u76 Z594 76)⟩,⟨Z1471,Z5163,Z1471,Z1471⟩,⟨Z2366,Z6000,Z2366,Z2366⟩,⟨(R u118 Z3211 118),Z6590,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u15 Z741 15),Z4402,(R (R Z7441 u85 85) u94 94),(R u15 Z741 15)⟩,⟨(R u100 Z1796 100),Z5429,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2551 49),Z6124,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3380,(R Z6752 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3691,(R Z6996 u70 70),(R u1 Z90 1)⟩,⟨(R Z1154 u24 24),Z4648,Z7759,(R Z1154 u24 24)⟩,⟨(R u40 Z2033 40),Z5730,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u118 (R u88 Z2898 88) 118),Z6280,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R u1 Z408 1),Z3882,Z7146,(R u1 Z408 1)⟩,⟨Z1341,Z4889,Z1341,Z1341⟩,⟨Z2237,(R Z5859 u48 48),Z2237,Z2237⟩,⟨Z3093,(R Z6503 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u76 Z613 76),(R Z4206 u84 84),(R Z7286 u82 82),(R u76 Z613 76)⟩,⟨(R Z1521 u22 22),(R Z5187 u48 48),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R Z2396 u106 106),(R Z6031 u70 70),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3251 127),Z6620,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4452,Z7623,(R u15 Z760 15)⟩,⟨(R u100 Z1864 100),(R Z5535 u106 106),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2624 113),Z6152,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3491,Z6808,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3729,(R Z7041 u82 82),(R Z162 u12 12)⟩,⟨Z1256,Z4688,Z7814,Z1256⟩,⟨Z2109,Z5795,Z2109,Z2109⟩,⟨Z2961,(R Z6331 u85 85),Z2961,Z2961⟩⟩,⟨⟨Z455,Z4014,(R Z7178 u82 82),Z455⟩,⟨Z1389,Z5088,Z1389,Z1389⟩,⟨(R u100 Z2285 100),Z5918,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3116,Z6536,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z659 79),(R Z4246 u84 84),(R Z7332 u94 94),(R u79 Z659 79)⟩,⟨(R Z1628 u24 24),(R (R Z5243 u48 48) u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2502 u104 104),(R (R Z6060 u70 70) u94 94),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3268 63),Z6678,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4496,Z7656,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1896,(R Z5571 u106 106),Z1896,Z1896⟩,⟨(R Z2673 u36 36),(R Z6186 u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3540,Z6862,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R (R Z6911 u70 70) u82 82),(R u65 Z22 65)⟩,⟨Z962,Z4546,(R Z7704 u94 94),Z962⟩,⟨Z1929,(R Z5639 u48 48),Z1929,Z1929⟩,⟨(R u118 (R u86 Z2792 86) 118),(R Z6219 u82 82),(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩⟩,⟨⟨(R Z268 u22 22),Z3800,Z7097,(R Z268 u22 22)⟩,⟨Z1291,Z4732,Z1291,Z1291⟩,⟨Z2147,Z5823,Z2147,Z2147⟩,⟨(R Z3014 u106 106),Z6438,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u15 Z529 15),Z4136,(R Z7228 u82 82),(R u15 Z529 15)⟩,⟨Z1427,Z5137,Z1427,Z1427⟩,⟨Z2343,Z5984,Z2343,Z2343⟩,⟨(R u127 Z3166 127),Z6570,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4358,Z7384,(R Z720 u94 94)⟩,⟨(R Z1735 u36 36),(R (R (R Z5294 u48 48) u84 84) u106 106),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2534 113),(R Z6092 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,(R Z6727 u70 70),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,(R Z6974 u70 70),(R u1 Z40 1)⟩,⟨(R Z992 u24 24),Z4620,Z7736,(R Z992 u24 24)⟩,⟨Z1989,(R Z5704 u48 48),Z1989,Z1989⟩,⟨(R u127 Z2837 127),Z6254,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3863,(R Z7124 u94 94),(R u79 Z343 79)⟩,⟨Z1307,(R Z4834 u48 48),Z1307,Z1307⟩,⟨Z2203,(R (R Z5843 u48 48) u106 106),Z2203,Z2203⟩,⟨(R u127 Z3061 127),Z6480,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4174 u48 48),(R Z7256 u82 82),(R u76 Z601 76)⟩,⟨(R Z1496 u94 94),Z5167,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2370 u48 48),Z6011,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u118 Z3220 118),Z6598,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u79 Z745 79),Z4410,(R Z7567 u94 94),(R u79 Z745 79)⟩,⟨(R u100 Z1800 100),(R Z5499 u48 48),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6130,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3412,(R Z6759 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3699,(R Z7010 u70 70),(R u1 Z104 1)⟩,⟨(R Z1181 u85 85),(R (R Z4658 u48 48) u106 106),Z7765,(R Z1181 u85 85)⟩,⟨(R (R u40 (R Z2051 u36 36) 40) u48 48),(R Z5737 u106 106),(R (R u40 (R Z2051 u36 36) 40) u48 48),(R (R u40 (R Z2051 u36 36) 40) u48 48)⟩,⟨(R u49 Z2921 49),Z6290,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3978,Z7159,(R u1 Z423 1)⟩,⟨Z1355,(R Z4894 u48 48),Z1355,Z1355⟩,⟨Z2242,(R Z5864 u48 48),Z2242,Z2242⟩,⟨Z3097,(R Z6512 u94 94),Z3097,Z3097⟩⟩,⟨⟨(R u76 Z617 76),(R Z4218 u84 84),(R Z7294 u85 85),(R u76 Z617 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5192,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2400 u106 106),(R (R Z6036 u70 70) u82 82),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3255 127),Z6655,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4460,(R Z7633 u94 94),(R u79 Z786 79)⟩,⟨(R u100 Z1868 100),Z5541,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2635 113),Z6158,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3498,Z6824,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3735,(R Z7048 u82 82),(R (R Z166 u12 12) u36 36)⟩,⟨Z1262,(R Z4696 u48 48),Z7839,Z1262⟩,⟨Z2128,(R Z5799 u106 106),Z2128,Z2128⟩,⟨Z2976,(R Z6340 u85 85),Z2976,Z2976⟩⟩,⟨⟨Z478,(R Z4022 u106 106),(R Z7185 u82 82),Z478⟩,⟨Z1394,Z5104,Z1394,Z1394⟩,⟨Z2295,Z5939,Z2295,Z2295⟩,⟨Z3120,Z6546,Z3120,Z3120⟩⟩,⟨⟨Z680,Z4318,Z7340,Z680⟩,⟨(R u88 Z1649 88),(R (R Z5254 u48 48) u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2509 49),(R Z6066 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),Z6687,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z879,Z4506,Z7674,Z879⟩,⟨Z1901,Z5579,Z1901,Z1901⟩,⟨(R u100 Z2690 100),(R Z6194 u82 82),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3557,Z6875,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3617,(R (R Z6916 u70 70) u82 82),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),Z4590,(R Z7709 u94 94),(R Z967 u84 84)⟩,⟨(R u40 Z1937 40),(R Z5659 u48 48),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u118 Z2796 118),(R Z6224 u82 82),(R u118 Z2796 118),(R u118 Z2796 118)⟩⟩,⟨⟨(R Z272 u22 22),Z3829,Z7104,(R Z272 u22 22)⟩,⟨Z1295,(R Z4764 u48 48),Z1295,Z1295⟩,⟨Z2151,(R Z5828 u48 48),Z2151,Z2151⟩,⟨Z3018,(R Z6450 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4144,(R Z7237 u82 82),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1436 76),Z5145,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2348,Z5990,Z2348,Z2348⟩,⟨Z3196,Z6579,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z726 15),Z4368,Z7392,(R u15 Z726 15)⟩,⟨(R u100 Z1751 100),(R (R Z5299 u48 48) u84 84),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2538 113),(R Z6102 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3351,Z6738,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,(R Z6981 u70 70),(R u1 Z44 1)⟩,⟨(R Z1044 u22 22),Z4632,Z7743,(R Z1044 u22 22)⟩,⟨Z2016,Z5719,Z2016,Z2016⟩,⟨(R u127 Z2849 127),Z6262,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z353,Z3873,Z7129,Z353⟩,⟨Z1318,(R Z4872 u48 48),Z1318,Z1318⟩,⟨Z2212,(R (R Z5849 u48 48) u106 106),Z2212,Z2212⟩,⟨Z3071,Z6491,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z605 76),Z4182,(R Z7268 u82 82),(R u76 Z605 76)⟩,⟨Z1504,(R Z5173 u106 106),Z1504,Z1504⟩,⟨Z2382,Z6016,Z2382,Z2382⟩,⟨(R u63 Z3235 63),Z6608,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4426,(R Z7583 u94 94),(R u79 Z749 79)⟩,⟨(R u100 Z1847 100),Z5520,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2596 49),Z6135,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3420,Z6766,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3710,(R Z7023 u70 70),(R u65 Z118 65)⟩,⟨(R u88 Z1218 88),(R Z4668 u106 106),Z7783,(R u88 Z1218 88)⟩,⟨Z2086,(R Z5747 u48 48),Z2086,Z2086⟩,⟨(R u113 Z2943 113),(R (R Z6307 u85 85) u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3990,Z7166,(R u65 Z437 65)⟩,⟨Z1364,(R Z5059 u84 84),Z1364,Z1364⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),(R Z5871 u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨Z3107,(R Z6518 u94 94),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z634 15),(R Z4230 u84 84),(R Z7303 u85 85),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5223 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6043 u70 70) u85 85),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),Z6663,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4470,(R Z7640 u94 94),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1873,Z5558,Z1873,Z1873⟩,⟨Z2654,Z6167,Z2654,Z2654⟩,⟨Z3515,(R Z6829 u94 94),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3741,Z7055,(R u76 Z178 76)⟩,⟨Z1268,Z4706,Z7847,Z1268⟩,⟨(R Z2134 u106 106),Z5806,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2984,(R Z6408 u94 94),Z2984,Z2984⟩⟩,⟨⟨Z484,(R Z4034 u48 48),(R (R Z7197 u82 82) u85 85),Z484⟩,⟨Z1399,Z5110,Z1399,Z1399⟩,⟨Z2318,(R Z5956 u70 70),Z2318,Z2318⟩,⟨Z3124,Z6550,Z3124,Z3124⟩⟩,⟨⟨Z689,Z4334,(R Z7347 u94 94),Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5264 u48 48) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2515 49),(R Z6072 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3295 127),Z6692,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z888,Z4520,Z7682,Z888⟩,⟨Z1912,Z5584,Z1912,Z1912⟩,⟨(R u49 Z2713 49),(R Z6199 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3572,(R (R Z6884 u70 70) u82 82),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35589 ok35589)
