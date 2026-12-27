import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s30208 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490135) (lf 134148203970596) (lf 90117)) (node (lf 1564815) (lf 7379400270195359711248) (lf 1564815) (lf 1564815)) (node (lf 1630403) (lf 9150422829054728552500) (lf 1630403) (lf 1630403)) (node (lf 7986896947) (lf 891817742196850748) (lf 7986896947) (lf 7986896947))) (node (node (lf 10268778629) (lf 878285499884830736) (lf 891813885987291192) (lf 10268778629)) (node (lf 129204361715851) (lf 981868287690637336) (lf 129204361715851) (lf 129204361715851)) (node (lf 50033618214931) (lf 981897975981359182) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905775554793) (lf 765686706262540296) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161207443) (lf 98959536521251) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864357) (lf 837755296490553372) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725987057755) (lf 105015977410572) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023615) (lf 101158828146700) (lf 2023615) (lf 2023615))) (node (node (lf 10268876937) (lf 900827140340645946) (lf 10268876937) (lf 10268876937)) (node (lf 1531963) (lf 900818886352863276) (lf 1531963) (lf 1531963)) (node (lf 7047274567) (lf 14966030372) (lf 7047274567) (lf 7047274567)) (node (lf 3227941) (lf 9002812830075578630164) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335435) (lf 3473761) (lf 9002812842170206535722) (lf 1335435)) (node (lf 15100813469) (lf 8264952072126085890064) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489772093634) (lf 9298167918430513791028) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727597867061) (lf 122609640030276) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 24740152582149) (lf 981891930814890000) (lf 891816086486958140) (lf 24740152582149)) (node (lf 1360147563759878158) (lf 8043591147639215128600) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 16376283284) (lf 1135043453861691504) (lf 16376283284) (lf 16376283284)) (node (lf 8389615731) (lf 765686708007419912) (lf 8389615731) (lf 8389615731))) (node (node (lf 99516339626131) (lf 123156241842220) (lf 99516339626131) (lf 99516339626131)) (node (lf 846777897163571348) (lf 7600869292068403839004) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1827023) (lf 127556167467020) (lf 1827023) (lf 1827023)) (node (lf 17249050849) (lf 828760191729549324) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550643867) (lf 1008916280780783688) (lf 12550643867) (lf 12550643867)) (node (lf 138001260109979) (lf 927843783054671916) (lf 138001260109979) (lf 138001260109979)) (node (lf 66527500755017) (lf 122606687174694) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506479) (lf 9002956945263654748180) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10000343173) (lf 3441009) (lf 1044928579018194986) (lf 10000343173)) (node (lf 10773348927598900822020) (lf 8265042144118633463824) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1908937) (lf 1116992771199991862) (lf 1908937) (lf 1908937)) (node (lf 136905641205941) (lf 122609640030282) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9731956871) (lf 927831143637172248) (lf 9003056051943247773766) (lf 9731956871)) (node (lf 32439284424723) (lf 8264979098121896673304) (lf 32439284424723) (lf 32439284424723)) (node (lf 1761481) (lf 1004396184519131144) (lf 1761481) (lf 1761481)) (node (lf 16846119099) (lf 8560117987306438590472) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838675991) (lf 95668451278894) (lf 5838675991) (lf 5838675991)) (node (lf 135802102669491) (lf 9297996768450533867548) (lf 135802102669491) (lf 135802102669491)) (node (lf 942187) (lf 1004406080929234964) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 1044938474622779404) (lf 3293449) (lf 3293449))) (node (node (lf 51129237020685) (lf 117658683834454) (lf 51129237020685) (lf 51129237020685)) (node (lf 4094074925) (lf 1135020364117164076) (lf 4094074925) (lf 4094074925)) (node (lf 7181262891) (lf 1044940128319766570) (lf 7181262891) (lf 7181262891)) (node (lf 3440961) (lf 828760191729549348) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355835527) (lf 3539321) (lf 945853783786160178) (lf 13355835527)) (node (lf 1908903) (lf 6715317487938654404632) (lf 1908903) (lf 1908903)) (node (lf 16040714439) (lf 8043744296414825070664) (lf 16040714439) (lf 16040714439)) (node (lf 16577880247) (lf 801715503818178568) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187983) (lf 878301993364799516) (lf 1187983) (lf 1187983)) (node (lf 8929061901273685835922) (lf 963853890657894424) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711950489) (lf 1098983321566609416) (lf 16711950489) (lf 16711950489)) (node (lf 1056879) (lf 7748524298456525225992) (lf 1056879) (lf 1056879))) (node (node (lf 31338296188949) (lf 1116991674574110772) (lf 31338296188949) (lf 31338296188949)) (node (lf 66524279136281) (lf 9150566931048665137180) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990851) (lf 122607492284452) (lf 1990851) (lf 1990851)) (node (lf 3375385) (lf 846758097832935444) (lf 3375385) (lf 3375385))) (node (node (lf 270351) (lf 5756068777307456864272) (lf 270351) (lf 270351)) (node (lf 1135011022429913244) (lf 9297969756748374245422) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7449731119) (lf 1044957721042681906) (lf 7449731119) (lf 7449731119)) (node (lf 3244363) (lf 103359059558436) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 286739) (lf 3440987) (lf 765703201084489766) (lf 286739)) (node (lf 2214830105) (lf 702640714223419408) (lf 2214830105) (lf 2214830105)) (node (lf 11953940559313576148996) (lf 8265042163909842763828) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577896691) (lf 1004418178241675324) (lf 16577896691) (lf 16577896691))) (node (node (lf 13490135177) (lf 878297594512916496) (lf 1098979471933341752) (lf 13490135177)) (node (lf 1053944578863022218) (lf 1134990677302935576) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12470512451469747699730) (lf 8265123247394833252438) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130745) (lf 74771354386440) (lf 16712130745) (lf 16712130745))) (node (node (lf 7748434236364146507923) (lf 100066497314860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325524299797) (lf 981870486713892892) (lf 64325524299797) (lf 64325524299797)) (node (lf 1567320846489067610) (lf 6375899148) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2105473) (lf 6174310412) (lf 2105473) (lf 2105473))) (node (node (lf 12416393353) (lf 963877535123947578) (lf 12416393353) (lf 12416393353)) (node (lf 67623924949035) (lf 1008905279020367916) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040927463) (lf 134148203995172) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 9002839851673342902292) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 828755794891046954) (lf 7158066364012550996100)) (node (lf 1008894837687255184) (lf 7379517363785671557136) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 8486466157489704943750) (lf 9150422830154240180278) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13724918087124272316468) (lf 127558314950724) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9887652990688889487364) (lf 107212048302096) (lf 8560235109484052758588) (lf 9887652990688889487364)) (node (lf 16040452267) (lf 9297969744653746339864) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856248672326) (lf 105014501302310) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8255332411) (lf 6789203534629336137736) (lf 8255332411) (lf 8255332411))) (node (node (lf 10537345173) (lf 136350381572140) (lf 10537345173) (lf 10537345173)) (node (lf 1098981675319574676) (lf 810733702350274588) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12987084341976450695200) (lf 134155384815628) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3195139) (lf 1098976173398310924) (lf 3195139) (lf 3195139))) (node (node (lf 12550627467) (lf 109964249923656) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 1135009369000722476) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13282196222757368004680) (lf 1044957720237375526) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3277107) (lf 846767993437601828) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1543577607) (lf 3539313) (lf 1044928579018244138) (lf 1543577607)) (node (lf 10847144912193109418018) (lf 8265069165716397735952) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 50033081278475) (lf 8265069188806141919290) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980549813) (lf 134148203995210) (lf 16980549813) (lf 16980549813))) (node (node (lf 13892706443) (lf 981874339165716504) (lf 13892706443) (lf 13892706443)) (node (lf 92487031319405306755432466) (lf 7896107267041817853976) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16711950551) (lf 1004403881100640264) (lf 16711950551) (lf 16711950551)) (node (lf 70926889558109) (lf 846751501702889480) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10268893331) (lf 1135014320159031342) (lf 10268893331) (lf 10268893331)) (node (lf 135801968320663) (lf 900805694897848348) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892581) (lf 1004411578487455764) (lf 1892581) (lf 1892581)) (node (lf 3260685) (lf 6174572556) (lf 3260685) (lf 3260685))) (node (node (lf 85837127663781805736280084) (lf 119857707090010) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107757) (lf 1008926169741606956) (lf 8389107757) (lf 8389107757)) (node (lf 1925291) (lf 860288695843356722) (lf 1925291) (lf 1925291)) (node (lf 3547567) (lf 97862709297188) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 8560181060790966075442) (lf 7305658333200028598407)) (node (lf 1908921) (lf 7895909108658213191704) (lf 1908921) (lf 1908921)) (node (lf 1695945) (lf 981894677446475848) (lf 1695945) (lf 1695945)) (node (lf 9150697582724241866934) (lf 891787497707765768) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1204243) (lf 927848736091652124) (lf 1204243) (lf 1204243)) (node (lf 31339638579221) (lf 981868289167409176) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133398278219) (lf 122605478772748) (lf 51133398278219) (lf 51133398278219)) (node (lf 14093889000144529899614) (lf 1098953083654324232) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 10330428900450345598996) (lf 878304194132918326) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8120639513) (lf 1116978477548830748) (lf 8120639513) (lf 8120639513)) (node (lf 7852597349) (lf 122608163455012) (lf 7852597349) (lf 7852597349)) (node (lf 3522841) (lf 1098959680723779604) (lf 3522841) (lf 3522841))) (node (node (lf 1319067) (lf 6862873421732043227152) (lf 1319067) (lf 1319067)) (node (lf 1564847) (lf 9298059828740921819182) (lf 1564847) (lf 1564847)) (node (lf 16040911023) (lf 1004406083345154104) (lf 16040911023) (lf 16040911023)) (node (lf 3359055) (lf 1098981670956531748) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204357) (lf 3244381) (lf 7305757421183091310630) (lf 1204357)) (node (lf 2214797329) (lf 900799095143497744) (lf 2214797329) (lf 2214797329)) (node (lf 56630687948871) (lf 8265069185507607035956) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577880275) (lf 1099000917242314812) (lf 16577880275) (lf 16577880275))) (node (node (lf 2885787659) (lf 837759150552727568) (lf 1044936275599786040) (lf 2885787659)) (node (lf 33538124898317) (lf 7600842268271616311320) (lf 33538124898317) (lf 33538124898317)) (node (lf 16309248211) (lf 1117010363386036310) (lf 16309248211) (lf 16309248211)) (node (lf 16712114409) (lf 1044909887320260616) (lf 16712114409) (lf 16712114409))) (node (node (lf 83417800140907063963435012) (lf 102259078152236) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702591025331) (lf 1134992876326191132) (lf 134702591025331) (lf 134702591025331)) (node (lf 1826911) (lf 6375948300) (lf 1826911) (lf 1826911)) (node (lf 1056893) (lf 846767993437601804) (lf 1056893) (lf 1056893))) (node (node (lf 3959660571) (lf 102265521045562) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648939) (lf 837769590141796396) (lf 103916399648939) (lf 103916399648939)) (node (lf 16040911047) (lf 860288695038050342) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 9002857866071852417044) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3342691) (lf 9002839863767970807850) (lf 2483101701)) (node (lf 352291) (lf 7896044212248988041232) (lf 352291) (lf 352291)) (node (lf 57729259986953) (lf 900819988549009462) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712114419) (lf 122608834658374) (lf 16712114419) (lf 16712114419))) (node (node (lf 3154255887) (lf 878287699444989976) (lf 108856617779268) (lf 3154255887)) (node (lf 131403384971431) (lf 7896026202248525037592) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430134471) (lf 122604673400840) (lf 14430134471) (lf 14430134471)) (node (lf 16980599027) (lf 8560090965708674318344) (lf 16980599027) (lf 16980599027))) (node (node (lf 99516339626117) (lf 878301994572759086) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772796951) (lf 7379517370382741323804) (lf 31339772796951) (lf 31339772796951)) (node (lf 1843361) (lf 860278798225293332) (lf 1843361) (lf 1843361)) (node (lf 3293443) (lf 101160036270092) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 1008919577168183374) (lf 1286173) (lf 1286173)) (node (lf 4094124085) (lf 1008916274136809516) (lf 4094124085) (lf 4094124085)) (node (lf 16712016101) (lf 860288695306485802) (lf 16712016101) (lf 16712016101)) (node (lf 3522871) (lf 828755793682972708) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2617434119) (lf 3309941) (lf 6936804531906789441586) (lf 2617434119)) (node (lf 11745419399) (lf 981863891120898064) (lf 11745419399) (lf 11745419399)) (node (lf 12175328513094792527882) (lf 9298167921729048674362) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121147479) (lf 1099000918718709842) (lf 8121147479) (lf 8121147479))) (node (node (lf 7600842263877932630150) (lf 89620399128600) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 102816485367955) (lf 9150485864056349065240) (lf 102816485367955) (lf 102816485367955)) (node (lf 1843401) (lf 122604673859592) (lf 1843401) (lf 1843401)) (node (lf 16980599029) (lf 9002857859474782650376) (lf 16980599029) (lf 16980599029))) (node (node (lf 12282159239) (lf 900818892459933748) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 8043708243428550230044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876131) (lf 122605479362580) (lf 1876131) (lf 1876131)) (node (lf 3440913) (lf 1098987168514752524) (lf 3440913) (lf 3440913))) (node (node (lf 846764701413228692) (lf 123156241973344) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 103916399665309) (lf 1117015860944044076) (lf 103916399665309) (lf 103916399665309)) (node (lf 2072805) (lf 105015306387506) (lf 2072805) (lf 2072805)) (node (lf 3293509) (lf 101159633616932) (lf 3293509) (lf 3293509)))) (node (node (node (lf 40133852209157) (lf 3441023) (lf 9003056040948131495986) (lf 40133852209157)) (node (lf 32438747504683) (lf 9150287705672744402968) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893181585) (lf 9150593976835685220424) (lf 13893181585) (lf 13893181585)) (node (lf 66528440295481) (lf 1044909887320064008) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5570224147) (lf 1008895937198424092) (lf 5570224147) (lf 5570224147)) (node (lf 64325524299827) (lf 9150593950447406153752) (lf 64325524299827) (lf 64325524299827)) (node (lf 67626072694811) (lf 122606686879756) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105567) (lf 9003056017858387312648) (lf 2105567) (lf 2105567))) (node (node (lf 84122774184073) (lf 927848737836482614) (lf 84122774184073) (lf 84122774184073)) (node (lf 136901614297269) (lf 819750793317302316) (lf 136901614297269) (lf 136901614297269)) (node (lf 7852564517) (lf 122608834625572) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 6936741465019331723284) (lf 3522845) (lf 3522845))) (node (node (lf 1826977) (lf 8043465042451602014224) (lf 1826977) (lf 1826977)) (node (lf 1441222253529727008) (lf 6863008549512073887796) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1657395039200723048) (lf 1004418177973239864) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3539279) (lf 6174572580) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1098969576328691750) (lf 1204359)) (node (lf 6509830161) (lf 7379481334988652527632) (lf 6509830161) (lf 6509830161)) (node (lf 127008023060679) (lf 9150548929844295155764) (lf 127008023060679) (lf 127008023060679)) (node (lf 16309182643) (lf 6375948356) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033517067) (lf 927831143100301328) (lf 945859281344299068) (lf 5033517067)) (node (lf 25841409253391) (lf 6862999526919656341528) (lf 25841409253391) (lf 25841409253391)) (node (lf 2007251) (lf 9298276025712291807322) (lf 2007251) (lf 2007251)) (node (lf 17249018041) (lf 747672309900558344) (lf 17249018041) (lf 17249018041))) (node (node (lf 10182836931262867980292) (lf 117658683621420) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103916265447573) (lf 7600842270470639566876) (lf 103916265447573) (lf 103916265447573)) (node (lf 778319) (lf 122609640030220) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 891806189405683724) (lf 8657969249) (lf 8657969249))) (node (node (lf 6107127819) (lf 963880284506996808) (lf 6107127819) (lf 6107127819)) (node (lf 138001394393259) (lf 100063074762796) (lf 138001394393259) (lf 138001394393259)) (node (lf 15503777959) (lf 105014501081126) (lf 15503777959) (lf 15503777959)) (node (lf 3326251) (lf 1098959680724041748) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630618117) (lf 3309929) (lf 8560136020396645777450) (lf 4630618117)) (node (lf 1466531) (lf 9297996761853464100880) (lf 1466531) (lf 1466531)) (node (lf 15638012103) (lf 963870383332311094) (lf 15638012103) (lf 15638012103)) (node (lf 139104933028069) (lf 1044957722384859206) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3154239495) (lf 878301993096364056) (lf 1099005860212703300) (lf 3154239495)) (node (lf 1466419) (lf 9150404799263056248856) (lf 1466419) (lf 1466419)) (node (lf 14430036119) (lf 122604673597448) (lf 14430036119) (lf 14430036119)) (node (lf 16846315739) (lf 7305739390291907379208) (lf 16846315739) (lf 16846315739))) (node (node (lf 6641530511650192507012) (lf 927848737299611694) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11437512781245968695318) (lf 7600896313666168111132) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 876647) (lf 860285395295158292) (lf 876647) (lf 876647)) (node (lf 3178761) (lf 103358656905228) (lf 3178761) (lf 3178761))) (node (node (lf 18143888187405) (lf 1117005970372755534) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064504365) (lf 981897974504865836) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925227) (lf 122606955561002) (lf 1925227) (lf 1925227)) (node (lf 3522875) (lf 93463454760996) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10134560903) (lf 3424633) (lf 8560136024794692288562) (lf 10134560903)) (node (lf 127005338427527) (lf 9298167898639304491024) (lf 127005338427527) (lf 127005338427527)) (node (lf 61028197556295) (lf 8265069196502723313736) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130791) (lf 1099005867393450088) (lf 16712130791) (lf 16712130791))) (node (node (lf 1224996691971784716) (lf 89620667007004) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 6863008549520194945170) (lf 8265069170114444247064) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1646745) (lf 1004418174752014344) (lf 1646745) (lf 1646745)) (node (lf 17249050813) (lf 74772965261320) (lf 17249050813) (lf 17249050813))) (node (node (lf 1253401) (lf 981891933230809140) (lf 1253401) (lf 1253401)) (node (lf 31339772813337) (lf 8265105201110486532124) (lf 31339772813337) (lf 31339772813337)) (node (lf 1892515) (lf 105014500835364) (lf 1892515) (lf 1892515)) (node (lf 3178773) (lf 134148203970572) (lf 3178773) (lf 3178773))) (node (node (lf 103364630364308) (lf 136350381572208) (lf 103364630364308) (lf 103364630364308)) (node (lf 103916332548252) (lf 1135043453861691436) (lf 103916332548252) (lf 103916332548252)) (node (lf 7584211047) (lf 105015306436658) (lf 7584211047) (lf 7584211047)) (node (lf 3293511) (lf 101161244229668) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740205143286557491204) (lf 89620667195420) (lf 7748479288848530505784) (lf 9740205143286557491204)) (node (lf 90068884478223274941366282) (lf 819738698689380376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1843345) (lf 9298276015816687157320) (lf 1843345) (lf 1843345)) (node (lf 13872528070710259515448) (lf 666607516205088776) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10134659219) (lf 1116999920441557020) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286629) (lf 9298275989428408090648) (lf 33538930286629) (lf 33538930286629)) (node (lf 137453853434066) (lf 97862910623756) (lf 137453853434066) (lf 137453853434066)) (node (lf 2056415) (lf 81368424022028) (lf 2056415) (lf 2056415))) (node (node (lf 12416393367) (lf 100066497790006) (lf 12416393367) (lf 12416393367)) (node (lf 16711622837) (lf 1008901980485435436) (lf 16711622837) (lf 16711622837)) (node (lf 2007269) (lf 115461539381284) (lf 2007269) (lf 2007269)) (node (lf 3490079) (lf 6936777493816350752788) (lf 3490079) (lf 3490079))) (node (node (lf 1826971) (lf 9297843639466133225488) (lf 1826971) (lf 1826971)) (node (lf 565315) (lf 819754095744565300) (lf 565315) (lf 565315)) (node (lf 202318730371176) (lf 1098983324787834936) (lf 202318730371176) (lf 202318730371176)) (node (lf 3277139) (lf 1044943972181000228) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 155653) (lf 3539287) (lf 1099005860212703268) (lf 155653)) (node (lf 1826959) (lf 7895909104260166680592) (lf 1826959) (lf 1826959)) (node (lf 1728707) (lf 9297996781644673400884) (lf 1728707) (lf 1728707)) (node (lf 8255332435) (lf 1004411581171810364) (lf 8255332435) (lf 8255332435))) (node (node (lf 13490004101) (lf 878287698908119056) (lf 101160036368440) (lf 13490004101)) (node (lf 837765199679471754) (lf 1008889885857513496) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 63227757748243) (lf 9150566958536455831630) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130805) (lf 801715503818375176) (lf 16712130805) (lf 16712130805))) (node (node (lf 12013756563) (lf 98966985670700) (lf 12013756563) (lf 12013756563)) (node (lf 64325255864341) (lf 900805692213264412) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332555816989) (lf 103360468844556) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958111) (lf 103358119837708) (lf 1958111) (lf 1958111))) (node (node (lf 12416393365) (lf 927843788759089210) (lf 12416393365) (lf 12416393365)) (node (lf 33539064487979) (lf 927840484519739436) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047274535) (lf 127556167467044) (lf 7047274535) (lf 7047274535)) (node (lf 3260709) (lf 6936804515414115024916) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597579) (lf 3490145) (lf 6936804527508742930474) (lf 1597579)) (node (lf 10805780625) (lf 9150395787665754980368) (lf 10805780625) (lf 10805780625)) (node (lf 7896134315035445444742) (lf 1116991671688364084) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13724936103172250681444) (lf 6376095812) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 24740957921293) (lf 1008895936393117712) (lf 8560181066288524214332) (lf 24740957921293)) (node (lf 1360147563759845390) (lf 8264952076524132401176) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 1761367) (lf 105012488036360) (lf 1761367) (lf 1761367)) (node (lf 8389615723) (lf 7305676339897124077576) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537312403) (lf 123158389325868) (lf 10537312403) (lf 10537312403)) (node (lf 1098981675520925874) (lf 7896017197248293535772) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1843297) (lf 127558314950668) (lf 1843297) (lf 1843297)) (node (lf 141304157634784) (lf 846774590507466764) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 14698127515) (lf 109958679560227) (lf 14698127515) (lf 14698127515)) (node (lf 138001260044443) (lf 1008908577555300396) (lf 138001260044443) (lf 138001260044443)) (node (lf 66528037642313) (lf 1004418176765280294) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162419) (lf 1098959680724238356) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9933226117) (lf 3457393) (lf 1098971775351947306) (lf 9933226117)) (node (lf 88255274414894044026257412) (lf 900799097828081680) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1646729) (lf 8043681238323460374586) (lf 1646729) (lf 1646729)) (node (lf 16712114357) (lf 6376095818) (lf 16712114357) (lf 16712114357))) (node (node (lf 11745239183) (lf 927848735823216664) (lf 11745239183) (lf 11745239183)) (node (lf 92484965266054652776169490) (lf 9150422813661565763608) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 2040023) (lf 860285394489851912) (lf 2040023) (lf 2040023)) (node (lf 9298289549712696230074) (lf 9002839845076273135624) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691175955) (lf 107214061568046) (lf 3691175955) (lf 3691175955)) (node (lf 135802102669479) (lf 7600959364060951412764) (lf 135802102669479) (lf 135802102669479)) (node (lf 876579) (lf 105013293121556) (lf 876579) (lf 876579)) (node (lf 3326217) (lf 1098981670956531724) (lf 3326217) (lf 3326217))) (node (node (lf 51131384569877) (lf 117660831318102) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094074909) (lf 1008923970718318636) (lf 4094074909) (lf 4094074909)) (node (lf 13355992209000575352874) (lf 1044957720505810986) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3473729) (lf 846774590507466788) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 97862709444658) (lf 11208417415)) (node (lf 12416508041) (lf 6862891440528599253016) (lf 12416508041) (lf 12416508041)) (node (lf 13893165199) (lf 8265105225299742343240) (lf 13893165199) (lf 13893165199)) (node (lf 16577781975) (lf 828737101985054728) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715081) (lf 837759151358033948) (lf 10805715081) (lf 10805715081)) (node (lf 1482805) (lf 9150548914451132366872) (lf 1482805) (lf 1482805)) (node (lf 16711753881) (lf 1099000913752653832) (lf 16711753881) (lf 16711753881)) (node (lf 1007735) (lf 891787499184635912) (lf 1007735) (lf 1007735))) (node (node (lf 31337759285257) (lf 1116999922052169780) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639449) (lf 1008892085954936860) (lf 3825639449) (lf 3825639449)) (node (lf 1990819) (lf 105015708942372) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 81368424153108) (lf 3424537) (lf 3424537))) (node (node (lf 221199) (lf 684626311150501904) (lf 221199) (lf 221199)) (node (lf 138551150149788) (lf 9150404811357684154414) (lf 138551150149788) (lf 138551150149788)) (node (lf 16040943823) (lf 1098983324385181746) (lf 16040943823) (lf 16040943823)) (node (lf 3260747) (lf 945859281344233508) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 6936777503711955402790) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 9150287701274697891856) (lf 2214830097) (lf 2214830097)) (node (lf 11953940559313576148996) (lf 900818889037381684) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846332147) (lf 122608163717180) (lf 16846332147) (lf 16846332147))) (node (node (lf 7379382255801213173892) (lf 878300893047848976) (lf 891813887463702584) (lf 7379382255801213173892)) (node (lf 8633913991695749628042) (lf 6641611576436974796824) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470512453668770955282) (lf 981902374027870294) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 141303956283625) (lf 891787497707962376) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1220629) (lf 100060054863916) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 1008892084880769052) (lf 64324987297813) (lf 64324987297813)) (node (lf 1567305453124927516) (lf 14965833740) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8658067577) (lf 127550328438796) (lf 8658067577) (lf 8658067577))) (node (node (lf 6789122479188201341064) (lf 981886984287633466) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11585104750433446281242) (lf 98963563118636) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 16577798375) (lf 134155384815652) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 846758098370002964) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3195235) (lf 7748461266753439596586) (lf 1089541)) (node (lf 1335331) (lf 8264961079325340647440) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 7600959378354602573878) (lf 1646665) (lf 1646665)) (node (lf 13724936101522781798452) (lf 134153237332036) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9887652997285959254020) (lf 1116982327450206224) (lf 1044938474623041596) (lf 9887652997285959254020)) (node (lf 11745419407) (lf 6863008534118911098904) (lf 11745419407) (lf 11745419407)) (node (lf 12617996332616565440534) (lf 12818571332) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8255266907) (lf 6936777487219280986120) (lf 8255266907) (lf 8255266907))) (node (node (lf 99516071190661) (lf 136352529055788) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098981675520925844) (lf 9150395794262824747036) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 12987084341976450695200) (lf 105013292859412) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3219847) (lf 846777889042399244) (lf 3219847) (lf 3219847))) (node (node (lf 14698111115) (lf 1117002671837872200) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 927851479636181036) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136904835915977) (lf 1098983323579875366) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359031) (lf 91264028819492) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617319431) (lf 3178869) (lf 1098971775351996458) (lf 2617319431)) (node (lf 10847144907794593103878) (lf 9298086833846011674640) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979607051) (lf 9298086856935755857978) (lf 58829979607051) (lf 58829979607051)) (node (lf 16443547829) (lf 134155384815690) (lf 16443547829) (lf 16443547829))) (node (node (lf 11745222791) (lf 981891931351760920) (lf 11745222791) (lf 11745222791)) (node (lf 102816619602099) (lf 8043681219631762702360) (lf 102816619602099) (lf 102816619602099)) (node (lf 15101255833) (lf 860290892048072712) (lf 15101255833) (lf 15101255833)) (node (lf 68727329235005) (lf 7748479262460251439112) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10268893319) (lf 878301994975412276) (lf 10268893319) (lf 10268893319)) (node (lf 7010591510958326464662) (lf 9150485866255372320796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925349) (lf 81370236403732) (lf 1925349) (lf 1925349)) (node (lf 3293453) (lf 127550328700940) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736280076) (lf 119859854573658) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107741) (lf 119854284357676) (lf 8389107741) (lf 8389107741)) (node (lf 16040943787) (lf 1004403883919212594) (lf 16040943787) (lf 16040943787)) (node (lf 3178821) (lf 1044932977064558628) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 3539325) (lf 9002902918560800620594) (lf 1122313)) (node (lf 1908873) (lf 8043483061248158040088) (lf 1908873) (lf 1908873)) (node (lf 1843407) (lf 9150566955237920948296) (lf 1843407) (lf 1843407)) (node (lf 2039929) (lf 74771756843016) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 963877533110681628) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864371) (lf 9150566928849641881624) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133398278171) (lf 12818087948) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105595) (lf 8560235080896750436360) (lf 2105595) (lf 2105595))) (node (node (lf 10330428896601853558792) (lf 900819991971561526) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11511308765289750364184) (lf 1134992876326748188) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 7047258181) (lf 12818350116) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 6936723450620822208532) (lf 3391773) (lf 3391773))) (node (node (lf 1319063) (lf 7379382255796850196496) (lf 1319063) (lf 1319063)) (node (lf 8657510433) (lf 8265069182209072152622) (lf 8657510433) (lf 8657510433)) (node (lf 16040714415) (lf 105015709040696) (lf 16040714415) (lf 16040714415)) (node (lf 3440975) (lf 108856349327396) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1335429) (lf 3277149) (lf 846767995585265702) (lf 1335429)) (node (lf 270361) (lf 1008885487811002384) (lf 270361) (lf 270361)) (node (lf 47834057990151) (lf 9150512901047276126260) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577880243) (lf 108864469516356) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033271307) (lf 878304191582781456) (lf 1098979471933538360) (lf 5033271307)) (node (lf 33538124849165) (lf 8264925054926368129048) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698569875) (lf 1008926170815397978) (lf 14698569875) (lf 14698569875)) (node (lf 136905641238713) (lf 1098953083654012936) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10182728842672787832836) (lf 109962102112300) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103915996995733) (lf 6641611578635998052380) (lf 103915996995733) (lf 103915996995733)) (node (lf 794719) (lf 14965882892) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 91264028819468) (lf 8658034801) (lf 8658034801))) (node (node (lf 6107144219) (lf 107214866874426) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648923) (lf 900819985864507436) (lf 103916399648923) (lf 103916399648923)) (node (lf 16040911015) (lf 1004403883113906214) (lf 16040911015) (lf 16040911015)) (node (lf 3195179) (lf 891794094777991188) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630585349) (lf 3178857) (lf 846770192997908522) (lf 4630585349)) (node (lf 417827) (lf 8043618164838932889616) (lf 417827) (lf 417827)) (node (lf 57729259970569) (lf 9150485880549023481910) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905641320629) (lf 1004418178912763974) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5301739535) (lf 89620398571544) (lf 108857825738820) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 8043600154838469885976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16577650899) (lf 860268901815189512) (lf 16577650899) (lf 16577650899)) (node (lf 16980599019) (lf 9002812823478508863496) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537312389) (lf 837765199141748782) (lf 10537312389) (lf 10537312389)) (node (lf 31339772698647) (lf 819740901605031964) (lf 31339772698647) (lf 31339772698647)) (node (lf 843877) (lf 1004393986301149204) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 945857082320945164) (lf 3318163) (lf 3318163))) (node (node (lf 51129237069845) (lf 1008919579315667022) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094124077) (lf 109958679560236) (lf 4094124077) (lf 4094124077)) (node (lf 15638241481) (lf 1004403883382341674) (lf 15638241481) (lf 15638241481)) (node (lf 3277113) (lf 846770192460890148) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4764917767) (lf 3342709) (lf 9002839868166017318962) (lf 4764917767)) (node (lf 15503581351) (lf 9298140877041540218896) (lf 15503581351) (lf 15503581351)) (node (lf 12175328519691862294538) (lf 1135009369001164858) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121147447) (lf 127558314950748) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 107212585173016) (lf 1187857) (lf 1187857)) (node (lf 133603213615283) (lf 9298059816646293913624) (lf 133603213615283) (lf 133603213615283)) (node (lf 2040033) (lf 891817738707189768) (lf 2040033) (lf 2040033)) (node (lf 16980598973) (lf 891787497708224520) (lf 16980598973) (lf 16980598973))) (node (node (lf 14429642887) (lf 900827139937992756) (lf 14429642887) (lf 14429642887)) (node (lf 9076653868811560468630) (lf 8265069172313467502620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925351) (lf 1044957719029415956) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 134148203823116) (lf 3457297) (lf 3457297))) (node (node (lf 87971467575444) (lf 123158389456992) (lf 87971467575444) (lf 87971467575444)) (node (lf 139100906021045) (lf 1135030259721961516) (lf 139100906021045) (lf 139100906021045)) (node (lf 16913350884) (lf 122607492431922) (lf 16913350884) (lf 16913350884)) (node (lf 3342661) (lf 891813885987192868) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40133852274697) (lf 3473791) (lf 846777889579302968) (lf 40133852274697)) (node (lf 25841543503883) (lf 9297861658262689251352) (lf 25841543503883) (lf 25841543503883)) (node (lf 15101190289) (lf 9298167929425630068808) (lf 15101190289) (lf 15101190289)) (node (lf 70926621122665) (lf 666607514057605128) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3422773267) (lf 1008913529384468508) (lf 3422773267) (lf 3422773267)) (node (lf 29140480991253) (lf 9298167903037351002136) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608357357961242) (lf 105014769303564) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105535) (lf 81366276538380) (lf 2105535) (lf 2105535))) (node (node (lf 101715094462613) (lf 963877534855512118) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639129) (lf 837765192095219756) (lf 12416639129) (lf 12416639129)) (node (lf 6778560549) (lf 12818399268) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 765693305077186580) (lf 3359007) (lf 3359007))) (node (node (lf 1269911) (lf 8264825971336519286800) (lf 1269911) (lf 1269911)) (node (lf 175930450870304) (lf 7379517383576880857140) (lf 175930450870304) (lf 175930450870304)) (node (lf 202317723713640) (lf 122607895281720) (lf 202317723713640) (lf 202317723713640)) (node (lf 3162451) (lf 127550328700964) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 6789203553321033809962) (lf 1335431)) (node (lf 794657) (lf 6715425569931664982032) (lf 794657) (lf 794657)) (node (lf 127008023109831) (lf 8265123228703135580212) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224480056519836713138) (lf 14965882948) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476787339) (lf 927848735286345744) (lf 103360267583548) (lf 11476787339)) (node (lf 61026049810471) (lf 7379508360984463310872) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728661) (lf 1117015860944175200) (lf 1728661) (lf 1728661)) (node (lf 16712016057) (lf 7748380183268449107976) (lf 16712016057) (lf 16712016057))) (node (node (lf 10182836931263069331460) (lf 117660831105068) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 134702859493557) (lf 6715425576528734748700) (lf 134702859493557) (lf 134702859493557)) (node (lf 1843423) (lf 12818546700) (lf 1843423) (lf 1843423)) (node (lf 1056881) (lf 93463454760972) (lf 1056881) (lf 1056881))) (node (node (lf 6107389979) (lf 981894683016511560) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393243) (lf 1116992771199516716) (lf 138001394393243) (lf 138001394393243)) (node (lf 9076870068535266164902) (lf 122606687125542) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457325) (lf 8560181044298291658772) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483200005) (lf 3506539) (lf 9002857878166480322602) (lf 2483200005)) (node (lf 10773132750418740527108) (lf 7600959357463881646096) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13490512009) (lf 9150548930943806783542) (lf 13490512009) (lf 13490512009)) (node (lf 16980582645) (lf 1098987173548294214) (lf 16980582645) (lf 16980582645))) (node (node (lf 5301723143) (lf 878304192119652376) (lf 1044943972181033030) (lf 5301723143)) (node (lf 32439284441139) (lf 9297978751853001097240) (lf 32439284441139) (lf 32439284441139)) (node (lf 16577650839) (lf 860278797419986952) (lf 16577650839) (lf 16577650839)) (node (lf 16846315707) (lf 828737103193374728) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237015) (lf 981891932828155950) (lf 1237015) (lf 1237015)) (node (lf 11437512781245968597014) (lf 8264979100320919928860) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 942183) (lf 1004400583371014164) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 103359059558412) (lf 3211529) (lf 3211529))) (node (node (lf 51129505521685) (lf 1135020368882270286) (lf 51129505521685) (lf 51129505521685)) (node (lf 33539064438813) (lf 1008919572671741996) (lf 33539064438813) (lf 33539064438813)) (node (lf 7449960523) (lf 891817740988891178) (lf 7449960523) (lf 7449960523)) (node (lf 3350935) (lf 93464662720548) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3449251) (lf 9002857882564526833714) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 9298275985030361579536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 43435743043599) (lf 927851481917931592) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712130775) (lf 666607512983797768) (lf 16712130775) (lf 16712130775))) (node (node (lf 1224996691971784712) (lf 878297595318222876) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 8929061901273753084066) (lf 9150512885654113337368) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2039961) (lf 122604674056200) (lf 2039961) (lf 2039961)) (node (lf 16980549821) (lf 1044909887320522760) (lf 16980549821) (lf 16980549821))) (node (node (lf 13745439023113) (lf 1008905283517022260) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524279136309) (lf 963856089681149980) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990891) (lf 122606686879780) (lf 1990891) (lf 1990891)) (node (lf 3277077) (lf 1099005860212703244) (lf 3277077) (lf 3277077))) (node (node (lf 103364831715476) (lf 136352529055856) (lf 103364831715476) (lf 103364831715476)) (node (lf 138551150198964) (lf 6715425586424339398702) (lf 138551150198964) (lf 138551150198964)) (node (lf 7584211023) (lf 1004418177570586674) (lf 7584211023) (lf 7584211023)) (node (lf 3342663) (lf 1044936275599491108) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740205143287027277828) (lf 107214463729699) (lf 846777891189915704) (lf 9740205143287027277828)) (node (lf 90068884532266470469812234) (lf 837753097467297816) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15101141137) (lf 8265105228598277226574) (lf 15101141137) (lf 15101141137)) (node (lf 13872496543863466164280) (lf 7305577260705321746440) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10403094675) (lf 1135014318951071772) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286613) (lf 783712100156801052) (lf 33538930286613) (lf 33538930286613)) (node (lf 122060489244826) (lf 122607492284428) (lf 122060489244826) (lf 122060489244826)) (node (lf 2056383) (lf 1098959680723648524) (lf 2056383) (lf 2056383))) (node (node (lf 88520954912905) (lf 107214598438966) (lf 88520954912905) (lf 88520954912905)) (node (lf 136901614280857) (lf 1116988373152940076) (lf 136901614280857) (lf 136901614280857)) (node (lf 1892455) (lf 122609640030244) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 801722102096216084) (lf 3522847) (lf 3522847))) (node (node (lf 1237135) (lf 702640709660016656) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 9150404814656219037748) (lf 581699) (lf 581699)) (node (lf 1990771) (lf 1099000916973879352) (lf 1990771) (lf 1990771)) (node (lf 3359063) (lf 1098987168514752548) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 155655) (lf 3359067) (lf 6936741474914936373286) (lf 155655)) (node (lf 8191210140627507527822) (lf 8043483056850111528976) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1459221259681833026) (lf 7600959377255090946100) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 8255332403) (lf 122608163569724) (lf 8255332403) (lf 8255332403))) (node (node (lf 10268844169) (lf 89619861700624) (lf 101161244327992) (lf 10268844169)) (node (lf 1053944579064422562) (lf 83570400264216) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12470512453668972421186) (lf 1008919573745631310) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 136905775554745) (lf 828737101985251336) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161240211) (lf 98960543219756) (lf 14161240211) (lf 14161240211)) (node (lf 33538661720085) (lf 927827290380140572) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725718605853) (lf 122608163454988) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958079) (lf 4563697676) (lf 1958079) (lf 1958079))) (node (node (lf 10805780617) (lf 927848738104918074) (lf 10805780617) (lf 10805780617)) (node (lf 67624059232299) (lf 963869282075574316) (lf 67624059232299) (lf 67624059232299)) (node (lf 7986798631) (lf 127558314950692) (lf 7986798631) (lf 7986798631)) (node (lf 3309861) (lf 828743699860488212) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3514795) (lf 828755794488393770) (lf 1335443)) (node (lf 15100813465) (lf 9297969740255699828752) (lf 15100813465) (lf 15100813465)) (node (lf 8486430125394151096454) (lf 1135006070466281524) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 112434676557187077582389300) (lf 14966030404) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 80999653353768227677749252) (lf 1008913528579162128) (lf 9002902924058358759484) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 810731503327019032) (lf 11745452199) (lf 11745452199)) (node (lf 65426781003847) (lf 12818571276) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615707) (lf 765686708410073096) (lf 8389615707) (lf 8389615707))) (node (node (lf 12147925139) (lf 10939662380) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759956) (lf 8043591149838238384156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 70925010313249) (lf 134153237331980) (lf 70925010313249) (lf 70925010313249)) (node (lf 3162371) (lf 97861098684428) (lf 3162371) (lf 3162371))) (node (node (lf 12550627475) (lf 109962102440008) (lf 12550627475) (lf 12550627475)) (node (lf 7010609527555859234970) (lf 102262098051116) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 13282196226605860044900) (lf 122606687322150) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195187) (lf 9003056024455457079316) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1105927) (lf 3482023) (lf 891806189674348586) (lf 1105927)) (node (lf 1368103) (lf 9150485859658302554128) (lf 1368103) (lf 1368103)) (node (lf 15638012041) (lf 9150485882748046737466) (lf 15638012041) (lf 15638012041)) (node (lf 16980549861) (lf 14966030410) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892722831) (lf 963859940656201752) (lf 13892722831) (lf 13892722831)) (node (lf 92487031319406406334308386) (lf 9297996766251510611992) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1761433) (lf 1004400582565707784) (lf 1761433) (lf 1761433)) (node (lf 2072701) (lf 846751501300236296) (lf 2072701) (lf 2072701))) (node (node (lf 5838659603) (lf 1116999921649516590) (lf 5838659603) (lf 5838659603)) (node (lf 100617327796375) (lf 8043681221830785957916) (lf 100617327796375) (lf 100617327796375)) (node (lf 942115) (lf 81370236354580) (lf 942115) (lf 942115)) (node (lf 3178765) (lf 108856349327372) (lf 3178765) (lf 3178765))) (node (node (lf 51131384569869) (lf 1117010368419266646) (lf 51131384569869) (lf 51131384569869)) (node (lf 8389107765) (lf 117655261069356) (lf 8389107765) (lf 8389107765)) (node (lf 1958123) (lf 1098983323848310826) (lf 1958123) (lf 1958123)) (node (lf 3506497) (lf 97861098684452) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 1044932977064706098) (lf 13355901063)) (node (lf 15637733513) (lf 7379400274593406222360) (lf 15637733513) (lf 15637733513)) (node (lf 16040714383) (lf 963880278936961096) (lf 16040714383) (lf 16040714383)) (node (lf 16577781943) (lf 846751500762972168) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187977) (lf 878304192388087836) (lf 1187977) (lf 1187977)) (node (lf 33538930286643) (lf 9298122867041077215256) (lf 33538930286643) (lf 33538930286643)) (node (lf 1117015867253129368) (lf 105013292728332) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 1007727) (lf 9002902895471056437256) (lf 1007727) (lf 1007727))) (node (node (lf 31338296188937) (lf 1135014320561684532) (lf 31338296188937) (lf 31338296188937)) (node (lf 8120639541) (lf 9150593952646429409308) (lf 8120639541) (lf 8120639541)) (node (lf 8929278100447367282850) (lf 122607894986788) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473689) (lf 891794094777729044) (lf 3473689) (lf 3473689))) (node (node (lf 188431) (lf 6641512492847125954576) (lf 188431) (lf 188431)) (node (lf 1564859) (lf 8265042160611307880494) (lf 1564859) (lf 1564859)) (node (lf 16040943791) (lf 1099000916571226162) (lf 16040943791) (lf 16040943791)) (node (lf 3293515) (lf 103360267517988) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1106053) (lf 3539291) (lf 9002812839971183280166) (lf 1106053)) (node (lf 270365) (lf 9297861653864642740240) (lf 270365) (lf 270365)) (node (lf 1459221259480481796) (lf 9150485879449511854132) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16443662547) (lf 1044940129527726140) (lf 16443662547) (lf 16443662547))) (node (node (lf 1138699) (lf 819744752043212816) (lf 8560181064089500958776) (lf 1138699)) (node (lf 33538124898341) (lf 6715398552731947221016) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698602707) (lf 9150566962934502342742) (lf 14698602707) (lf 14698602707)) (node (lf 17249018101) (lf 945830694041714696) (lf 17249018101) (lf 17249018101))) (node (node (lf 29138736029715) (lf 107214597963820) (lf 29138736029715) (lf 29138736029715)) (node (lf 103916265447603) (lf 85769423519772) (lf 103916265447603) (lf 103916265447603)) (node (lf 1567320846287716380) (lf 122608834625548) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8658067569) (lf 134148203511820) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269787) (lf 1008908582051905594) (lf 1269787) (lf 1269787)) (node (lf 11585104750433446215706) (lf 1116991671687872556) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 15638257863) (lf 860285396503117862) (lf 15638257863) (lf 15638257863)) (node (lf 3309863) (lf 7305757411287486660628) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3260771) (lf 828755796099006506) (lf 872488965)) (node (lf 303139) (lf 9150404794865009737744) (lf 303139) (lf 303139)) (node (lf 57729259987013) (lf 7896107283534492270646) (lf 57729259987013) (lf 57729259987013)) (node (lf 13724936103172250566708) (lf 134148203995204) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1171471) (lf 1116999919636250640) (lf 1098981670956793916) (lf 1171471)) (node (lf 16040452263) (lf 7379517368183718068248) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856248672278) (lf 127556167467103) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255266875) (lf 801715505026449416) (lf 8255266875) (lf 8255266875))) (node (node (lf 10268876933) (lf 810743601377476654) (lf 10268876933) (lf 10268876933)) (node (lf 1499191) (lf 9297969746852769595420) (lf 1499191) (lf 1499191)) (node (lf 1585337444088922144) (lf 81370236092436) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3260675) (lf 101159633616908) (lf 3260675) (lf 3260675))) (node (node (lf 14698373275) (lf 963883583041880142) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 963880277192015916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16712016103) (lf 1099000915765919782) (lf 16712016103) (lf 16712016103)) (node (lf 3424567) (lf 91265639432228) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764803079) (lf 3195253) (lf 1098971775352143914) (lf 4764803079)) (node (lf 10847144912192639614982) (lf 8265105194513416765456) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12175328519692063694914) (lf 981886980865081402) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9298276040563618513076) (lf 122609640112210) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13892706439) (lf 1008895936929988632) (lf 13892706439) (lf 13892706439)) (node (lf 100617462112403) (lf 8265042148516679974936) (lf 100617462112403) (lf 100617462112403)) (node (lf 14430052505) (lf 1004406080123928584) (lf 14430052505) (lf 14430052505)) (node (lf 14020102025499227619388) (lf 846751502910849032) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12282175639) (lf 837768497676632116) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651925158) (lf 9298059818845317169180) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990885) (lf 122605479215124) (lf 1990885) (lf 1990885)) (node (lf 3326221) (lf 134148203773964) (lf 3326221) (lf 3326221))) (node (node (lf 103914386186389) (lf 1117012567442522202) (lf 103914386186389) (lf 103914386186389)) (node (lf 33538661785629) (lf 1135026961187029036) (lf 33538661785629) (lf 33538661785629)) (node (lf 16846250155) (lf 860290894866645042) (lf 16846250155) (lf 16846250155)) (node (lf 3195205) (lf 1098976173398310948) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13745036271623) (lf 3359103) (lf 1098976173398507570) (lf 13745036271623)) (node (lf 127555698213000) (lf 8264843990133075312664) (lf 127555698213000) (lf 127555698213000)) (node (lf 1695889) (lf 9298140907827865796680) (lf 1695889) (lf 1695889)) (node (lf 66528440393833) (lf 945830694041518088) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5570207763) (lf 981870486713819164) (lf 5570207763) (lf 5570207763)) (node (lf 33538661834789) (lf 9298140881439586730008) (lf 33538661834789) (lf 33538661834789)) (node (lf 67626206978123) (lf 6375637004) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105591) (lf 9002956938666584981512) (lf 2105591) (lf 2105591))) (node (node (lf 10330428900450345598984) (lf 900827140072210486) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12416639157) (lf 9298275991627431346204) (lf 12416639157) (lf 12416639157)) (node (lf 7047258149) (lf 14965833764) (lf 7047258149) (lf 7047258149)) (node (lf 3473693) (lf 9002758786880050085908) (lf 3473693) (lf 3473693))) (node (node (lf 1319055) (lf 7600743184681767469072) (lf 1319055) (lf 1319055)) (node (lf 175925887434784) (lf 1008901981559586862) (lf 175925887434784) (lf 175925887434784)) (node (lf 1076488969238724782) (lf 122607895085112) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3457359) (lf 4966613028) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597573) (lf 3293533) (lf 9002857875967457067046) (lf 1597573)) (node (lf 6509830169) (lf 79172353753104) (lf 6509830169) (lf 6509830169)) (node (lf 98531217785703672605851654) (lf 8043744285419708792884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846315731) (lf 122608834625604) (lf 16846315731) (lf 16846315731))) (node (node (lf 2885804043) (lf 900809545336029200) (lf 891816085010546748) (lf 2885804043)) (node (lf 1351112876580175884) (lf 9150368770466037219352) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 16309182611) (lf 9150593986731289870426) (lf 16309182611) (lf 16309182611)) (node (lf 16712114361) (lf 6936723444023752441864) (lf 16712114361) (lf 16712114361))) (node (node (lf 10182836931263069331474) (lf 109964249595948) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 134702859460787) (lf 6715398554930970476572) (lf 134702859460787) (lf 134702859460787)) (node (lf 778331) (lf 115461539381260) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 828755793682972684) (lf 8658034785) (lf 8658034785))) (node (node (lf 3959644179) (lf 927851485340483656) (lf 3959644179) (lf 3959644179)) (node (lf 138001394393267) (lf 963870381587218476) (lf 138001394393267) (lf 138001394393267)) (node (lf 16577781959) (lf 860290894061338662) (lf 16577781959) (lf 16577781959)) (node (lf 3244331) (lf 81370035027988) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 3211625) (lf 7305757423382114566186) (lf 1409392645)) (node (lf 1368227) (lf 8264979093723850162192) (lf 1368227) (lf 1368227)) (node (lf 1477237857281687560) (lf 9298059833138968330294) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16980549875) (lf 122608834805830) (lf 16980549875) (lf 16980549875))) (node (node (lf 3154239499) (lf 107212584615960) (lf 1098987168514752580) (lf 3154239499)) (node (lf 1433745) (lf 8264961083723387158552) (lf 1433745) (lf 1433745)) (node (lf 14430134423) (lf 1004384089891045384) (lf 14430134423) (lf 14430134423)) (node (lf 16980599003) (lf 6936804508817045258248) (lf 16980599003) (lf 16980599003))) (node (node (lf 12147990677) (lf 878304193596047406) (lf 12147990677) (lf 12147990677)) (node (lf 30239992635415) (lf 9150404801462079504412) (lf 30239992635415) (lf 30239992635415)) (node (lf 876645) (lf 860280997248581652) (lf 876645) (lf 876645)) (node (lf 3326211) (lf 101161244229644) (lf 3326211) (lf 3326211))) (node (node (lf 33537051025421) (lf 113260637323342) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094124061) (lf 1117002666804314156) (lf 4094124061) (lf 4094124061)) (node (lf 16712016073) (lf 860290894329774122) (lf 16712016073) (lf 16712016073)) (node (lf 3359035) (lf 93463052107812) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4765048839) (lf 3252619) (lf 846774591044419634) (lf 4765048839)) (node (lf 12282290311) (lf 1008885488885170192) (lf 12282290311) (lf 12282290311)) (node (lf 99740291233317385788735498) (lf 7896134315027861192776) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986667575) (lf 134155384815708) (lf 7986667575) (lf 7986667575))) (node (node (lf 9346855575561) (lf 1116999920173121560) (lf 9346855575561) (lf 9346855575561)) (node (lf 102816619585683) (lf 7896134288639582126104) (lf 102816619585683) (lf 102816619585683)) (node (lf 1843353) (lf 1004411577682149384) (lf 1843353) (lf 1843353)) (node (lf 17249050869) (lf 74771757301768) (lf 17249050869) (lf 17249050869))) (node (node (lf 14429905047) (lf 927848737702264884) (lf 14429905047) (lf 14429905047)) (node (lf 1515577) (lf 9150512887853136592924) (lf 1515577) (lf 1515577)) (node (lf 1990887) (lf 1098983322371915796) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 1044950569250865164) (lf 3490065) (lf 3490065))) (node (node (lf 846764701413228692) (lf 1117015865977405536) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 139100906021021) (lf 136347495825452) (lf 139100906021021) (lf 139100906021021)) (node (lf 1957999) (lf 891817741525762098) (lf 1957999) (lf 1957999)) (node (lf 3162439) (lf 101160036270116) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9739988966106397196292) (lf 3506559) (lf 7305757431078695960632) (lf 9739988966106397196292)) (node (lf 58827831894059) (lf 783709901133545496) (lf 58827831894059) (lf 58827831894059)) (node (lf 1843401) (lf 1117002666804641864) (lf 1843401) (lf 1843401)) (node (lf 66528306077753) (lf 6567707497755597504520) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570256915) (lf 89620667564060) (lf 5570256915) (lf 5570256915)) (node (lf 64324987412517) (lf 1116976278525575192) (lf 64324987412517) (lf 64324987412517)) (node (lf 104576584825608357357895706) (lf 93464864047116) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056439) (lf 828743699054886924) (lf 2056439) (lf 2056439))) (node (node (lf 10268893333) (lf 981891933365026870) (lf 10268893333) (lf 10268893333)) (node (lf 16711622839) (lf 900815587817930796) (lf 16711622839) (lf 16711622839)) (node (lf 1908965) (lf 6375948324) (lf 1908965) (lf 1908965)) (node (lf 3440927) (lf 9002776801278559600660) (lf 3440927) (lf 3440927))) (node (node (lf 1269903) (lf 684626315713904656) (lf 1269903) (lf 1269903)) (node (lf 175930450837536) (lf 7896026217641687826484) (lf 175930450837536) (lf 175930450837536)) (node (lf 202318730371182) (lf 1044940129259290680) (lf 202318730371182) (lf 202318730371182)) (node (lf 3195219) (lf 134148203773988) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1597575) (lf 3408225) (lf 6936777505910978658346) (lf 1597575)) (node (lf 10805813401) (lf 7379508356586416799760) (lf 10805813401) (lf 10805813401)) (node (lf 118211393151111) (lf 1008905280094470196) (lf 118211393151111) (lf 118211393151111)) (node (lf 2007157) (lf 115461539381316) (lf 2007157) (lf 2007157))) (node (node (lf 11476885643) (lf 963859940119330832) (lf 1044938474622844988) (lf 11476885643)) (node (lf 1360112928808026126) (lf 7600869289869380583448) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 16443400341) (lf 1135030259722092640) (lf 16443400341) (lf 16443400341)) (node (lf 9445854497302812360888) (lf 6789167505832317108232) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 99516071190675) (lf 119857706909740) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025301) (lf 6862999529118679597084) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827035) (lf 6376095756) (lf 1827035) (lf 1827035)) (node (lf 1056865) (lf 93464662720524) (lf 1056865) (lf 1056865))) (node (node (lf 10537361555) (lf 1008916274136809507) (lf 10537361555) (lf 10537361555)) (node (lf 102816351084699) (lf 1135007169977434156) (lf 102816351084699) (lf 102816351084699)) (node (lf 1908841) (lf 891817740720455718) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 9002902902068126203924) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 891806189405896746) (lf 4630683653)) (node (lf 10773348927599370608674) (lf 7896107262643771342864) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15638012103) (lf 1008906379606097974) (lf 15638012103) (lf 15638012103)) (node (lf 139104933028021) (lf 1099000917913403462) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5301985295) (lf 900809545872900120) (lf 8560235114981610897478) (lf 5301985295)) (node (lf 30240126951443) (lf 7379535382582227583000) (lf 30240126951443) (lf 30240126951443)) (node (lf 9076798001593970114710) (lf 1004393985495842824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 7748461248061741924360) (lf 16846250203) (lf 16846250203))) (node (node (lf 1677910035) (lf 1008901984982138926) (lf 1677910035) (lf 1677910035)) (node (lf 101717107957927) (lf 837755300114546716) (lf 101717107957927) (lf 101717107957927)) (node (lf 843843) (lf 1004403881905946644) (lf 843843) (lf 843843)) (node (lf 3227913) (lf 945859281344233484) (lf 3227913) (lf 3227913))) (node (node (lf 51129505521677) (lf 981902379597906006) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570860077) (lf 113257214492716) (lf 68723570860077) (lf 68723570860077)) (node (lf 8255266891) (lf 105014769565738) (lf 8255266891) (lf 8255266891)) (node (lf 3375425) (lf 1044928579017981988) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355786375) (lf 3473785) (lf 891810587452407858) (lf 13355786375)) (node (lf 1515687) (lf 702645107706527768) (lf 1515687) (lf 1515687)) (node (lf 12322920488879339945998) (lf 9150512912042392404040) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712130743) (lf 74769206706184) (lf 16712130743) (lf 16712130743))) (node (node (lf 1224996691971768328) (lf 810737553593761820) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 8929043885775664726162) (lf 8043744270026546003992) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711950537) (lf 1044940126038065160) (lf 16711950537) (lf 16711950537)) (node (lf 1153060609606975676) (lf 1098953083654275080) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 31337759301641) (lf 1008913530995081268) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825655833) (lf 9298122869240100470812) (lf 3825655833) (lf 3825655833)) (node (lf 1925315) (lf 105014769303588) (lf 1925315) (lf 1925315)) (node (lf 3293461) (lf 801722100888141844) (lf 3293461) (lf 3293461))) (node (node (lf 270363) (lf 138549404860528) (lf 270363) (lf 270363)) (node (lf 1135011022429913244) (lf 7379508373079091216430) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7584210991) (lf 122607492628530) (lf 7584210991) (lf 7584210991)) (node (lf 3375433) (lf 1098979471933243428) (lf 3375433) (lf 3375433)))) (node (node (node (lf 10268778631) (lf 123156241842243) (lf 8560136028093227171896) (lf 10268778631)) (node (lf 102816082649227) (lf 900803493190008856) (lf 102816082649227) (lf 102816082649227)) (node (lf 123159128375440) (lf 9298122896727891165262) (lf 123159128375440) (lf 123159128375440)) (node (lf 13872528070710259417144) (lf 8559955857719852957704) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12013707411) (lf 95668450738220) (lf 12013707411) (lf 12013707411)) (node (lf 64325524332597) (lf 810733698323677212) (lf 64325524332597) (lf 64325524332597)) (node (lf 1126021967331868826) (lf 105015708942348) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2023663) (lf 91262015537164) (lf 2023663) (lf 2023663))) (node (node (lf 101715631349909) (lf 1116999922186387510) (lf 101715631349909) (lf 101715631349909)) (node (lf 16711622809) (lf 819754091852234796) (lf 16711622809) (lf 16711622809)) (node (lf 7449944167) (lf 12818546724) (lf 7449944167) (lf 7449944167)) (node (lf 3178789) (lf 7305712375291212873748) (lf 3178789) (lf 3178789))) (node (node (lf 1564823) (lf 6715317483540607893520) (lf 1564823) (lf 1564823)) (node (lf 614467) (lf 7379535397975390371892) (lf 614467) (lf 614467)) (node (lf 7852679251) (lf 105015977476156) (lf 7852679251) (lf 7852679251)) (node (lf 3424599) (lf 1044950569250865188) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155659) (lf 3391835) (lf 765703200681836582) (lf 155659)) (node (lf 1318945) (lf 8264843985735028801552) (lf 1318945) (lf 1318945)) (node (lf 1459205866317692932) (lf 8043681235024925491252) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7718199347) (lf 945860937725395004) (lf 7718199347) (lf 7718199347))) (node (node (lf 13490069641) (lf 107212047745040) (lf 1044936275599589432) (lf 13490069641)) (node (lf 1053937981793255562) (lf 1116976278525018136) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12470404365078690807826) (lf 9150593980134220103758) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130793) (lf 846751500763168776) (lf 16712130793) (lf 16712130793))) (node (node (lf 14161436819) (lf 107214463729708) (lf 14161436819) (lf 14161436819)) (node (lf 64325524299813) (lf 963856087935975452) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725987057693) (lf 12818350092) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445859000902036996286) (lf 108856349065228) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12416458905) (lf 963872585778118714) (lf 12416458905) (lf 12416458905)) (node (lf 32439015923739) (lf 981883680853491756) (lf 32439015923739) (lf 32439015923739)) (node (lf 6912794663) (lf 134153237332004) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 828743701471100948) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597587) (lf 3539297) (lf 7305739408983605051434) (lf 1597587)) (node (lf 15100813457) (lf 6863008529720864587792) (lf 15100813457) (lf 15100813457)) (node (lf 8486466154191170060422) (lf 9298276004821570879540) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13724936103172250681396) (lf 127556167467076) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 9887580933094851559428) (lf 89619862257680) (lf 1044938474622894140) (lf 9887580933094851559428)) (node (lf 11745452175) (lf 9150395792063801491480) (lf 11745452175) (lf 11745452175)) (node (lf 47834326425623) (lf 12818571300) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615675) (lf 8560054936911655288840) (lf 8389615675) (lf 8389615675))) (node (node (lf 99516339658901) (lf 13087146028) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098979476296319124) (lf 8264952078723155656732) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1585337444088922204) (lf 134148203995148) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3187075) (lf 97862709297164) (lf 3187075) (lf 3187075))) (node (node (lf 14698111123) (lf 109958679560259) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029098) (lf 1116994970222805036) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13282160193960349040712) (lf 1044940128051331110) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3227955) (lf 765703198936973348) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1006706695) (lf 3506545) (lf 8560181056392919564330) (lf 1006706695)) (node (lf 30239724199943) (lf 9298059812248247402512) (lf 30239724199943) (lf 30239724199943)) (node (lf 58829979639883) (lf 9298059835337991585850) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104664461493) (lf 127558314950730) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11745222795) (lf 963877532842246168) (lf 11745222795) (lf 11745222795)) (node (lf 92487031301390908245950482) (lf 7600959361861928157208) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101255881) (lf 860288693024784392) (lf 15101255881) (lf 15101255881)) (node (lf 68727732084829) (lf 7305757404690416893960) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 5838921751) (lf 1135002774548742190) (lf 5838921751) (lf 5838921751)) (node (lf 135801968418983) (lf 8265042150715703230492) (lf 135801968418983) (lf 135801968418983)) (node (lf 106994141370981130044981282) (lf 122605479165972) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 115454224400396) (lf 3244301) (lf 3244301))) (node (node (lf 85835946946058649289785356) (lf 1008926176385433690) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094009373) (lf 1117010363385823276) (lf 4094009373) (lf 4094009373)) (node (lf 2056427) (lf 1099000916034355242) (lf 2056427) (lf 2056427)) (node (lf 3522881) (lf 891810587452260388) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13356032135) (lf 3391869) (lf 1098976173398458418) (lf 13356032135)) (node (lf 1515657) (lf 7600761203478323494936) (lf 1515657) (lf 1515657)) (node (lf 1071978770998018190) (lf 8265123239698251857992) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577650871) (lf 74771354189832) (lf 16577650871) (lf 16577650871))) (node (node (lf 1319057) (lf 900827138327379996) (lf 1319057) (lf 1319057)) (node (lf 31339638579237) (lf 8265123213309972791320) (lf 31339638579237) (lf 31339638579237)) (node (lf 1794139) (lf 81370235961356) (lf 1794139) (lf 1794139)) (node (lf 974959) (lf 1044909887320571912) (lf 974959) (lf 974959))) (node (node (lf 10330320810210796666888) (lf 837769597188259894) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 66524279119897) (lf 9298167905236374257692) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876069) (lf 105015977410596) (lf 1876069) (lf 1876069)) (node (lf 3490073) (lf 1044916484390027284) (lf 3490073) (lf 3490073))) (node (node (lf 10551960966120767406094) (lf 6715299469142098378768) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1564855) (lf 9150485876150976970798) (lf 1564855) (lf 1564855)) (node (lf 16040911055) (lf 860290895269298232) (lf 16040911055) (lf 16040911055)) (node (lf 3342667) (lf 1044938474622779428) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138821) (lf 3178845) (lf 846767993974652966) (lf 1138821)) (node (lf 6509830173) (lf 819734300642869264) (lf 6509830173) (lf 6509830173)) (node (lf 47834058006599) (lf 9298059832039456702516) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443662515) (lf 1044957721713770556) (lf 16443662515) (lf 16443662515))) (node (node (lf 1812045835) (lf 878301992559493136) (lf 945857082992246840) (lf 1812045835)) (node (lf 24741897609229) (lf 7379481339386699038744) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 1008923971792142422) (lf 14430134419) (lf 14430134419)) (node (lf 141303956283577) (lf 74772964999176) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 29139004497941) (lf 102265520603180) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740181) (lf 1116978477548273692) (lf 101716973740181) (lf 101716973740181)) (node (lf 1567320846489067548) (lf 12818399244) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 8658067553) (lf 765703198936973324) (lf 8658067553) (lf 8658067553))) (node (node (lf 1946378251) (lf 1008913531397734458) (lf 1946378251) (lf 1946378251)) (node (lf 11585104749883086422042) (lf 1135006070465789996) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15638257831) (lf 1004400584578973734) (lf 15638257831) (lf 15638257831)) (node (lf 3326247) (lf 8560136008302017871892) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3309923) (lf 8560118005998136262698) (lf 1409359877)) (node (lf 319523) (lf 7379535378184181071888) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 8265042165009354391606) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104933028083) (lf 134155384815684) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1140973579) (lf 1135014318145765392) (lf 9003056046445689634876) (lf 1140973579)) (node (lf 16040452239) (lf 7600878297068635340824) (lf 16040452239) (lf 16040452239)) (node (lf 12618104422856248573974) (lf 105012487356424) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255135803) (lf 7305712368694143107080) (lf 8255135803) (lf 8255135803))) (node (node (lf 12147957909) (lf 878300895061114926) (lf 12147957909) (lf 12147957909)) (node (lf 31339772796967) (lf 6863008536317934354460) (lf 31339772796967) (lf 31339772796967)) (node (lf 2105569) (lf 122605478903828) (lf 2105569) (lf 2105569)) (node (lf 3285391) (lf 891813885987192844) (lf 3285391) (lf 3285391))) (node (node (lf 8043618171440365453450) (lf 981897981551394894) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548349) (lf 981894675969933356) (lf 1548349) (lf 1548349)) (node (lf 15638257865) (lf 860285396771553322) (lf 15638257865) (lf 15638257865)) (node (lf 3506487) (lf 1098969576328445988) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617368583) (lf 3277173) (lf 9003056036550084984874) (lf 2617368583)) (node (lf 12282355879) (lf 8265123208911926280208) (lf 12282355879) (lf 12282355879)) (node (lf 12175256455500754599946) (lf 1008908578629353530) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023543) (lf 1044957723190165586) (lf 2023543) (lf 2023543))) (node (node (lf 13892968591) (lf 1008913529116033048) (lf 13892968591) (lf 13892968591)) (node (lf 133602945179827) (lf 900803495874592792) (lf 133602945179827) (lf 133602945179827)) (node (lf 16711868569) (lf 105012487815176) (lf 16711868569) (lf 16711868569)) (node (lf 14020102025499227422780) (lf 8560136001704948105224) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12282159251) (lf 878304193998700596) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 7896134290838605381660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876163) (lf 1004418175557320724) (lf 1876163) (lf 1876163)) (node (lf 3375377) (lf 1044943972181000204) (lf 3375377) (lf 3375377))) (node (node (lf 103914654638229) (lf 1135026965952036954) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570745373) (lf 123152819290156) (lf 68723570745373) (lf 68723570745373)) (node (lf 2072811) (lf 1004406082942500914) (lf 2072811) (lf 2072811)) (node (lf 3260741) (lf 846777889042399268) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13745036271621) (lf 3383707) (lf 1098976173398655026) (lf 13745036271621)) (node (lf 1400875) (lf 702645112269930520) (lf 1400875) (lf 1400875)) (node (lf 15101190345) (lf 1008916275210747976) (lf 15101190345) (lf 15101190345)) (node (lf 66528440393785) (lf 74772964802568) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3422740499) (lf 981891931620196380) (lf 3422740499) (lf 3422740499)) (node (lf 33538661834773) (lf 1008889886931681304) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398212635) (lf 14965571596) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105583) (lf 1044909887320719368) (lf 2105583) (lf 2105583))) (node (node (lf 10330428900450345582600) (lf 927841589735833654) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 101717107974297) (lf 810743593928343596) (lf 101717107974297) (lf 101717107974297)) (node (lf 7852564549) (lf 108864469516324) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 6789167512429386874900) (lf 3490077) (lf 3490077))) (node (node (lf 1564833) (lf 7895891089861657165840) (lf 1564833) (lf 1564833)) (node (lf 175930450870328) (lf 9150593962542034059310) (lf 175930450870328) (lf 175930450870328)) (node (lf 1657395039200723048) (lf 1004411580903374904) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3490127) (lf 115454224400420) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138823) (lf 3342685) (lf 91265639677990) (lf 1138823)) (node (lf 270353) (lf 1116971880478507024) (lf 270353) (lf 270353)) (node (lf 98531217821732469624815622) (lf 8265105214304626065460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846315699) (lf 12818399300) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033287691) (lf 900827137522073616) (lf 103359059623996) (lf 5033287691)) (node (lf 1433647) (lf 6715425574329711493144) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 1135026961187209306) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249018089) (lf 747672309497905160) (lf 17249018089) (lf 17249018089))) (node (node (lf 10182836929063844724740) (lf 113260637044780) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702322573461) (lf 7379481341585722294300) (lf 134702322573461) (lf 134702322573461)) (node (lf 778327) (lf 115455096930316) (lf 778327) (lf 778327)) (node (lf 1056889) (lf 93463052107788) (lf 1056889) (lf 1056889))) (node (node (lf 6107127827) (lf 927851487487967304) (lf 6107127827) (lf 6107127827)) (node (lf 103916399583387) (lf 1008906378532012076) (lf 103916399583387) (lf 103916399583387)) (node (lf 16577781927) (lf 1004406082137194534) (lf 16577781927) (lf 16577781927)) (node (lf 3309867) (lf 1044916484390289428) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483134469) (lf 3260777) (lf 846770194608521258) (lf 2483134469)) (node (lf 1400995) (lf 9150422809263519252496) (lf 1400995) (lf 1400995)) (node (lf 1646791) (lf 9150512902146787754038) (lf 1646791) (lf 1646791)) (node (lf 139104664576181) (lf 1044943978019749958) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5301723147) (lf 878300893584719896) (lf 127550328897604) (lf 5301723147)) (node (lf 1425552) (lf 819738702581776408) (lf 1425552) (lf 1425552)) (node (lf 16577650887) (lf 105012487553032) (lf 16577650887) (lf 16577650887)) (node (lf 16980598971) (lf 828737102790721544) (lf 16980598971) (lf 16980598971))) (node (node (lf 12147925125) (lf 927837191689322542) (lf 12147925125) (lf 12147925125)) (node (lf 65424633258023) (lf 7379535384781250838556) (lf 65424633258023) (lf 65424633258023)) (node (lf 942181) (lf 1004396185324437524) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 1098979471933243404) (lf 3350935) (lf 3350935))) (node (node (lf 51129237069837) (lf 113262784806990) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107771) (lf 1135017065582231596) (lf 8389107771) (lf 8389107771)) (node (lf 1117020816129425608) (lf 105014769516586) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391803) (lf 891806189405683748) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597689991) (lf 3375481) (lf 846774592655032370) (lf 9597689991)) (node (lf 15503646887) (lf 9150593946049359642640) (lf 15503646887) (lf 15503646887)) (node (lf 1695823) (lf 8043708267617806041160) (lf 1695823) (lf 1695823)) (node (lf 16712130803) (lf 1099005865245966440) (lf 16712130803) (lf 16712130803))) (node (node (lf 18143082815497) (lf 1135014318682636312) (lf 18143082815497) (lf 18143082815497)) (node (lf 133603213631667) (lf 8043708241229526974488) (lf 133603213631667) (lf 133603213631667)) (node (lf 2040009) (lf 122604673908744) (lf 2040009) (lf 2040009)) (node (lf 141304224719037) (lf 945830694041976840) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 7896026202252887867526) (lf 963877534721294388) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825655861) (lf 9298086840443081441308) (lf 3825655861) (lf 3825655861)) (node (lf 1892547) (lf 1099000914557960212) (lf 1892547) (lf 1892547)) (node (lf 3522833) (lf 127550328897548) (lf 3522833) (lf 3522833))) (node (node (lf 103364831715482) (lf 1135030264486920288) (lf 103364831715482) (lf 103364831715482)) (node (lf 139100905971869) (lf 138546787516460) (lf 139100905971869) (lf 139100905971869)) (node (lf 7584211051) (lf 1004411580500721714) (lf 7584211051) (lf 7584211051)) (node (lf 3260743) (lf 945857082320945188) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740205138888510980100) (lf 3539327) (lf 846777889981956152) (lf 9740205138888510980100)) (node (lf 90067113590792198824411146) (lf 810731499300421656) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1646737) (lf 1135017065582559304) (lf 1646737) (lf 1646737)) (node (lf 13872528070710259515496) (lf 6936642379230459625480) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5570453523) (lf 107212853608476) (lf 5570453523) (lf 5570453523)) (node (lf 64324987412501) (lf 1134990677303492632) (lf 64324987412501) (lf 64324987412501)) (node (lf 104576584825607806998102042) (lf 105015306240012) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056431) (lf 846758097832804364) (lf 2056431) (lf 2056431))) (node (node (lf 10268893321) (lf 1008913531129298998) (lf 10268893321) (lf 10268893321)) (node (lf 12416622745) (lf 927837185984806956) (lf 12416622745) (lf 12416622745)) (node (lf 16443580645) (lf 14965882916) (lf 16443580645) (lf 16443580645)) (node (lf 3473695) (lf 6789203541226405904404) (lf 3473695) (lf 3473695))) (node (node (lf 1564827) (lf 9150269686876188377104) (lf 1564827) (lf 1564827)) (node (lf 1597507) (lf 8264961099116549947444) (lf 1597507) (lf 1597507)) (node (lf 1657395039200723048) (lf 1044957721445335096) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3227987) (lf 108857825738788) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1204363) (lf 3440993) (lf 801734198334734378) (lf 1204363)) (node (lf 10805813393) (lf 7896017190651223769104) (lf 10805813393) (lf 10805813393)) (node (lf 127007486173319) (lf 9150593965840568942644) (lf 127007486173319) (lf 127007486173319)) (node (lf 68727597867123) (lf 115455096930372) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 93468824289419) (lf 963877532305375248) (lf 1098981670956597308) (lf 93468824289419)) (node (lf 1360147563759878182) (lf 7896017195049270280216) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 2007189) (lf 9298276029010826690656) (lf 2007189) (lf 2007189)) (node (lf 2056315) (lf 6936741458422261956616) (lf 2056315) (lf 2056315))) (node (node (lf 10268876947) (lf 119859854393388) (lf 10268876947) (lf 10268876947)) (node (lf 134702859460757) (lf 7379508363183486566428) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827031) (lf 14966030348) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 1044928579017981964) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361547) (lf 1008916274136809539) (lf 10537361547) (lf 10537361547)) (node (lf 138001260109995) (lf 900822184887795756) (lf 138001260109995) (lf 138001260109995)) (node (lf 66528037642343) (lf 1004411579695415334) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408175) (lf 1098959680724090900) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4630814725) (lf 3375473) (lf 93463454973994) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 8043681215233716191248) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490512009) (lf 9150593966940080570422) (lf 13490512009) (lf 13490512009)) (node (lf 16712114405) (lf 115455096930378) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731956875) (lf 900827138058944536) (lf 1044943972181180486) (lf 9731956875)) (node (lf 32439150206995) (lf 7896044216647034552344) (lf 32439150206995) (lf 32439150206995)) (node (lf 1843415) (lf 860280996443275272) (lf 1843415) (lf 1843415)) (node (lf 16846250171) (lf 828737104401334280) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691192343) (lf 1008913530592428078) (lf 3691192343) (lf 3691192343)) (node (lf 101717107957911) (lf 9150422815860589019164) (lf 101717107957911) (lf 101717107957911)) (node (lf 843811) (lf 860290892853379092) (lf 843811) (lf 843811)) (node (lf 3260681) (lf 103360267517964) (lf 3260681) (lf 3260681))) (node (node (lf 33537050976269) (lf 1008923977362178134) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 1117005965339246636) (lf 68723570860061) (lf 68723570860061)) (node (lf 8255266859) (lf 122606955757610) (lf 8255266859) (lf 8255266859)) (node (lf 3408193) (lf 1098971775351734308) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 3506553) (lf 97861501485106) (lf 11208351879)) (node (lf 1368201) (lf 6641530511643681980440) (lf 1368201) (lf 1368201)) (node (lf 12322920488879339913230) (lf 9298086864632337252424) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880279) (lf 765686706262343688) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956873) (lf 878300893853155356) (lf 9731956873) (lf 9731956873)) (node (lf 8929061900174174208146) (lf 8265105198911463276568) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15101141145) (lf 1044957718224109576) (lf 15101141145) (lf 15101141145)) (node (lf 1056887) (lf 891787497976676360) (lf 1056887) (lf 1056887))) (node (node (lf 18143619751945) (lf 107214464221236) (lf 18143619751945) (lf 18143619751945)) (node (lf 8120639543) (lf 981870488190664732) (lf 8120639543) (lf 8120639543)) (node (lf 1925283) (lf 105015306240036) (lf 1925283) (lf 1925283)) (node (lf 3326229) (lf 828743699055018004) (lf 3326229) (lf 3326229))) (node (node (lf 270359) (lf 138551552344176) (lf 270359) (lf 270359)) (node (lf 138551150198940) (lf 8264952088618760306734) (lf 138551150198940) (lf 138551150198940)) (node (lf 7449960527) (lf 1044940128856637490) (lf 7449960527) (lf 7449960527)) (node (lf 3162443) (lf 103358656905252) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13490004103) (lf 734170311808974864) (lf 9002857885863061717048) (lf 13490004103)) (node (lf 129205167055019) (lf 927825091356885016) (lf 129205167055019) (lf 129205167055019)) (node (lf 1728595) (lf 8265123242996786741326) (lf 1728595) (lf 1728595)) (node (lf 13872528070710125199416) (lf 9002677715489687502856) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12013723795) (lf 107214061027372) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 819740897712635932) (lf 31339638464533) (lf 31339638464533)) (node (lf 137453853434010) (lf 122607894986764) (lf 137453853434010) (lf 137453853434010)) (node (lf 2023647) (lf 97859890610188) (lf 2023647) (lf 2023647))) (node (node (lf 10805780629) (lf 900822190994817082) (lf 10805780629) (lf 10805780629)) (node (lf 1116994424628740248) (lf 837768490630152236) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 7986815079) (lf 6376095780) (lf 7986815079) (lf 7986815079)) (node (lf 3195173) (lf 8560090972305744085012) (lf 3195173) (lf 3195173))) (node (node (lf 1826967) (lf 6862891436130552741904) (lf 1826967) (lf 1826967)) (node (lf 680003) (lf 8264979113515059462196) (lf 680003) (lf 680003)) (node (lf 7852679219) (lf 122608163520572) (lf 7852679219) (lf 7852679219)) (node (lf 3473751) (lf 127550328897572) (lf 3473751) (lf 3473751)))))))
set_option maxRecDepth 524288 in
private def p30208 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e3dd800a8f0f1eec3c3474d8f761d323a1c7bb0e851cc640c8730902b206440a474b90321d2a421c84510851fb642287ec8f3721143cd47fd90b61ff2427c86910cd201e43488068f6f21a43db482d90de20b239ac86f0e69201643788048ff721bc3fd47e990de1fa23dac86f0f691eae43787aa907b20f44274813907a204a3d9c83d0f65204642a88108fc321543f0474790aa1d1a414c86310511c9643187248fe7218c3f946e990e61ba241dc8770dd120c643a86e8905f21c4374482d90da1ba22e1c83b0b85151e4168546905720ac2a348299052151a3bdc8310a8d1de6417854683cf1de40f347778eee079a3bac77b03cd1dce3ba81e68e6b1dcc0f3400b8e6a002a398c73100151cb6396800a8e531ca400547258e4a002a27bc51509ed13ce28a84f28953145c25444ad8a2e12b2255c517095512be28b84ae88bf146422f444f87fa113a229c3fd08a511361fe844c89170ffc24545298a2614a2293c5130a4d463e11b918ea30f086c8c3518187ca46028b5c3e522d514ae10c852aa2431c7489051558b82455212cc0cb04b144be30c912ea2130fe4884510f80ba443a88ac3fb222943be1f290ee85670fa415944678a42119a141c23705050a1e11b8286850b08dc14244f98a3a13e286fc23921bd0d361f3834c86a30f9c1a8435387ce0d4a1d6c3e507590e9e1f283a6874b0f941d2425b846a096a144c23705110b6611c82d885bb08e416e44978806125a213c401084d12f628f84bc86970f9c1a5434f87ce0d3a170c23905c10b6e11c82da85bf08e416f428b846e0a2a214c4010851109620084248843100421044238802108a27ec51d09f913ee28e84fa89ff147427f518b8802462a0edc23903b5442e1f3910aa34315dc326519f903e1d8e42d8762a33b00f4205519ba29a102a8ccc5550c99200641288008f5b216c3d65197a32218a28cac6292327102c8c8c7d110a1463e153809b050d46363ae8850a317019c2cc8428a313032c063802888170fe420551878a261c7429447718d6a1b720e4c20f104e07243e48770a30b086c8bc51838446062a8c0c6b7074d14b6289852ca2ff0f9c0a6834aa2fb207c42cc85b10b145ee1528284a2ef0fe401e8117229a102a59fd177167e0ecc58751798a261c74294912307e545de1e383b5174d0ea61f283a8a2eb07a40f9818a8f331eec3cc517383e207fc0c55171a2da08740f981d4a2df0b84014827d03520eaa2c9c5970b261c1a163c233058d45b610e818aa2d71adc1d450f190721d0640c87408f3b43c43ce516981620a8a2c2c5850c020cdc2a3824d0e6e20c28b3c21f22cb0f548b043ab87ca0eaa8b1c3e50d6e0eaa8b0c1a103ad457e2b585a8a2bb08c40488276a2b717a42f28564a2b329c44fb80a3150d455e219856b08152fee55c915706ba0da45fd515795722a9c1af8a96a2ab08c404c827a8fa320643e8515381da00ec185910521fe045a3aec8190eb945462bc86db0c99453e1fc81c1221244648a6c7d30ebf1eec3af514b8a96153436151498aea163c89442598df61bdc12c82b2a28f1c648a2c5dd1042450e42288430be945062ee80b1054144fe387821b227b0f241f9513b8bba17d289cc71107e114ae28987190a5544de3c8877ca26b44a438f8706a2671004290851f085144c604c82788f47218c3d1512f820e125a896c73b0f9910260198408a25721bc3ce476b903a21a43b551298d661ac42b2512783c60362892c5dd0bed448e3e28823904a208a890c21b07e9447e357819b0715447628e83e50d821c1a88dc63b0db9076e30c810705b907660ec81e903b5446617b80eb0231445e2b68240a22b161c02a8416a22701dc432c77f0e77219439d51118ff621bc3b0440587f21012887c54f0a9210ec212440d87f21032399c7d10e6644363c290d08e5f1cbc427862aa217199c0aa834e8fbf1f7c43187ca847f00e4118828f0ae608fa0bdc17b02e20812884c56f007a1032883c0ed023144162b8830b0485440e10781e70a521dcc437881aa203046487fc7830eb720f43ad50fd8d021a2c38350fb828219440b690f98cfa43de3b3882510bd05f634386970e0d05ce0b9817d027105ce07c820502e604e2877c6bf074d03e607d80f904091e268778788a1eb14842f58466a1b708e418b90da8f1f05341b7818a8e6f1cdc3c747d990321f62879c6e90bee21b4878c86f107d1f5643187de8e4f1c9c3ea50ef90c620ca3c8c8630f211fe639787f8a1db160420a48358b521cae39588348f531cbc3d450eb8fc221543fb478b90ca1e2a3f2c7330fc91e4e3c588650f2543a67b18fd106323f7a3d3c8630f111e563d388550f29439e4108753908a1d4a872c151029e00a2871c14b029200a2870c0b101b5437e18780fd05b92ae61b2835706c62ae286ec42708d210a286dc0fd0c1e0b7286cc1eb03e6075a86bc5690cea188a86ac235003a155c12d50d383da07d40eb50d1845a08fa866c2350aaa0b5c12d50c9a196433486450cf9e463c0c17a8f42a19b43347f482e720b5432e86582fd05ca0be47e650cd85d60c047e150c9a192432e86582f1060e3f02865cfdd05da414a864cfcf20a20bd483f50c786c60d9446a50c580be018c102440787f2101a72dd0c51cb600b40188ef29cb7431473980371cb54316017803500763972861c21b07e1) (ReplayFast.packedGroup 6 0x14b28d2c1ad23494a2e05f80c100511e6e3cd83f4a5130644353838aa50f1c74942c2190a594a0e1e7827124194a060a08651095949fe15c861d065149f62b9840a8bdf2164421867d0dce17ba3b5c20f0326140c3b5852886770d8409f865306752f3693e8bcd0a062c4293ec5010a0e2c2293dc155097947c610a91f0a4f3140453952778ca219e293ac13f02822e52080c10502020812939c1d722c2067c1444c4d8d4e1a94626527184260f14388836307e149be1f281a1040949b60d083aaa4d701cc8d1526995f2140457551efa3de48fc0145267849e0aca915c147245549962db826ca4c7073c07c526185c648e4864525f871a496e92d83f2a4bb0e3492dc7b70f7d47f68fe840aa4b31724143496387aa258a8dcc21b2371495e0d0916aa4ab0d5c516525383060604136525184424582914c7bd07e9484e4169228a22f082c3aa876f222d439e059820b2426439c06c4b2b8e320864595524f823e04b4014524d8eee03623b6c76d038d492e2898141224f449c296524980960932923c07302d94916020808aa4871174920c7ed104148fe0ce812303a548f615d911ea477211c2fa523981fa0b6291bc497094148d61088b2aa2631c3c8985231880613ea916c1a103a948ae32a8338a44f06ac27f4c19803204e23f5cc190fd51fc63ba87f0a2a7454c06d52178ec61dca908c74d0fa547f62d491fb8e561f32881c041223600a23ccc7990a51309e1e381ca98471d8c609c7c107e930363fe881e9803210c2f941cb87e6072c3b787c4971b47a42054b2b8bb602cc88149618ff6206c296422792c2308c60084731826176c38d822724563032113c96118461c6c60084731826176c11391fd171a17d442487c7237a0f1c1d99227165530361098aa703c2308c4b08c0d1801307e0ce819f0051300660f821b183e258461191fd1802309c10f91b9242e2e328d1c13f02d9309e6118c01165648448dc4c018e3247e2511c1a303ad1dde3a9877692c3308c38d8a23042e288c4b08c2323f608848fe91a3171a485c8de47518ea2036a4b1c1a122c5258660f8c230e320adc5c69231184e288c10c91fb246a07a410e91f923fa258c4b091b922420ecc5fd8c01049e458c13f922ca46b47f460f91fb18461c645c68a230432458460083b3246747e48dc5231944648be10c921ca45b06848b5835521b2458410e8bfb06a20b5c33285d10ac948ae3f49229907e17d2913d1611801487638e921ca44b197c38352238bc21172910c6130e0d487e2f082a0a43b47e489f521b8b524866395877ea42f45841d98c00a42b1afc1d551c78796471a8fdd1fb1655484e283870f0a5147ee51191fb1846082c38d91a3242246f28fdd1fb24230f1c5c6520f879645e28fdca231846307c38e820b23f548360c886a70719482e2e48284a4131c44903c3f3240b1b3c42787bea4071eec27952018d6a47128ffc82f18331ff42574c0d8996306423d8473181a46bc60951fda3fa308c1d7847914461c6c10b91bd23471f0c42187c50fde1d548d151fd98460ebc60f8719043647ee8de91f98f8a47de411852ca3eb46a42fa51f38bb617d28f8c52d233e05b28f7c13303a547b62ee91d38e36474a3a8c7630ea147ae12091e98f0e1f4a8f3c07301ba4796873852ca3c707ec0c551d9817a117a8d1d1d9234514ae283852aa2f308342839178a34b1b0427e452b841e028c29591a51042078c3a980d8a3c3103c8efc65523bb051c25751db829a0d3a8ecc47508d6303460985db23af02cc22f84310bed47561f9879b01b1474e8df91d1a35a17d28ddd12b0f6a46ec15051cf85aa0d2a8e6c14d06a1472e14383aca39305040b651c78e220fca8e2c1a309fd470e2cc8426a383064c28291b78d4a13d28d2c20f236d21ce10e812903a51b8635388730bba09c441f912b0f6a469415045f9835a1b0427f45f38bf21b842f951bf841a46f638d83f2a3771b941c6479b8eaa1f1214ac3f3052a1e6c3e151b98e3a0fca8dbc52b0ed71dac0e551b58ea6036a8d9c8430bed46c635a84fea35f176c207845ea35b1f1c42451ab8e4a1f2a8d4d16f0a59469e3b387c4886b103c21a51a583c60e328d1c0db016611ac609517b8a5245be4118846a2af1d5c06d51538fd21d3a8a7c5e105451db606e87530ed945263fc87cea26314a43678799909e20723bdc7990ef5449e39a881aa237015c02c8204a2331cc43bc5117a24e072a882c1e71061440e06c85f50eaf1d5c42450ed8ade4652870c0b301b54376083861905bd21de11c916e90eb144c8814585845e1612439c70d227521c6019915690df08d48bd486d846a4522434c22d22a510261fc840890cf00f48a748638b8244c242dc3fb21d9215601d9104908b08b488b4825807a446240cc71f22350b0e11982c2847708b411d427b846209ea13cc23104f111561fe84549017085c870441787f6105a126c22f049909261178248849708bc125445187fa1142120c22d048108f6116823c84ef08c413b4243845a090a164c23305910b1611982c48f93100486e448987fe122220ac3fb082912161ff8484890f0ffc24344f58a2a13d222ec51908b91dd63e487748f8f1f243e347b98f921ee23d8c7c90f611da63e487688eaf1f243ab41e7904a079a3b7c8250edd1fbe41287ee8f7720944054755904a1d523b3c8250ecd)) (q (ReplayFast.packedGroup 6 0x334c01d803f1a854bd62748452a5e70cc497f92fd05c6334c99388450f0a1f442b692df25e64bd297fd2f125fe0cc2995c0d3255d4c2e03b90f10b4d4bc6198932b265e4cb4198930b19a60a3c978532f99a64cac198930b26624c9c2b6932f1c6d4cc6683828f1b6d4cae9958cd3264e15b4116833125be4cc403590d10efa1e143bf87270e821f443958e371956384c68393211bce0fec2c08dd5262a105c03b85a90422050439280d501e603dc3ba880325014cc69958cd3264e15b4868932b19a64c9c2b6833125be1e143e892f325ea0cc2979d2f308154cbe3e9878706624cac66993270ada48a465d8844a65b097c657532b8662097c994ccd3006200fc66753278662097c99492291a424c9c669922906620a3c9858dc0a65348a49775327a452334c66e803121a248a43c287d11c4e38de66980311c6e102a669c33104be334c65b802d19d54c969928033005a341a992cccf007232ba991c5810b4d4c86667804d1c25334e6698d6a9bcf333c2188e1299a748a46c1856b06624b7c12f8cd308161f3439587d30e8609746b78cb71ac6494c6ea867502c6379c6c34e37a4520cc496f8433085e38da98fc0ed022d4c761ae8a0ea63700fc0198cb6a6331a442db531781d603b46af92c71af14c560498e16a6270c0412053118066102c8968076a61f1f643bc477b8b821dec8aa530d80661f4c3e687430e5601e41b0915e99a710b42198cd2a6170f941f383e91b330a146cc8282a6131d046ea52efa5de15b42b58d6aa5df389c2b98d82a5d70cac87b8322a27703dc39250f787ca0f9c72bc0fd05c138ee02081810886022a700c14124ee43dc0b44df9a2761e748b44de7893e34aa6eac04d00f1373601d8163252937266d58dc09b5f156c3264cbb87ca0b8c97e8cbb1ad6374498482ed1c564ab46fe4cbb85c64bf496f83e71b5e360c6b78d5f085a37246b18263196e00cc0268cbb1b0e17fc1788d67257e1b1420587d30f9e1d0c41e80790c46369e0ac92b8997736bc17192fd1abe37246b18cbb1a560bbc6d38d669b930b8c1f282eb05ca361c9568d669b5f0b8c6e48daf05da0b9c6e68de7257e00fc96f8dd49bcf00fc96f86db1bab38347008de7085a102c97782631995373601f92df1c76395c6fc8581085a098c670804d25d6102a6d7d2fd25be378c6ea8ddf1b5e00fc98590d09b5f0f946d58daf051a4ab46e6530b885a2e326e4c2e325fa0bd4180825d1b914c266b582f51ba14c1e3959252a60b00fc981cb8d04814c06026816300f14bfe12f8cc2a5fb0f941f383e905b60b642aa801904b54bee1f283e71c5636546e84dd587ca0f9c6ea8d951c754be618a8dfca5e710b421992f2a5ef024405452f584be333a979c25f19a54bc612f8cbea5df00c4218804d07d21f4c3a1807725db034c15b52eb87ce1f4c3e687430f0e1cac03c88450b52056417183670cd60dfc6fc52e9900220c2914c261066147de2e084508f5f47dc3d747ab8f5648a290dc56d24362112973c03110894b962b882f50481219643290d0a5c7146405e81e693cf0d7c4f352bd81d60bcc95e52e18e621e1296fc3e707d24b762cc806704b54b6e01d82ff02c64af26ccc553002e096a6acc6c50c550cc66cc8d59007e15cc19882e325b347ac20652d78f0e090296ac09325a71e143a580aaa5a312c4967c05d084d4b3604c85c108a54b0e0d892c2a5971ebc3b38168a593039404552c787ca0f9c962c1070c320b82961c6c507bd1e5611d878101510006000800304f61e5416452af87d20ada955c35d173536ae1f283e92415365630782da9b1b02440554331866235623c0c7470f010cc69558d8d06620bd46d582ed1b2a369e1f292ac99770f9c0c1869506fd0cc6198826906624aac6c683e71b4e15b46cc803f108a1e143c187d1107a102c2198cbb03120dfc3358695255d4b0658e83b716594afe1f283daa57b045c87f8844a57319ac1bf52b788621604026841686630cc46cc52a98076367608b8d31a1fe0902198c33102b215cc01f82410f0a1d746ce8d312552045a929c42d0b02457a6cec3310ae600fc12087850fa2060465d9253195210ac2178d9d09b649f62c68d918aea16da654c03f24f92f6e2c68426866336441f38bfb256e1a441984a9795462a842808aa88663364495b92b9255636346d3826d0ada21143be87850efe1e8c3ae872b093e34c4954806b07ce2fec3358ca907ca0fa40728bdb152e2a6454589e502220cc4058821701b606443bb4bdb87ca0f9c1f4816106ba2fc45ed82c7143614ec35486010162036c2d2874f0bba1c6c41652bb97e60d7454d52b7a56e4ae601f8d98a56f36446d583e717f64aac6c685ff0ae219ac959d2b304814ad641e8628a5570f941f382db05b248e430780e91a6236ac185803b0ae209043c287830eba20f408b92ab02b219ac1bf8bfb1b214ace31492b1907a1e0a957cdab0bfe18a2956c6db07b54aae1f283e705b617ec30786291b554aa61f283e701d203ac16c8d8ca54f1a9c41652a58f561ef2951c71b23ab085c8ea52a1807e1ccc20252218c2e488294fc6a70d9d4a7601d823aa53718d4322915a8cef194433b5223817a488a921c2190166490c2965299843e075a94bc0310ae20c0494ac07910ca0902949c04b006601e48968406a523050438a928f842a4a360b48763103e) (ReplayFast.packedGroup 6 0x2a8428085031552297c24f86db03a92b7e6fb8d8505fe2b7624f8d5295ab146c28f851d15aa37dc5918add15be394c281850114d22b9490f863b0c9245cc571521f8df21bc428f86ff0d3a1b7457183d722e70d9454f4c15817a487a591cad5164645cc26c808518294d5e68984a0982b146c290847c9647394c6fb8129025e4d6c9ab851f0a3a30542818b22a6b704bc6fb851b0a3e305c9abc49f1cb24d561808d84a6a310fc9a95235807e36128d9d14d0225322e3a3873c96b71c6c2ed821715c20fd25acd16f0bed2b5656a83550a36147c0fc851d1ca62d641d791b3191e322c281887316b546ce2f988490f8e343638d83ee96b3394c691851b0a3e07c40fc85211c1e075c0e28b59169e34345ad4ae1a3661f0a56ac51f0a362b7c2908ad506aa2b84686c5db0e3217dc42487c7224134163e98743246a375267dcd2326aa15ac6868d0526a233a401e840b0fa61d7c67d8d1f038604641828cee99f7147c28e80e901da03ac68c8cfb0c32125a9a8cd231a1a34149aa856b093e126c68f8d291a321b2c2fe935708161f3c41e862b060e33ba689c403225d34369ab93550ad6102c3e587d30f9a1fcc3c3872b26a219ac686935b19d2344c6948cef26bb0c2c1204d13a2a218343078d1f1a3233ec97984e91a254d6e171824119dd34369aa93570ad6102c3e6872b26a2127c6948d0d0cea0c6467f4d0da6aa4d5c2b5840b0f9a1cac9a8851f0cd61f4c3a1935b093e34a433987870f961e9c2908cef04820c0467f935d04ce32c491a8d0d231633c48a4832d06fd48d63e6872b0fa61d0c3e587270b02494402685a7246a01da9aec51b0a3e4d542b5840b0f9a1cac9a8866b0fa61d0c9ad84e526ba110c658535d8a3e14846ea929326b34d64686535b8a3e14840ac81811962375403c8d0d00964d668c58cf0a6af00fc67753558a3e14842158433085a32c4686935380ba108a9a8c56b0a3e14849298d0d231633c42c185a9085610cc211805d19614d3e32881410e2e0da41fa87c10ec61ff442c816d095e10c433e534d8d8206b41d5534b809601e439c87430f4e1f4c12685330815481e38886a5240d181630286a70591470e03391c2a4f30f4c8b54a6b94d649e4536534986e60d42071c53101c611f29a3c50d0a161b248f8534580aa092a97ac09325e939d673a82f505ee39ca73ace7506163a0a9a1c541091544363a5910ca6831634212532f85264cba99fc55b05114cf62448005082d4cee183829304854ce62e491a505114cde35a84f8a66b0a9492c53338ada4342997c305037e44041215219a4324342047c3ff01ea023c392532d830e05e410252f18b06012c12552518b0210c40268414a293160c92447298f161ca269cc75f022d346e333927a9a2b00fc12147a987aa4942161c0370062399a000c0010a6e08f43be87910f460b0a000c2c500021ea43c1823a99cb452420642c3858a0b0c2a0800704f50f7667580971a0e00fc2b983dd19ee339468092f105e603ac12187850eba346c08c43dd9a0e33ac04b83dd1a7215cc01f8d14a65315cc961c03f0481345602d8cf719ca33f407582f3065e09043be87a3058e181c24c8d1487bb33ac6838573007e025c67b8ce501d60bcc9618d251a620f72961c5ff05e603ac9614d399a724c9e2b992d9807e4b6297fc7850fa2103269cd2ff1a720c2c6f143dd86360f941f38119022e06c40ac83dd0c760dfa956c3e506364ab2961c03b0ae24b0c1205321a38e1cd43de41cb841a072a961c3e50f0a1e0c3ae883d02324b0c31552ff85ea0bcc6aa52f381ee4bca97ec573007e4342399c73308194bce303848aa5e30a346d58cf2a5bf0cbc1b552d78f8e218291dc21307e948a638b867910c243ee3e383f49bb31c5c1fa409587962ea2027c22f012a013c00547378e6e1f4a37dc6fb0de61b7268dc1c31a350cc60b18330994b1e9c1254331886645da04bcceb012e15cc6834097a55e376467280971a0e0cc402d803f01a60bfc12087850e8238dc690826b195d025e683803f1bb20cc49638ca51a2a339467e809709ea349204bc30b012d13d61f283e70c1e0c4416d4097848217f407683ff00b608bc3be87850f061fcc3ae883d0912122c88381170c5218ac32881410d4a14140c982090e1619f487d885f00961eec0f38725012e13d271bc04b02c601d26f3c30b25f5376668383e707ca48e4171803f1bb2214e96b88529bb30f9c1f2923906260b8c87b85fb21b63494680862b0d96346a546c35f06d22a32198c3e507ce341c01f833121b643dc91c85fb05c60c3c4228783107a349467e8cd38cea18a2198cce51a0e00fc19888450f0a1f44884803f108a1e143e8875d07f24b1c1f283e71a2a3494076860f10e2102c08b82e1195e10ac0ac8cbb802200649644331a58e0f941f382e305b6183c250405b8662334c993856d00b600c465d8dd925fa0b8c42287850fa238dc6834dd999764bc467b4cbb9976334c02d803125e24c9c2b683311c2e3764219840925fa1f4c1718787108932ee04983fd19a6016c018806b25e24c9c2b6822d24520cc496f8cbb108a1df43c2877f0e4e1d043e8872b1c6e37447098cab2642379c9638581082e10546ea872500ee169c2d48e1d028a176c22d821101ea1c4c0f3923a80b70cc41f383e925fe4bcc99690f70aaa096c02d9328a65b))) (q (q (ReplayFast.packedGroup 6 0xe420687cb0fa61d3405581c507c235025a8c2e31a5e15b401b8b090f0a1f442068d46961315b401b824295cb127c5724aed89ae11f2572cae51a820a4c6974ae58af21b6c697828f150234da37cc4e925e50f8636d87f30faa0f8437c8d4f09d24bd497985c11a760e4469b46f98db615e437c851f03f21474201912f15020eb2337c60f01fa0c5c16f46058cde348c3028d8505260a3c7078dc315c7172456ec579152f1b6c2e9466f8c0a2b7454b8ae30cde07c40fc851d03a62c22571c49f0c092a5e54b8d22953315cc68a466f8c0a12643378e4e91db322c03b480d80aa161c20a46058c0a38a2396c7f90e59181691a8604901311fc25047b9a2fa19f2302c60511da19be54c8e528c0b23b472c856f081a1f3c41e87cb0f461f4c337851f0a2214747278403225e3784027849b1aa5013e2ff875f0ade0fe417b882501d618ac31482090326181416482c70a0a13cc1df813f101220343d687b90eea0cec027920c91db39642b7840d0f9e20f43e9875f0f961e8c1fc866f0a3e14744768e4f080644bc6f082330bfe394c24d8d5305ee20940758629041206cc1638ad50a0e18aa56ac51b0a3e144428e8521191231fc0a39281016e1dce3fe877291db394c3378e590ade10343e785fd0f961fcc242848b01da354c074814110261f4c3c3815911da01ac0208ad505c64d5409c81b1268d23b62b7840d0fa61e1c4768ad584823612476ccdf0ade10343e587f30bfa122c07680f501d2001c337848502821f3c40987d30e9a146c288851d0a424d5447686c90c422b5426b8c951906085428381690ec21cd469180b3014d2b561718d530cde056428d851f0a3a1484947850b18ce06c421781391c72003421148ed902620f42b785092522188a439c66b09c91d2602e91328e5f1cbc3e7466f9a461d2433784991c9d19be24f8e531c8e13a433781f910e638a401c809307fa2b5428f851d0a42354c0e080ed09b223b45a88113168a1d6420787251c72011421147499ca63964723809315da2b946988d53038202ac3a4874b0eb61e14089800915c534c65768ae51cb219bc714856f081a1f4c3c38d8504860c040c18df695db00e47144ae59cb219bc28f851d15ca38a42b7840d0f9e20f45768e4f080644bc6f0812f025217fc6c2829305ea383c31586c507c52bb672c8e290ade10343e987430f961fcc3ea8e47012619bc56a85fd09d2113c24592f301d2378409781830302136466f8ae71c72103c6ea4ae783fe147c37f8521231610841a8855505b92b966a981c11b0a15c41858d3102352b8e42a8d84957710348f48d14956734e43e94a978382394a05dc4a7094a116c22c9104816f02dc05d872491934644206466f8a3607c40fc851d1ca6232453581d3093e19ba540c5c90ba5298e30786950c9919be72988c91cb219bc5318a971a46361417a8de115020a3c6e18aa187220f6a540ce531542146c540850115052a0628e8a809543394c28e88c90cde298c72c8aed1b0a0bd46f08aa91c9e2a662748e46952f394c464866f14c6396470783071b0919be3378d531ca6146c28e88c9026a29aa337ce591ca6146c28e88c914d606c433781f103f2042c0ea8a9705c60c346f08d8501d600ec2b881119a62044254bce5311923964531830b1b09298e28d851d152d23266c28a630db6298c55081b11532354c01d88c90d8a394c56a851b1cb215c41858aa302361d7438e885115ce19443164aa19532354c4648e530a3614745598e5906162a8c550850314bd2ace36d8a629553147c28e8d129533298c36d8e591a4623245318a991b0a394c28d8ab31576140c5518aa915052aee28e8aa115522a02559ca5f14ba2aa617a828f1bc2370c553c39107b11cce01f8732953336145538de114c6348c1ea83af119219bc1aa8a9905ea1b6c72c4a998a3614745518aa1153229dc0cd86af0e3a086c147925d07e12a9e5318d2307aa2324362866f247203f4196833d05be36a42fd860f1cb236142b88037154e19ac31188510fa210347144aa7806e19bc28d851f09ca10ac714934b04ce337a531ca630df21bc4533c49f0db9298e46486f90de21b745718e0f1aa60c146c248c98cde1be437888c90c921b72464c2e30d8a0c3436d83191bc239646a98d8501d617fc2b8803b022e4634315466f9ca61be437886ff0a3a37dc55d869d15521b7455383d722e619bc575850314e119be7298df70de21bfc55d869d15521be455386dd07ae45cc1e98e5903fe147438a866f14c6232c464835f21e62aca531c5110a42140c5338a630d5e2b94537517383fe146c37f88cf119a2bc41af8ab521e717442e7834f06a20b3c591c2570ac92a9e55d86f90de22aa436e86ff0d3a39646fb8e530a364d54553866f15461c54573c5110a3a14845508a9d0a06297c1ea8a99154a1abc572c5db21e52aa637886ff15761a7472c8e530a3614745728ae724d22aa4280862115412aa66fb935515512b9e5798aa30c422bc2572ce530a36147453581f103f22b7e09a81d29577394c28d851d15be2b8c55d864914d729ac5728ae70a0e2bb2572c5030a0a2bca55dcadf15c637dc72981f103f22aec09a81d4957707fc37f851d07ae0c541a78abb15660d7c3218aea9577146c28e8abb156a0d7c3218af09577140455d835f0c8649a2571ce530a3607c40fc851d1546) (ReplayFast.packedGroup 6 0x18142b5849b0a36147c66c81810d8e103471987cd0e56110c272866b24a5001e57280ab001200e4302856b07f2126c29c80071c82394404985bb0b7a10343e587d30f9e1d3441e881301e233643638e33085a06dc02a86c91b4506de24d86c71c661c9c72080931ca2150c2a0872510b603a422386e881e300e42b5840d0f9a1cac3e987430f961c9c24d851b0a22148421980f101a611f421b8e33009a03d620b85a900f219b433992e9250103c605d80390ad610343e9874d0fca10cc3e6872b0a22029c0db88ed262219b43398049220902ee219856b008e2032003c54115ca02ac00480390c0a15ac288840d0f961f4c39387f30e9a02ec725857d19ae10cc1f0848b000e001407880f50d56177c3f287f1101b035498847f18fe211723f2c039037a035c05346ab8a3a14849288ad718ad0f8621980390ad610343e6872b0f961e9c39385390a3e144429086ab09d60f849288e3123163684025914904964a4c2d493110b4e194c2ee813f0ce6035406b910487c31aac21980390ad610343e587f30e4e1f4c2a183f90a221f9441a848107c2203241ac51b0a3e20d46318ad7886e38c2406c51f0a421204406800b1c62012c8c58da08fcb177c35580390ad610343e7883d0a821404311866d0ce620b4418881b15ae0784296457d815602ec7258ae5001200e4302856b081a1f2c3f987270a8615041fc857d0d561b1c718842d0fca20d4240880d07c302dc04885df07c12b5e3f7845c8ed31da441d48358a8214e499e480d8902104c39247e58d8e38c44068da10d93110c0c086f10a36147c37f84e504c61a72363c51f0a424d422bec18100d600e42b5840d0f9e204c41e87d30e9a1f2c3f9851b0a3a1484242848b000e03a40a2857d18fe2b5c10a816708861d843b18c570ff6207c216852d0dbe12ba05dcae50156002401c86050ad610343e587f30f4e150429c86f10a36147c0f881f90dfe024c2e084e90df21214245800501d202ec6e38de51b161b1c67180410302110c272869d061e098c09c8dad03ae09341c8832d05b11b1e3e6872b0fa61e1c3a180390ad610cc47688450b4e1b1c03c871306ce380205dc54101562b9400480390c0a15ac20687cb0fe613a424580f5090a051407480050faa024c22786f90b821f3439587cf102620f43e9874d0b7214e405d86e90fca188c31486cb060220d44768cc5199a33043648391001e0a22476c56b19bd20d630286f10dfe14740c184d90d3a33242198c6a8fcb15ac20687cf10261f4c3c387430cea1f940ac8183199210cc03c47e58ce619d4335851b0a3e139423b87e50a12188442247e58a22147494887e513e11ba6049857d8a36147c0358041030215f4364c6230c521b2417181390362029c28580b30432479406d40bb8a8202ac5728009007218142b5840d0f961fcc274848b01ea12140a280e90faa024c22787cf102620f43e9874d0a2202ec02081810dd2188c31486c905c604e40d880a70a161f960598219224d1ba60c0851b0a3e15f63358c88817702ac5728009007218142b5840d0f9a1cac28d851f017632e421986e90cd619d42be84e48dd314e42d440bb81562b9400480390c0a15ac20687cb0fe61f343958539085602ec2d4457d8306359205dc6050ce619b42a080bb1971002624d86050a36147c70d8e2f1c4215a42fe857d0cd619d46f6818309ca110c3fa80090dd235b2004c4e907fa4bd43f187e50ff21de4004848a8feb147c29085830b021dee6cd918b1c291ba628885bb0c0a19b433985bd0dd2210c29c8037085617f42b48cd101761fd439585f50b4d02ee2dd85110b7a20c44008823085613a4049851b0a3a1484242848b000a051407a84af0d8e14b405d8c7e8d8f06f406b88ed014d15f6717849b1c4217f430285690a221dec5738dd31ada08b42be85390b8236e4363883510991b1e31186290d8a1b2c1718aa11bfd15f627485fd0ad20ff497a87e30fca20f43fc87790c461214245857d0afe160436386c9028a47fa573c5fd0df21fcc425862905ea35b23bdce2f0936388427485fd0c0a15a404986f10dfe10ac573869d19063854218858119a2098c6cd822f00aa1dec6e9872d006e35b23bdc2631b3608bc020818303e207e407e830f0272075c3bd837505b11dee1fe8381072236e46b6828f0ef5320e24d8e210126147c290918b0842108c6cd8555008a01741178cd1005a1cb46e9837521bd1cb61fe86f901ee1cb2573c42b0a36147c28e852119063234272840f025e047c0c18e15044e37b457382eb1ba513be27784ed2209322e28f85211b5a462c71e4b5181fa0b7a572cae509363932572c0ab0c0a39545728e250ad210343e6872b0b862d4433584d71916336c66fc4330b51322e28d852101ca11f25a8c0ab0c0a39545728e250ad210343e6872b0a36147c64586751be6060c27284430a36147c05586051caa2b947128569081a1f343958c8b0cea37cc0c184e50ce62d4421b8605015639542b485c31c8a389420687cd0e56169c66d87d30e861f2c3938e35009a494420b8459094e4c4403c80d702d2450c3b24c8b8c0a38945a885c30ad216a2644c44309c92d4628d851f085610cc272818119b52b9601c8e248b87147c29085830b0236948c58e3487c311743f785c2815718140f881f9093e35446a681d301262b945a88d470ad6)) (q (ReplayFast.packedGroup 6 0x1e1c11f8ae31b65056e2e48a9680a733bc6b280af085a011c2b5859d000e00d420587cd0e5616a42d387130cd61f4c3a187cb0fe61c9c27580ed0c3a14440298cb9009a49446ea84172622176c0ad815f094a49dc059885710c21dd441684f10c06122a275c499009e3464275859d000e00d4057842d0ad6102c3e98787006a35ec29ec2ff048113ae12e8df089131c543b5433184ba013a131cd81038635a20d9c1b31ac20c146e741b385e60bbc6b4404f8b3a013c0038cf0809f36940578d9b085a06cc2b5840b0f961fcc3ea804f1b46098c6788da109d24d0c97a404f9b360cc421580af07f615ac0d9840b0f9e20f43e9875f0f961e8c28f851d080644bc6c7823308fe098c28884991b4a36b417b85ff009d0cc60578d9b0ad606cc2168d9b0a3e1474201912f1b1e098c28d84991b5a0bdc2ff9177232a056443942638a3e147407680eb1b46344c6c741b3807e356a086c22d10aa44dc43140f1805e4c02057c0af01e103d608584a0809f20948ca91770c560b1c0d981bb009e141c56a40f18a3e148407a40af8b3a02bc3f840bb8a3e14843bd40af815e0434418826325b602ec12e8808815f03b407580f115ce186405740bb9b3e10040868831006215b41208783107a1e143e8851b0a3e4b6c6ce880902b20cc421584e50cd61a5464580bb0c510cc62058d9a84c70b8c185830505fe0bcc6458809015e183c34a91510a3e148441a41458ada0bfc96d80051b9904363638ad681e3147c28e80e901da125c57340bb8a3e14742fe85ff15ce44bc057404980764d72023c59d0af6160c2c0804710621d2402486ab017620242d0849f191502ee3a48b4e8093160c2c0804710620cc46cf814505fe098c40440478b02160c2ce87f10b02160c05d8c8b0fea10cc01983310afe14cc29d851105ee102c3e587d30fe61d7c3a180af15522b9c02380ed0912044c24581930091011e2c185810176322c19882f7015e2aa457387f5086600cc299840b0f961fcc29d810d0916057c2c085830fea02ec6458331021a011c0ad85110afe14ec21980330a66102c3e587f305ee02bc5548ae7091212bc401877509d6170a057c51f0a422032023c433006614cc20587cb0a7a14fc0238725015e4c4205dc5810b061fd421980330a6614ec24f80bb0932102c2e18ae70f9603b43f9848b09d203c2024c07b00f2082c02480470ee612ba2d0c33106020512198c7f518c200f429983310b02160c2d08c8b0d2a320c20587d30f0e21c2641c5810b060cc4219805310611686630803d028a14cc2d04c618b02160c299859d0d56051424f803f1916168698185330a7616849594c578076045a5a7c2631b3d20d6701918b1b2d20366eb918b1b1d0cc62c18581101220d4554880d10622b9457380ed06612b9e28f85211b46462c7194ae58b3a16f2406c80d01762b9429987f525fe2b94299887184820512406c181101920d643880bb106a2b9601d8144906b20d40a243318a660cc43fa483590e202ec2c18581101214cc2bd851f0a4209043c2874115ca462c3638cbd02c620d2572c5830b02202443880bb1bae03ac57292db10612b962c1858115af097c6cf48718b0616042ce810b0fe3001c3f848358a3e148421091330856011403c48318a3e148466a918b1979203624f859d028a160c2c088090a6614ec378851b0a3e1bfc645869d0cea139421587f5007e4652404c51f0a4237bc8c58d928fe3147c29093588fcb15342e947778f4e1ce23b4c62b007e464a0a2c51f0a420512374c51f0a424d4a364c04b252916f600385bc8d57001c674467386c619b60b491a707e114962928b6a8b7b33ec68545bba3f6457a2bec3512471150e00f81388a4b325c2818c9c89df0adc12e82b2895303f409c445981ee0b22229c4330811104e219930c87c314ec31441bd86320f8a0dbc5c9051105162c1858101eb356c8c58d7081e7086c38e83f52246461a055c77701b5014e28d851f088600260c484e4800f181428f81f103f2144429080ab000e35446a681d31aae0ff404985691a8e00e420687cb0fa61f343d387d50e861d3439580bb0012114c2a185bb0b7a014c6a4918b0d8e34cc65a804b08661f94392915f00f209340a1866d0cea19cc3b4816880a7355c6a88d470ad200e420687cb0faa024c0f881f903a6002422985bd0b76150c22780bb0e4e0ff428f851d085a116c4048053082e318402684431969014e2168569007210343e584130e4a051405d8569007210343e6872b0f9e204c28f85110a3a353c201912f1a7603cc029865122bd014e25688030ffa1dd441781bd0a4a142a004c0bb0ad200e420687cf107a1f2c39383fd0a3e144428e84e909da353c201912f1a7608cc2ff80090cda19cc41485bb088e20c440080f5095212b42168053082903d628d851f0a4231ec2818b4e8177147c29085830b0234cc8c58d48801317fc31482f51a5d001e57280ab0c0a126c00483f90ad600e400380bb1c82392c2fe840d0f9603c4414822d1aed03c628f85210b0616046d0918b1c6102ee01c86050ad60fe424d851f0a22148404981b71ca203c4219887101761f2c3e987cd0e4e1e9c3ea87430e9a1cac22984510fca13b407a8e332316368c2c1804b2292092c94985a90b4e194c2ee813f0ce613ba07ac581009a116407a41b780724bd43ef840c81e3) (ReplayFast.packedGroup 6 0x152c2f64bf58ca22fd2974c55725d14d9e2d18eef217f42fc21790b6a6cb040c1c982d8a6c7018421251958ca2103c8ca84ae8b97172c1435361813a08129afc21d024e0ddc8b881d5010201f40ce819f005208e41904875828e21d29aec2cb24f24d6e0f9834e987704fc61d535982760d4a43ac503032621d29aac5cb0509200640087c4a69701640ab53498c6e186a9a3c91512261592920c40f0a5a49048ec5345803610929a1c20d07860fc288ac36522294cbe2aa855b0bd94c361b18226a607100c2008d1b12354c069808afd076a2dfa980c3c307622c0297fc1a9050d4bce37b86fd05ae4b7e96f8352a5d315742f652df83e60eb296dc47f25014b5e2e285d2a58708d411c834ca57b1bdc37786dca56716242db52ab961a0f2c5eb519fa33e059a8f8c3630cd9215e42b91f08cdb084c336529586da093c94a529f8b46363a336c10f078619b294ac2cf06994a261ae8b92a4f70da4955492b87622e7a45ac239080618642b248b3916622d42b24929925224ac2b249239242248c2b25277859e0d3a6c7c35f1b1d19fe32a81470dee1bf43fe87ad0cfd3fe67fc842f1fe5215e32887fb10ae19f2915c0b30fd519fe256922b08fe0ae430d467b8cfe1b7c33d50bb9dbe42ec21990b0a4d7026c143526983e612f292ec0bd0fd7051c3f54789a14a42bc84f901521861e2492947998f324a7a371c859109e188437147eb881e19543f5524b86d20d9453b523587962c2a6f0c3791bc1487e1c88284a42f1c5429640d1803e00640684f658596442a729c15506a514a60a384ac83930724294487390e63d9490b900283bf077c72946e38d9a1b8c33c521785ee0c2c7e54e299c52430a3f5c7eb08bd48361b4835d18814446888816c991b141c1e58c8ca3ff0db419551f18282475a8f4c2cb24f1479e0f98352867304fc19c51e5878236e23d7c7150f5d475e20791c78ca212ba3d7c2150f5d3d9e38c852c8a4f1c642934f6590e63d9a462c8c51ec9450e2d19142a32b079422f47af8f5e0cea8c9c43308623faa8c6c03f08190b4619382d107bd03e607c8156a2fb168c5f75173873a08128a1c71922672d64296512fa42e05a2893c103040944561e18c8ca21b0da453a510180623334218804d222543e60aa8350a1e732943be50f18032022a861c587268938e60818e38900f201c3df4e75806e443497b41df9cea39fc1798eb282df0e44193416b82de077c0b54fd386161daa7e3d15f23f610127bfc39107bd3df6220847c9ecb3fec7b282f71f8d3bc638a87b89dcb06b41d6407ba25a01ea72cc65321f21b82729ce751d25380638b82131c01393e1098e4b87e24b5c33e4e479dca3bc42168edc9c83019425c84269c730e4c16f4e338e2a38c610a852c97370d941ab8b9a9bf33f446fc8e848f271e4c1254e298f1a1f6488a4db9843636e269bc00f1a6d383e02693108fbb10bc9884435881e10d425787fb0fb9380e1b48bb49c030cec95283f09bf310bc7e94df786be29e26f0c6ef0dfa19042d8869c9bb70e5c1444dd784361ee26e7c40f095d373607e82dc9b8703e409c4c8da30e448c6464db98e3a47e46464da9a1e201da576c4d315d9368e2d08b849b43012c9884d9f8202125a6cec12f06551ee63dc852c9b2f093c1a84d93849e33026c7c6530cf9361689684089aa745f42964d5190b221026a6c7d108a52ea61e283b1175134e6049872c9a6f005c0454777806610cc02592f10eee01da698c14123e1348e02e8424859317fc07582c89a3303ac301486580622192396c2330e59345610a924a99f708448f34cd38ad2334a678c03b257933a62ee8df88dc3084493543bd877a1b8256ac58915a920d610788348a7b00ec29e40e38886038a66fc039081914ae1e7852a94c7054453148558cce215266bc3c7237d33360189332998305349a442c3807e0b0a65ec3bf2511325e10691c69447088451148638462218a646c71d2185013e0278da899130f6c1f181a10759114e2b584528ed715cc3b54c838ad64b0a630c5890b161c1a613c2e725bd0ce63298338969f155c2a785b695cf01942114ad783e607ac0e94ad58b8a15d42b24abb8b22109254bc0610409298e12a835092c303ac20b48c78b06092a462c8c505ea0bcc7ce48c59efa0c2c835487390e641c41858f7e90e70bd41798fa48003016c6fa8dc11bbe0a341c1832f00012196432807490e3488416f4861842605a242ac49924f520d628185289063231446385649023083410b821313c1203627486f90a1a20443fb47f58bb602cc3e287c30eaa1fbc42191d701b51fc6107871d184d1dee38685f48ee702cc2ed845e8ed700fc55d47498d6e0b2c1e983a903e60d2a326c35f06ba2bc2306c71524ed180e2ff82c68b87146c28e8c67168a141c63645a18e2a08544b092808aff0c2c17b8d608a7f0c4416e451181da03ac6ed44f18a3e1474306849689d70ebc0e8433181da4aa2029c59d0b7a014c2bc8d6d0ada126471080ed0076342c9978dff0db60cc420b82e305fe0bcc6f68a631ba51296307864c882f00ec880824086630704712415fa29a0462029c59d0b7a014c27580af085a15ac023803d01da102c3e987cd0ebe1e1c395853d0b52057c08983670231057e67781c11b01014e27580af085a15ac2ce8053007e0cc467f800701da102c99787d31bd2)))) (q (q (q (ReplayFast.packedGroup 6 0x1212a16c093089d50ae0e0850aa853145428b80ed090d509e22787d5101d509630382c6a32700b403b44138b06012c3e584130f4e4922257cf67181a12ba862c3e70cba1c1a820c067284d196e32d869ca07b431412d4f7ba84a0c2c17a8f7a9ff340f482084311d413c9e78482f51e4d3a2e74591931ff1509e2cc84249d173a44744842d1d1550967b182f71f89185691082da8c17185430887068c13182c3048706a8471adc1d65421842e44f2a0fc12302664622a0ec21707660fca8a7c0bd229d1e7e38e879ea24b168c61486e70cf9195e32c86570ac91d5e38d880b0eae4492a0dc3f503ca1f043b192468dc3085c1ae8c230dc1506661181688f37085c3cd54178ca219f23cdc79b01b5505632e8d92a38f05048e352478422491a8d3d1a72715504e38c92848c1b1c541b2860ca8230da4890540f843e074aa06c3d124d9502e09881d8a81310849bc94078b2a1c1aa02c0bd27e9500e63085b6a80308d41594e4f84ba393a9ffc2171ce101860308422a7fb177461453fb842e0fca9f2c5a30bba4f9433b53f9842e1c6c3fa83f2a7ef1774151879d18514fd62ee85f50f3a0a8a614c71318514fbe2ed87130b4617dc42088470ffa4fba9f9c14d03153b2e84c90a908663b2a088c03b02214fc613582690315499611a85590aa249929f7c7ef23294fb62d1867ca68b15649a253eba7d62e041e28bb6a7d70f041e48c0ea7d3176c738491582520752489c913122a00a29f3c5490aa6174a9f2cd510bed4f8e5bf83b7171d497e2e385d2a3a318ec34e4e4f84be062a3dbc7170f3f086c72741dd876609c438d85dd03ba0a840f081e324bd07763cf912b0f6e1ef41c681dd23790cc6029860482371c6c8e883ee822b15cc19840038236000c08a53e1845a012c970d2e104754f4e20093d2a7bf324c64e93dd8a0a2d8a71bc02f1c6d4a56330929486730d8419c50f98cce43e29edc6bd2389495e1ea92569a0b10c468253d98c920caa55dc46115754f5e19086db064d4f566378c690a062d229e9c5910ac9467e10a919ea7a302741ce8103035d4f3e02e8abaa60b16242f64fb59fce3d0414790389f4f15cc9824efd9dfa0a447d34f179f6a0a341498f16821b0a3c08653cd841a4f0a8d6d1ad271545ee38c917b0be94f0e9e1938aa1f71c6c10990fb10914f2e1659180a79315b4218804d22254f1e2c884610bd946b68d685f09ce34f0c8de4e699cd210b47384e739ce63a3a860c433085e43029a7c213269d215e2d1871310ad4f162618420a78746b49d051f7813247da7dacfb505223c12787c293051a3c3a72fc28d1cbd39ce7498e891cba39cc4338e82a7830a447404b8d953215cc01f8b8ca77f15bc80153bd8bfe18aa9ddc5fd0c554ee60258864955f0d7c55753b78096444a9dac2b10b95444e0189113048101ee204803300f51e56048828f0f294e8e38d8ae1237d4e76220826c966f2cdc1e383b5173d2cde58183b3166d28b61068a2c9bef49ec6fb8a869887064c0c88c4294c329849ce4b3da7462c341d98b3c94c30da45304c298b4617da466c21b04262332326c64d18520da455a4e039c0629f28b7c213041a29924bed16f12f9480e3579202a76723d428189c8a6931bdc37e9348a7171c6c1fa52a18ae64a828b7c3692715149e293916f0be54ec661e835d15dd3d3e2178f4ea75f08d413652e9826a0caa961c71923e905b60b6927787ae4e5a0b6c2b50b8a1c1437b87030dde03940b6846d265e4ba49c385ed15aa4eba919c21b23f31c74919416d88f20ad41aa837906da0ddc536846d08ee05b48ecc71d1c9f47e4890416d8baa49dc38b83f50f821f143e187630fde210c2fa8c6f187a2d8c5e78aef17da3214329813f078e4764727843102d92cee9618b3b07662c2a2f8c71b0be14ebe2c9826ca75b18f434e53ab8b06486a9d4c71b274f17c49d2d1ad23794e8e1e383b517494b0e1e383b5174549de5e88b65078e2fbc64d91ed16c92c8e1b692c302aa43e493b8b229ceb0a3c73a52ffa3024bfc8b553a18e3617d2536c21b0426083453644f38d4a064c28284f2a73f1bdc0d2912707594e7659a835d14e130fe109820d14e130a63268c3e95872b0c1ae8c2892fb25f446a539b8af212926a9c7150c1b354c30650e383e607ec04f90e29a2b064c68a539980aa09329cbc13503b110d603985a30ca2050421a49ff876e0f2c4ff539586ca4d0a9c9cf8320a20bcc7e75391843614b23dcc7150ca21ee292ad25506c60d944fb5255844e0da44f24a1ba4aa0d941af8a1aa4ab4954113535b828e079a725c2cb26b60ea2516c65306be392a4f3ca2d06d2279a516c9f706ba28b26ebc7171bad4e3e20e8068a71b08341e18e4a88b317fc22c4a6186be2982555c35f15554e2e1af88b892fb0d744be47998a0e1e62893c7050e0603fc89352e3a5c61f129c4c71b07e14e1e2ac855f0bd94e1638b83f0a7071e9c8a453818c1e0b72725c7171c954dfe0608068a6fb0d7c55b4e4f8e2e393a9bdcc7506d22b3a61cc6510ca630e2603cc0f1812140460353798b2210829b4c54926d14dde00d8017001a09548728068a6eb41fc7c182f720a14dce566836918e130b60a0813f1859431e863822706d222da9b8c3b107860f145a0466d828219b29b7c36906ca2a6a9b6c36518654dae38b871b18e94ace2ba92b2a6d3) (ReplayFast.packedGroup 6 0x38960ce812103a905be0b7832a9c3b08749374e178d1a1c8a709ce13060e2e72709ce131ed20bc47ae4e1385de0c247e64e0b896212826fec5950cce4b3a0e4c20f0a0607226f9c71f23a10af67bd82bc9bd717142e387069bcf0d148b94dd18dd6186a6d7c54b1b5d2fe632a81412222477255bcab706ba2fe231cc62f0c7215925fcc35715492ade5fc8363156d02a604980a882bf03ac0af4dbf8432485a3c9c5ff05d61e4a6dbd19b000535ae3338e528b7710cc2dd8452857b0af47fa4483809a0ffc393872509064ada6a1c59904ba442c12d4d07802e003c9644ccf8aaa15342db4caba6121e12613c2f5060e0c2c7bc4b9d973a0bcc182905a973b3e441768f8096e708345b8d38b0f86210c38d91f296df19449f64b59876a46fa53cc35d278524461ae91a292174dc496048758fa61032434c51f244920be91082e09007093c1a9478187260b823bac57126751dce9068af48e5315cc66f45ef8e261f042f787c28c4b07cc1d446018e22064c28281ca8b6302cc95145a5842e02cc8a987728b0b47ec22945538e2a21d229dc04b0ad610cc98842838506026c9b044ad8bba1c645ac941287d71c648a2941282d705ac1c3c213184503de07b9424869f15b411e42cd8b5a16c42b240f981f20812163d211014d0afe2ac85510b6d0af67bd906705e63e6213ac56b277d08be01b82430f0202920dcc5530a9616da0cac2372801058632e834e82230b341a540ef983e0742028cd6b07ce0af46f980511a0e4c5401b81611a8603bc6e892fb061624445be40ef80b60f9c17980ef02222df20b0cd6b1a0e00dc98a8df300a20af402d822f07ca0f9c91c8dd101de04444858b7d057e0b9c6f5826904ce389c667804b0e524522088c22f05820aec123890525c103be1f383e916de0aec5b840519a0e0b8c6b58037047618946e882bd0efa1e9c0288005032a03bc07580f71a8636fc70e83e710d2242c1f48b710c4a374415e8d6b1956016c1c1838905360a6413a8dfd06320c7c6f58e2b0ae209342c285871c2612c45ca84ad10061ff43ba83eb105d01463be87a31ad600dc98a83e710d2242c1f48b710c4a374417182bd00b608bc65582c727c21c9430185370a761aa43008ccf01720144715826704d637ac7138dab1b6e0e0c0888dfd063e350a088c77f0e561e0c3d983870536044461385a502c21c6c88241118e2e0da441d811103721dd2434c6251ba20b8c15e8d6b00b60b041978deb10d237f418c8d4307ba00ec98a8a7907fa385a53ccd6b00b64f841338cce90d30af41c18dbe8c4b0b8c15e8d6b012e00dc4348d43061e0c4c87b83171bd637f42fd8e2b0ae208ec3c1883d14f20edc1af862494f30b8c1f383b5076e2bfc312812706d229e2434c3e707ca4b1470e83ff1ad6025c01b931505c6016c07693e1199e09ac13392ef1bd62dcc93d811110d206fc97c8e2a96e70f9c1f292c51c3a0ffc6b5805b012e00dc171931501da4f84667891104ce09ac15e86f30e021a7418a863d1bfa0edc5ce491187ce0f949628e1d07fe35ac02d8097006e4c5407693e1199e08ec3c2875d04ce37ac1ae8c56857b35ac02d822f07ca0f9c1f48e0b057a350c1ee803b262a37cc5b98911048e379c171823b0efa1c9407580ed1ba24b1470e4de7857a37cc6a18d6b07ca2dfc1798de6857b382c6b5805b045e0f941f383e91be62dcc48882471a0e4c5401b8e2524722dfc6e882bd05ce1c946f5877d04d24bbc8684e259c160f946f98e2506ba0d7c53d84db174d3896705805b07d20f946f98b73048e341c98a822f1ad600dc48882e304761df43928143021637ac1bb837914f62e9c10987172831382e1f283e7172237ce6b58dab266136fe6d58db69b4b0d745424d8187ca0f9c18782d89a3f084c10b89f299b7178492e47bf880a464466947938b060cbc2d488330f4e1e8c1268005058d08c611880910e49056e6c08e251a3e00dc0ad857321a21e143e88cde82b708b43df8e2507f200fc2b98e4d1b7e336c7228d1f02b6001c0498793081246ac025833104c236926dfc5211b7e38d428f93509b7f1efc6df833100aa18140238e4d1c4a15cc6548fa70f961f343d3872b049a16a41ad82671be536fe68f815b8f7e15dc14782931b7e056c7054e4d9c4a10ac7268cdb0dd238d4216826b0c093936215851f0a4210cc217860510d638d23dfc7bf1b7e0a3c68f47bf9caa15c43df803b0616347c71291eb19bd1efe72a8e4d0c0a17242b88ddd0d8a347c71287bf060209a46f947bf8f7e1cbc66f513999be46449dd50f38ae2214c9dd4e4d8b3a001c68f4ddd8aea174a3c9c0ed01d61e4a3dfc5ff0bfa1e4e6ee8aa91c991b8e388836522721f0437187be84f343cc29a85330f2609e2879d0d121e61df429c879104f143ce87990d08c7f504c891938a8c6318fc3188564a8870fa42f4870690d7163421041a78356069a366c86b0d99510635c84fe9c3f50a470f543f835a1b041d4486b90d61f1c1f941a7834e00a272cc3611cb1481690283f0a87b1ad427e543b8b1a12f235cc6b90d7a1592a1cd3e71b2150de2b78cde8cbf162c32f8564a5a307043f184559026142a21fc43f25a1026628c85150132170422a5435808206040455433a85e387a62ac5190a2e144c62a84d118f550b628c8515285950c62ff82f5058950be2fe85150a2e)) (q (ReplayFast.packedGroup 6 0x202a21ac2bb01ea120485d8434890303d415d88ad0166120421a89d4890303d415d88ad064a23546139111139a007400a8401097e13444e289ab011601cc20789cb1dbd10d607a832511aa309c88889cd0802100c38e8db912fa431c68d9139138a345447c42bb81ea11e415d89d4882310442409118857703d42b0854f0aba155c15d8928864b03d42b0854f0aba155c49480f509aa275415dc71d2722209c3e3821b07e6043e07a8c2707820f1c113913911f103d621a84c50576043c07a8c270cee227c3db836512ae44e4192891a8cef19dc07a82bb021e10d42628c27222226f41118373010a4fcc094812f11d649744ab467781ea0aec0878435098a4d9c4b9460d92da01cc44744358c1a100420184351a360aec087897d0802100c68d87152722207c42c86770c3a1284085867b1172234c94f88be8cf7086c20084031a361c54946813b027e12f4a24864f1bad19de33c867b0ca65122306c4c1086b0aec08780f50ac2153c2ae8557106213944e187151c662084421846923e626b215dc55d0aae03d426a854f0ac212fc41884d11332270c2d182bb003a005423c808a8577309c26a84d1097e26645a7911108f2227c77580731dcd043e07a8c270802100c85e89bf1a3613144bb88cf06c2466c4e993bf057623cc087876710be19f42d18434821f131446782090802100c68d8977027e309c0b4810b021e257432484a0857725dc88889c70a2a42f42b080272272257416e9257131e1abc15d883b0f620ce221ac4c113410c9638a9285104e1f1c324812f1caa44841af91b906aa0ebc1e3832511ca0b2c47040f581ea136426a860d1342183461380f509aa19dc2018765086a25723b2c3650ca223cc8df938c8cef183407a84d9184e44e4a0c861d09aa25744d086510e2e0d9433c885d1086274c9df8c288c1b03d461387150eca18349c8881f10b2232c47388df2832187433b85a312bd239e38a9391104e1f1c10d836507e9232e38a9391104e1f1c88888cb272a2562465c7152722206c3f4881f0ffa140c88a88cb125e43d44aa91950bb6257a465c21b288e450c4af460d8eca136488889531336183492e88e68c1b13643b28953080604a4250861d043618323b2c403086b192409784a087e3100406240f58946309c3b280f507e2233c21a848988ee139221ac8b1110210d42b0854f0aba155c6094435a222232c45885610a9e15742ab8489078e22ca1f8c4a3086a03d607a87630f820da438b923a81eb309c1f886490282100c1b480f510c1215e05980b111d243d446d43f187e21d9400a80270272215c4ae90c72899215e20184a109a218744a9885708f2222a42bd1d712aa43d449793e512bd1d961f88c27227222dc8638141184e44e4a26895d09a2254c3b29247111611cc4af885712a91d964a987650ece210c42f895f0e264492a26c14108061c5410a8d53251a187407a51398806192489c43f185c6431c1f8944d119e15842a7855d0aae4794459544d87e2128c21acc2709a210d2461d0f5118510d645f9111003a005423c808b169e10d423588c2a4bb140c88a4c13814622ca1f8c14106ce194438b821307e24974609544b930201cc449525d86ce1d8c42c8169061219e21f8c2130e2e0d9c20183f10ce61f04085885924ba19e29f2c71327c9407e80f82f5209951264b685a312f5511e2ee895ea88b0f141e48906a87b096c13654198252506290ec21b243950964cd8e5311cd49062f09240a6cf0d7c3db525d8c3a12828dfc5a313a542f620084030ca2194c8df50bb915a26e4058925c9dc3145c28a89bc886b100420190bb1dd6103c21a89cb217a01cc4548ee1115942f6200840311aa234c770c5a326ce13a485e49cb8802100c77184e91dc110d645089cb119610d44e64eeb8ac2153c2ae85570802100c41889c5113e270c4de80730b463bac9b350bb8ac2153c2ae85572176103c41889c5113e270c03985a31dcd42ee20090baa3af01cc05982110282475c8da87fea73302cc0589398a833100c25054018802100c4b88d1b135946ae200840323554fb638e871113ad18061e58600818b031423353e18e221e6a9dfc5db0bba4e664d990f5127d4dc614383a4a6c3208c41a53518f961ca299dc5dd136d40c67ee9031051e3cda0e5c0a303954cc60fc870699cb00fc2b98ce4a62b134c4ae4ce599ca1be2984c65d06994bee3d39216a5f31f543e58cde8e5f1cbc20252e183420e92399c5730e654b0616e832d04991896165834d06961bd431244138826114a93cc56f2621497687a89449b0b361403c522589d24b3290bc5872731484687089baa347141c28091a2a3f7177496151eb804615748eec28712c54646201943ca28b086406c4c278a9e15742e948fba28a464447d4b9d984e2e728e8c401080604fc0a091bf92ee346c4df51ab911e346c44f51a39106394c450519ba336275438c89daa3371c4c38a89d2a323275c28189ce9cbf399472f8e5ca2e740047e482eb1fb13c9e7938f58a2a7176c9615145a28a141428389c6a28b23cc28088eea27304d4250512385960c8a775c4e91dd544462019336a1eb17ac20080cf08cd3dee0f981eb03a9395638e928722465072729c1a32461393621890b29c8b1bdc2334e35a4f21adc18b86dc9c57033c87a4127843a049c0ea416185960582713c56f2271) (ReplayFast.packedGroup 6 0x4e9a0cbc0f50cba15842a7855d0aae007415a89d7127e0ef4491416793a601b410a899302ce264c89c88f7076a47e20b3c9df076e47e20aec35d12ed03761d991f8815715842a7855d0aae248c49388ff0e3a17748994015802a009e26b80f4803b1c7c9d6401580da0d5407a80230aba100c15b835d01560574306824f0f624c240f981fb05720a2415986f709fa512c109801511521c6c44383b31142496c88f4015842643d4013801d00460054039899713520a7428c80b30e36079c3e2941d122502ae10990f50802100c05580dd2356065c3b394011a36059a0cbd0f5131225cc4d689c30e361fd4a0e930281bb02ac87a80dd1126261420785a513250376055821321ea03744b8888f02cf02cc0cb80da81bb43d400e801502b2022c07a8561004e093c3d8930903e607ac15c82df01ba100444d840f1dbe48c44e588a081bb050428b821321ea0fdc3f487fb01ba1d4c41087c3250e059c39a819b03c60fcc8de86df1b9e26da0f1c3b70766078c4dd91af13bd078e8c8891e82cf03d4269939881bb0fdc3da821321ea036c06e80b3136e078c0b387630f822d648de8857075e075a0f1c0b303c6084c87a810b0716215c0df8cbd223e26ec88889ae871707441d783d707161a9c90843f7842643d43b0874f0f7a059c06d810b016626dc5ac91bd09d6215a055c21321ea1004201898112da225c4cb8d1b0a3202cc4cc829d028202aa14fc433208d0a760cd81912849065e10980f50e9e1d4c410928712ee13244b9851702821cd40cd819112ea394c470406d80da0d7414f8197056e43d44b8897b111e084c07a871b053a25dc94288210ea6036c26b860c853b223c07a84c912e60a742d2840f09ba25b214ec0f509ba18320cbc35d00da0ad4498897b08da25c410980f5032e134c4bb41978e3617848fa406d86c601b40cb888b08da222c15a89550802100c68d89571116084c497806f12ba1c74920847712a5065e07a8355053e134c07a82cb2612093c0b081f30cba4d7420191a5032e273c4e3829d11f623bc1e59184832f03d432e935d05964c24127816103e604ec20191a50802346c7708213032e275c14e88ad11e50a76011855d115d065e07a865d26ba4fb49c880f505964c24127816103e6209c3e380230aba0a1c1d283af237101b607a829f06c6084c0ac8355053a01b4418845701a603d420084031a36007400a895712be19ec38d8197108e17dc2ce819900d6022c06d84dd0ea6257441092848333093c136419781ea208c3f79413235e257426e895280db0a7414f836306aa01b407a82cb2612091432e935d00de4fb40cb9285103644ac8a78949245e23fa0cbc0f50cba4d749f682cb261209142b0854f0aba155c49f89d7229e44ac3de9421124501be26980f480db24bc47280f5080646942008d1b1dc2255c0a0895910ba064c0cb819911be01b460a87a110461dea036c38101ea09bc4b1806d10421dea036c9650bc221ec1fb87530fda22e44ae9243245e4554405879700da01bc39848b981ea13744a991af12bd217610980f50e6a206c3bdd28526290a7614f836306aa1dec20191a50802346c770821310ba24bc4ab89550282239414e818d0e6a206c3a788b8853b239407a88d503f61ec4122829d11961f12472c71b12bd0a769fd829d11961e8214ec3af053a09bc8b1944512c92356200846712be175437b871b11aa1e843e282a127f609bc1d783aa91ab257c38d88cb90461d5445cd39110162574039846f12a5217607a80230802058416581f303f64c2445c885d08cd22e607a82cb02c207cc09d865d26ba100c8d284011a363b8410980230aba26bc4dd88ad11d222be1e89370915b064c990477b81ea43d4456429f86c6084c1ae835501ea0a7c87a877b016625c4456c83112a91dee1ae821306c60a7c3bd82b5111d22261e8821f22c1217e35b83d310311dee1ae821306c60a7c1aa80f50ef620c6165824f26111dee1ae821306c60a7c15a888a853f0d5407a88310cba1dec14f935d125e222c05e846d12a91dee05680f50046157420080b1016624bc49c8161059622ba14fc83106aa1dec41880ad06aa03d4011855d08020a7c456888911160584165885f115f07cc23386f7239522b607a846d10be134c49f485f81ea02f426989b28ef703d4011894912ca22bc05e8161059626ec0f9885f26110a7e418835501ea008c3bd829f12be250c0b082cb017a07cc98489b710bf0fc442ec6f7276a0eb23bdc0f50cba02b420088891116468c8c280bd075e226c7228e4a853f20c420191a506aa0a7c49d850108da0c948c3882110861dea14fc403234a02f42ee829f12b214048bd429f8bba100c8d280f502c20b2c0f99309048a11b44d78501230e461440d83af22560e94137829e906324c44a580b1017a223c4b883f108e625ec2ea816d27da47d44bb47b18cba0d423a4c3d3004615743a493cb049e0a1a351c0331b091a8635186a11055049e0d08561004e0f5492b812705b91d9e20084031312346c4b447658dea1b72192c325267624e233dc95f0bb6255233bc7130b463962240c213271510d67878efc864b176c2f08942857743d48f5410f9db23b8c2168eee81eb03d42b0854f0aba155c15d810f12510aee07a832511aa0aec4568211090226e487a8945086a275426889db135646f403987c50eaa))) (q (q (ReplayFast.packedGroup 6 0xcd43e281e7027e0ccc4599051010a09a475590590ada2192150c027053208e411a8d6b1232144c2b185510abe15648dc87c503ce04ec0a0834b06e622ca0eec71d066902e605a802704e202e411c82370aba46044718027047208dc2ae918123da264205cc239046e15748c0802704e219ea05ac0b5124202e405a802703ba23644928b590f7a44ac60a822b88da245a0eec239046e15748c0802711b2221436f8191016246e48dd87bc817302d411c82370aba460448740b5847208dc2ae9181004e02d44c686df09d646e43de912b182a11b44c140b5846e15841dd8fb304724074275855d004e0e3443e89d119ae17740ee87bd0d5a1aa489582a1017202d4115902305ce0b044ad438d8776083c0c891b90f7a1ed41c686e508da009c8dc87bd2256305473889b48ac323c41d98561046e009c47a8235200a177443c82671d3e46e40ee804b0f7a1ab4354822b225602d41504561846e3ecc11c901d0aba408c17388dd05831924191422b846e3ecc11c901d046a4014115826904ce40e474f85830ada00c43bc882b0e621e2c160924889d7009c22fc297056d0e9617a903a832b193c9ac415d843a245206ec0391b19009e27582b5004e03744e884eb0b4a26c42ed815d27fe228a0aec0dd004e13ac1d783a5131a0ecc49040dd89d60ad410d91f902ba13ac0ca821b075e0e9444880dd1109065610d8f6710421c64275863f23f20d541d783a508be210c3a982350bb643842fb806b0b3a09b20aec8a709d6009c11c856102ba0e944e483af230a0654280925713b9158610c860d23f1117e2d28658866b0e2419a83372209103ea1183d8853b1c44a104195a7662742013c47909d611d426a801b00264b2437085a5046a0a741368355081e009c4da88d1016601cc22f84d313b1009e2d280271182085c38d938b00e61f0c3cd8843015a06542ea93a0804f085c38d8026881f13ac23a801b0026135496482350dc20a7413683550b4a26544d285db042e4f0a14ec5a50472154411a85590b3a16dc134930909921a4414e8995134a22f44b5835d16b50a762d2829d136a23444bc89c1042e01cc1ae840f17f10a762d2856111820a744b745618b4a02cc2ed856104724fe41d783b307820e94191894c8dc3169411c82351132229c44a887f0bb6084c370826d24ca167498491ad06ba2232370c5db06aa46b49c585a30f8222ac3fe8375099222348f0889c8dbf1b7c46c83b5121d1b7e1d9867b878e238a33cc2172715196648b83b31305183649283b313210e9611c8237074a0e9c0fa86f7032917c60fd82b28bc3085c9f445a5819e17ac0ca45619232158c2a8855f0ab2245c48487eb268d15762a8855f0ba513ae15b84eb128211b423c8937127a155e2ed821b1ce113ae47e83b307920f04499894709d624b22a7d0ad1fca0bd482b44fd847204bc193415d835a0572275c239046e0f4c8c044cf8bca0aca22fc7170f35100e11081d2880306841ed81d887ef103c3f487fb08be1b9c6e743f185aa0eb21f7c653027e1d8c3d6885902d20ce433c810b24fd0e2e341868d0e0d0c966398b470a0a319a15dd1c31bfa47320cdc5830ada16a20cbc6590b35059e01e80ed2366102a0aec239046e1b041d640f590220fb2037ce95202210bc807406d80da3b14218909c80db10bc2168ece804f1fd49c540158336005407a85610a9e15742ab84d31245008e10991a710c1005601180270336005403782ba802b009c0ae80230336059c38d801501ea01b427088a5042e4e2c3fa8197136501b60b3871b002a220410b938b056e1fd446140238716059c07a82b500460df41bc88b7125e084c2ee8167002a4f0a011c0230aba0ad414381670e360fc42ce806d07ee11cc1928ae102ce1c6c1c5801507de4e2c66b83c90766084c45d88b711ae22c435b940c87ef059c00a819b119e4efc87d85f087e303942ae82b50a9e09b486a85d301ea19746f9438b81ea136c03783f1119e0e2c00a91e487e301bc1c58167002a47941e08213277e39c21c5c0f509a615842a7855d0aae066c49142bba3a2268400a88a5273201cc1088751248d0a7638d86e083d710c4840419b802a1e7a0b3c06d11a6084c00a806f23b2274a093ceb9085a3b02055c42f0866423200ac54f0aba174c03781270156059c00a80f511a6249c4e988a9099e0ad410d871d1386250c8fc9241078e0ecc4db88f70576264a093c06f042e02ac00a835511a6249c4e98e5523f2264c1e383c111ee257c3a48126815702ac037819a83c7119c23e419b82ce034c215847d032f43d415b40ab80de15842a7855d0aae02ac4438923056a086c8fd88fe815702ac00a806d119d02ae10d91f901ba0f041e38197056a1c6c9c888270f8e086c011855d050e066c4b191fb0155066e10d8167002a03d445d8935129e133c0b6898907e249044c24197804615740cb889323ba220a0cbd0f502ce005407a88811136229445484cf282a3d9c44f888f181a47820b3c015004e057645f806d89b603d200ac06f00da0054109836312ba253c06e8906802b01b400a815d042a0d744b480dd121900561aa80f50cba153c2ae8015003a174a055c8ff19ae236a00ac01502ce0d540368213032e16747b3882110861c6c15a80ab23f217dc1d985dd1269065e38d85610a9e15742ab898f277e065c2ce89230766) (ReplayFast.packedGroup 6 0x147c443869509ca06240ac849902be2b9401d80531c423344076804b00f21cfc3ad811303670704685415f95ca221c002851b0a3e1bfc290869509ca05640c48cf102be22e466883110c1e10c470a84230032330416e415f8ada014c023851f0a4210b48c692d908661f2c1718cd5198a1e9c211860f008a00649604005910e1a54002404f8ad63f1a002c2690e061aac02782030c0a10ac443851f0a3a15e40028d6d04c615ac20287cf1026057c0d98d13094a1b14449850c82bf10ac4478aa902bd0016443835504d2013c10187030af207c40fc81d50d561814215856d000a15b4023861d0a3e14742028fa70f961f3c3e681b3060a1fcc409872b1a26129470485a90d8a03b470284e90a1a142424381bb1aa50016215851b0a4237fc0e1830515fa2c845938b29082e0a4c1338b2b000a444c668470384d222da101c2690c0a221c171831d06221aac24c820282bf35b46b082630ad6101401e815e8407223c288856d25b2105c0e18dfe809f09a444381ff0dfe0c6c23b84d906fe0cb41a9804f056e1c0c1018aa70565013e28e851f1a261814023804f0e06080c0d882b7052e0acc12483910f1a19bc1ed87d1102a1aac36288a51132143245ccd6d19e2374a45bc10b0b79223e2158d2f1ada35ec13180ed080f00f408c914d080d170e28d851d064a170c28185011699223628e851f111a344c4478d4e9167147c290843d10d522c62b882f5277922ae2fe85ff115635ea443c2690c0a220c45788b11c5e342c00381c102160c2c25084171552221a458c8af0c0a220c28f851d231a1f4c3c39329116234a4003810b26ae15fa458c30b0b7922be6c58d6d19de001c0858867094222ae5548d60915328345028501140d229e21b859a914b15ac01e840c914733142298dd29143442401e8ab2913f1104272489d88664a4a44dc42d1f4d226671084e91c35225e3028413066122566898df089ef146c29085b508f912ae2e48ddc88b71f043e287fd0f76079c255845b09ed224e6bb84e91af502be02580ae91230504947488f9ca20c2c6bd488d8afe355c69782f51a7515fe2bf8de505e6362a445c1c31c11221e0758dd2910b186c2b248838ad215b46c548819552374a43fc3e50a361c8435b8638886b10d48028f11051e3ea2294c6550a5121f62e785d10cad190632086330ac921ee01e840690f3032406687348ed315cc3b44877964e141460d486d8bba4ea2432c10b27ad21761858f7690af4524424c32d0b52369c03c483183ee07bc0e9482b80ca2a5a405c0a323a91fee36f81d28feb1e040e947f19fd20bdc7e147ef819a00a20aec1a302b91fb69878414891703b424547eb80d200a23eec6fd0dde1a723d0c21100e61e668ab8c288c731644a034015802a18e2166c015059918c600a86308f2f0054a2046b9802a1ae232fc0150cbd069e00a81a681df00540774795802a507a3c0c015183d195e00a86568ef700548714779802a2c8a3bac01526ed1d9e00a935e8ec3005456a4751802a4a6a3a4c01525151cd600a924e8e6300548f746e1802a456a36fc01522051ab600a88768d530054436467b802a44d2336c0152251196600a90e4805300540144565802a1592163c039058e102a31fc239046a0dc4984460d8a061fc22fbc039080d16960fb93308543083c1504561875e384a2a8c0671a8513b63898b6e897b086c31f422b8e2e08aa1f8c1a507e105861b8816088bf040c3c043b9806e1dd213ac57304e90e362b6853c8713086c68f4111829e044219ac3d327950cce07e8d808583005414b802723110a863878798848f00dc3ca422b86d219b20eec35d1c0102e638b8d8e810b091c1158085004e158c2a8855f0ab213ac15082c1124a24242ee871b0172248428991b90f7a1ed494c81a3123a1abc91e882d1206194c0ee42c1846e08ac013824704e23ecc11a900509d6034c236847701ca4d148198e9f206a15cc02587dc854308e411a80850aba43640ec83530dda1bd45334247804e0a5c15b8239046e15748c08479131a264438c80270bba08ac2fa88490f8e46e2115c22b048e08e411b855d2302243c04284eb2532068c48e86af08f2248438c851303b2436401385dd0ac615442af855908da11dc48b9345268e02f42fa9213108e193c3f791af1232126c25e41dd83ba24a2123c2470772009c13884eb01a608d411b843508da11dc9a28f1705420a4c2b98f1901ca397c21793b6854311b423b9345010a08dc7db80e51d0210bc9cb8950848f009c11585dd09d6021411c82370aba460411a8479253210d44c681a308da11dc28987191316260c4bf85f5017a211c41f87ef2256488c8d78c15130e0a341488d6b1dfe3c244b384ed066e484a115c239046e15748c0860c83bb157411c863d06f20c8a0cace3306c20fbc40f40b988f213aa042c027052e0adc23c8084816b034c22f4085810a08e411b855d23021b7a042c0b9124223641078239046e15748c0890f032202d40428239046e15748c0890f1f860e2401382351f520a6414d81dd1212144c11c82350e3a46e43e287bd03ce065441641dd804e0a6414d851303b9021605c892111b2083c11c82370aba46044878191016a13ac042802723721ef4895914f045502160698513047208dc2ae9181121e009c2b185510abe156414d829905422424123871d2372)) (q (ReplayFast.packedGroup 6 0x2ee00486ab0c0a00146f688a50f9a1cac05d856b1aca4b64171826305e6372c3079150817719ac26b80051bda0024302804711da33249298408815f001407480bb001218140898331022e33c46e5810b0ada147428f8d131be203b495482630dfe07fc12283510c1e0b8c16d83911b660ffc01d80af199208b46f6918d0d8e1f2c3e98def0f4e1e1c02a90c321a209cc005411781d20014004800719fd03a600485bd000a1bfc0ff800902260cc412283510c0a02ec2b6853d05fe4aa43c280e90eba13c428882030c1e170a089c0090c0a02ec2b68113022e042c17f8cf109424b644404117822602ec00486ab000e045c1808d28822f002430280bb02261bfc00286f10d3a15b428d851d25b238bc33a8227025e04d45388aeb0a062bc2089c00519fe002430280bb0ada00146f6918d0fa61d7c00380050a3e14740e080350226045c07688951b9502ee6b681f9007a02ea0fcc0090c0a15ac057840d0f9e20f41328cb90dd235c421684450662127c0fc4445800a359400486050de2146c37f851d0d3a362c33a88ab18d631c428090d6822f0014075811705d20bdc6fd44098dd237ba132c42b001202ec08581f9066222ba0fcc0051aca02bc65c80090c0a15ac20687cd0e561f4c3af87cb0f4e011c2d486750d8e362c6b88499242e0d6c0fc40bb8012001c67740af815e35b40198444815f00242048265085602bc3558031088a02ec0259297093e38ba05dc0bb0662013494b8e2e888b0024302840904ca10ac023889708a616ec94987d30cea1112204c265085600243028005081237b2132c0090c0a00141328ded08661026229803325261f4c204880884cb002405786ab0a3603c428f84e5025e127c302804704ca121c33a83010b7635b2243c009015e1aac24f86051c5e10cc229803325261f4c222cc8b08131d0c6ea42658012181411386751c5e362c0f8c4331f4d03c600480050de21bfc24f869c815f002400286f10dfe042c1328409015e07c424c869c815f042c1328409155200243028005085602bc6f68dcb0ad603ac8bb82f31ac902be215810b04ca1024554802f00d6002430280af0e7e1d0c3ad87d3114603ac1748116815f00bc03c80f1015d07c608581f103fe01ac002818b0a36147c2724409800a00242508df1112e3882132c10b00d611fc250800500120cc40c4c24504d900261358009093e062471780051bda09941808d6c84cb09940c48cd10012127c717849b1c4217f428d851f1ada00c42b882410f0620f4314866b113d09960c48cd10012127c717849b1c4200146f6851b0a3a04a40978d6d00620c0487981bb90ee141c2808b24831306ec1328409001206240dd84ab115615bc28d81810a3e1114272866b000a07fc37f8351090e18a431182e305d61b146b080fd0f4a0b72243c8510fa250dc67741bb881213dc65c856f0376146c290804d085e121c98844f788120024255c49f1b1510260c48009093e06ec002851b0a4215cc01f918d0fa61d0c3c392d925fa0b8c18082e705f23794708840919c601342178077090f034c7be440983fe1bfc694828f1b8e0e4412f857c8313002424d849f000a146c28f8df11bf617f42b78189199211140c084e51aca19ac8c687d30f9e1e1c41e862319fe1b1411f84ab1b6506260dd842f0012127c0028dfb0ade10243e98743006606ec02680770312034c27b41898a36147c6ea8159113d00260dd8005090e128455485870012180c2bf81891bf6372c4338cfe8313180c01e8aa904ca1c0c6f28dad065e062420685731b151c0e554856f0e064b646b04703a2121f2c3d180eb0e49180e0028aa904ca34f46ab8d3b1a6615bc1978189231a34ba004c58703fe001424384a1155206ec28f81f10a3a062c38180091a7a355c65a8d3b0ade17fc21782eb081a43b43e587d30f9e1e8c3a1883d0c561b143c5860301d2125c3d2c55b1bb91e2e1b08dd480132aa4002878b199237ec6e5842f0ade1104004478b95521e2c18182e91bc91e2e554851b0a3e14743c580e901d6125c6628de50bf610bc0b1856f221236dc3e781b1107a3564535478b8f4a1e2c3ac87cb022e44240b18ce28f4b33146f2816311411e2e3d1878b0e4b17fc3928d188f17338c2178163156621ea392c56f221222843e783612569161e002848709422aa40dd83fb1bda351c7178dd3060608cc07588250b0e33440268163022e1d643928e1b0126342a2c3c0eb000a37b418181bb04ca366c2c38055065e180c3d2878b049920966a3803b1ad91c0e381803d006632d2381cd47005e33422e1cc5701d2144418a82dc890f1a4422081ff0a36147c0f893f109c9098e13184871a7a0be46a0448785fe0c146f442639aca34bc17d8d688407315c00180ed111507e66bd931f1a5d06ee4598d71116638540028def0ae600fc20687d30f0e14f496c8d490602127c71e4189a5f61f2a0b3c32f242d057e9728d6480a7010409c400584ba0012004c4050f9e20f43e9875f05ee17fc412862b03621b142e140058a36147c443800500a61a54004405380a632e46ad8005110e146c28f869509ca35b40ac815f113a18120afcd6d1ab632e40af8d71085e4a4a0afc51f0a4221aa029c05304d21812029c15f15ca15b44438053000a146c28f84990d2a13940ac818903764a4c66c8167038232c20ddc51b000a) (q (ReplayFast.packedGroup 6 0x29943008aca91932324311496d8cc2476a4b5c13f25960cea0eeca4503ba28a24b4c09d1bb5246e288891a92cf07bc0fe818a92cb027414449638aea250a4afce39040519f6389867c92bb248c1d64959918a0af40ef8e0f118a0af421781de92af163c27849558aea36449f386d90da6147213fc27f07bd254e16583de92a31494283850116bd253e35d86bf05992536092802892970c641bf48f791ee0a0a4a4c0071c75251e0bb8d36928b1b6c2bc89438b26174a4a0d2c5094124fe3608ee4927b164c36144b38966139249dc6751f7d24e62bc8daf0ba524de2e885cf0cc123f600b88fc926b09d415e493384ca13c2498c4d709b20dfa2d0c5a114411906330820486e30dc4320869c925f3f747e082f71ebd24a64948e6908663d3a496c65d06e20072255c71f0955247e48f8f0492533d147a584311ccd04260848028924f0ddc37849238b8e1aec2b2486990d2198c2b249219fd638a47d544b38966128248fcf07085a3c2a48ec531097e23ea48dc51b0941246600a87dc922f18142124915922a3e5c73e842f1f35245648a8433085a39ea48ace7908623e4a330c6650cc2159227fc1a709fd244e3298ab0921f1304334490d8512156c1704909a33e38c2347c7130e2a31ba342c6850d1e0812483c2bd03be10cc43949038cd2081247fc5c90ac923f600f815691f7080c07c81570202128247cc9e5143e4a445104417882e073c0e688ca872f0e5c04e81b691ef0e5c10148f58da61b6410248f38afa0dfc478c6890d320812477c4b7040922fe7a088bf1e711bc60f681fb0de2062a476ceb520e610bc83a48eb9cc63cb42178f2e91d343e427248e797c60d7454a48e58cea427a471ce0b09c90a7e7fc88e3053e3a8a471c42d085e3a9a460c6570d3905d60ba817f040501b603688c121291e4e33a85690f25238636e86f50b3619b246fcf7302c64092451c8a31e81237645c85d291b7091402d8445068e235e2c9856491ab130c8e141d583ea07b40ea48d38dea1bac34e48d187920f1c5a645338066012c29948cf878e2d22299c07726221ce42998ca4856315d42e482b09197055c10148c38b064042460d0a308663b1a185d07f06163e0a45fc4331cc90ac615885d2917b470c2588eca85630fa4158858f117716dc45cc65704c522de36a85108b0b161499146f99f663f947f08fc31fc6489487586f8916712e421148af9fce10cc74348ab8096160c9854185a65e1d820bbc177030a080a452c3031fd1228e33a8f4291432a3c1b48be6913b189459b489984ca096a44bcf0b0cea3c3244ac7810405224e10f81a103a5223e514835f148922365cd8b7d06be089a445ca0f06be285a443c3e31efe0c9a441c09f00511ae635c84f8910303fc0ab408b8f6201640a6808a90f74b4c11d4773a41a4df43b9487786ba30da3d8c7b106a2162c2db40498ae20122438c35f185d20de2e4921e815300dc054482f86d22b1a415c44505b920961ed8adf07bd20261d182888ff71ad40d747f18bf2125a3dfd0dd0bf2344a3d2cf011fb207047af478b8a0e14045a2476983521d6e0d280288e7f0ecc919472583da478a383c3e7029a080a381c0c9017e11f237fc21f08111bc608e812b05811ba65ce87f11ec11b7e097864306551b2624684f88d8f15cc8c646ab85820aca031c56905ea444a02fc06300be080a354c04d0862058c01780788cf70e7410146398ade467230ac0410b79182e04e82028c1315d4354925e800b00144154605800a18e2301c0050ff50e2e002838a8b87001430a45bd800a370a2c9c0051bd5161e0028e1c8aff00146f340f9800a03e20bec00502f915f6002932c85070014141453d800a20ba290c0052885147e00288708a3b0014a01451b800a182a288c0050c1113de002940889e3001481e44ab800a43120bdc00502f5121e0028c60888b00149104417800a498a204c00524dd040600281008663001436f4273800a446a132c0050b25098e002867a845f001487e4173800a05ca102c0050e0d080e002820483ff00143058d9e83f30f5c32492e88393001441584248367001411a86d10daa173c2c9856482bf00dc01a8f5e82b70da43cf4117837e0a4c11741138bfa1da2078c193039103a6018921a817700c436440af865a4ae2023cdaf15b9002601c840a800f003460c400582b602ec24f80bb01e2002405781590c0a146c28f8883093613942158007000a011c6b68d7b1b1617f43df4047800a001c05781590a3602ec078851f09ca10ac24d80090c0a220c02392d91c5e388433a85fd01d1001600380090c0a220c0028d6525b237b2003c0090176042c003800519fe02bc0ac851b017603c428f84e5085600243028883008e0d9c2d488390fa210146b683011c5d03a62d480090c0a220c41c88370fa220f42028cd31c5d02ee07484a1155211fc00486ff000a1bc434e80bb0c0a22341938883044e19d46c592d91c5d03a605780090d5602ec0b18605093203a41ac836102261b1c08b8d6d1c4215b407681b3082d045e00486050ad6229496c87cd260e35c2089c0090c0a334465c856b25b103a605d80090c0a0cc405786ab02c603a445287cb0fa61e9c3c39217071a35c43638cb881d335b4668856d0a7a1b1c3be92fb1c2902ee00486ab0c0a00146f688a50fa61e1c01e80bb094237ec554815f1b95) (ReplayFast.packedGroup 6 0xedc5d04a9d844e0da454e47fb80321fea6a1ce47218242d421890b8901302744044d419d9210cc853487190e231c269dcd3b181130ae62e835f185534ee1b28c7093a334ec4e84d3d96620d7c5a54d3b87920f1c5b34d339a660c0c1758f789a673e44174905a9a5f00f40198e769a53001410181c9019200a268fc0050406026c01448798cc24732392c8790e4932e61ab8cb88c17026c3054cb99972089a378c6f1056532e61af8bf291ef49ac47b49c981fa147a0f5c3c71971049e46889c8815707ac055812692f743640eb90d312f5242e48583be9a3729741ae8afe9a334c744f148c38b02230a366c7110d9934565e983b318a132e61e48a72873f0e7c65c4d0ba51229f2066c153019933fe258937892eb25d465e4cf18986246c91b4ae1a6de2b8411340cd819a4e3a677ca4519c70da44f54cdb8146298266cc79f142507ae84381eb1d6d26be0fd89ae99af285c1b489e295e307b43ca81d29103335c1b18af08cf7220433d4cd7844e0da45514af186ca2bc2668c219041e278257cd15914e22be44fb8cd115e133562828c9499a73f3c7d3907299a3439c56d406983ea01a2664c6350c8a1592662c433254132f61918e5706551fae04f877b0fd532e62e686c298c341046304cb581fe0b72658d2a120e532967939173051e407a622cc450e7e31c2645ce2b08f90a0614082b298db19841a84c61a1f21084573859506a1311e9788d4d0f1930de2f5847c986717ac06782b2958b0f241d98ac4984f08143028668983f19841a64c199e0218b61488fb08c4f0e740d745378c5a14dc313494d826e25322e5c2a90b95300660087c2982b14145274c1382060eaa185c30b1f9d1d6e07f82de87530e9c1d4827d0eb530369c583f50e2e326a5fccbff076e30825b7d13716dd1f962ad87e497372e6c7ef4be39f56430c7f54bc387320f6a58cc5dd0bb62c620cdc19b0c452e8e19f839304051ba6374884d860e0bb483346e99fea0bc47e2419b90a221343e8872b080a3f7c84e819b201d1ab607f86ac8ac31584374493d927a07425cdd033048e3ce25b7c03b04852d7e36a86d10c812d6ea0682e08a9315248cc4ac785be4cbc28f40ff81fe2b1a5a7c7010de61a725a6c1a3281d2d162bc85930da2174a43ac74d10e92d063cf8c089313040c07f898905b52cb638f869c96574cbc2884b25833615b490c4b2386d24c32559c26311ea021201dc03f00752ac6372920891831c7c4604a798e3e1b72320c3e70c81220e3c0888292a70cac4a98326931f00e44c7403b806e00ec77c428b83420a2a248c4910d7128a6048872c93572ac464e49a582da23d24a8c52312a125260c08948836717440d94117860a045a405c3c7101515161068544915b084c53c40ef810a03ba3bcc779260104ae1e0812a8ef30f044d246c98cce1de235dc6bb15651af630b8a288a7f1af436441ab8c1e14fa0a7c1ab09f5021e0a791ce8107185c4d5407f810601fc04384eb0051099612282648a8b145445644838a8a120a53cc5dd14f119ce109867283970f1c0e54b2187a638d22bfc3e70afd2c7618283071f11117e193845f06552b9657283c507962c9a575c30705e23f22572cb6707863082570c36315a12b7e63c836915a50d5e1ab936c95ab3f64842908b1136424255acad515460d5c55a4ad586ba0d8c5fb4acba5760d5c1b18aac958f040c1014ab385a60e9a516cbf7044e28b45934ab18e224812554c3a30d852a9e4a08328851702741454a97976a0d945c04a8f976a0d7c5c94a89a4964c3454349db95060da45e849c193b62702434c8690409271e09589c68dbf1b7c5c743bf97524f8a150c3bf05411b8e1e286e294f7449c16c49c7938e2e22533c79f176128a61ca82da941f2e241138da314ed2816272849b1a3524f60d1893c8dff0f8c37f83da93bf141c5ec49dd86aa1e7a4edcb0307862e024eccb0f07962f6204ac3b501291b7e1e58afc86f70dec36f49d78f3e2f424eac79f150505a693a816893a72a241db8a7a93a348d45e949cf876e2e8a4e6c121026200a24e5ca890796297249ec1f70b4a068449e49c9976e0f2c581412b878a0f0c588411d8256047401449c7971e323457e440f881e0f8a07bced701ee3ab24e2c3130695261e3c0898684cb016c13249c38f3e2e224e0cdb9176126fe56b8133135d26f65cb8bc319b62eea449c89307b51e2e762907302c63e2a192c3250f162d342818c6c93770e8410149b9834e13ea4dbc28f1d3d26d678482911f7526ce149828d1e3926c679c8fdf051e40ca4d7c1f3013e19624d6c3c107922cb24c8cdab132126ae1d0810305c126a683a8eb51f9e4f2483e49a587660f1c58e49a19e563f3c147902293370eac0d2882b074d266681b8f3f051e3f924cbc49f07b9265679c8f431e7a044c7814993867e080a4c8cd671a020a3c6da48cb84e6232a4c7c03d1de5198e331859a931b027c3c081a907bd262e8128f2d051e3f42397c2750e5d26261f28202894b0c5425249878ed20f7a4c2c5731b41260e1f183df061a24fa4bec3c712f92606026804b202122ce00288b30405196e469865b09ed242e1e3890a92ff0e8c2d2497d87660f245a0497b80d21e024bcc3c90766311a4b8c97115a20d7c55649778a22111419449758c2e0c8a4b9cc71185e28b45a3497186ba0da4619496f95a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x150c0dd849b0fca0e942e481b724b237748d285430982042c4ac837f065a04ac536822906aa10ac23484430012463c2e583a10a9e433c3d78d690fde14942ed80a314950e861bf8341067e0e82310c25d18660ada1d2c30b025606ec2d084c109361f9421584690886110431090cf0df20e94426462186fe0cb45368355021610ac5a8833d269a00244cc8a6b0c421ebc6b487ef0a4a176c1158c7c8f5f188453686e28c4330846f34543801e150a1d8c37f0cb21e54101430b837616842348443086e18841bf90d306aa13ac3ba83eb0246042c260830b11f209f43cf8c1d18220ec42f04621837618841bf43a5851e0e9480e462183761684215843721a6110c3ba87af0e460f9c196844103620d54275849b024621bc12e82b7052e09f415489c90a9e230c1e08d8b219e32442fb87cb0f9e1e9c4098b130c422c768f2850e962740549788ed091870f046c58c911186013a437c441088610ac15b895904fa2ea400447afa1a613ac1f5cdeb024704cc0918028810f093c136808700a506ee4418be1044e10ac2348443088209b41228b1d0376093c3d78bfb1ca6334a0ddc42b07d62c4c1e78cd31b9e23940dd85c90bf221ba441c5a10882110c13690d309d604cc09182b7054a09444414c21993e141c2818c9898272c3c5df8bd1142e2f54105915297c316843f290c91b9a110c7094b2985ba304c16d4a258b92463a1f5cbe1184a28941f58c2096272c9c5948cd11625168670583550982128423f8e550b4120062e792fe8b43089c40085a10f3e08445514e55894213043df85609ca70f1c4e34e0b8886382a728cf8320f607047954a0d941a2002723c3c307822c2a705c3090882382c0ec8bfb14da2002506c227110228348a98a9c8c2f03f46e6861705b137fe15485ec8c5b18b44d044bd96162c3425e89fa92773814669862d852618b2472c8971f4e3c5c472909c912f225c49d82911bfe3fa249dc93b1f7939167a390f31e9938f67d38e871f52311c7f34e358b924bfc9054e2f9c4225ac4ea4e218f3e2e5a70ece2b056d386e1b68e0a9873176c61c4e158e421b72668c5dd19a24b0a709c4411c1538462e4920b24d632d497f4cd1842a3342081c2dd05b6040c8b14e0f80d60622705c26d1c13093c15b47718e421dc2702cf2d1f4e3c02157c2af056d380635582b6982f0dcc9f94801844e128423f84c10f3e2a8c60b8c0d10024a024d9c9b3133137f653b815b171135b612790f8963b29dc5c58b891ada2e0a545c79f19352296545822686170e246b8430986120bf66fe82fd114a3d8217ec2fd05f63da2184c30b163a3f741848f5e9aaf1bb46ab4cb199623f3a6ffc6751fcd37f617f82f906023e426fdc7cb0faa113a699cd3326e937ce37e86aa9be3098487c4113a0fe41cc7e7811320f137be2d7825704d92a2e1b48a8a94730da452f4a0d86d22a924ffc9ff14720ed45064ded83ea48526f5c19f013d266e2e383e521de266c1f383410b251af635e9365126537a671c81d29bcf282c5b485e116a937960e781cd04e5376e29787229b8f371c7fd4dd79fee38a47d64dd3802243c26bdcd7b04ea3fd42b48ff29b9f426c9938fe49b97160c0274dc79c523eba1d0c37f0e460f9c1d0835295770f9416c443b80ba10ec55d4d658dda35942ca87c89b87204c2874197832e2aca5fac8af1fbd194e3298bf49b5b10b47574d519dbe3b9c2168ed4943f12fc62049e5a13e42942178ed0912328844f28891143d248e25f923691f323e411343ad9246354416b83ac9b471b4436a851c99ab198416b91e722d52c6e96186e52261168650f85a113c91ebe58d8a5f0f5e2c9a64fccd5193d30ee5b3889118764a3a620caa70bf231020cac21503290bc67e58fe705e2400a6bbc7130be907760ee89ea84ef0e0c13b4959849e24c249ac93512b11cde39b91489aa307cc1c983528cfb168c2f98d510cf9169619f834107430e842d2820292170f944854d5998ee0f2c5a44a29805a403c8199055212e42640258a28992335dc8544009992235647f38fa91fbe3a1c8a48737001135661618d7b1b5929ce6ac84a087eb368c1fa47ef8fde29ca6dbc6cb21e536d624d87bf008626bc1a94b1996324b0a6d1c3ef0f812d9e38b870f0e3232825aecda304091fbe5b68b5d25222d9a064c0c90fdd36ce4bd813303b136be2c993c7040936b686892a10efa427480793831d892136950884d1b15090e161857104864ac4458453d81fe14f2426d2a1109935c63cf8c1d1ae22f7a648cf0325423ce2620d35706511d963768764987320449e146559872310432a8c909b4f106c3314da384ca17b26cfd0b51c5240626cdc09101a6045a456ca9b17ba302c4568bf29b1f19b436e4d8b9fbe415417a909e8c2f185c9364bf797ee2f7c55188ad18390e8610183a10eb536062f784809af709d42b8856d217113ee93484fa9ad31e7c6b44d77a14e416484e8ce51fcd3146766909b086642aa5fcc801238d0f167f292a121350ec65fc83c5076231426b8c5dd278535b610a91529ad34f0c64e45c38d6e170a6b2c6f50dfa21a2575c1d922c22d422a7caeb0a9d358674982f11d05002613a80089ab73cec1838f529ab3076c2b04aeb95d64004176906e9aaf1bd437e870110d126264c482dc9a9f18142b24d4d9fca3d840e08f029a9304a48b64d479782) (ReplayFast.packedGroup 6 0x9a406c84eb1272220c23492bf12620adc1ed83e3034205a40998795039e0ec413e83a082d335ec21584a11cb6081c23f87bf141a21cc2c288c503be0af42298581009a1f2c0278d850e4e1c5c95b9251250247cc42187fe81b30fb4324837707da0de444183d70632134425084c107a61b641d786c506da0b8c1aa842b088210dc021825d056e387414b83e918aa243c2e880d90bf6246c11585d501ea36e48e987c10cfe30f206cc47f121e0adc1f48297045229b427586e1092607fc05681bb0a2e03d46dc87c10f8a1d8c3aa80d90382028c0b48a828a2f243c5368553032203d46dc87c514564d6c52641bb921e06ec28b80f51b721f043e287fd222e14a40518b968a2f243c2a9819101ea36e43e29203149d124e47c84930d550fb61f6857925ae130440b4207840e074c53643ed8982205c2e293e708d217b427587e50dee175423a851706ee0de44418319075e0db41aa84370942097415782a910a601a4a0691c5040e35a41f693c30e221ef432a8c4d1059214e1bb822907be260c9cf8496902f0de41bb8817093e0c64441481788ea0de4391836d102e4abc4294817885611d472d843708820de4391846927ce0db43f2866906ee0b8c1aa88831af612841d7830d04ba0adc14b83e911ca08144d581b107a2452c2738aa712c236e4285880f102e1e9c3c3824117c525867ca8ff112c2418a553cd7b1cb63e9c20587cb0f9e1e9c4098aa70f3e142a4d5c3790e460adc1f482050d3e0ebc1bb835514da08a41ef911d03fe02b44d5890f0e36474c6dc85db1776202c524490f9b72243a553cff721863eb24d5cdb9193a324c9ee89aa92ef25dc369891b184d25de3248976946f084c6118168946b0f24904482b957620aa2c2cd7b10e6231415e858503bd28ce2c98d4e944f073409c497792ee309c35b8aa691af25dc33488d68aa728dc5138a331462154c51a4a8b8a36309a52bc6650a41214e2bc93e70fca214a034c04315ae074c03487f487f70fe41fd90b08a2f144c28b851918f5292e00a86570a4128e6132825a87d7434c1f541098f0204221c7c191071d28a651c8226938f26fc45390c907ca11121b8c63f06e121de1b48876937f498418449b587822ea24d9c5e71b4d26be388913c8503031c14048ff846e23fa208c3ff0821263600b898c88b7145422d43ef86c20fba4ccc1fb137d1fb61fd87ec920716349e2465b969e196a1b8c65d06e1236e11c88da8f2f15e43cb48e58fca497c3918902914713644414897912e0be418088e5114525668479093210a389c79a493b8bae176441441bb83763e9c6eb47f18fe206da282cbd3179214145854921a0660a3c79c490f96c630e45a948f98bf21ad491381b691cb40ec1478fe8918730845b28b6d0a022d8230bd3690c2d229e1848dcd219122464d78c6c910b0f1c530488389a2020a2f8c2cf0cc20d4437085f090f7176c5f54853921e250a426d1fb22a62dda397c9b3136a266230bd2bd25ad066e72881c503863bd2043d3c91d99020e2208437088611a4260819b010e10ac70d8c410936020c70d8c41061e0d540928137021629b411482e309d6097415b83e9058221349f387e50e461cbc33487171286185c42982a9040a21ec0db814f229521ee1718125026e0b0442983e9052e042c13e83a3129a080c022813b10f61fbc71e8ec521d2425c84c8f3920aa00c469c487b93a24a3c0f54853852e0acc37b83a712fa266471e8ec514523ce2426c5cf0ba24af43b2859b0cda2212397ca8b15f230ec52b8c8713a21782041c0870982110c2208e1b1882049409b849b08d2066c536822905c610ac27583230f5e0adc15583e904a20a9407c8029010606a435687e50d8a21344298cd31c0a185c149872e90a723946fb484d98262cfc4d08de7132a028c4f34789a7823a1a397c8971832334a33dc03710f516863cf8bce86171e7c5bc422b9af608ac6cf89210c560b0c429422b9f4e1cbc6e341bba16638a480b419ba72e021e26885a10616150c0dd8765257a17442e784eb010e0dfc0cd82b7036e256466a8441114e15920cdc08706fe0f9c1968355061629b42d084c1093606ec3b292bd0d8a042c21582b7052e25649338c33015a07d40fd826904ce458c1a989c916a210dc38485fb0c2e066c47c87790f3e26540518b26833729b430b8d7b0ef21fbc426867b0336479440589f3045629320cdcd7b03361e2233dcdb90a1d021e18582290b42150c260849b03761d9495e80070ba2173c27588831b5606dc92c86b70882021c1d4861b00821594129826c810f021c00382a70cf5220e2158883044e0adc6fe886f17f624ea441c2b710de2fec53684690c2e0f044d0486f9b2e07ec933430b89d60c2c441835506fe0adc127826708d210dc3cf8db3183a30441038b708f5f110c9ce430b837606c436285a1085613ac185835506fe0cb415b8297049e09a41338d7b0f5e00243f78b1d109b203c40987a70f9e1014762909d2292403a3f7cecd2136404c62390aa8f5f093c23484371b66081c1e086178f3e2eec5b88bce874b093c35543a1888610dc3ba83ea861743643b290c901fa0adc6cb92610c2e09f4220807f266a09b20ddc5a1061606ec1d082270e2e13041aa810b0749172e5c78afd0a0e2e22292c9c71ca626b21d2c46911221e7c60e8c1115ca17821d0c5a10616)) (q (ReplayFast.packedGroup 6 0x15542ad854d0c261f94259c46d0a2d0b5e05f856103be11e41aa807b056a07645368d7083bf02fc23c807b0652077c0b6825d08ee173c2e8876506f2139425088b50962166a0efc0bf06520de423c807b0e4611dc23680e1056a039c30b836d0a7a0de427284b30942081425a89ba817f11e403d82b504ba0384073847708da02fc1b68375112e224c36c8ad705ae12cc1a940bf88da11dc07380e104ba0ad423c835500f6034c29288970db21b4c05f81df17ee086c6b841df9af6077c48382bd126a4c440228916912f010c2ae86ff07c601a403287f48a4b11dc23c837900f6149425989a48a4b11dc23c804301ce038412e855d06f201ec27284a1096212d4292489380f60f645d1888d9ad61392429c35506da06523f5d23316151ec644983e2867f1c6c33940ef867e03ba1f7cd6b02aa03be0778202832b01ec71089d50426275c38b819507de1f0460643f5a69e084c38b83f517290b5e19f80ff158e0b5c4af45258a4a080a1abc357078e0ecc59c478f897e108a3bdc4a109621efa1cfc445073e08120a3cc2d1592051c556475b9b5216a239ac301264d1c1e5818bb323da2dd2374cb0317662dcc5d546df8c0a109a2c3c0d900d9161663c835f1869156631e85d1044514a611a80670051021e85090ab010e3f92292d37f130d145e2f68ab289fb1b6417641858aea0ad42d6818511b9103e9198c6e876b48cc63942ed848a016c2c982ec86af2c141da8ba085db1b6436988f5055a2d7216cc31512b9088e042866d14f106ae9198b468297052c03641a7979e168c5e8417981b22e242e5918482eb027407f839d1219052e14f8291125103be04e839d267e1d6a05fc0ff0ef501ee07280bf00f604a41118ad727e102fe03d81290446305c03d8129044602fc56b818a817f0ddc0bc835509b6135426c807b0252010c11184c501a603842c3814b01de0ebc91f87f505b215642b180bf084e454449a414b80f605e4070837704ba136409484c526fe11b40ec883108424de437f859511e905260958e86825b43bc2c2412b9ac20bb41838eb281b304ac06c40df87820f0c58140c1a4b2103a05fcdb912b501d6019840d225a01d203dc1ab06ae021403d81fb017e030439a80df230503c671a8a8081b3036436f407b81ca01ec0d5812f12ce088c3c784db09aa13141ab832b0af2192428b407b844601ec38381ab04464fcc0a684d906ae03c42ba82610f6103c624f812d0216136c26a84d9098a021413691c304aa1cd40d381a9013a1de403680f1134231149198897181101ee26d84d509b213141ab81ab0292127c15a807b0aea06e46c885d30aaa37344538e352302214a03dc2b508da13f40ac80d304da09148e1805b02ea052c3bc81a924b235ec2028f1719722d0403d9031060e3a120a5c5290dd206b44df4149856a06ac8c1814b029245d44b3822309b6135426c84c506ae11b42928ae723621fac3748779121e45aa3f5d17512ce02141308043102e38443f545258e460ad4292812b0ef634cc2a48b2b04b64684136477b996a4cbc41544fd911a19521abc0e50356088c15a8357025e13643c7918312ce136c9328955008609b43bd8d9915c605ba05ecc5917ca2d1c63380bd18e50d5e1ab81ab04460ad41f183d907ca1b6c27e8913025a047c3a4817492270f8c36c83d90d6e0f949f984d909b624cc4aa826c921f076c9c084a086af135407284db09b207dc4aa81ab22ea136c24f84d9098a047c096812f075e499415a826d07b2470c0d681a9005209541ab44059d160a7c147892886af11b429488e506ae1012472c0ab1d160c046a141ab81ca060c0d5453b9cbe14ec79c48739d3e14ec81940f196062ed45d88baf0d1e03c2121c2f504851b5e8e182b318664de21f6c8cf17650ec61f690aa83570ddc0d584c509b2136c26a835506e6158c2ac8669004e0a5c0428239046e103c1ec839b03ee0f8c00d8427057e11b49c388730dae08120d5c37706e60ec424c846d09b6135426c84c5044609a415a80e1035513d637a86eb168906ae1aa865511ca13d407f81aa91cb24e436886d50db6173c97f84f90ef2264427b86e980da1ba232ac9c10f3e1952462ce8b12520a4c03643b184d20dcc0bc84db09aa1364262835508da0ec4211887381a612840ed89351682270c2948e8b052624a21d8c2231c9e11b4021801926fe10842aa82dd0942125c1d883d914e6214e3bc852889fb08dc11c808509fa103a40bc5550a9a16dca1e47ffa38609b2374c5291972101691984048d7727641e483c716d902f605e85448a4b14a429280d9111914a691985291811189e04e862687db48cc1f693d4880b30bc4b98c6318de051c20245ef8b4617ba32ac9bd061514a611385291839161635d85648aa7070428745298b4628b2282cbcd0a09145e96b93e711c9101628b8c9516ca2fbc6438d0d0326101228bc7170b46319c5a38be518b2064c9a18405841a4b8a1f6cb4717ca17749d143b187ca06b468f893e87431944489408384ce020a115d09909d2425a103c56b080906ee789828f200d05a63748d8a81b30f1c4d6408381b213ac0b480830af21b543688931056e1d442e78640810705a426c84c109a2135c12e80d909d6020c36c86d312620adc52b85cf0ba224dc3208565055e0aa49798db507b20e84250416989b2130426884d7086e) (ReplayFast.packedGroup 6 0x77e52280a31695030623285eb0bce1714382823715020e5c9aa88ff24b220dc1e983d508d2003c00b801f03ba03040b9817b12da136c40b41dd95021b6c25081bb15020e5c8d886d90da617246d58237067a23d4320814710fa2a2c00f8e2b24b106ee2f5815788da0ada0a3c51b10d2125a086c2f70591019625c806480ab4abc02a40f58b462cfa02ac26904ce020c07a80550af211f43108649150103d602a831d063613ac34a836d0c9214bc2bc92d727ce12fc46b40698e663b6202ac25d010601541bb806908fa077c70e406986da0ddc041805506aa13ac15b8297028e171415485eb055e17a450f83af061a01a436285d107ae15949a48cff0baa12fc0868405102203d473887c1186219fc6324069810614c427587e5097e12849bc810100d2260c491414781060154297853106f20db41bb835505060c3423583af1af6010c15b829705c612fc250891b08fe055c36283d707a6124c4bb81ff015a0a9c086840518aa0a540a38c43058e06ec105924c837706ec0ee8e730a663c12163cc430146290c51f8a3d147628bc8b793890d5e116a086c6e91a862454494829f1d160434399824320bd055e1d784eb27ce19a4210820500d20f7c1c086c1073207fc05682c7080a051c0ab8295969228042f08b4282af0c3c0ab82d712de1c4c10992a303760a52187c0a3147e151452342c78dd224a414f8e8b16de4572141c05506da287a0d4c07313a904e639085d11b1d03262e4920b050e06a427840558106015423e86210106015423e8183063213ac1bc84e5026a049409b849b0452032409c92bd08ce107420d84b9129a02746944139845213942e4847d09d64f9c3f28ddb1c3a1184720841d096e081469489b91551015602a81390c420c6429786dd0eca4af404184eb0ba219b412e82b70b3609643c74055827214c404193e708d6015205fce5f0f120a4c4db405583060c641aa836d06f2097415b8297050613ac02a813112f501566bd82e3017e10d420288d11f6a160c163805521861e343d387d91066216c2d385e1098d0b1e84a8c471d8d02fe25f80be827314bc0c183190b9204e436e86b712ca0a2400b809b06da247209cc3190a621724939808327ce11ac1418183061e0c641aa836d06f2097415b829702710a0e25f842082730b8c24d84bf017e23144688e3d0fde3f7c7629099212e415479c82c3130234e205fc6e907ea01b2009c26900120dd41bc866b06aa11e400981390ba2170c111857b056a02fc30b812b078205a42dd873305e102fe009800906f20dd409c85c3017e4af415a8e350eca17442368477050606c4163428386f201ec00384c3084609740cb4139802600241bc847906aa01ec09c80d9043e458415a89b50a7904e605f800906f20dd43f28dcd002611dc33582b5027206c410f8283058f09746bd80d30c021d241d890cf02d2024416341398fca37349f38d7b00f6034c2a1800724b2096c3a4870707623ed421a8dcb02d1004e05f800906f211b423c847706ea042c1aa83af0e5a173c15a8013043e07348b3828501c2080c09d8139043e07341d7807b098622cc20b8405003621f419f88f48357046c2074013801211dc23c846d017e0de41d7872d0da60ad436c837506aa01ec2a1800724b2130c36f80e101ce16f4009887d11ea175432a840503564f34207472d80120de405f837507c6087c15a93e701c21bfc09d8477039a11b40e483af08f2042c1aa813902760d5403d86990d12130c30b859311fa0a1c202840f076a1c348f2867315991bb6768909f086642ba2d0c04b0e5903062a180c0876301ec456433f881e175408d4139938601ec4ea833f0b41049e3768dd0801309a409c82b50762087c141916108f211dc03d812706fe0cb412e835501a6002430b83c1125601ec4eb85a113aa1be62f784808c2f01ec29ecd710a77086c1098aa2801335ec3008749001210d429d8fb487630ad403d8127017e150c92c813906fe09741aa847708f211b407080e70c2e35ec37c853d00f629b4069849b1ae24cdc44986010e920ec438384350a7714ec1478e871b423f7a3a4c601117e39d45fa46f980f6223209cc127017e04e410f81cd00f60dfc23b847901c2080c1f8c15509c904e603d812706fe02fc15a825d0a860f8c1ec92590da60fc409c8013126e4b7c07080e71745049e05f8135017e0c6423c830f05c60ad412e80d308ee11b407388531af61be409384c71b9e482c71a943f06491be605f81250632021409b8749118a22cc37c809d24b11be618c8479061e0b8c1aa807b14da034c24d86f91002173c97f887290031e7c4e846f98c0222fc12386f8824f049c4008b36912f021409148938f3e391a238c47109c90a0e86c9161050521ce59e835722a62cea05fc269017d1b9e3738ef08b871c7c95e85c314f11dee2ee8e708c03401443990388a4b14947ef45a5878e2d1a292d00f276e3b12263cb9b037610d46d08e8687eb272c1fa89d8885310942638428867b1b6436985cf10d106ee19e8fa70376091c9db8ea0867b3e9c0dd93b71ccd0b5e5a58c6b0c0231e20abcb4918d2180463b406580ca055a0efc37911c502fe03d8479017e077c16b852506ea0cf407082b501ce11dc23686170a7a173c2e884e509421dec33188b48a7b1f9439185a48a4b0b5c0ef807b01c20ad4073837f1312))) (q (q (ReplayFast.packedGroup 6 0x4114217903e895b36f40094493886640fa239c0e51d49000e0e18002871b40a41c687850fa240fca1b8f1a871b15c40189312849b160c2b68031009616a441c82b70e82034c03b423f8af2497c96b868512710306794906701821e143e887291f9903062498fcd1bc609348388575018201ec1c69053047e408411b85c9183e11b48339329030a2ae211fcfcd1e5208fc833438d849a09a483840c19f9a12b4275824d20e23f3479485751bc60a3c149902120b6172454086d90da6121c22082c7018237fa126d0671f9a0934216843320d63acc02e826708e60e34829424da0ce3f34257932905c600fc249900d0b0615b420587cb0f9a1e9c395915f098e3acc1339053071a0d6c7c0824d008a38ea263cfcd007e15b420587cd0e561f4c3a187cb0f4e124c80685830096104c8a4884920a512be249900d1f9a034c0728eb308662612256d2fd20cd12a6026842f2325124e249826120e1124e24982a520420a5c7e6856d1e520a3c141877d0f22218c83644938952124c7c0826120e23f3412e84af20a5124e2638f2909263f3401b826120e215b4256828f20424cd497684cd0a8606c4053874d0fa6337c83344cd80f60ada256c25f1d664bb47e6826120e2440425644c789520b8c13090711f9a0adc06993c9095912f632e8b2c895f0e343c287410d5212b6835859900ce15443e444a984be3aca249c09320d9122e0e0800288ff43fc001418f8382063a239cf8108df039471d445d90d21b7a225c3e30b0d111e452836506c62a52208cde903b10b5e36b8e2a857b094c15942af84a20ada0cec2ab04d900be23a802f1062111c1578447005e20c436984110e42067425f84f6833b00bc41884470db60f5c20892010a621c8429186c5036213540e98ad7033a0e5c2698923094217ec48d932f0c3218444018d7b06fe2fec16b850f102620543e7885108920af4315908888930cfc20642d785ae329456a4447805e0762208c02f03b211bc239802f0e421b4c20181f7072e0adc7158c330bd623bc8e143eb83ae067c44b42af89a6255212ccdc30a8d00be298923f005d063e01b92d5050500be23c92af005d02de5d58a110bc22eca017c0b7005e073423c84eb0e42127c09c86dd033e1ea40db83eb04b20ada05bc47909d614c40c782af056e02dc10182a91331063e0e6849f257902de37b86fd08f213ac3d4853103ae0f5c15b8a7b0bca2b742e886e100bf126c30d402f8a62075c23c82b70ba2173c36984eb0e4219043ca847909d6135423a85310e42075c1eb86d30b9e174447a886911e621f407c88cb12aa017c136400b94ee085438a85230cd6241448084a30ca205045c5924b1c66283c2578d531a621ee4947881b0b0215a42fe8431009a00bc07687e9100a02dc39c8759109601dc88393bb0a0e104492887ed0fb61f5c00587f9031e122c22591b6882311fc28989010bb6490c9538b7f234a2e1c2248447082102de076802f0b021c9c3f9893b105249442458447016e1172240d0151f520bd4805446789a611f222dc20b01461db21fac28f205d0f0e46f8ea0870b071403c436f9c2203bc71a419987860f0403c413181ca004a044c131008501e603c8a5d09aa2c2c58683f5161e01e452e807b13f608647b388211086206c29184bd0fd60d941af83af15fa2bfc1b785f316020d7c57f835522561c64289807914ba01ec4fd859d0b4619c4581808903322bec2ee9141070a20b21b7c07914ba0dbc8a38625049e2bea1fac45b00f301e42338afc80f30fd4585807916221c3c71888270f8e49c2233c3f5161601e4588870f161a38c441387c709020d541fa8b0b00f22c443878e31104e1f1c0ac88d90fd6119c68d83af076e2c3c32e8b0106e3189472586bf04ae1bac4a7837088f720840f291b480f30fd4585879f02b201e446c83691a360d8c58784ab15fa1ac435982cd1259119e1fa9411161510e6109865106d248a21fac4d116060fd42698b0e87eb0fd49a78b06882b02c42ee87a087eb0fd42648b0e87eb2c341fa8b0308de2c142ed843887eb2c342d183691b0102e610880730e2e0da4a0d879a80f32c3405c8b0f082a2c0c2ea8c29108e208c23389fb07ea297403c93ef160e132ca098b0a87eb119c4fd80b9161e175420a8b031852211c3aa807304221e8487080b107e9119e05c8b0f082a2c0c2d185d500f629741098369235902e605c84d316150fde05990e107ee1d3a05cc5230172116e26d8a5c882b119c20a84df1615105622d841488cf2c3420a8a5d0172175421cc47b13f608441b493c2882b2c3c2718b0f14ba137405cc439161501e658285eb15f602c452e80b9161601e48a28753104236fa05cc5eb15f62c342ea86fd08de132c5818b071852168c9fb8841048a21642768355239a02e457f407994ba2c142f58afb01622c342ea86fd0432450c58184cd160e36fc256881f103620842cf87fd22561d4c8b480db048a012c016807919821ce457f8727082a477a22dc4d902b6297221ccb0d042a175496143f595f617ac58243b185c60ec47438fe91f5243a4025927887633e9c84f85710a490e6621c934086ef2b8c2678adc867f00ec4c7431d80f64ec2187c07b05c60c24864929909510bde03d8da517310afe15f81b90aea364432f943a85af3f64399908485932f6c3ff42c78aea22ea141c03721a1) (ReplayFast.packedGroup 6 0x3dc1c78a3101722afa07bca03017229a2078cdcf00de02dc14a899503be028c671406f80de2794124878d0f4e1f4440a877d0a1208ac99494371e05030e23587210ba20024576851c817b11ac2e485331b561744390846b010e08dc1588269005e00242e482c70aaa1634243858b0d6e2d1436981b7003e0b7c1668c1f21921de405e84d517f502f647681950c023caa04ec5d10d6e0f4c28e84870ab1021e6d585c9046e482c98286b7090e0b1a038c543056d002615a80091b5603c409840098b920a1c00b800927ce2a0423b846d08f2482c2fc809d011a159c9358ddd1b56030c078807b010e05bc07280e7040604ec24d82e3084a0e04536826d04b60cb41a29123140a0ebc33580bd01563a2c1618241264e1df43c187a30f6603dc038836a817b103c19283b5163602f2038c0711d16350c12093270efa1e0c3d1883d286218a4832906109064172043c5c9050e005c00493e708ee11b42128479241617e404e800f1bba030c07880e501a60f8c06c844b061e301c0434195a0e61ccc7e74065a19a159412b82dc8013039490586b70b9236ac14580090e3e0d2403285750d0e121c2594065a41603c435b8a790b920a1c00b8dab00c9002623b8008818b066c7288f35037e3e1a032c6b70db22264136400981ce172403d847909ca030c078920b14da0a2c143809d2362007c007926b1b561b14101813b00ca12d400484a1021616f41e98b210e1203142ce8957032a1dcc32691a90be50656171807b01a606544ac82ed11da37e414988ea85db0b8c9ea83b11c0a071430840c582da0314171807b14da1b1406982ed1352065405589590b4a233c70281c516310bb62e188c51bed0a2e23c80f1051601ec1a484bd05da199c24442ed81e2482c2e48287013a0d2414584bd04da49ac17680e70afd0bb603d916b22161b6423882ec869303c46d58012851703c46d580130b92110423c82370aea198490586b71b5601ec14585550966333a145c575046e1d8447f84ab0b1e23a2064cd570cae1392061c21f0192030c8b2920a81870d24061807b019236ac017821f0b920a2c36989690406055423b84e5055212aa1a4c0c9018601ec6d5821f0b920a2c4b483d5040606dc23984bb055223d2145c21f0b9249ca064c2b50b920a2c10f80f100f611e494c83af1b561a3c072846d1bba4f9c90584770276390456b88890216004c136824501920d24502869d0e1219cc29d9233183a1dec5ef467391ca103c03d867324662a4ca028ad88d1f17246d588f681e30394078436f9b5622dc30782a91c6903c657185790b9208dc0788ddd1b561b4436a84870aca183c15a8e3481e30ad42e4918f0d1e2b8c2bc8a811b5603c4307831101ce0dba347c6930af22a046d588b70d1d1a4e5718579150236ac15480f10c1e1a3e0d9826c8d0b1c7c52588c08523264467582911ab919fe7858fbd05223ed2338c5d10cda21a22f6c5c50bd90fd61fa8fda8cbf0d543cf8a208cab0d545a041a983523362315c68f0e3a31c2308cb3114ca0d740114601943a028c58f43858af2174a19ec36d064d02d619e80e51cfe0e1405a8fa4870b180419e8efb01a63e647b485731aaa14f423685cf1cea0e147ba89550da614cc0be460188ee0cf619e8e7f016a3e943008efb1f3e024c7d18f690c223e4417e8293038a19ea308c33d1cfe3da405a8fa50aea3bec7cf809309d63e6401f8d5504c23db402584410a7a25542e786d90da605f432b86111eea0a3c13c92a1052e10bc6d78f9c8c2315d40ee8532816b3bec7b48f99086602d430892a11f4e0a3c17e82e71eea1954060433d89d63e647b48d5508863bec3158f9d00ba10ec19e847d08ae3e8c7cf8093070a197c9f3843f1f421ca42748dfa8cbf17442e78d6511e90e167d18efb1f2207641c2433d8876110c2758d5508d63e8c8878d2326a64f9c19e802f1f220e1614983848c573e641358fa5085a3da465487cb0fa61f343d387870e56099c7c48c8304d63e947cc925306b6485c3154655854a20da308cf8904ba1842315c25f1ed918467b480b59eda3e642198c47016a2612300c2691f11170e4b88cb9025e1924193832b09420f4c96245a9a09e3d6c147900280c3470c61980610dad169e4a893de8b3f141c60a4233846644ea0a8c151069516665498af315820ef45414587958a274a2b8d07b20f241444069076823300f408c914d081915462bc8da28a7b15d49f3853d0b6d151e01f85731191151638286ef0dfa258a1dfc9b5077e2e3c1d98c02877f1b141e483be84fb09f415b4543854a09b229ec6970d0e258a299c2a9260903ee07d8a268a4b172430582888a372684658450f8ade18aa276c24f17f5137e0da912e89bb126c7eb44cd806e2c92005c2271712002c5c244c78f021da41ec44af92720bf2256c3130699124e2b286e1050111ce47e860a8163168c05887571c1e4fda1c6c01f001e09f435540af815e3ee2126c551238502be81f80af208a09342178472849b11cc0579045009a15cc0699310815f10dc057900908da4102057c0e51d4a00c4057838d209640fc12687430fa61ca478d424d8096034c03b842b085e10cc82290490b1a15dc98c40af9d4a12b4249903f0062012c06980770e761dfc39c87a700f64ca41718269056a412412680af2291124e2158493209215dc34985b70b1a)) (q (ReplayFast.packedGroup 6 0x3384147824280ef01d402d8267195d01d60b2818880c715ac8fe405b80a200cc000807500b60f9c9778063012e265c67583dd1a42349467b843305ea1e4c05d93ab19fa0564335894a80c701d4977805b00960144019806b000209141f3806308664abc069807b015201dc33587430fa609b41bf82e306320c6c8898d2b0c72361a031cd83265639d46e4400180ea016c122800100d609b403a8dab0002016c025805100664bbc1fc870504020d5403180af022a32b47068dc11b06024414182790efa1e1414c82310e9613bc069811727720294104813d09bd04566d58063015e01d4000805b0096014401992ef07f21c141008433198a329c6b38d5d012213bc06980770eee02a445587390e7a0a6414d87a704621d1c6bb914902860294423820d036a079a031c0750002016c0258051012e265c6758d211a4a33dc219932b00c500066d58001022a331c0b2c0e5255d045603a8dab00020454028805b07ca0f9c133931b199632dc6518cbf051a4ccc3be879102ca0ccc6578cc301220e0c13b8b9104f60a6c19b85bf174a1c6c9094165996e332c6d58cbf00ea4bbc1ee8cb31b364aba08accdd04ce37d2000c07525de014408a8e0d1b82360c146803f21a21df43c287a30fa20004394809680030be46e0835500b6377c000832f070615041624115a6560452090c4431ba5045603a835500b609141f287050de607bc1f38701024202bc0eb811502ca19ac5a78d950c1e18f417080110032436c49e826d03a2016c6b384cd08564b220e8c3e501ca27fa0b2c3e702ca279a08ac07506aa01440f781f707ce056403d81890302074444592c707ca0f9c5a78d9505c618f44ff8d671a7e045470341d780ea0484057835507ce075c143818903020c8426d8a1a831301d40c4805a850f0f9c68c41d786aa016c122819781ca09b20b2c07b07ce37da090c35507ce265c5a7809706462fec03d8a1a815f02bc14840a9809600cc2b5858308661d6a03ac165015209a46b1812100ea11046678d6700b607f41f281ef03ee0f9c1f481d71afa0714530807b27e243dc6af832f16622ccc59789fd162a2cd41c191410f3a4ff20b2c0a900ea359c0f781f702ca1a440eb86fb12150596054826900ea014409080390d220b8c3358d8725d615bc2fd91970819048667580a980ea016c1f283e70152265c6928d01012e33dc17a826919fa0c8c1978bf107662df2054c075015202be149899081531ccc028407584d209ac028812100ea15cc01f90d10efa1e441d7859d00b607f40f783e707d21a3c95780d3015232bc6798cfd1a1e4ee417b886302ca21b2054c0d30ae600fc86887850e9639d405480ae80eb09ac03a805119d60484995819684670f941f383132471065e6d580391aba065c97b856f10e9065e01c805b07ca32dc6ae8d870096024497b866f0e8a357c119849b1af1048603a805103fa07bc1f4826b255e034c0908ceb196e1a3c6ae8d7d1ae6065c6c386db063e4afa0cbc5c100b6012c2b7943726221f2c215842f0faa35bc97a91f71af2115c258886a824309ac95780d304d201440fe81ef07d21a3c09089971a4a1cd467e412180b60a3c65f8db1130a10ac2178dbb0b1a364434887351b8901d6028805b03fa07bc1f4826904d60f740cb857302420a3c95780d30d1e34d465f8db10096058c03a419780b609ac65b804b04d2358c695931707ba4c9402883f903fa07bc1f4868f255e357406982310e7238da090c3dd00a207f40f783e90ae60a0c3c2874b0d1e4abc0698e75015236f2050c025003204843fa404f84d2099c1bc83750df61c7c36e84d30d621adc16d86b50eca4af4261804f0cd61b14143837900260df41c480850ba2098c1aa86c51386197c6b88253032e01840db801f092e3b2c45f86ed014243cc5fa42878ac2126c37681691d9622bc2fe8546809f0dd41bc871f0cd60214133826904ba130c2e8887d0dba1bec95e819704c6134c35b86b10d6a004c2bd82db056e0a5c03081b7003e125c32a87ef02d2013c64842818bba0a8a137c6db06dd096e010849284670ffc1194249819e0b5a07bc55501ed07fe1fe83fa83d71794140419b8a9a0eb20cac0851b6505be1f486ac82ab003c4c6413b847217c2045c0e50115044e2e2899a81ff158c66a40f78a9a1242078c36112d5030e04283a8817b07ac4e5409d8e261c3463c40878012172411b85d1010e1b4405e872114960ada043c4bf00de17446d585c9046e14c405e88c1010e0dd435b809c817b01bc2e880090b9208dc15b918f05520a9406180bd0c922d7c1bf826c817b11d403780f10e4217440178dab0b9211ac29880bd11f211cc0ff81b709421adc36e896907a6001c47d40f18e4217446d585c9046e21a433886630d6e12e4298852481871c846d584450ba2172411b80c30c922d7c2988988818701bc0178dab0a6223e407f89230c4e150c4c990de817b172411b866106a62d7c47a8ae711c102e625f8d12810f36ac2e4806f0ba2002411b88c1010e23c204ec473036d021e15482b680df11d42ce87210ba200bc3628dab0a4600242e4826f046e11ac298808711f20a5c1588269017a0b8c04e81b70a4a005c1cc80c30dea1a7c3588b450da619b42bd82cd197a0c8c196887902aa0ae468980b91b9e03c4037811281732cdc59f8b3d06ae17cc9f7883f0f6a) (q (ReplayFast.packedGroup 6 0x4f444b283a3034a0d2c47080a50d0a051c0fb861d102219245fd82790c9e03142b88079078248a411342a39a460a8c43f8964863323e42e48009046e11f4715805d063250d446084a1087e12c42aa84e5092e04140bb43ad855200242e4823704d637741d6806f191511161e993d8887741347ac828f2001045608a82cc884b162423682b50bd9105e9198bce860f0c1c99344139152167c529850314b1102e2b7840c87ff01ec188863b06fe0d0430782390daa15e436882f708f2215403d848887fb30cc0ab43fb8a6208a2172c4b705c90fe6538836514bd0fbe52b825a87d3118421043e78db6127c0ec43e5852e009c37041d5a2e23dec0ea807c807b00f489743dd807a20ea1eac3d70ecd087610e81d315ae07d403e91748763016492243ad8b9e1634163409b813606da176c6b705d90ea64698a7885a30b441f1439f8a7e355a1c7c69d11a619745ad82dc838715dc1188564821b1d842bb8d910386159204cc4bf26a500f601e839f285a1f543e58099071e1b1c0868d2c873f02641c7803d0a2a144c7218d4b0382142c40987cf0d8e35d21ccc5790daa173c13b85648133127c04c410d9afe04346ba439195ba157c00a81b8871f00f41c787e3285a38621c7c7f90132127c24c8e1f1a890c662bc86d50b9e1b4418c41a38346100a01ec099007a127c673403d8132146428a8d09007a344424c8d1728521fdc3fc87e10f9e113429a840c83fb15246c841c38b8e07f2086c0930a321454a13810c81330e441c781c31a1202646a2942d0fc61fe424d94328723070c1c7856f073202641c78ce707221f2c3f9942f0936345a1c8c6c719d9070e04c838f1a2238646a594370f961fcca17849b1c7d02661c785150a2602641d4838f073e0262086c5150a2650aa04cc5190a2a144c6848d11221234743e587cf0f461f544098099089e11342858cf5011a16e40e182891a060e041c8810d19f10ea670c91091c860ea43e7439f873e1454289942d25a2388a1d4c1c108a90e7e2b78399a5f250b21c7cd891c5a3924693942d0faa4d4208ac5cd02f9007643e801c80fb01ec275808100fa0452002c00508450a76600829c8717246413d42a38a620a8a1c3c2ad056d0e0e062807886e31904415436f9bee0dae66d89e686c33f547eb84e91fb10d6e147886286b318041ac42f5925e0bd405a82f301810bd617a885c86b3287460585b118090af62f482bc86af083403c434986f200721a2d2e7006232aa000c001128d0cde000853c866700042a8433180023792197c0010c150c66000845c858f000416341478002051a187c0010d7903be00080ee85fb00041f74185800206120bac00102e90bee000839e85f3000428b42f7800228ca176c00113910b9e0008cf085cb000461342e18002250a16cc00109e90b5e0008944858b000447a42b1800221a2151c00111650a6e000891a8533000420b4177800205da148c00112a90a2e00088f2850f00044994285800223c213dc001117109e60008614839300040e441b3800206ca002c001000909de000860484e70004301426f80020e2a131c0010b2503e600080f882fb00040be4243800215f211fc0010a3d08ce000851c84630004288422f800213da104c00109e105ee000817a82030004080420580020cc2101c00104e50806000826283fb000411741f7800208120f7c0010405079e0c9860c83af0f241d98c4a83a30d7c59841b5950e168c5424189844e2e045c58b8327de2e120b9cbb301462d22081c103230102564be809482cb084c4884095812a01e200fc00105120a144b2800f003e031c0b94143a286168c373413d86d24e12098c0010261045e31b86470ac90456000821d11290196000823e802b00042ba868b0d0216b42c980151285018e16c83de809700040258f8f1ec215b477b803700ca10ac7c5811508164a847d38f830f960a3c18482e70f4e3dc42bc84f51ef22a0430786d511fe06cc031406580ca39dc09e80011f163d8477b803700963e3c2b68085022e102c9508fa70f960a3c17e87a71ee215e427a85c9150209bc2b281b30daa018e2bd8f6b0c0a018c7c6835b242d045e00083551f163bdc0328e771ec2012c7c78085085a3e3402e843b022e15e427a838b0e664c9c14782e31ee212bc2e486d508b9045e7c581171ec104f61338f8280cb3d840258f8f1f1610cc03580652541012e13582611f1639dc7b58f61009610ac2178f8d0b1a3644348869b022f0c24993404b80023d842b98e77009632a47d386a30f960b8c3d382691f060c241ac8691242e12bc7c6843d0aa101967b08e7700ca3dac20981171f05019673b8f6119521f4c3c392e705c6021477b828f1ee24cd415285c9002e007c12e920b1f060c24173857900ca3de208bce7708a61f4c3c38d2f108a0b8c3e6872b0e861f2c3d384330ad6012c2c18856822b3e2c215808301a6039473b84371f1a013498885731ec1004e000801281bf021432e83708177037c5c083c7163d02be17c82e505f63d72054c211234e491a052c07d01021da204bc38710c101de0d48a6680eb058c245405b90ee2abc56d405180fa0204014400180ea099c04b807700ea016c0008051196e32cc0fe81ef07d21a3c9568cbf19c20a3c7e9409780ee01d402d800103fa07bc1f4823304ce0c6465b8cc30d1e4afc9568cbf0d8a) (ReplayFast.packedGroup 6 0x584064419986d231d20b0c235032d03ce8fd844681bf01ec5fd4097812e18743e0810b0ffa4b6c25040a583422f3c052819902b62a12052cbd503322a140d08bcf014a105c3cf83af06aa06141b1835d17ae2e2c5cc83b701be2e92052c1a1179e1c740b08bc503322a140a0807923e22e2c052850717ae217c59e8416814b05845e29185014a03ca0d0c1a108ea2eca0d0c199150a05845e2847908d628540d08bbc833313545e7819923721f14411807b142a36fc26d8bd483332f3c4ee83af03322f3c0b08bc50f3e07540524199825e04a45c58199082d062e2e293d282c305842628a8482e309a46f841618986058425f8bce82c3056c5ea40db8c923852052c19917162cf495583af014a036c8f48b9906ba0d7c54284e317a9036e0f980db09b22a1206dc36902c1029603c8bb301b607a40f980a5150a4d3c0b0c35d17aa05845cc40dba3d22e641ae835f150a0dec5ea40a58e3a01ec50a8219124a07cc0d68bcb0a0620d4079882106aa1d4c097818b00d6029406d80ad03dd057e17a815f060205c2181cc97100e4702179c31512810876094821c80d301a474740a18dea13e2008c011014103fe2ad80fe85d71c6c1f542e98b220fa209ec213027905d60fa817481ef158c07b428da57a23820cdc5550335055601081548273021409c423f85c6229a089c5c9022503fe2a680fe83af075c6a3417583d205d2102c2cb069507964158347047d05c617583031eb9057e05a80c105d20bd2096d2d70d55047e5588e70815301cc9f081e5015104661e3923281d74f9c540812c81c72c8c552836515e9035e5b4836914dd00ce1b18a70805700ac016c03305863a240168f04805700d4072802b08d2047c6e9403b8e3e21f40fb402b81ca099c015803a81ab05c41d8403b80ba00ec12f8e0081a73244855403b89d61bf437785e30bce18c4135869c806b0cfc01d8f05006a3d8a047c6830d1a0b8201ec05d00730a34316828d014e262c069828f205a00e48188add093a16e481590290e521f7c97a4039814e262c14680d3051e40b4a1b87cb0faa03ac1fa80390b7240a497a8118807350dc3e7883d0fa61e1c3a187cb0fe60a3c0af803d0aaa15342b187e50d621b1436c90291162143c80d82e301fa18641b8902b007213a48138485086e128c1f4403d8faa0a3c24d902b0072409c21b9029012613a4672844f2036115c630839c80731fcc393828f045a00e4085842d0b024cf425382f310b6023c22b80e31d3a12a406a8dd501ae00f2071c0e5030201040718443024234dc2758845040a0b8c07d42f3808a01342378e9c82bf17f408cc49b205503aea1b87cf107a15cc220833705221b1436986d90cd61a1c0be862304c610942fd84eb0599034e1468fb11faa3f64053898b09ba00e491287d50f9617dc206840b085615ac0af9030814f00fc146898b014e15cc66f87d30f0e034c024903081a700fc147902d03820b642bc8add0db61714069901b01d60bcc08c40a7851a029c16c857915ba1b6c2e280d30f4a262c01f8fc101d60464171849082330464203856b0856057e1c883f481a709bc25240a793160a347ec8fb101221e940af803f2062102c43387cb0fa63f043ea874d014e034c7ea92cd23ee139c1b084570172344c260847c89231b6c16c8c88851b3c541468490892703944a444919e6a3cb478a8f31092200fc78086c70f961f54912849b1e6512467968f3722121f4c3c380491e010a3678085791e623cd416c8f2d051a3cac36d92d704de129424c8f2119ca3cca245cbb7191a2ec2244cdb9172d121e7da867f051a0a4c78f4483978e2a1c50b8bb503422efa239c5a7064a168c46144718096353417f8e5088bb012c9c982ff05d23f0a229c73708a50c6636883188553098c8c7832f036e0aa44bf81ee88ab229c30b444d8b5a1562225c1cd039e07ba21fcad722d908ce0be823287ef44345bd43eb8e2e1c4465043ad939a074a1d4c6990e4508fe0fb8395047d0e8e5b3852c873b0c4c6e6423185b21b541188398871721ec73842a385462b0a1a8c1f515e100fe77a8f85007e1ccc7af403f807e3d7a18cc6d503ed00fe147805d1edd00ce01c8033007e3972173cbbf06d229fa151c369155507e631d83a8830b00bc0fc83550b9e18ec2e8818509d623042da887d0b5a080461b82b6830b17442e781f90c760d5415188c108da0612151c1f906aa00bc11a8239004e0214466930907ae2ad48fd8ab683f30d540fc9277005e0a8c1d7923311010a8e04282a321b2076453183510246067c94c8e0885470f9c3b2415184aa054213cca63046f087c1f581d883f30d540fc8bfa834b2a3447341a18282084403983f682d71c5c0b541478ba2173c1c540c58bca17a414b80270fba24642bc92d680bb002415b82a5144a00242e487af075a150c02e81b712ca000202ec0c50b92174c2bc93e70fca0a943d783ad0a860aa451280090bf201749678e2b08fa038c297814703e60e5c1ce83a3034a06841a5832303ee19a44a482e6828f05dc0f78dd30762248a02ec2a5018a17242e9857927ce1ebc1d68543001212fc23e8e2b00ba10fca1a84a0818b0a943d783ad0a8617441d68009054a0aa42e48a25046e23e418c846b0a5e14c415180c5000205dc0f782891ba61adc15886412695031601786c50012172411b81f3072e))))) (q (q (q (ReplayFast.packedGroup 6 0x3172066c0c504261662062c77b0715030e00f80c480cb01cc03240c18b16162416293e6812702941e38b6a810b0214533408d976e2e7c1508bb0810b4e2c2f789d6810715b41f080e880ef10c41a2403394520fe41b3803280d30ebc8b08586809f3f3c9939072809b1d8c3fe885905ca4724026804e80cb0864718847b121101566f083e4809f1c44a0b91c7087219442b493230b02187c419872b0e4e20a4350885b0bbe0f72022c72f078900b618184f309d2481a00fc08304ce09a404280ef003e1f949f3847d00aa097415b86210bd638ac720808d005a12dc02283a905520bec0c3835309860dfa022c14f267100b60778085003e4f9c3f2847d0c420adc715808d0bd6033c14b802d04ba019422b805506aa062c3e4804f008a005c00c81b726720b741c080690126030406180cd264e2e740c180770526034c6238480819b05a44e182930f3e08ac60d40c39af6030c7f68fef1a723f12061c40d0f961e9c3d180c320063f2c17884591ff9030e978843327d63ea2060c54f1386373c1498fad1fe2311c7ff40938182024c7938f4903e23d5a060cf031e0a0304785409381263d3479c81691b6e3d1a049c0c30126356c99340c39e7a3d54060c43327d5024e67280c1060e3c8a034c02d00d239b47358e6f1cba399c6728e6080d3024c766806905263a3a049c0931dda03047498ee919ca3b72049c0931d0e05247468e890d96389a049cd7b0186024c3f387d50f0e1f2c1208cdf02d1030e3c687a70fa21df466f83b91d89024e0498ee7118e3a62049c09308a2113c29c84e904963a6a046c4b10f92005c00c87f0809f2f0c1cb828a803f03bc042847d003e00ae7158156803f03bc042847d0c42013c0c1808501de015423e8461009e007c275837f005624dc162402b81de021423e806500aa1184027801f06fe042c12e82b7052e35ec23186c506aa1d9401581b121b20d4c07e808d21ba0b7c2fd84e50946030c0668ecb0dda22fc62880ff0a1a08ac2748d4081ff203c40987f30f9e1214a1b822a819b06ac20785d70bb21fbc3cf899f133a0962061c0c307821e7c1d98bfe818727544eb807702d5023602780ef010a11f412e805508c2007c1bf846300560adc2e884eb071a03fc47f841f024500ae1bf82290199007e2e784eb005600ec35b801e809f0214077847d00ca097415b84630b9e174402a81dd03b2030c11481130e3e0234027411386fe033617e84e48187010c1be837306aa090c0d6817512ca15840618b41044e0334329867d0f6e3072032c08500aa13ac0fe8064810b04c4133812b0c76002409583ff05b21b6c1d3811308ee03bc03d86490ef202142e786d5002a15e41aa837f056a19042ea93c700da06aa095c0150af2044c23b800901de15749f387e500ca174c171837906da0c6c18890ef0e4602541708dcf0cd20e7c23984870a09044e08980e50026019418d939682270f9c09840ef88f203bc27582d902261c842e780550c761354664837f0cca148415b411381de0154032408d875e023436e40ef810611ac02a8143026614bc13484bf09aa134c298812b01064f9c21081130a96099c12e819506fe204406c832d00da02dc14a83590346463c07790cf03be028c3718a468347121c05f843508a626c2089c08327ce108454085d305c2044c334834106860cb41df826700da065405b8359090e02fc21a845302d1050e04187e509aa134c095413380aa020c26a84d30256050c04184d509a604ac0de84d509a614c40998055010604ac27583db06fe068c204865904fa26620d1c4eb06a20ada0cdc1a31245050e1f1822103a504ae2e881430da600bc275826704ba0adc043812b0dfa0f9402a837f03360f62095c5cf0ba213ac39086410255050e3b292bd0272099c134825d056e021c2cd84bf00c104ae02a837e81332cf459d8b3702862cfa046c7790d6e0362015c09904ce0df4134837906ea0974174863b056e0d54017871f0d8a19ac275868904c60bd495e82850d6e0b6c23e85d10c4200ac0ec827b036e126c2bd808d009e0bdc4e1807702550bde1e08d7b05ee0cc47f88fab1fda3f1474485a11fdd0cc620687cf107a14dc80185bb1d250bde99382931c890bd60178c3705890ba615b802f09d615542ad854d186e09ea04cc02f0c7613ac1668a7907ae026464582b6859b1acc35882cd11a5074e20081d283fb387423082308387070c6d68eb0838710bc2199068821b278c2f08a7e802b110400a82e903864f9c6c886330219070e1c88084802b070c1c881c305d200540fe42e986661b6c00ac0850029070e2da847712721b5427585af05d2173c0e142e98b6a11dc49c82b709d61d42172c21317f2376213bc3cb1695001ea1a8181000d07a61a78a99253a3e5a0bbc2c102ed0756443832a810711dc04141ad8b9a2022029cdd3248a0cc4029418b86e60dd42724147856a2132079c03901c603cc4404099828e11b404c414789d61c7c36982770986051c174817c8133026438f89030cb502660d093cf1a461654162809903150686820927d04d9062e23e8c61010a06b436a86450c6a18ec36881a103160b920d6c07b035a139443581f8835b318403d84c3097212c45fd82bf02c2155415a845483431b5432286350db61b4404282f682c3348c820826c819303242c58d90819301ec23c85d10b9e) (ReplayFast.packedGroup 6 0xa244b2817b1a6d034e03d8355049e044415a85e503d6034c13680d5008208140db86aa81a701ec127835504da01ec12781eb06aa044414b807d004e01449b980e101a61acc06d40e586aa01ec14b802701ca03bc07080d30c9247fa077c24f02220ad41369245008237cc53140e986aa01ec14b800f049e06e400a8289064615d409d40d380f6093c1aa80e10c4a0a5c007802701ca0ad456f8e0301a603cc56889eb159e2af410b829d0d4e19d436640d383320d5403d86251c0603cc07480d3036e30ca074c5e119dd038614b800f004e0d5403d929501c20b2c0db80e91b2e21bc0f983e5080617441ef40e98dfa499c0fa8403126e0f7a070c24f069a0d2c19e86fd03e607ec32586490806499c13f8c1e801f0d5403d802700fa038407282b5049e34dc00792b304d9003e03d824f06aa003c08883a506aa0172072c24f022205346c982250dfa0394007832f074903966c986fd049e0534102811100a203a437840e195c2135469d407d804e0394070807d017648ca03ec0e100f6148c5708a97049e0d548bf814d00fa0b54622923307660d945fe40e180f60d54127852301c2380c077818501e648741da40f3875e18944bc40ef80f6093c1aa9233075e2272070c07b049e0d54291814d1b26081437e80e70de20384074c289037209b2070c07b1b261bf41aa852301ce249c15a8d6d002e03840f140e786aa01ec12781111b261bf415a8d6d01020aec16081e280fb352403e80c700a103964508be706ca2f7491983af0ece2c5c1e38b7481c3470c2138595239901ee06f8cb912e201ec1ea8d3c80f725c403d888f01c202cc615846b151e046443840e192e201ec44780e10c56202c54740df92e2161406f84d510e1037e07280df12e1039690781d104ee45e45a540e189aa25c206fc3550439018e2bc86db15c64f9c03140cd825210fa064c10f018b42fc2198e4c80930bfc0e0847f009100de97e823b069e00dc7a540af803e0682049ce631d3a0a3c74240458d9a1b947388c4c805b1174057803f060a0bbc7e0401b803e0172009ca8f091601e2004c47700360ad4004801f002611e4072807b008a11b42e780930522333c93e889f01ce09840b8819501be040c01c802c812715d42d6868705f1011623b83370037039c070800908ee007c009847901ca01ec15a826d0126006c96e8045018a07e406f80e8818b1f941df80d913124b82022c06d1596146a00dc09301ca007c13693af08ee095c00d8579004a15942e2804503f2032418c404581ca007c9d7826d04ae006c01285790aca171416c801304de24e200dc0e5003e09b412a8093275e002423b801308f201ec00d846d18c208dc06c806d0a360114570832511a613e427f849b0085006e072801f04da095404982b5001211dc009847900f607e411b8a6d01e6006a049c0e5003e09b49d7809304aa033436d80c4819b039c070800900261bfc1f181f31bd61cc2062c0e5003e09b4049825501ce4ebc0708477002611e403d84bd019a07bc0628043098d033623b847900f60fc2062c1cd07b20e4c88584e48127039400f826d01ce0ad400980c50db6024a062d3e70f620f8c0e682088127039400f826d01ce0ad41d7801308f201ec36c86d3061e28e4143800d01f6057c9198bf6804b18d43f240138012004a00dc0a508f201ec049401388ee004c03d847914da0ad401280a50036024e04289db23f60fda012c01f0072006c15a8477002601ec23c8a6d004a024c06280cd0ee60cd459e40cd9ece47ec41081a51142210c19a80f50be5031632683351675024e00f803900360ad423b801300f611e453680c508f201ec919937301261dec8be409380f6024a062c01f0072006c009807b08f229b491980690127326c1b48aee8037006c0124069a74a17ca016c07b08f229b40528079010a380c17389db1ece176c41391430f8e2d645d3402588f2004c03d8a6d004a274403480a5193a2d8c4d787c50f7600b464987bd0f6a17e46279283056a2fb2034c46d08f2004c01289d100f629b423c82b501890096009807b08f229b4012846d012601a490e80788127024c91983c722a62d5a049d153178101a628383cb023d009600980a5243a024c9194013804a03949cb831b0025009610f847901ca01ec012818508ee002423680ff066e0ad403480cd014a0c745f68c4f18de3184138829e80d3087c03d8025030a11b407f82b501de1c740348113042a14b441387c70e7e44fc6294113843e01ec012818501fe11b4077821522a6075c9194069814a01a410a8146819b11e403d8131019903be10f807b004a061407f8069022603bc09541319a2a0f244e7412b80f62b148c2411388f201ec5778af315820ad41de8a9281ff0f448b040ef80f600940c280ef15ee14045748135169903be03d821f004a061403480ef00f6086c3bd855708da2a42077c3af22c22b12034c21f08f201ec0528a83056a086c53a80690ef5009600482b508f200e418580a50bba01ec23c89d504264f0a010c703013d006e00d802102da03bc00d8285032d008637a8348803705b431e869b02fa1a1c35b801b07ae09e44ba401b8c7a1a6c0b6817d0d6a1adc07380e100f60b34010801b004a08e431f81af064e130c07c40ef81de1a6c31e823502da0b340be40ef846a007c00e40e9815600e453340d3905e)) (q (ReplayFast.packedGroup 6 0x124c250400b804a001c71c852f0a620ebc00f93e707c62a840e484d5001603f4029838f008e23940164025800e007c01287e501c600cc298847515d60cdc0af80b10612124c120415f804a1f9400380e303b637342504033800e009407187e5003e062c02e81d70882110c46980ef03f62ca2012c01f0066062c2e885cf08821ebc01281f903ad00ce003801f0e4202c40198309257a0bb436e4033816200bc00f849f032e13540198a89070500ce01e8033079a11c2058c01f08ea065c25f84d50161038e16c857925ae09bc9cd40a7832e4e6a005c531005e1f9420840078016029c00384d5032e12fc00f80b1816200f40c440b1844e039407181a1153a176c05993ef0f422a7a016c197044e135400f802d009a060c6028a9b0e2602cc8f98841107e09b43d6912b048a0cec1408bf3049e2f72016c4d5032e12fc00f802d27ce108402e8405031102be00f8bfb04da093c058402d810e06240578404800f029c005801f0a5e00b486490cb02be06cc369802f000e12fc0cb84d5045e0a4404388e5008d06ce00f800b014e00b40af90cb219212fc0cb84d500a60cdc9f3842111ca0174023c01f15c200e405b402d803e127c01686db032e011a053c18b001702ec268824b01e2009426b81d70982136400f82a50366057c00584ed014d06ce1558251049e0a641f140f1804a134426b81d7075e1364122801f0b9e13f42e886d9017608240fd81dd17f6165c152816d053600e408589d513ae03c4244402589ae00940d989388497110c22080ee840b098410240b1844e007c22381a10162038a121c01f047236441364241803e07ec136423f819e02ea0a4cbe917ca2dd40a4852b162d08e612f8205803e062c02e83fc805718bc3688205005507be0c393d103dd00262f580cf0011046610b811881e7106c7154009801203ca070c00901c1040e081872480c7040c031410982060422086c009021908de08182cc80a7002402941178206045a003c009000d00ee081803a846b002424142318012119a075c10301d5034600480d08457040c1d6422982060d42112c1030461087e0048c8a843b0024209421980120fea08ac10302290486004812083c700240f140d58012035210ac00906d50846004836e841300241c3420582060e6200ec10300390806004881083fb040c4e641fb80123822000c009000106a600481a8823b040c08e41f9820623020f9c009055d02de00480b683d7040c16341df82060a320eec0090711048e081812283af002445141d3820622420e8c103183d073600488828397040c6ab41c3820625320dec00919ad06be08182b0835b040c4c341ab82061ae20d2c10304e5068e08187968343002492a41998012279a0cbc00915d9065608182008327040c336418b801211f20c3c0090451061600489f48307002450e4029820600a20bec009142505ee00489e282eb002450b4173801227a20b6c1030ac905ae0048a4882d300244f6415d801227e20adc009148d054600489ea829b00245084149801228620a3c0091481050e0048a54828300244f9413d801227ba099c00913ed04c60048a5a8257002450441298012278208fc009141504660048a0682270024528410f801227c2081c00909d503ee4ef8bd081eb462c8208419085102fe16c84f8812f3b147438097003602fa04bc0f501a6025c3c287d10e523992038c00900e103d62208ec501ea3a1c00a8ed11cca1a6c75a830126521e143e8943681eb03d41348eb481eb49f47438ec5002a3b4418093290efa1e9c07a8ec7242e098474a40f586aa0cb42ba8e871d8a333c00a823f26521df41308e950b6e163476387a72186036e14b80bb80120ada04bc56d199a0a0c73240518386419482e84311d5901360048a43009a31bc38e805118d2025c05d83af272e302c1e080a481770134207409796924f540c981cb0149013623c8a4309a601345a4936b08d6316c059880b014901362698c7509aa2b3c9bd802f18ee268c4d3804d097e3192026c213009a3762028c0f500a211ac62d80b301f6025c63b8d590205025e08780fb01ea12fc63286b509aa036c40c80bb012d043e07a84bf18ca0ebc26a84d3012f2b3c0a08c7526f64dac21c80970279040e388817323a903ee02880f5097e319401784d509a631dc51183af18ea1c2c56782111346269c9bd93fb009b1f043e3804c81eb103c07a8c770792029207ac40f075e31bc35a881918ea056c567815d07d903ce23581e281df007c13640e989ae2352073c4bf059103960138ae081a7034c00f907c81c3281c5b1821700d1034e1aa8fe701a61ccc84e40d380ba121a05ec13506560c9c1e882f280fb0ebc04a80d9017a392c442927a80f7117c5fd40518012290a013c009056e003e028826b00a206e403d824f052e01f41aa800f01a64dcc01380e901ca038437e84ac804f01ec127835500a206e400780d3052e01f49b98027059618940a8894d01c1039614b807d06aa01ec02881b9001e034c9b9824f051203a493380e103f62712069c24f029a364c49382050dfa0a24933400f80f60d5402882b51ada0a5c00b800f17b6322a028c07b049e0d54136835500f6034c077824f02220a5c03e802701ce01449b980e10c4a0a2407240e7856a0a5c69b800f01cd03be1278111056a09b406a80411b2e081416086fd24ce) (ReplayFast.packedGroup 6 0xfc1358032807f00cc01e8fd1210e006c8128f2d0122021c03c808905c6124c01f81c1210902267968b090efa1e4484180db06b5021e0d8805300ba00b4171867a80673adc01982e31d0a00f43b540338066021c7618ebf0012148c3628e63286e1f3c41e88130a12139c74288b11d5202e475e84e91d75021e75f8579002a3b042b58e6319be1f4c3a687cf1026021c24f803e810f398c00485230aa607043628a811d3a024c06e407f8a460022038c4d3001101be00f863b0e3e08dc36e4069804e2a5a033c1390011018603380f480170c54005405d88ea0022029c02f0011011e59084448077021c004402b80de0022010c13b03a1007626a800880270b44195400980760814023802b00420b8c00e803b0472062c00484c3098a004c5358473064a08740398edb264e3a42009c48d00c2053c05f841d03861282004c03b031600ac00d8013003a1cbc00484b70962107423180530942385c16b4053805601740104009803a130c01d818b0472011c01580090192014a030c0a109f5004e00e84c1003a130c023802b0042007400f84c500e201840468f6500250186052802b008e01e403483a31042210c2f980610b4603ea038c0a5003a007c5d88a8317a205f433b8415172e35b45bc4069841e082c0be4061814a2d9c7b3917b0a4e207437285a3109e2f6435d86ce80bb05540e1404f9e9a3fd41479042808f02ec01d801b0042007411c8047055a0aac0c581e31bd610740fe8ad703b207ec0448529009e0c542478108809f008400f80bc808f08e4015801f008e1514136404780420acc0fa81ed0196031c115402b808e007400f86b70b9e174401086c9039602ec01586d312e9011e01085cf003a17440e580bb0056011c36c80cd00c2126c0308021026a04bc0c380bb024a04dc16080470db21c7c2e7801d0ba2072c01586c9003e013c2aa805d057e0c8c0a9816e80bb02ec129805d0039013e37780210b9e00742e881cb017600ac0b681eb024e0b4c11c801f03ba1b6438f80210b9e00742e886c905c601a404c804e80d303941088a611bee0a8c1dd88be80c3011c00f86d90042173c00e85d1039602ec015832a80bb26cc0c540478b9e00742e881cb017606bc29082090076130c121403b89820072015c6d50da2148408b4021803a00cc2e785d10396001c0ab80f3032605b471584b10bd6089430d801f266e065425c8d6d019e1304262802103ba2fec0f78039004b0214052401d803a00cc05d80250316006c124402589ae007400f8723005600943f293e7002a15e416c83e515020b84334824f0222499c1f7807f033900ae02e801d27ce090a012c24b003a006c9f387e50e46023c00f81fb03e60824155866903ae098c0fb81550d860e6c1ca8327004a047407c401d803a11a401586d3003a011c03084e508ca00ea030c01f003a011c11c8102808f00740dd823900561b4c36c85d1003e08cc04e402b803a011c11f85d10b9e007c01581f904464af42c685ab03c5011e00e8047047202ec004806124fa007c038404788d2007600e84d90315007600f85cf0ba2001c00e804700d207340c540698c92001a023c63d089a07e200ec007003e0ebc1eb8069003a011c05180a501b248cc1f987c51046023c06f8b62808f083402340a3875e001c1eb80a7011e1c6c8de87c50f7a1f0c3b787b5108648cc8f9800707ae0f4c1d7801f16a631240b58c7f0322028c88f81c705722192053c08f00f20d5c38d8e71237a176c3e28bb926c22eea034c00707ae0ebc2ce80b1014e01a405240a7875e001c1eb859d003e173c36d85d1015e029c06080b101b20fcc3e28823011e037c5b480e11b7e04aa06fc0df022620d40a140df8146202c0598c8103ce321206cc7170e3a326a060c3af000e0f5c2ce80b100d316741d78068815f001c05d85d10b9e03040b692950b3a0f5c1d781eb0baa02c40578e71009902be73880ae8163083410d80e0815f48cc61e8c85028648ac647408f811e02bc05880cd89b2135c0e640b1811e02bc05893e70af212640d540b1816211a400340b18c921ad453c81d6815f02bc2e785d1236223e40fa80bb057a03dc0b640af811e11a4003801f003602bc9ed91c5070a02ec37a86f710de02f2057c5f907bd029e2da81f8811f0814047408d811a01e204ec26d2386078a047c0bb0472007c136805da386087a023c21b023100ce0038469005b00b400f8007017600cc02e8c328067001c01980bb01d20022019c047000e11ac00d8033003e014c06785eb24ce4fac1f180df0a35014e026809d27ce052412185dd048a17d49fa8ce9108e07840a388230745011e003846b003600cc11c8337003e011c06488e5080a172a023c00708d64f9c02391c30485011e0038157000e118c230846b003600cc15984c5008e08e419b801f07c603640bc80af1341011e00f83e31bb607ec4e34033800e11ac11c801f019a1394010800902ad0086003801f096210742508123033e0174010402d8af2023c49c402582fe073c0c3400b8db6038a003c025000e002c36d80a68017001c01680fd004a002c00f818b032e02ec3d780f11bb60ab40f2402d8016062c00384a109821efa005c4d1004a002c118829080170094003800b0c2618643f284fd0059002e2978025000e38e400586d30ba2173c8d8816d01720994016c02f01de))) (q (q (ReplayFast.packedGroup 6 0x218c841401394fa00ac26b84c1042e37dc54383a12451000e013826d000e0b8c0f487850eba093c128801302b2000c013842b098a0b22009c42b05c6004c013826d000e00ec00c80210156039c00440198076190c3248df7004a272c00c85868043190c93d4013804e09b400381e90f0a1d7404b804b01a607c43c5907318ae01dc0a280ed212a10ac45e400380da245400180c88017002c18980168017002c009830d002d004e02e801305c60082009c0130083002401ec005066d004e01383af0026002401e803f88d602da01ec02700261ccc013803d21723d2c76d90871f2e058c02490b6807b00240138013006e1e143ae8d7b08d600f4218826d208224a448a80c900ea420201ec0271cce39e476a818f1db100960ee8024804f005c1338443004d00e60008df6806b000403482e7014a06f411a85db0166085c3cc402780121354004807105c601ac12f8001014a11ac01a82e7004e37dc0de85db016643e410b8799046900d60359327007d008e0528d0b004629f2016c1fb1bed00a66fb80568027001c1364011893e014a006c323002d00060008009000a017405d80110cd600b400f800f0079000600480050176001c00d800100ba00b400982d90af250342e980351bda133a000c01b003e00e405d8009000a00443358001008e001c2bc85d3099e08a404a81f500ba4f9c6c88531093e1354412872f090e012c0e085a301ad000605d8009000a01749f380110cd6364401682e30fca007c003826d000215e454085d325ae096c23584cf010e13540fa81ed19760694412891f012a00a2000c05d0012001400680bb00ba0a9c2e4896500020a22014d3271241004603880bb0082002400284d5044201749f38d91005a007c00380430036004413680471a0e00a40d2404380120014110805d005a3894a0580430a9615e49398046808700240028007150204b2020c0bb001200149f3801f000e1aec02680430c3a0b642bc8a810ba611ac26a84cf187e02b40fa83ab034600e41758041008a202c098404d806a010e00d8046806b0024002805d005a001c031802983ea0dda003c00909a20024002801b000e1874009400784ba010c004846b009e005402e9041000e097c494400784ba010c027800908d60174820800700b23c1c00480051e0a0054785856b00ba0134014870d093e097c10380351a0a397202cc015001200142bc85d30b7207fc1718059045a3e9c7a58f451e2e15b42c08f3900160c7c7928035108a1df441484990c0e3d1a027c009000a11ac00382e304ba010c02c8f0d009e01847a8805b066e226c2d4405b88563e9a021c059008601740048005005a098412f8047063e0c5c2bc82d901d64b5c05d846b2082052c4bc89a104de003a023c05d00120014009404380ba011c021860f0012001426984bf0af24f9c29792d705c2236c33440478012001405a80592062013c19b802d04ea16a417184490fa61d7c3c38c830012001401682e304be10ec03a8e928087011c029801704be010c004800503e606b4201806280b30a9405d40538642005a023c327002d00ee1958016805f4e5c00b402b830a002423581690bb600ac094817b000a05741e782011ce100ae029815d00561a7c35291c5021d00ae0bd805302ba00ac0a081dd146a140408785f90e7e05ca015c02b09a60d5423581690176061409981991ada04f49f7847502a100ae0c2846b02d2176c0bd805302ba0f2408d4017802e0022010c009005a00160028649002f11ac003400589aa1c84017846b000a0864090801f000e173c2e8803b024a12840808495020a041c068816d07ca011c19482c50b2e0082002c46b08ea13543908017000a001c2e785d10da60f4c0158021013606dc01d8397000100ae132816d04120a6a010c007003e02ec01082f3064d001600b810b075e11ac00f802b000e17443698313026e001405d801b0d561bf402f83e4800b134c002846b08ea135425f80bb04be0a940fd8059007210140134059814a1c6c0868df7146d00ae00b847509a60a4200bc00508d611d439087710dba019c00f80070ba21adc3588923026e005c3048cbd0ba2173c00f808b0056074a00bc6dd0d6e007c0ef825712e9001623a846b000a005c3c7400588d611d426a8721005e086425f822f000a108c35b87fa80af077471789d680270034009404181ae2d542f0811e805301fc639804115a613840148c7906ca009c60740418052056403f8c7309a62b7a014c15b009a19e43e188430e3600a403f846b18e500a68f98c5e8033088491640138012134c016801f004e00e2006c00909aa0cdc9f3802d0112016c05d80090a62101412f801f00721f9465d8019001a016402b82030d561bf40618a63002601ec07f844b197900660448197066e4f9c044805b080a32ec00f846f00721f94004819b00270cdc9f38009003e016c202801300d6097c23785310176042c02080d50302006410186ab031a1bf437b8d9700fa066422d8a608027007c016832b07be0c9c1c98013066e101405d8029010205da02dc01f02c100a6016801f0656254c0ea83af005217ac01c819900b602cc0464029803e00b40ea89530fca117c009808f04be0aac0f98043013e00a2047c01f005a0cac1d781d512a60acc0568039011b08540cc92a30ee502262358008810f41049b182b2807f) (ReplayFast.packedGroup 4 0xb8c000823b0f0a1d2c010846b0023007c00180110047017400083af016d008600480050af22a040008929053e363406281c1038a245418f806c802b007c013826d0012005400cc46b00c10056004801f0006003400083af002a017401f4015803e009c001800d000202946bd83af0062005c171823b0efa08b44948d4300a2006c2ff81ff053e24ec9ff824680270294039927b0df205d2007c4cb0071002e003802c8007005c000800304d2002c00180151b3a004c00182b9003237dc0108441001d00866fb8003085600f401240198016000c03785b5066d004e001800b002a367400182cf0176002c0b88261002a0cac0138013003237bc2d9843d04b6070c0658774803313940dc80051bb9004e02a865d022a21ba001c01f0005003e052871b029a2e4c5da8a7d042e1eac19c4003802e0b8c05d800b0006042c18b800f1b3a009c1368007171a35ec11e8783107a093c12280130066422484380830cd60064268802880332e4c011813f14f9004e68584d71bed003e00183170176009c136824f04a2002c6ce842b004e09b4003800f006602ac07381a8801f01c401c40038176009c1368007049e150c14b800b0076000c00984d9014a053410b864309aa003c04240138c3a009c136800700260b8c5c681e90efa1e4401380210786)) (q (ReplayFast.packedGroup 3 0xd2006c001014a168c0388175036a00340028bd9015200e412f8071000202942d18007046a003e00d83fc801b000405285a302ea06d438d81a700ca33ec91983af037e00bc03c40079ada02ea001cfdb004e001c161801705c6000411d87850fa21df43d38009000a098419b843d085632a400f8027002a00cc0018e971d5a059c769400780121344004801f004e09b400a80330006001c12691c3049e13240074007803e009c1368007002e0b8c01b877d0f22002400a8003003611ac05d82970032008c008800c80330a7c4318d50802b007c00a82610f5e010200ac01f004e09b40048019004e002400a8031002e) (q (ReplayFast.packedGroup 2 0x2ca1c8033000202941368003048a07ec0068a7d17262ed4109938b254a0cea006c0130369002e004800500e2001c005943904d9001e221825f00d600040528007029a29f4109800d00d219e43e0876323922eb487c81651725003600384d3000201fc5d8400784d6097c035800d000601c401c8007001e) (ReplayFast.packedGroup 0 0xe801f00ba00240028071000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30208 : (runProg 6 (evenMask 217) (s30208,get4 s30208 0) p30208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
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
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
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
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  intro h32 h82 h84 h86 h88 h96 h102 h104 h106 h108 h110 h118
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u118 (R u104 (R u102 Z1953 102) 104) 118)
  have u98 := (R u118 (R u104 (R u102 Z1962 102) 104) 118)
  have u70 := (R u118 (R u104 (R u102 Z1966 102) 104) 118)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u104 (R u88 Z2901 88) 104) 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s30208 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,(R (R Z7289 u82 82) u110 110),(R u1 Z4 1)⟩,⟨(R u79 Z754 79),Z4758,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5530,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2927 49),Z6498,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3976,(R Z7643 u98 98),(R u84 Z181 84)⟩,⟨Z1065,(R Z4947 u86 86),Z1065,Z1065⟩,⟨Z2096,(R Z5829 u120 120),Z2096,Z2096⟩,⟨Z3099,(R Z6749 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z447 65),(R Z4257 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1303,(R Z5076 u86 86),Z1303,Z1303⟩,⟨Z2351,(R Z6058 u70 70),Z2351,Z2351⟩,⟨(R u127 Z3259 127),(R (R Z6905 u70 70) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4476,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1447,(R Z5330 u86 86),Z1447,Z1447⟩,⟨(R u49 Z2597 49),(R (R Z6220 u82 82) u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3491,Z7106,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3761,Z7422,(R u65 Z29 65)⟩,⟨(R u79 Z788 79),Z4822,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1812,Z5583,Z1812,Z1812⟩,⟨Z2978,(R Z6548 u98 98),Z2978,Z2978⟩⟩,⟨⟨Z259,Z4032,(R Z7701 u110 110),Z259⟩,⟨(R (R Z1153 u24 24) u31 31),Z4974,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u110 110),(R Z5872 u120 120),(R (R u106 (R Z2187 u98 98) 106) u110 110),(R (R u106 (R Z2187 u98 98) 106) u110 110)⟩,⟨(R u63 Z3125 63),(R Z6783 u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z491,(R Z4298 u86 86),Z491,Z491⟩,⟨(R Z1335 u82 82),Z5107,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6090 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3293 127),(R Z6959 u70 70),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4576,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1492,(R Z5355 u86 86),Z1492,Z1492⟩,⟨Z2655,(R Z6264 u101 101),Z2655,Z2655⟩,⟨Z3542,Z7162,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3828,(R Z7450 u98 98),(R u65 Z63 65)⟩,⟨(R Z888 u20 20),Z4864,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u108 (R u104 Z1861 104) 108),(R Z5650 u120 120),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨Z3006,(R Z6608 u101 101),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z331 79),Z4090,Z7795,(R u79 Z331 79)⟩,⟨Z1247,Z4998,Z1247,Z1247⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5972,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3166 127),Z6826,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4358 u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1371,Z5137,Z1371,Z1371⟩,⟨(R u49 Z2518 49),Z6128,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3357,(R Z6989 u70 70),Z3357,Z3357⟩⟩,⟨⟨Z689,(R Z4682 u120 120),Z689,Z689⟩,⟨(R u32 Z1511 32),(R Z5396 u86 86),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u49 Z2719 49),Z6338,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3616,(R Z7215 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R Z7591 u98 98),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4908,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2009 104),Z5774,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3057 127),(R Z6718 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4140,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1287,(R Z5044 u120 120),Z1287,Z1287⟩,⟨(R u108 Z2287 108),Z6026,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3234 63),Z6850,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z577,Z4414,Z577,Z577⟩,⟨Z1404,Z5185,Z1404,Z1404⟩,⟨(R u113 Z2537 113),(R Z6184 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3432,(R Z7042 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z728 15),Z4733,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1551 u86 86),Z5430,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u63 Z2826 63),Z6440,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3665,(R (R Z7240 u82 82) u101 101),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3737,(R Z7299 u101 101),(R u1 Z15 1)⟩,⟨(R u15 Z759 15),(R Z4765 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1735 u38 38),Z5547,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2940 113),Z6512,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3992,(R Z7651 u98 98),(R u84 Z187 84)⟩,⟨(R Z1074 u86 86),(R Z4951 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2107 u42 42),Z5853,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u108 Z3107 108),(R (R Z6754 u82 82) u98 98),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z455,(R Z4262 u86 86),Z455,Z455⟩,⟨Z1307,(R Z5083 u86 86),Z1307,Z1307⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6063 u70 70) u98 98),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3264,(R (R (R Z6913 u70 70) u82 82) u110 110),Z3264,Z3264⟩⟩,⟨⟨(R u108 Z611 108),Z4492,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1465,(R Z5336 u86 86),Z1465,Z1465⟩,⟨(R u113 Z2621 113),(R Z6231 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3498,Z7117,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,(R Z7426 u101 101),(R u65 Z34 65)⟩,⟨(R Z810 u96 96),Z4828,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1817,Z5596,Z1817,Z1817⟩,⟨(R Z2989 u42 42),(R Z6560 u98 98),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4040 u120 120),Z7720,(R Z270 u38 38)⟩,⟨(R u88 Z1159 88),Z4978,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2210 u44 44),Z5891,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3137 63),Z6806,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4306 u86 86),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1339 u82 82),(R Z5112 u120 120),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R Z2477 u44 44),(R Z6100 u70 70),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3319,(R Z6970 u70 70),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z658 79),(R Z4580 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1496,(R Z5362 u86 86),Z1496,Z1496⟩,⟨(R Z2671 u20 20),Z6284,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3559,(R Z7177 u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3832,(R Z7465 u101 101),(R u1 Z90 1)⟩,⟨(R Z939 u20 20),Z4879,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1886,Z5683,Z1886,Z1886⟩,⟨(R u106 Z3010 106),(R Z6627 u101 101),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z341 79),Z4102,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1260,Z5015,Z1260,Z1260⟩,⟨(R u108 Z2274 108),Z5984,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3189,(R Z6831 u101 101),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z539 79),Z4368,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1387,(R Z5154 u120 120),Z1387,Z1387⟩,⟨(R u113 Z2525 113),Z6136,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3376,(R (R (R Z6997 u70 70) u98 98) u110 110),Z3376,Z3376⟩⟩,⟨⟨Z694,(R Z4698 u120 120),Z694,Z694⟩,⟨(R u32 Z1515 32),(R Z5408 u86 86),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6402,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3620,(R (R Z7223 u82 82) u110 110),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z139,Z3875,Z7602,Z139⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4915,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5780 u120 120),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z3068,(R Z6722 u70 70),Z3068,Z3068⟩⟩,⟨⟨Z406,Z4160,Z406,Z406⟩,⟨Z1291,(R Z5048 u120 120),Z1291,Z1291⟩,⟨Z2300,(R Z6032 u70 70),Z2300,Z2300⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6862 u101 101),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4424,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u32 Z1413 32),(R Z5190 u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u49 Z2543 49),(R Z6192 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3439,(R Z7052 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z742 79),Z4739,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5472,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2850 127),Z6452,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3680,(R Z7247 u82 82),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3745,Z7344,(R u65 Z21 65)⟩,⟨(R u15 Z763 15),(R Z4789 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1782,Z5562,Z1782,Z1782⟩,⟨(R u113 Z2952 113),Z6532,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4002,(R Z7682 u110 110),(R u1 Z200 1)⟩,⟨Z1084,Z4958,Z1084,Z1084⟩,⟨(R u106 Z2115 106),(R Z5860 u120 120),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u108 Z3111 108),(R Z6761 u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z480,(R Z4267 u86 86),Z480,Z480⟩,⟨Z1318,(R Z5087 u86 86),Z1318,Z1318⟩,⟨Z2401,(R (R Z6071 u70 70) u101 101),Z2401,Z2401⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z6921 u70 70),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4502 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1478,(R Z5340 u86 86),Z1478,Z1478⟩,⟨(R u113 Z2632 113),Z6246,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3517,Z7127,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3774,Z7433,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4843,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1828,(R Z5614 u120 120),Z1828,Z1828⟩,⟨(R u106 Z2994 106),(R Z6572 u101 101),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z308 15),Z4052,(R (R Z7733 u98 98) u101 101),(R u15 Z308 15)⟩,⟨Z1168,Z4985,Z1168,Z1168⟩,⟨(R u108 Z2217 108),(R Z5956 u70 70),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3151 127),Z6815,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z502,Z4320,Z502,Z502⟩,⟨Z1344,Z5117,Z1344,Z1344⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6106,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3325,(R (R Z6974 u70 70) u101 101),Z3325,Z3325⟩⟩,⟨⟨Z671,Z4634,Z671,Z671⟩,⟨(R u32 Z1501 32),(R Z5378 u86 86),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u84 Z2688 84),Z6302,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3579,(R Z7190 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3848,Z7567,(R u1 Z102 1)⟩,⟨(R u84 Z949 84),(R Z4895 u120 120),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z1894 u38 38),Z5704,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z3024 63),Z6672,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z349,(R Z4110 u120 120),Z349,Z349⟩,⟨Z1267,Z5019,Z1267,Z1267⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5992 u98 98),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u118 Z3208 118),Z6838,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u79 Z555 79),Z4382,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1392,Z5167,Z1392,Z1392⟩,⟨(R u113 Z2529 113),(R Z6156 u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3394,(R Z7008 u70 70),Z3394,Z3394⟩⟩,⟨⟨(R Z718 u70 70),(R Z4710 u120 120),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1532,(R Z5413 u86 86),Z1532,Z1532⟩,⟨(R u118 (R u102 Z2796 102) 118),(R Z6410 u98 98),(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,⟨Z3639,(R (R Z7228 u82 82) u98 98),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z156,Z3883,Z7631,Z156⟩,⟨Z1025,Z4919,Z1025,Z1025⟩,⟨(R u104 Z2063 104),Z5784,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z3080,(R Z6728 u70 70),Z3080,Z3080⟩⟩,⟨⟨(R u1 Z421 1),Z4174,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1295,Z5052,Z1295,Z1295⟩,⟨Z2314,(R Z6040 u70 70),Z2314,Z2314⟩,⟨(R u127 Z3251 127),Z6882,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z593,Z4440,Z593,Z593⟩,⟨Z1424,(R Z5314 u86 86),Z1424,Z1424⟩,⟨(R u49 Z2550 49),(R Z6200 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,Z7071,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z746 79),Z4746,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5509,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R (R Z2881 u24 24) u54 54),Z6472,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,⟨Z3688,(R (R (R Z7253 u82 82) u98 98) u110 110),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R Z7361 u98 98),(R u65 Z25 65)⟩,⟨(R u15 Z767 15),Z4803,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1799,Z5575,Z1799,Z1799⟩,⟨(R u113 Z2958 113),(R (R Z6539 u98 98) u101 101),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4018,(R Z7691 u98 98),(R u1 Z213 1)⟩,⟨Z1141,Z4967,Z1141,Z1141⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5868,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u108 Z3116 108),(R Z6771 u101 101),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4290 u86 86),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1326,Z5094,Z1326,Z1326⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6080 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),(R Z6937 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4568,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1482,(R (R Z5349 u86 86) u120 120),Z1482,Z1482⟩,⟨(R u113 Z2636 113),(R Z6254 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3525,(R Z7136 u98 98),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,Z7441,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4848,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1850 104),(R Z5640 u120 120),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z3002,Z6592,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z317 15),Z4072,(R Z7767 u98 98),(R u15 Z317 15)⟩,⟨Z1235,Z4989,Z1235,Z1235⟩,⟨(R u108 Z2224 108),(R Z5964 u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3162 127),Z6820,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z506,Z4340,Z506,Z506⟩,⟨(R Z1364 u31 31),Z5130,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u49 Z2514 49),Z6118,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3351,(R (R Z6982 u70 70) u98 98),Z3351,Z3351⟩⟩,⟨⟨Z682,Z4644,Z682,Z682⟩,⟨Z1505,(R Z5392 u86 86),Z1505,Z1505⟩,⟨Z2700,(R Z6312 u98 98),Z2700,Z2700⟩,⟨Z3596,(R (R Z7194 u82 82) u101 101),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,Z7585,(R u65 Z116 65)⟩,⟨Z962,Z4900,Z962,Z962⟩,⟨Z1989,Z5764,Z1989,Z1989⟩,⟨(R u127 Z3049 127),Z6708,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4126 u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1282,Z5032,Z1282,Z1282⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6008,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u118 Z3218 118),(R (R Z6844 u98 98) u110 110),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z565,Z4404,Z565,Z565⟩,⟨Z1397,Z5179,Z1397,Z1397⟩,⟨(R u113 Z2533 113),(R Z6170 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3412,(R (R Z7033 u70 70) u110 110),Z3412,Z3412⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z4722 u120 120),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5417 u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u63 Z2811 63),(R Z6418 u101 101),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3649,(R (R Z7234 u82 82) u110 110),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3903,Z7637,(R Z165 u20 20)⟩,⟨Z1046,(R Z4939 u86 86),Z1046,Z1046⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5788,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R Z3094 u44 44),(R Z6738 u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),Z4184,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1299,Z5056,Z1299,Z1299⟩,⟨(R (R Z2342 u101 101) u110 110),(R Z6051 u70 70),(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,⟨(R u127 Z3255 127),(R (R Z6891 u70 70) u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4458 u120 120),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u84 Z1435 84),(R Z5323 u86 86),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6210 u82 82),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3465,Z7096,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z750 79),Z4750,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5518 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),Z6490,(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩,⟨Z3703,(R Z7262 u82 82),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3724,(R Z7291 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z755 79),Z4762,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5531,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2929 49),Z6500,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3980,(R (R Z7644 u98 98) u101 101),(R u84 Z183 84)⟩,⟨(R Z1070 u86 86),(R Z4948 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2099,Z5830,Z2099,Z2099⟩,⟨(R u108 Z3100 108),(R Z6751 u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4258 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1304,(R Z5078 u86 86),Z1304,Z1304⟩,⟨Z2352,(R Z6059 u70 70),Z2352,Z2352⟩,⟨(R u127 Z3260 127),(R (R Z6906 u70 70) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4482,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1452,(R Z5332 u86 86),Z1452,Z1452⟩,⟨(R u49 Z2598 49),(R Z6222 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3493,Z7107,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,Z7423,(R u65 Z30 65)⟩,⟨(R u79 Z789 79),Z4824,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1813,(R Z5584 u120 120),Z1813,Z1813⟩,⟨(R Z2986 u42 42),(R (R Z6555 u98 98) u110 110),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z261,Z4034,Z7702,Z261⟩,⟨(R (R Z1154 u24 24) u31 31),Z4975,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2189,Z5875,Z2189,Z2189⟩,⟨(R u63 Z3126 63),Z6784,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4300 u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1336 u82 82),Z5109,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2454,(R Z6092 u70 70),Z2454,Z2454⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z6960 u70 70),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4577 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1493,(R Z5359 u86 86),Z1493,Z1493⟩,⟨Z2664,Z6272,Z2664,Z2664⟩,⟨Z3553,(R Z7169 u110 110),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u82 82) u98 98),Z3829,(R Z7452 u98 98),(R (R (R Z87 u70 70) u82 82) u98 98)⟩,⟨Z889,(R Z4865 u120 120),Z889,Z889⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5667,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u106 Z3007 106),(R (R Z6615 u101 101) u110 110),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z334 79),Z4092,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1256,Z5000,Z1256,Z1256⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5978,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3175,Z6828,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z524 15),(R Z4360 u120 120),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1376,Z5149,Z1376,Z1376⟩,⟨(R u49 Z2520 49),(R Z6130 u98 98),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3359,(R Z6991 u70 70),Z3359,Z3359⟩⟩,⟨⟨Z690,(R Z4684 u120 120),Z690,Z690⟩,⟨(R u32 Z1512 32),(R Z5404 u86 86),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R Z2724 u54 54),Z6340,(R Z2724 u54 54),(R Z2724 u54 54)⟩,⟨Z3617,(R Z7216 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R (R Z7593 u98 98) u110 110),(R u65 Z128 65)⟩,⟨(R u84 Z1004 84),Z4909,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z2010 104),Z5775,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3061 127),(R Z6719 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u104 Z397 104),Z4142,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1288,Z5045,Z1288,Z1288⟩,⟨(R u108 Z2288 108),Z6028,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u63 Z3237 63),(R Z6852 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z579,Z4416,Z579,Z579⟩,⟨(R u32 Z1406 32),(R Z5187 u120 120),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u113 Z2538 113),(R Z6186 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3434,(R (R Z7043 u82 82) u98 98),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z732 15),(R Z4735 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5441,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u127 Z2846 127),Z6446,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3666,(R Z7242 u82 82),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,Z7321,(R u1 Z18 1)⟩,⟨(R u15 Z760 15),Z4766,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1736 u42 42),(R Z5548 u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2943 113),(R Z6520 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z189,Z3996,(R Z7656 u110 110),Z189⟩,⟨Z1075,Z4952,Z1075,Z1075⟩,⟨(R Z2108 u42 42),(R Z5854 u120 120),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3108,(R Z6755 u82 82),Z3108,Z3108⟩⟩,⟨⟨Z459,(R Z4263 u86 86),Z459,Z459⟩,⟨Z1308,(R Z5084 u86 86),Z1308,Z1308⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z6064 u70 70) u98 98),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3265 63),(R (R Z6914 u70 70) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z612,Z4494,Z612,Z612⟩,⟨(R Z1470 u31 31),(R (R Z5337 u86 86) u120 120),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2622 113),(R Z6232 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3500,(R Z7118 u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3767,Z7428,Z35⟩,⟨Z811,Z4834,Z811,Z811⟩,⟨Z1818,Z5609,Z1818,Z1818⟩,⟨(R Z2990 u42 42),(R Z6566 u98 98),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z272 u38 38),Z4042,(R Z7727 u110 110),(R Z272 u38 38)⟩,⟨(R u88 Z1161 88),Z4979,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2211 u44 44),(R Z5915 u98 98),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3138 63),Z6807,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z499,(R Z4308 u86 86),Z499,Z499⟩,⟨(R Z1340 u82 82),Z5113,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R Z2478 u40 40),(R Z6102 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3320,(R Z6971 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z659 79),Z4584,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1497,(R Z5374 u86 86),Z1497,Z1497⟩,⟨Z2681,Z6290,Z2681,Z2681⟩,⟨Z3572,(R (R Z7178 u82 82) u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,(R Z7467 u101 101),(R u1 Z91 1)⟩,⟨(R Z940 u20 20),Z4882,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1891,Z5686,Z1891,Z1891⟩,⟨(R u106 Z3011 106),(R Z6628 u101 101),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z343 79),Z4104,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1262,Z5016,Z1262,Z1262⟩,⟨(R u108 Z2275 108),Z5986,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3196,Z6833,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z543 79),Z4372,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1388,Z5155,Z1388,Z1388⟩,⟨(R u113 Z2526 113),(R Z6139 u101 101),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3378,(R (R Z6998 u70 70) u98 98),Z3378,Z3378⟩⟩,⟨⟨Z695,(R Z4700 u120 120),Z695,Z695⟩,⟨(R u32 Z1516 32),(R (R Z5409 u86 86) u120 120),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2739 113),Z6404,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3632,(R Z7224 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,Z3879,Z7604,Z141⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4916,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5781,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z3071,(R (R Z6723 u70 70) u101 101),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z414 1),Z4168,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1292,Z5049,Z1292,Z1292⟩,⟨Z2302,(R (R Z6034 u70 70) u82 82),Z2302,Z2302⟩,⟨(R u127 Z3248 127),Z6871,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4430,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1418 u20 20),(R Z5191 u120 120),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u49 Z2544 49),(R (R Z6194 u82 82) u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3452,Z7057,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z743 79),Z4741,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 Z1625 32),Z5484,(R u32 Z1625 32),(R u32 Z1625 32)⟩,⟨(R u127 Z2852 127),(R Z6454 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3683,(R (R Z7248 u82 82) u98 98),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3746,(R Z7349 u110 110),(R u65 Z22 65)⟩,⟨(R u32 (R u15 Z764 15) 32),(R Z4795 u86 86),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1783,Z5564,Z1783,Z1783⟩,⟨(R u113 Z2953 113),(R Z6534 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4004,(R Z7684 u110 110),(R u1 Z201 1)⟩,⟨Z1093,Z4962,Z1093,Z1093⟩,⟨(R u106 Z2116 106),(R Z5863 u120 120),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3112,(R Z6763 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R Z481 u42 42),(R Z4274 u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1320,Z5088,Z1320,Z1320⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6072 u70 70) u101 101),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),(R (R Z6922 u70 70) u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4504 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1479,(R Z5342 u86 86),Z1479,Z1479⟩,⟨(R u113 Z2633 113),Z6248,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3519,(R Z7128 u98 98),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,(R Z7434 u98 98),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4844,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1834,Z5615,Z1834,Z1834⟩,⟨Z2995,Z6580,Z2995,Z2995⟩⟩,⟨⟨(R u15 Z309 15),(R Z4058 u86 86),(R (R Z7737 u98 98) u110 110),(R u15 Z309 15)⟩,⟨Z1181,Z4986,Z1181,Z1181⟩,⟨(R u108 Z2218 108),Z5958,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3152 127),Z6817,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4322,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1349,(R Z5124 u120 120),Z1349,Z1349⟩,⟨(R u49 Z2509 49),Z6108,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3326,(R Z6976 u70 70),Z3326,Z3326⟩⟩,⟨⟨Z678,Z4636,Z678,Z678⟩,⟨(R u32 Z1502 32),(R (R Z5379 u86 86) u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u84 Z2689 84),Z6304,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3585,(R Z7191 u82 82),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3849,Z7577,(R u1 Z103 1)⟩,⟨(R u84 Z950 84),Z4897,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1896 u38 38),(R Z5706 u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z3025 63),(R Z6692 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z353,(R Z4112 u120 120),Z353,Z353⟩,⟨Z1268,Z5020,Z1268,Z1268⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5994,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u118 Z3212 118),(R Z6839 u98 98),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u79 Z556 79),Z4384,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1393,Z5168,Z1393,Z1393⟩,⟨(R u113 Z2530 113),Z6160,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,(R (R Z7015 u70 70) u101 101),Z3395,Z3395⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z4712 u120 120),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1533,(R Z5414 u86 86),Z1533,Z1533⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u120 120),(R Z6412 u98 98),(R (R u118 (R Z2801 u86 86) 118) u120 120),(R (R u118 (R Z2801 u86 86) 118) u120 120)⟩,⟨Z3641,(R Z7229 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z159,Z3884,(R Z7633 u98 98),Z159⟩,⟨Z1026,Z4920,Z1026,Z1026⟩,⟨(R u104 Z2065 104),Z5785,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z3082,(R Z6731 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z423 1),Z4176,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1296,Z5053,Z1296,Z1296⟩,⟨Z2318,(R Z6042 u70 70),Z2318,Z2318⟩,⟨(R u127 Z3252 127),(R (R Z6884 u70 70) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z594,Z4448,Z594,Z594⟩,⟨(R u84 Z1428 84),(R Z5315 u86 86),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2551 49),(R (R Z6202 u82 82) u101 101),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,(R Z7072 u98 98),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z747 79),Z4747,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),Z5511,(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),(R Z6480 u110 110),(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩,⟨Z3697,(R (R Z7254 u82 82) u98 98),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,Z7411,(R u65 Z26 65)⟩,⟨(R u32 (R u15 Z768 15) 32),Z4813,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1808,Z5577,Z1808,Z1808⟩,⟨Z2961,(R (R Z6540 u98 98) u101 101),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z232 65),Z4020,(R (R Z7693 u98 98) u110 110),(R u65 Z232 65)⟩,⟨Z1142,Z4969,Z1142,Z1142⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5869 u120 120),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u108 Z3117 108),Z6773,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4292 u86 86),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1327,Z5102,Z1327,Z1327⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6086 u70 70) u110 110),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z6938 u70 70) u101 101),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4572,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1483,(R Z5350 u86 86),Z1483,Z1483⟩,⟨Z2645,(R Z6256 u98 98),Z2645,Z2645⟩,⟨Z3531,Z7142,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3808,Z7443,(R u1 Z43 1)⟩,⟨(R Z885 u20 20),Z4860,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u104 Z1851 104),Z5641,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u106 Z3003 106),Z6598,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z318 15),Z4076,(R Z7773 u101 101),(R u15 Z318 15)⟩,⟨Z1236,Z4990,Z1236,Z1236⟩,⟨(R u108 Z2225 108),Z5966,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3163 127),(R Z6821 u101 101),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z512,Z4352,Z512,Z512⟩,⟨(R Z1366 u31 31),Z5134,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u49 Z2515 49),Z6120,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3352,(R (R Z6984 u70 70) u101 101),Z3352,Z3352⟩⟩,⟨⟨Z684,Z4648,Z684,Z684⟩,⟨Z1508,(R Z5393 u86 86),Z1508,Z1508⟩,⟨(R u49 Z2712 49),Z6314,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3613,(R (R Z7198 u82 82) u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,Z7587,(R u65 Z117 65)⟩,⟨Z969,Z4903,Z969,Z969⟩,⟨Z1990,(R Z5765 u120 120),Z1990,Z1990⟩,⟨(R u127 Z3050 127),(R Z6713 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4132,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1283,Z5034,Z1283,Z1283⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6016 u110 110),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u118 Z3221 118),(R Z6845 u98 98),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z567,Z4406,Z567,Z567⟩,⟨Z1398,(R Z5180 u120 120),Z1398,Z1398⟩,⟨(R u113 Z2534 113),(R Z6172 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3417,(R Z7035 u70 70),Z3417,Z3417⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R Z4724 u120 120),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5418,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u63 Z2814 63),Z6428,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3651,(R Z7235 u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3918,(R Z7639 u110 110),(R Z167 u20 20)⟩,⟨Z1048,(R Z4940 u86 86),Z1048,Z1048⟩,⟨(R u104 Z2074 104),Z5824,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R Z3095 u44 44),Z6739,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),Z4188,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1300,(R Z5073 u86 86),Z1300,Z1300⟩,⟨(R (R Z2343 u101 101) u110 110),(R Z6052 u70 70),(R (R Z2343 u101 101) u110 110),(R (R Z2343 u101 101) u110 110)⟩,⟨(R u127 Z3256 127),(R Z6900 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z602,(R Z4460 u120 120),Z602,Z602⟩,⟨Z1436,(R Z5325 u86 86),Z1436,Z1436⟩,⟨Z2594,(R Z6212 u82 82),Z2594,Z2594⟩,⟨Z3467,(R Z7097 u98 98),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z751 79),(R Z4752 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5519,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2912,Z6492,Z2912,Z2912⟩,⟨Z3716,(R Z7264 u82 82),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3733,Z7296,(R u1 Z9 1)⟩,⟨(R u79 Z757 79),Z4763,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5543,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2930 49),(R Z6504 u101 101),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u84 Z184 84),(R Z3986 u86 86),(R (R Z7648 u98 98) u110 110),(R u84 Z184 84)⟩,⟨(R Z1071 u86 86),(R (R Z4949 u86 86) u120 120),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2104 u42 42),(R Z5832 u120 120),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3101,(R Z6752 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z450 65),(R Z4259 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1305,(R Z5080 u86 86),Z1305,Z1305⟩,⟨Z2358,(R Z6060 u70 70),Z2358,Z2358⟩,⟨(R u127 Z3261 127),(R (R (R Z6907 u70 70) u82 82) u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4484,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1456,(R Z5334 u86 86),Z1456,Z1456⟩,⟨(R u49 Z2609 49),(R Z6224 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3495,(R Z7108 u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R Z7424 u98 98),(R u65 Z31 65)⟩,⟨(R u79 Z791 79),Z4825,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1814,(R Z5585 u120 120),Z1814,Z1814⟩,⟨Z2987,(R (R Z6556 u98 98) u110 110),Z2987,Z2987⟩⟩,⟨⟨Z268,Z4036,Z7704,Z268⟩,⟨(R u88 Z1156 88),(R Z4976 u120 120),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2203,(R Z5879 u70 70),Z2203,Z2203⟩,⟨(R u63 Z3127 63),(R Z6785 u101 101),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4302 u86 86) u120 120),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1337,Z5110,Z1337,Z1337⟩,⟨Z2470,(R Z6098 u70 70),Z2470,Z2470⟩,⟨Z3317,(R (R Z6961 u70 70) u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z656 79),(R Z4578 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1494,(R (R Z5360 u86 86) u120 120),Z1494,Z1494⟩,⟨(R Z2669 u20 20),(R Z6280 u110 110),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3555,Z7171,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z88,Z3830,(R Z7453 u101 101),Z88⟩,⟨Z917,Z4866,Z917,Z917⟩,⟨(R u108 Z1864 108),Z5670,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u106 Z3008 106),(R (R Z6616 u101 101) u110 110),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z335 79),Z4098,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1257,Z5001,Z1257,Z1257⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5980,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3177,(R Z6829 u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z525 15),Z4364,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1381,Z5152,Z1381,Z1381⟩,⟨(R u49 Z2522 49),(R Z6131 u98 98),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3372,(R (R Z6992 u70 70) u98 98),Z3372,Z3372⟩⟩,⟨⟨Z691,Z4688,Z691,Z691⟩,⟨(R u32 Z1513 32),(R (R Z5405 u86 86) u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6346,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3618,(R (R Z7217 u82 82) u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R Z7594 u98 98),(R u65 Z129 65)⟩,⟨(R u84 Z1006 84),Z4911,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2013 104),(R Z5776 u120 120),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3062 127),(R Z6720 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4144,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1289,Z5046,Z1289,Z1289⟩,⟨(R u108 Z2293 108),(R Z6030 u70 70),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u63 Z3238 63),Z6855,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z582,Z4420,Z582,Z582⟩,⟨(R u32 Z1407 32),Z5188,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u113 Z2540 113),(R Z6188 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3436,(R Z7044 u82 82),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z735 15),Z4737,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5469,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2847 127),Z6448,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3668,(R (R Z7244 u82 82) u110 110),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3741,Z7331,(R u65 Z19 65)⟩,⟨(R u32 (R u15 Z761 15) 32),Z4767,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5549,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2946 113),Z6522,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z194,Z3998,Z7657,Z194⟩,⟨Z1081,Z4953,Z1081,Z1081⟩,⟨(R u106 Z2110 106),Z5855,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u108 Z3109 108),(R Z6758 u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z462,(R Z4264 u86 86),Z462,Z462⟩,⟨Z1315,(R (R Z5085 u86 86) u120 120),Z1315,Z1315⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6068 u70 70),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3266 63),(R (R Z6916 u70 70) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z618,Z4498,Z618,Z618⟩,⟨(R Z1471 u31 31),(R Z5338 u86 86),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2623 113),Z6242,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3505,Z7119,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3771,(R Z7430 u110 110),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4836,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1821,Z5611,Z1821,Z1821⟩,⟨(R Z2991 u42 42),(R Z6567 u98 98),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z300,Z4044,(R Z7729 u110 110),Z300⟩,⟨(R u88 Z1162 88),Z4981,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2212 u44 44),Z5943,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3139 63),(R Z6808 u98 98),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u106 Z500 106),Z4314,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1341,Z5114,Z1341,Z1341⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6103 u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3323,(R (R Z6972 u70 70) u98 98),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z660 79),Z4628,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1499,(R Z5376 u86 86),Z1499,Z1499⟩,⟨(R u84 Z2682 84),Z6292,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3575,(R (R Z7184 u82 82) u110 110),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3843,(R Z7485 u110 110),(R u1 Z92 1)⟩,⟨(R Z941 u20 20),Z4890,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1892 u38 38),(R Z5699 u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z3013,(R Z6660 u110 110),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z344 79),Z4106,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1264,Z5017,Z1264,Z1264⟩,⟨(R u108 Z2277 108),Z5988,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R Z3199 u54 54),(R Z6835 u110 110),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z544 79),Z4374,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1389,Z5156,Z1389,Z1389⟩,⟨(R u113 Z2527 113),(R Z6140 u101 101),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3380,(R (R Z7000 u70 70) u98 98),Z3380,Z3380⟩⟩,⟨⟨Z703,Z4704,Z703,Z703⟩,⟨Z1517,(R Z5411 u86 86),Z1517,Z1517⟩,⟨(R u113 Z2744 113),Z6406,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3633,(R Z7226 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z146,Z3880,(R Z7611 u101 101),Z146⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4917,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5782,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z3073,(R Z6725 u70 70),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z415 1),Z4169,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1293,Z5050,Z1293,Z1293⟩,⟨Z2303,(R (R Z6035 u70 70) u82 82),Z2303,Z2303⟩,⟨(R u127 Z3249 127),Z6873,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4432,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u84 Z1422 84),Z5192,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u49 Z2545 49),(R (R Z6196 u82 82) u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3455,Z7067,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z744 79),Z4743,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),(R Z5503 u120 120),(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨(R Z2855 u120 120),(R Z6456 u98 98),(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3684,(R (R (R Z7249 u82 82) u98 98) u101 101),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3747,Z7352,(R u65 Z23 65)⟩,⟨(R u15 Z765 15),(R (R Z4796 u86 86) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1788,Z5572,Z1788,Z1788⟩,⟨(R u113 Z2955 113),(R Z6536 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4010,(R Z7688 u98 98),(R u1 Z206 1)⟩,⟨(R (R Z1102 u24 24) u54 54),Z4964,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u106 Z2119 106),Z5864,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u108 Z3113 108),Z6768,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4276 u86 86),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1321,Z5089,Z1321,Z1321⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6078 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),(R Z6934 u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4558,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1480,(R Z5346 u86 86),Z1480,Z1480⟩,⟨(R u113 Z2634 113),Z6250,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3521,(R (R Z7133 u98 98) u110 110),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,Z7435,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4845,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5616,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u106 Z2997 106),(R Z6588 u110 110),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4060 u86 86),(R Z7740 u98 98),(R u15 Z314 15)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4987,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u108 Z2219 108),Z5960,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3153 127),Z6818,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4324,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1355,Z5125,Z1355,Z1355⟩,⟨(R u49 Z2510 49),Z6110,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3327,(R (R Z6978 u70 70) u110 110),Z3327,Z3327⟩⟩,⟨⟨Z679,(R Z4638 u120 120),Z679,Z679⟩,⟨(R u32 Z1503 32),(R Z5380 u86 86),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u84 Z2693 84),Z6306,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3589,(R (R Z7192 u82 82) u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R Z7578 u98 98),(R u1 Z104 1)⟩,⟨(R u84 Z951 84),(R Z4898 u120 120),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1897,Z5762,Z1897,Z1897⟩,⟨(R u63 Z3037 63),(R Z6700 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z354,Z4116,Z354,Z354⟩,⟨Z1273,Z5030,Z1273,Z1273⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5996,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u118 Z3214 118),(R (R Z6840 u98 98) u101 101),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u79 Z557 79),Z4392,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1394,Z5170,Z1394,Z1394⟩,⟨(R u113 Z2531 113),Z6166,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,(R Z7024 u70 70),Z3397,Z3397⟩⟩,⟨⟨(R Z720 u110 110),Z4716,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1536,(R (R Z5415 u86 86) u120 120),Z1536,Z1536⟩,⟨Z2806,Z6414,Z2806,Z2806⟩,⟨Z3642,(R (R Z7230 u82 82) u101 101),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3885,Z7634,(R Z162 u20 20)⟩,⟨Z1038,(R Z4937 u86 86),Z1038,Z1038⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z5786 u120 120),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨Z3086,Z6735,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z424 1),(R Z4178 u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1297,(R Z5054 u120 120),Z1297,Z1297⟩,⟨Z2319,(R Z6043 u70 70),Z2319,Z2319⟩,⟨(R u127 Z3253 127),(R Z6889 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4452,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u84 Z1429 84),(R Z5317 u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R (R Z6203 u82 82) u101 101),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3463,Z7081,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z748 79),(R Z4748 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),Z5515,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),Z6482,(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩,⟨Z3699,(R (R Z7256 u82 82) u98 98),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3759,Z7412,(R u65 Z27 65)⟩,⟨(R u79 Z785 79),Z4816,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1809,(R Z5581 u120 120),Z1809,Z1809⟩,⟨Z2965,(R Z6546 u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z237 65),Z4026,(R Z7694 u98 98),(R u65 Z237 65)⟩,⟨(R (R Z1150 u24 24) u31 31),Z4971,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R u106 Z2172 106),(R Z5870 u120 120),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3119,Z6781,Z3119,Z3119⟩⟩,⟨⟨Z488,(R Z4294 u86 86),Z488,Z488⟩,⟨Z1330,Z5103,Z1330,Z1330⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6087 u70 70) u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z6942 u70 70) u110 110),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4573,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1490,(R Z5351 u86 86),Z1490,Z1490⟩,⟨Z2647,Z6258,Z2647,Z2647⟩,⟨Z3536,Z7144,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R Z7444 u98 98),(R u1 Z44 1)⟩,⟨(R Z886 u20 20),Z4862,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u108 Z1852 108),(R Z5647 u120 120),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z3004,Z6600,Z3004,Z3004⟩⟩,⟨⟨(R u15 Z320 15),Z4082,Z7784,(R u15 Z320 15)⟩,⟨Z1238,Z4992,Z1238,Z1238⟩,⟨Z2241,Z5968,Z2241,Z2241⟩,⟨(R u127 Z3164 127),Z6823,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4354,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1369,(R Z5135 u120 120),Z1369,Z1369⟩,⟨(R u49 Z2516 49),Z6124,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3353,(R Z6986 u70 70),Z3353,Z3353⟩⟩,⟨⟨Z686,Z4676,Z686,Z686⟩,⟨Z1509,(R (R Z5394 u86 86) u120 120),Z1509,Z1509⟩,⟨(R u49 Z2717 49),(R Z6318 u101 101),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3614,(R Z7199 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3862,(R Z7588 u98 98),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4905 u86 86),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2001 u40 40),Z5766,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3051 127),(R (R Z6714 u70 70) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4134,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1285,Z5042,Z1285,Z1285⟩,⟨(R u108 Z2285 108),Z6018,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R Z3226 u110 110),(R Z6847 u98 98),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z573,Z4408,Z573,Z573⟩,⟨(R u32 Z1400 32),Z5182,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u113 Z2535 113),(R Z6174 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3418,(R Z7040 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z726 15),(R Z4726 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1549 u96 96),Z5421,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u63 Z2815 63),(R Z6436 u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3652,(R Z7237 u82 82),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3959,Z7640,(R u84 Z175 84)⟩,⟨Z1063,(R Z4942 u86 86),Z1063,Z1063⟩,⟨(R (R u104 Z2081 104) u120 120),Z5827,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R Z3096 u44 44),Z6745,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4254 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1301,(R Z5074 u86 86),Z1301,Z1301⟩,⟨(R Z2344 u110 110),(R Z6054 u70 70),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3257 127),(R (R Z6901 u70 70) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z603,Z4464,Z603,Z603⟩,⟨(R u84 Z1440 84),(R Z5327 u86 86),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2595 49),(R (R Z6218 u82 82) u110 110),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3488,Z7098,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z752 79),Z4755,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5522,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2920 49),(R Z6494 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3719,(R Z7280 u82 82),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R Z7297 u98 98),(R u1 Z12 1)⟩,⟨Z758,Z4764,Z758,Z758⟩,⟨(R (R Z1734 u38 38) u42 42),Z5546,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2932 49),Z6510,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u84 Z186 84),(R Z3988 u86 86),(R Z7649 u98 98),(R u84 Z186 84)⟩,⟨(R Z1072 u86 86),(R Z4950 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2105 u42 42),Z5833,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u108 Z3105 108),(R Z6753 u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4260 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1306,(R Z5082 u86 86),Z1306,Z1306⟩,⟨Z2364,(R (R Z6062 u70 70) u98 98),Z2364,Z2364⟩,⟨(R u127 Z3263 127),(R (R Z6908 u70 70) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u108 Z610 108),Z4490,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1464,(R Z5335 u86 86),Z1464,Z1464⟩,⟨(R u49 Z2610 49),(R Z6230 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3496,(R Z7114 u110 110),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3764,Z7425,(R u65 Z32 65)⟩,⟨(R u79 Z793 79),Z4826,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1815,Z5586,Z1815,Z1815⟩,⟨(R Z2988 u42 42),(R Z6558 u98 98),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4038 u120 120),(R Z7709 u101 101),(R Z269 u38 38)⟩,⟨(R u88 Z1158 88),Z4977,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2204,(R Z5887 u82 82),Z2204,Z2204⟩,⟨(R u63 Z3128 63),Z6790,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z497,(R (R Z4304 u86 86) u120 120),Z497,Z497⟩,⟨(R Z1338 u82 82),Z5111,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6099 u70 70),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3318,(R (R Z6967 u70 70) u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z657 79),(R Z4579 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1495,(R Z5361 u86 86),Z1495,Z1495⟩,⟨(R Z2670 u20 20),Z6282,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3557,(R Z7173 u82 82),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3831,Z7458,(R u1 Z89 1)⟩,⟨Z934,Z4867,Z934,Z934⟩,⟨Z1885,Z5671,Z1885,Z1885⟩,⟨Z3009,(R Z6620 u101 101),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z340 79),Z4100,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1259,Z5013,Z1259,Z1259⟩,⟨(R u108 Z2273 108),Z5982,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3183,Z6830,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z531 15),Z4366,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1382,Z5153,Z1382,Z1382⟩,⟨(R u49 Z2524 49),(R Z6132 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3375,(R (R Z6995 u70 70) u98 98),Z3375,Z3375⟩⟩,⟨⟨Z692,Z4696,Z692,Z692⟩,⟨(R u32 Z1514 32),(R Z5406 u86 86),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6348,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3619,(R Z7218 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R Z7596 u98 98),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4913,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z2029 u101 101),Z5779,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R u127 Z3063 127),(R (R Z6721 u70 70) u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4152,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1290,Z5047,Z1290,Z1290⟩,⟨Z2295,(R Z6031 u70 70),Z2295,Z2295⟩,⟨(R u63 Z3241 63),(R Z6860 u101 101),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4422,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1410,Z5189,Z1410,Z1410⟩,⟨Z2541,(R Z6190 u82 82),Z2541,Z2541⟩,⟨Z3437,(R Z7050 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4738,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5471,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2849 127),Z6450,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3670,(R Z7245 u82 82),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3742,(R Z7343 u98 98),(R u65 Z20 65)⟩,⟨(R u15 Z762 15),(R Z4786 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1770,Z5550,Z1770,Z1770⟩,⟨(R u113 Z2947 113),Z6524,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z199 1),Z4000,(R Z7674 u110 110),(R u1 Z199 1)⟩,⟨Z1082,Z4956,Z1082,Z1082⟩,⟨(R u106 Z2113 106),(R Z5857 u120 120),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3110,(R (R Z6760 u82 82) u110 110),Z3110,Z3110⟩⟩,⟨⟨Z471,(R Z4266 u86 86),Z471,Z471⟩,⟨Z1317,(R Z5086 u86 86),Z1317,Z1317⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z6070 u70 70) u101 101),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3267 63),(R Z6917 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4500,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1473 u31 31),(R Z5339 u86 86),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u113 Z2624 113),Z6244,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3506,Z7125,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,Z7431,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4839,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1822,Z5613,Z1822,Z1822⟩,⟨Z2992,(R Z6568 u98 98),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z302 15),Z4048,Z7731,(R u15 Z302 15)⟩,⟨(R u88 Z1165 88),Z4983,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2214 u44 44),(R Z5954 u70 70),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3140 63),Z6809,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 Z501 106),Z4316,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1343,Z5115,Z1343,Z1343⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6104 u82 82),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3324,(R Z6973 u70 70),Z3324,Z3324⟩⟩,⟨⟨Z669,Z4632,Z669,Z669⟩,⟨Z1500,(R Z5377 u86 86),Z1500,Z1500⟩,⟨(R u84 Z2683 84),Z6298,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3578,(R Z7187 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3847,Z7487,(R u1 Z100 1)⟩,⟨(R u84 Z948 84),Z4894,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1893 u38 38),(R Z5702 u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3018,Z6664,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z346 79),Z4108,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1265,(R Z5018 u120 120),Z1265,Z1265⟩,⟨(R u108 Z2278 108),(R Z5990 u98 98),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3201 u54 54),Z6836,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z550 79),Z4376,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1390,Z5166,Z1390,Z1390⟩,⟨(R u113 Z2528 113),Z6148,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3392,(R Z7006 u70 70),Z3392,Z3392⟩⟩,⟨⟨Z709,Z4708,Z709,Z709⟩,⟨Z1520,(R (R Z5412 u86 86) u120 120),Z1520,Z1520⟩,⟨(R u118 (R u102 Z2787 102) 118),Z6408,(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,⟨Z3637,(R Z7227 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z152,Z3881,(R Z7629 u110 110),Z152⟩,⟨Z1023,(R Z4918 u120 120),Z1023,Z1023⟩,⟨(R u104 Z2061 104),(R Z5783 u120 120),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3075,(R (R Z6727 u70 70) u110 110),Z3075,Z3075⟩⟩,⟨⟨(R u1 Z420 1),Z4172,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1294,(R Z5051 u120 120),Z1294,Z1294⟩,⟨Z2304,(R (R Z6036 u70 70) u82 82),Z2304,Z2304⟩,⟨(R u127 Z3250 127),(R Z6878 u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4438,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1423,(R Z5313 u86 86),Z1423,Z1423⟩,⟨(R u49 Z2549 49),(R Z6198 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,Z7070,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z745 79),Z4745,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),Z5504,(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨(R (R Z2880 u40 40) u54 54),Z6460,(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,⟨Z3686,(R (R Z7251 u82 82) u98 98),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3749,(R (R Z7358 u98 98) u110 110),(R u65 Z24 65)⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z4797 u86 86),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1789,Z5573,Z1789,Z1789⟩,⟨(R u113 Z2956 113),(R (R Z6538 u98 98) u101 101),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4012,(R (R Z7689 u98 98) u101 101),(R u1 Z207 1)⟩,⟨Z1129,Z4966,Z1129,Z1129⟩,⟨Z2135,(R Z5867 u120 120),Z2135,Z2135⟩,⟨(R u108 Z3114 108),(R Z6769 u98 98),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4282 u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1324,Z5092,Z1324,Z1324⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6079 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z6936 u70 70) u98 98),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4560,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1481,(R Z5348 u86 86),Z1481,Z1481⟩,⟨(R u113 Z2635 113),Z6252,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3524,(R Z7134 u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3797,(R Z7440 u110 110),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4847,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5630,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2998,Z6590,Z2998,Z2998⟩⟩,⟨⟨(R u15 Z315 15),Z4068,(R (R Z7763 u98 98) u110 110),(R u15 Z315 15)⟩,⟨(R (R (R u88 (R Z1232 u86 86) 88) u96 96) u120 120),(R Z4988 u120 120),(R (R (R u88 (R Z1232 u86 86) 88) u96 96) u120 120),(R (R (R u88 (R Z1232 u86 86) 88) u96 96) u120 120)⟩,⟨(R u108 Z2223 108),(R Z5962 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3154 127),(R Z6819 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4338,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1356,Z5128,Z1356,Z1356⟩,⟨(R u49 Z2511 49),Z6112,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3328,(R Z6981 u70 70),Z3328,Z3328⟩⟩,⟨⟨Z680,(R Z4640 u120 120),Z680,Z680⟩,⟨(R u32 Z1504 32),(R Z5381 u86 86),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2694 u120 120),(R Z6310 u98 98),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3591,(R Z7193 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3858,(R Z7584 u110 110),(R u65 Z115 65)⟩,⟨(R u84 Z952 84),Z4899,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1977,Z5763,Z1977,Z1977⟩,⟨(R u127 Z3045 127),Z6706,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z364,Z4120,Z364,Z364⟩,⟨Z1274,Z5031,Z1274,Z1274⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6000 u101 101),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3216,(R Z6842 u98 98),Z3216,Z3216⟩⟩,⟨⟨Z562,Z4400,Z562,Z562⟩,⟨(R u32 Z1395 32),Z5171,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u113 Z2532 113),Z6168,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3399,(R (R Z7031 u70 70) u110 110),Z3399,Z3399⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z4720,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1545,(R (R Z5416 u86 86) u120 120),Z1545,Z1545⟩,⟨(R u63 Z2808 63),Z6416,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3647,(R Z7232 u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3886,(R Z7635 u101 101),(R Z164 u20 20)⟩,⟨Z1044,(R Z4938 u86 86),Z1044,Z1044⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z5787 u120 120),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R Z3092 u44 44),Z6737,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4180 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1298,(R Z5055 u120 120),Z1298,Z1298⟩,⟨Z2321,(R Z6050 u70 70),Z2321,Z2321⟩,⟨(R u127 Z3254 127),(R Z6890 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4456,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u84 Z1434 84),(R Z5319 u86 86),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u113 Z2569 113),(R (R Z6204 u82 82) u101 101),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3464,Z7095,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z749 79),Z4749,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1659,Z5517,Z1659,Z1659⟩,⟨(R (R Z2884 u24 24) u40 40),Z6484,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3701,(R (R Z7261 u82 82) u110 110),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3760,(R Z7419 u110 110),(R u65 Z28 65)⟩,⟨(R u79 Z786 79),Z4820,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1810,Z5582,Z1810,Z1810⟩,⟨Z2966,(R Z6547 u98 98),Z2966,Z2966⟩⟩,⟨⟨(R (R Z244 u70 70) u101 101),Z4028,(R Z7696 u98 98),(R (R Z244 u70 70) u101 101)⟩,⟨(R (R Z1151 u24 24) u31 31),Z4973,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5871,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3124,Z6782,Z3124,Z3124⟩⟩,⟨⟨(R u106 Z489 106),(R Z4296 u86 86),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1333,Z5105,Z1333,Z1333⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6088 u70 70) u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),(R Z6943 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4575,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1491,(R Z5353 u86 86),Z1491,Z1491⟩,⟨Z2652,Z6260,Z2652,Z2652⟩,⟨Z3538,(R Z7151 u101 101),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,(R (R Z7445 u98 98) u101 101),(R u1 Z45 1)⟩,⟨(R Z887 u20 20),Z4863,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u108 Z1853 108),Z5648,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u106 Z3005 106),(R Z6607 u101 101),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z328 79),Z4084,(R Z7791 u110 110),(R u79 Z328 79)⟩,⟨Z1241,Z4996,Z1241,Z1241⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5970,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3165 127),(R Z6825 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4356,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1370,Z5136,Z1370,Z1370⟩,⟨(R u49 Z2517 49),Z6126,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3355,(R (R Z6988 u70 70) u110 110),Z3355,Z3355⟩⟩,⟨⟨Z688,Z4680,Z688,Z688⟩,⟨Z1510,(R Z5395 u86 86),Z1510,Z1510⟩,⟨(R u49 Z2718 49),(R Z6336 u110 110),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3615,(R Z7201 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R (R Z7589 u98 98) u101 101),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4907,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2002 u40 40),Z5767,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3056 127),(R Z6716 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4136,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1286,Z5043,Z1286,Z1286⟩,⟨(R u108 Z2286 108),Z6020,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u63 Z3233 63),(R Z6848 u101 101),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z576,(R Z4412 u120 120),Z576,Z576⟩,⟨(R u32 Z1401 32),(R Z5184 u120 120),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2536 113),(R Z6182 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3420,(R Z7041 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z727 15),(R Z4728 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5427,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u63 Z2820 63),Z6438,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3661,(R (R Z7238 u82 82) u98 98),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3974,Z7642,(R u84 Z177 84)⟩,⟨Z1064,(R Z4944 u86 86),Z1064,Z1064⟩,⟨Z2083,Z5828,Z2083,Z2083⟩,⟨(R Z3097 u44 44),Z6747,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4256 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1302,(R Z5075 u86 86),Z1302,Z1302⟩,⟨(R (R Z2345 u101 101) u110 110),(R Z6056 u70 70),(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,⟨(R u127 Z3258 127),(R (R Z6904 u70 70) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4474,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1443 u96 96),(R Z5328 u86 86),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2596 49),(R (R Z6219 u82 82) u110 110),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3489,Z7104,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z753 79),Z4756,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5528,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2921 49),(R Z6496 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3721,(R (R Z7287 u82 82) u110 110),Z3721,Z3721⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30208 ok30208)
