import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s34137 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440955) (lf 990883184735125542) (lf 90117)) (node (lf 8191210140627507527822) (lf 7379562399781945344016) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 128106595147973) (lf 860268901815189512) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584211023) (lf 747672307484426248) (lf 7584211023) (lf 7584211023))) (node (node (lf 79791760533807327459983364) (lf 3391851) (lf 1044943972449714246) (lf 79791760533807327459983364)) (node (lf 11745419407) (lf 7379481341585722294300) (lf 11745419407) (lf 11745419407)) (node (lf 12470404365078690807826) (lf 105013292859412) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16443547829) (lf 8560172030501967134728) (lf 16443547829) (lf 16443547829))) (node (node (lf 5570256915) (lf 837759151089598488) (lf 5570256915) (lf 5570256915)) (node (lf 101717107859607) (lf 105564793733166) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 122606686912550) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025499227619436) (lf 1044943972181000204) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12416393367) (lf 1116994973108994106) (lf 12416393367) (lf 12416393367)) (node (lf 1441222253865320480) (lf 963882483865796680) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16443547845) (lf 1004411581708681284) (lf 16443547845) (lf 16443547845)) (node (lf 3178765) (lf 97859890659364) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335431) (lf 3342661) (lf 891820483057057834) (lf 1335431)) (node (lf 303139) (lf 117657408552976) (lf 303139) (lf 303139)) (node (lf 12175328519691862294538) (lf 1004410478170505224) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129856946281) (lf 7453151213295266594824) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (node (lf 32439284441139) (lf 9150666010240467468316) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443400341) (lf 891794096455729172) (lf 16443400341) (lf 16443400341)) (node (lf 16577781943) (lf 990866692060708872) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004497941) (lf 837759151358033948) (lf 29139004497941) (lf 29139004497941)) (node (lf 136902151184565) (lf 109963242962996) (lf 136902151184565) (lf 136902151184565)) (node (lf 16980353181) (lf 105014501408806) (lf 16980353181) (lf 16980353181)) (node (lf 115457138689183988937637950) (lf 81371108507668) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107389979) (lf 13422362691) (lf 6107389979) (lf 6107389979)) (node (lf 1459221259681833026) (lf 1080977173957705806) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16040911015) (lf 1099000917779185732) (lf 16040911015) (lf 16040911015)) (node (lf 3408153) (lf 111063023042596) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630814725) (lf 3342673) (lf 9002893911361545863218) (lf 4630814725)) (node (lf 56628003282983) (lf 7379517368183718068248) (lf 56628003282983) (lf 56628003282983)) (node (lf 120960038027460) (lf 1098953083654496264) (lf 120960038027460) (lf 120960038027460)) (node (lf 7718199347) (lf 74774038741000) (lf 7718199347) (lf 7718199347))) (node (node (lf 1206980094371930116) (lf 3383707) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 8929043885775664726162) (lf 1116994970222805032) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12617996332616565440534) (lf 122606686879780) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712130745) (lf 12348325900) (lf 16712130745) (lf 16712130745))) (node (node (lf 1237015) (lf 117658683621416) (lf 1237015) (lf 1237015)) (node (lf 16845856923) (lf 9150485880549023481910) (lf 16845856923) (lf 16845856923)) (node (lf 876611) (lf 12818677802) (lf 876611) (lf 876611)) (node (lf 9445859000902036996286) (lf 828760197903564820) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51129505521677) (lf 1135024764781297750) (lf 51129505521677) (lf 51129505521677)) (node (lf 47834058006599) (lf 119860592590926) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807751456828358694338600) (lf 1044957722653294666) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227941) (lf 990907372917112868) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208302727) (lf 3244381) (lf 1044950574619754578) (lf 11208302727)) (node (lf 57727112241161) (lf 113259898847256) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770998018190) (lf 122608700391436) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724936103172250681444) (lf 1044909887320309768) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 7600842263877932630150) (lf 878297594512916496) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416622741) (lf 131955086458920) (lf 12416622741) (lf 12416622741)) (node (lf 1794139) (lf 115461539381284) (lf 1794139) (lf 1794139)) (node (lf 8255266907) (lf 101167015542796) (lf 8255266907) (lf 8255266907))) (node (node (lf 14429642887) (lf 963869287243235380) (lf 14429642887) (lf 14429642887)) (node (lf 2072757) (lf 9150485886046581620800) (lf 2072757) (lf 2072757)) (node (lf 1990819) (lf 122608701341764) (lf 1990819) (lf 1990819)) (node (lf 3227907) (lf 9002902902068126203924) (lf 3227907) (lf 3227907))) (node (node (lf 778263) (lf 7084252365015470014480) (lf 778263) (lf 778263)) (node (lf 8486430125394151096454) (lf 122605479125012) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742763) (lf 120959097733212) (lf 7315742763) (lf 7315742763)) (node (lf 3408175) (lf 7748434242956652068902) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 1098969576329019430) (lf 155659)) (node (lf 4362346525) (lf 7896107262643771342864) (lf 4362346525) (lf 4362346525)) (node (lf 128106595147913) (lf 105012487553032) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449731119) (lf 945830694041518088) (lf 7449731119) (lf 7449731119))) (node (node (lf 110510650499207) (lf 3260781) (lf 8560280157574954451026) (lf 110510650499207)) (node (lf 1071961176664227982) (lf 8043681221830785957916) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 1004393986301149204) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 8117459179931387346952) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 963859940656201752) (lf 10403094675) (lf 10403094675)) (node (lf 135801968320663) (lf 109962840309806) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 105015709843494) (lf 1810525) (lf 1810525)) (node (lf 16980599005) (lf 120953527566348) (lf 16980599005) (lf 16980599005))) (node (node (lf 101715094446217) (lf 927848738507571264) (lf 101715094446217) (lf 101715094446217)) (node (lf 2105537) (lf 8043708267617806041160) (lf 2105537) (lf 2105537)) (node (lf 7986815079) (lf 945863680263340100) (lf 7986815079) (lf 7986815079)) (node (lf 3293453) (lf 120952453414948) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3342663) (lf 1044943972181000234) (lf 1335443)) (node (lf 1368227) (lf 138548129792016) (lf 1368227) (lf 1368227)) (node (lf 129207314784459) (lf 1004418174752014344) (lf 129207314784459) (lf 129207314784459)) (node (lf 8657969261) (lf 666607518889443336) (lf 8657969261) (lf 8657969261))) (node (node (lf 5033287691) (lf 3473785) (lf 5033287691) (lf 5033287691)) (node (lf 63225878470707) (lf 819754091852234792) (lf 63225878470707) (lf 63225878470707)) (node (lf 2007237) (lf 1004418175557320724) (lf 2007237) (lf 2007237)) (node (lf 66528440393833) (lf 1098953083654602760) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10182836929063844724740) (lf 13087506460) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1116998273120780468) (lf 117659824472116) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 778327) (lf 122607492284458) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 828753600833699860) (lf 2105567) (lf 2105567))) (node (node (lf 14698127515) (lf 1671203) (lf 14698127515) (lf 14698127515)) (node (lf 1459221259480481796) (lf 1080981572004216918) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9076870068535266164902) (lf 990900776048754758) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375389) (lf 12348915748) (lf 3375389) (lf 3375389)))) (node (node (node (lf 107762072748165) (lf 3277139) (lf 1098976173398786098) (lf 107762072748165)) (node (lf 56628003266567) (lf 918839887300919320) (lf 56628003266567) (lf 56628003266567)) (node (lf 14765629636) (lf 122605478772748) (lf 14765629636) (lf 14765629636)) (node (lf 16443662515) (lf 7231871349203642138632) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301723147) (lf 3506559) (lf 5301723147) (lf 5301723147)) (node (lf 29140480991253) (lf 12885426216) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577650887) (lf 105015306240036) (lf 16577650887) (lf 16577650887)) (node (lf 136905641238713) (lf 127550328438796) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5838675991) (lf 1597480) (lf 5838675991) (lf 5838675991)) (node (lf 12953542813) (lf 117659958689846) (lf 12953542813) (lf 12953542813)) (node (lf 1925349) (lf 122607895986226) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 801722104780570644) (lf 8658067521) (lf 8658067521))) (node (node (lf 10478164982626875817996) (lf 16107724912) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 56630687883271) (lf 119861129461846) (lf 56630687883271) (lf 56630687883271)) (node (lf 136905372803301) (lf 1004423677276291154) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162407) (lf 120953527566372) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 1098999267706437724) (lf 11208417415)) (node (lf 1333122667058085896) (lf 9298140881439586730008) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 7583948817) (lf 122609640030220) (lf 7583948817) (lf 7583948817)) (node (lf 139104933028083) (lf 7231925392399170682888) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1140957193) (lf 878307490117713936) (lf 1140957193) (lf 1140957193)) (node (lf 1098979476296319124) (lf 14362001448) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51133398212635) (lf 120952655151140) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599003) (lf 108863999754252) (lf 16980599003) (lf 16980599003))) (node (node (lf 13745439023113) (lf 837769597188259894) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 13691781184) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 122609640865874) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 1044916484659019796) (lf 3293443) (lf 3293443))) (node (node (lf 1319063) (lf 8855139796094808195088) (lf 1319063) (lf 1319063)) (node (lf 4899528773) (lf 14966784063) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133265261412394) (lf 1099000919389798492) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3522863) (lf 9002812839971183280166) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 107764488110122) (lf 77978150488493595035746308)) (node (lf 10805813401) (lf 9298059812248247402512) (lf 10805813401) (lf 10805813401)) (node (lf 15638012041) (lf 1004393985495842824) (lf 15638012041) (lf 15638012041)) (node (lf 16175194287) (lf 1098953083653816328) (lf 16175194287) (lf 16175194287))) (node (node (lf 110511187370117) (lf 3408241) (lf 1098993765584830546) (lf 110511187370117)) (node (lf 16174817455) (lf 1080976071224852508) (lf 16174817455) (lf 16174817455)) (node (lf 1810643) (lf 801722103908155412) (lf 1810643) (lf 1810643)) (node (lf 7986667575) (lf 8117477194329896861704) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 1080953530968047640) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 117659421818926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 191323345494044) (lf 1004411579695415334) (lf 191323345494044) (lf 191323345494044)) (node (lf 1153060609606975708) (lf 747678904554389524) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10805780617) (lf 1080971125838446656) (lf 10805780617) (lf 10805780617)) (node (lf 581699) (lf 119860189937736) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 1044942878508122180) (lf 7986798631) (lf 7986798631)) (node (lf 3490067) (lf 101167015542820) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1409359877) (lf 3244363) (lf 891813893235064882) (lf 1409359877)) (node (lf 10773132748219717271556) (lf 810731499300388888) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 129207314768011) (lf 1004423672310235144) (lf 129207314768011) (lf 129207314768011)) (node (lf 140753663541480) (lf 801715503818375176) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 102816619602099) (lf 12080021544) (lf 102816619602099) (lf 102816619602099)) (node (lf 14832672917) (lf 1044940126843371540) (lf 14832672917) (lf 14832672917)) (node (lf 1693423836756623476) (lf 101165002031116) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10537312403) (lf 100066497314856) (lf 10537312403) (lf 10537312403)) (node (lf 1116998273120764056) (lf 138550545711156) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1827023) (lf 107758515421226) (lf 1827023) (lf 1827023)) (node (lf 2056415) (lf 8560036929110215540756) (lf 2056415) (lf 2056415))) (node (node (lf 14698111115) (lf 13825761358) (lf 14698111115) (lf 14698111115)) (node (lf 15369576645) (lf 1117012568046501978) (lf 15369576645) (lf 15369576645)) (node (lf 66527500754985) (lf 1044957722384859206) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359007) (lf 990899676335603748) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3424599) (lf 1044942878038360132) (lf 4764803079)) (node (lf 100617059360903) (lf 8043681219631762702360) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028197556295) (lf 105014500835340) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315699) (lf 8560036922513145774088) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956875) (lf 100066497421366) (lf 9731956875) (lf 9731956875)) (node (lf 1387137825643986964) (lf 963880277192015912) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 2040023) (lf 14966784036) (lf 2040023) (lf 2040023)) (node (lf 17249018041) (lf 101166210138124) (lf 17249018041) (lf 17249018041))) (node (node (lf 5838921751) (lf 11678277678) (lf 5838921751) (lf 5838921751)) (node (lf 1532061) (lf 9298023806540972556346) (lf 1532061) (lf 1532061)) (node (lf 1925351) (lf 1004418177570586674) (lf 1925351) (lf 1925351)) (node (lf 17249050873) (lf 1044936278552674324) (lf 17249050873) (lf 17249050873))) (node (node (lf 14832378013) (lf 16913031292) (lf 14832378013) (lf 14832378013)) (node (lf 98531217821732469624815622) (lf 131956025983066) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052579048063176) (lf 115461539594322) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3457321) (lf 134148204101668) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1122313) (lf 3309923) (lf 8560181070686570725444) (lf 1122313)) (node (lf 10994736881380318601250) (lf 9150666008041444212760) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1513271052682723344) (lf 127556167467020) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 16443662517) (lf 891813890416492552) (lf 16443662517) (lf 16443662517))) (node (node (lf 10805715081) (lf 13087408144) (lf 10805715081) (lf 10805715081)) (node (lf 65424633258007) (lf 16643981352) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825607806998102042) (lf 7248273444) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16846250203) (lf 127555697704972) (lf 16846250203) (lf 16846250203))) (node (node (lf 1261021641035644936) (lf 13087719478) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 516143) (lf 113262583201856) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 127556168122472) (lf 7852630117) (lf 7852630117)) (node (lf 3457287) (lf 801731996492808228) (lf 3457287) (lf 3457287))) (node (node (lf 1269911) (lf 900799095143464976) (lf 1269911) (lf 1269911)) (node (lf 4899528713) (lf 122609640030271) (lf 4899528713) (lf 4899528713)) (node (lf 68727060930667) (lf 1099005865245966440) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309875) (lf 1044936279760633894) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 120958627840042) (lf 1335429)) (node (lf 12953329817) (lf 1080976070419546128) (lf 12953329817) (lf 12953329817)) (node (lf 50033081278475) (lf 101164197077000) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911023) (lf 6567707497755597504520) (lf 16040911023) (lf 16040911023))) (node (node (lf 900799099506311300) (lf 3228021) (lf 1099005860212736104) (lf 900799099506311300)) (node (lf 1974417) (lf 117658213859356) (lf 1974417) (lf 1974417)) (node (lf 14832787653) (lf 122607895740436) (lf 14832787653) (lf 14832787653)) (node (lf 16712130743) (lf 8560235080896750436360) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 1134996726496591896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297269) (lf 100067638165556) (lf 136901614297269) (lf 136901614297269)) (node (lf 139103053766861) (lf 990896932522786854) (lf 139103053766861) (lf 139103053766861)) (node (lf 1007711) (lf 891794094777729044) (lf 1007711) (lf 1007711))) (node (node (lf 1269787) (lf 927851487487967304) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 138551887888456) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 107759388057668) (lf 16577798375) (lf 16577798375)) (node (lf 3293461) (lf 97863783039012) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483134469) (lf 3211601) (lf 1098979476094484530) (lf 2483134469)) (node (lf 10773348927598900822020) (lf 7379481339386699038744) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8634058123378647646346) (lf 74774039224328) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7986896979) (lf 909801896485879816) (lf 7986896979) (lf 7986896979))) (node (node (lf 9887580933094851559428) (lf 3441021) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102816619585683) (lf 12214255656) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761367) (lf 122605479493652) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 1098959680723648524) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537312389) (lf 109962102112296) (lf 10537312389) (lf 10537312389)) (node (lf 11585104751532957909018) (lf 9298023804341949300790) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 942183) (lf 122609640030250) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 101165002211348) (lf 2023615) (lf 2023615))) (node (node (lf 15944730714125) (lf 14362894422) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311429) (lf 1117024662674407536) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129453998121) (lf 1099000917913403462) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490079) (lf 990900775847247908) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4765048839) (lf 3440987) (lf 1044943977549987910) (lf 4765048839)) (node (lf 1035927981061849222) (lf 9298059816646293913624) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405532717199) (lf 12819300364) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727597867123) (lf 882780298319052808) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892706443) (lf 734170311808974864) (lf 13892706443) (lf 13892706443)) (node (lf 134702591025331) (lf 1135017065582231592) (lf 134702591025331) (lf 134702591025331)) (node (lf 1646745) (lf 108864469516324) (lf 1646745) (lf 1646745)) (node (lf 8389615731) (lf 1044926379994693644) (lf 8389615731) (lf 8389615731))) (node (node (lf 12282175639) (lf 864790095440904244) (lf 12282175639) (lf 12282175639)) (node (lf 16980123829) (lf 13691732026) (lf 16980123829) (lf 16980123829)) (node (lf 1990891) (lf 105015306715186) (lf 1990891) (lf 1990891)) (node (lf 1157563659344281792) (lf 8560172037099036901396) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 778273) (lf 5756068777307456864272) (lf 778273) (lf 778273)) (node (lf 127008023109831) (lf 138554572243056) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621465800) (lf 1099000918718709842) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3260715) (lf 1044926379994726438) (lf 3260715) (lf 3260715)))) (node (node (node (lf 22541666230281) (lf 3178857) (lf 1044942872938086468) (lf 22541666230281)) (node (lf 25841409253391) (lf 963856087935942684) (lf 25841409253391) (lf 25841409253391)) (node (lf 63228026216531) (lf 14966161420) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905641205941) (lf 1044936277747367944) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3422724115) (lf 89620398538776) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544503480342) (lf 6715425586424339398702) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 138003542139035) (lf 134153237332004) (lf 138003542139035) (lf 138003542139035)) (node (lf 2072701) (lf 945863679390810124) (lf 2072701) (lf 2072701))) (node (node (lf 101715094462613) (lf 864793393975787578) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564847) (lf 136352327729216) (lf 1564847) (lf 1564847)) (node (lf 7852564517) (lf 134153237889140) (lf 7852564517) (lf 7852564517)) (node (lf 3260681) (lf 990883183660941348) (lf 3260681) (lf 3260681))) (node (node (lf 1237135) (lf 95667175669776) (lf 1237135) (lf 1237135)) (node (lf 57729259970569) (lf 105012487356424) (lf 57729259970569) (lf 57729259970569)) (node (lf 1639378441399517284) (lf 134148204101727) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3506487) (lf 9002893904764476096550) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 155653) (lf 3473723) (lf 9003001991155533185062) (lf 155653)) (node (lf 1318945) (lf 918839886764048400) (lf 1318945) (lf 1318945)) (node (lf 110514274869385) (lf 666607518017028104) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584210991) (lf 101164196659208) (lf 7584210991) (lf 7584210991))) (node (node (lf 79791760605864921497911300) (lf 3178861) (lf 9003056051943247773766) (lf 79791760605864921497911300)) (node (lf 16040452263) (lf 98966515908636) (lf 16040452263) (lf 16040452263)) (node (lf 12470512451469747699730) (lf 81370236092436) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9298276040563618513076) (lf 882780301003620360) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5570453523) (lf 864780748853870616) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669479) (lf 9298023799943902789678) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 860285396503117862) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227619420) (lf 1044950569250865164) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 88520954912905) (lf 1135009371618508858) (lf 88520954912905) (lf 88520954912905)) (node (lf 1441222253865320480) (lf 13691846728) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 134155989721284) (lf 909834883244310596) (lf 134155989721284) (lf 134155989721284)) (node (lf 3195149) (lf 12348375076) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597575) (lf 3162439) (lf 1044942872669356074) (lf 1597575)) (node (lf 319523) (lf 119856431841296) (lf 319523) (lf 319523)) (node (lf 120410416455883) (lf 1004411577682149384) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211049) (lf 7748299118475156291592) (lf 7584211049) (lf 7584211049))) (node (node (lf 2885787659) (lf 3375481) (lf 2885787659) (lf 2885787659)) (node (lf 32439150206995) (lf 864786790262095912) (lf 32439150206995) (lf 32439150206995)) (node (lf 1810629) (lf 1004411578487455764) (lf 1810629) (lf 1810629)) (node (lf 16577650871) (lf 9003001974662858768392) (lf 16577650871) (lf 16577650871))) (node (node (lf 83417800140907063963435012) (lf 864780749122306076) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136901614280857) (lf 8855337974269622157364) (lf 136901614280857) (lf 136901614280857)) (node (lf 1135028616763637916) (lf 122606687453222) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105595) (lf 1098959680723779604) (lf 2105595) (lf 2105595))) (node (node (lf 10537361555) (lf 13423370312) (lf 10537361555) (lf 10537361555)) (node (lf 1459205866317692932) (lf 1117005970976735310) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16577781959) (lf 1004413780866187334) (lf 16577781959) (lf 16577781959)) (node (lf 3424537) (lf 115461069619236) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3162451) (lf 9002902918560800620594) (lf 10000343173)) (node (lf 56628540153895) (lf 918834389742698520) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758972100) (lf 1099000913752653832) (lf 13758972100) (lf 13758972100)) (node (lf 16577896691) (lf 1098953083654012936) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154255887) (lf 3408255) (lf 3154255887) (lf 3154255887)) (node (lf 8929061900174174208146) (lf 1135009369000722472) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12618104422856248672278) (lf 12818137124) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956283625) (lf 107756703219724) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1677910035) (lf 117653516083240) (lf 1677910035) (lf 1677910035)) (node (lf 138001260109979) (lf 963882482657837110) (lf 138001260109979) (lf 138001260109979)) (node (lf 876579) (lf 14966161450) (lf 876579) (lf 876579)) (node (lf 2105473) (lf 7231925398996240449556) (lf 2105473) (lf 2105473))) (node (node (lf 51129237020685) (lf 14631067738) (lf 51129237020685) (lf 51129237020685)) (node (lf 56630687899719) (lf 131955220676686) (lf 56630687899719) (lf 56630687899719)) (node (lf 136905372803303) (lf 111057922941002) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260709) (lf 1044950569250865188) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355786375) (lf 3277149) (lf 115461069832274) (lf 13355786375)) (node (lf 57727112224777) (lf 9298086838244058185752) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092016033906830) (lf 108864469516300) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724918087124272316468) (lf 74774038790152) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1187857) (lf 819744752043212816) (lf 1187857) (lf 1187857)) (node (lf 16443187381) (lf 136353133035560) (lf 16443187381) (lf 16443187381)) (node (lf 51133398278219) (lf 115455096930340) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 882803388063301644) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 12080930868) (lf 14429905047) (lf 14429905047)) (node (lf 16980025501) (lf 9298059838636526469184) (lf 16980025501) (lf 16980025501)) (node (lf 1597603) (lf 122608835559494) (lf 1597603) (lf 1597603)) (node (lf 3252619) (lf 8560235087493820203028) (lf 3252619) (lf 3252619))) (node (node (lf 778255) (lf 7379400270195359711248) (lf 778255) (lf 778255)) (node (lf 8486466154191170060422) (lf 14965792804) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960523) (lf 120953527591004) (lf 7449960523) (lf 7449960523)) (node (lf 3440943) (lf 8117369124431514189862) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 548875) (lf 3375425) (lf 101167015542826) (lf 548875)) (node (lf 2214797329) (lf 8043681215233716191248) (lf 2214797329) (lf 2214797329)) (node (lf 15638012101) (lf 74773166325768) (lf 15638012101) (lf 15638012101)) (node (lf 16175194347) (lf 990866690986311688) (lf 16175194347) (lf 16175194347))) (node (node (lf 110511187370119) (lf 3309933) (lf 990907373990936658) (lf 110511187370119)) (node (lf 1581231) (lf 109961632350236) (lf 1581231) (lf 1581231)) (node (lf 16309248211) (lf 105013292908564) (lf 16309248211) (lf 16309248211)) (node (lf 8121147479) (lf 8560181037701221892104) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 963877532842246168) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 927853685101936686) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605853) (lf 122607895887910) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050869) (lf 127550597431308) (lf 17249050869) (lf 17249050869))) (node (node (lf 10268876937) (lf 963875884313002048) (lf 10268876937) (lf 10268876937)) (node (lf 12953526433) (lf 113263120072776) (lf 12953526433) (lf 12953526433)) (node (lf 7047274567) (lf 1004418178778546244) (lf 7047274567) (lf 7047274567)) (node (lf 3326221) (lf 127550328487972) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3424585) (lf 1098993765584617514) (lf 7158066364012550996100)) (node (lf 1466531) (lf 7379400274593406222360) (lf 1466531) (lf 1466531)) (node (lf 120410282221707) (lf 990866690986729480) (lf 120410282221707) (lf 120410282221707)) (node (lf 13577380161132323242088) (lf 9002677715489687502856) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 2885902347) (lf 3506553) (lf 2885902347) (lf 2885902347)) (node (lf 63225878437907) (lf 837768490630152232) (lf 63225878437907) (lf 63225878437907)) (node (lf 1613973) (lf 990896931314827284) (lf 1613973) (lf 1613973)) (node (lf 70926621122665) (lf 81366276538380) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10182836931262867980292) (lf 1116982328255512604) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9150449853405433594008) (lf 119858847760436) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 778319) (lf 12819300394) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 7231871355800711905300) (lf 2105535) (lf 2105535))) (node (node (lf 12550627475) (lf 1671331) (lf 12550627475) (lf 12550627475)) (node (lf 13758963909) (lf 1135024767532761174) (lf 13758963909) (lf 13758963909)) (node (lf 1908841) (lf 1004423676470984774) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 134152767569956) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3293523) (lf 891820490707484740) (lf 1105927)) (node (lf 56628540137479) (lf 105563317338136) (lf 56628540137479) (lf 56628540137479)) (node (lf 1695823) (lf 12818087948) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 7305658325498614562824) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154239495) (lf 3539327) (lf 3154239495) (lf 3154239495)) (node (lf 64324987412517) (lf 1116998268757737512) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430036119) (lf 122607492284452) (lf 14430036119) (lf 14430036119)) (node (lf 16712114361) (lf 7248052236) (lf 16712114361) (lf 16712114361))) (node (node (lf 3691175955) (lf 131952334995496) (lf 3691175955) (lf 3691175955)) (node (lf 16980123835) (lf 131953610063926) (lf 16980123835) (lf 16980123835)) (node (lf 1990885) (lf 882810542271004722) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 9002812830075578630164) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361557) (lf 16644333688) (lf 10537361557) (lf 10537361557)) (node (lf 98531217821735768226848834) (lf 131955757547606) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 132506789388489) (lf 1044950575089516626) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211559) (lf 1098999263142838308) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355901063) (lf 3162467) (lf 127555697737832) (lf 13355901063)) (node (lf 1333122667058069512) (lf 131951596797976) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 7583899665) (lf 120959097602060) (lf 7583899665) (lf 7583899665)) (node (lf 16712114419) (lf 8560090965708674318344) (lf 16712114419) (lf 16712114419))) (node (node (lf 2214731789) (lf 900809545336029200) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 14630469672) (lf 1499191) (lf 1499191)) (node (lf 67626072694859) (lf 122610311200804) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980598971) (lf 111063023042572) (lf 16980598971) (lf 16980598971))) (node (node (lf 18143619751945) (lf 864791194952532022) (lf 18143619751945) (lf 18143619751945)) (node (lf 532543) (lf 1080976073640771648) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 120959098355804) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 9003056024455457079316) (lf 3318163) (lf 3318163))) (node (node (lf 1319055) (lf 810727101253877776) (lf 1319055) (lf 1319055)) (node (lf 57729259987013) (lf 107764958093380) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 127556167499880) (lf 16040943819) (lf 16040943819)) (node (lf 3162419) (lf 882806693175001126) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 108863999754282) (lf 1106053)) (node (lf 10805813393) (lf 927853683088670736) (lf 10805813393) (lf 10805813393)) (node (lf 1044945627757707400) (lf 105012487602184) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943823) (lf 666607514057605128) (lf 16040943823) (lf 16040943823))) (node (node (lf 110511187435657) (lf 3482023) (lf 1044956067077619804) (lf 110511187435657)) (node (lf 16174669969) (lf 1117004868243882012) (lf 16174669969) (lf 16174669969)) (node (lf 1728709) (lf 1004400583371014164) (lf 1728709) (lf 1728709)) (node (lf 16712130803) (lf 8560199052099731406856) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013756563) (lf 1080971123154092056) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 131953073193006) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853197) (lf 1004413778718703654) (lf 14832853197) (lf 14832853197)) (node (lf 1056887) (lf 81366679322644) (lf 1056887) (lf 1056887))) (node (node (lf 12416458905) (lf 1116998271643877440) (lf 12416458905) (lf 12416458905)) (node (lf 614467) (lf 9150566955237920948296) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 1044942872669577284) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 882803388063301668) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 3260747) (lf 990893085037396018) (lf 2483101701)) (node (lf 10773348927599102173218) (lf 900803493189976088) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8634058124478226456770) (lf 1044940126038065160) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990771) (lf 101164196855816) (lf 1990771) (lf 1990771))) (node (node (lf 13624369291) (lf 3375485) (lf 13624369291) (lf 13624369291)) (node (lf 100617462112403) (lf 1080962874132037672) (lf 100617462112403) (lf 100617462112403)) (node (lf 16443482261) (lf 1044957719029415956) (lf 16443482261) (lf 16443482261)) (node (lf 1693419988264583272) (lf 882786895388639244) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10537345173) (lf 102259078152232) (lf 10537345173) (lf 10537345173)) (node (lf 1531963) (lf 7379562420672666271798) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 122608700391466) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 747678909252026388) (lf 2056383) (lf 2056383))) (node (node (lf 14698373275) (lf 13826023502) (lf 14698373275) (lf 14698373275)) (node (lf 13490495621) (lf 16107798640) (lf 13490495621) (lf 13490495621)) (node (lf 57731273269289) (lf 108858899685446) (lf 57731273269289) (lf 57731273269289)) (node (lf 3408159) (lf 1044942872669356068) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617368583) (lf 3490135) (lf 107764488437828) (lf 2617368583)) (node (lf 819750800901554310) (lf 109961363914776) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 61028197556239) (lf 122606686879756) (lf 61028197556239) (lf 61028197556239)) (node (lf 16309182643) (lf 747672312182259720) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956871) (lf 105564055560256) (lf 9731956871) (lf 9731956871)) (node (lf 1387172460461703204) (lf 981894675969933352) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1761433) (lf 107764957872164) (lf 1761433) (lf 1761433)) (node (lf 16712016057) (lf 882796790993436684) (lf 16712016057) (lf 16712016057))) (node (node (lf 84023517546404981246148614) (lf 13087653934) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2072763) (lf 8043681238323460374586) (lf 2072763) (lf 2072763)) (node (lf 1990887) (lf 1004423675128807474) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 101165002752020) (lf 17249050865) (lf 17249050865))) (node (node (lf 14832345237) (lf 1117024659922944112) (lf 14832345237) (lf 14832345237)) (node (lf 118211393167559) (lf 136354072559706) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117024664621465828) (lf 115455969452114) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162411) (lf 801731996492840998) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13745036271623) (lf 3342691) (lf 891820485607211076) (lf 13745036271623)) (node (lf 10994736874783047434250) (lf 864776894657396764) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 184725470298128) (lf 127558314950668) (lf 184725470298128) (lf 184725470298128)) (node (lf 139104933028069) (lf 909828288926007304) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 87970662170760) (lf 1116982327450206224) (lf 87970662170760) (lf 87970662170760)) (node (lf 65424633159703) (lf 16912449576) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733439179) (lf 12818677796) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250171) (lf 12348915724) (lf 16846250171) (lf 16846250171))) (node (node (lf 1261025489527685128) (lf 1080963977066709046) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1581247) (lf 117660629778496) (lf 1581247) (lf 1581247)) (node (lf 7315693637) (lf 127558315606120) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 101166210138148) (lf 3178761) (lf 3178761))) (node (node (lf 1269903) (lf 112159850037264) (lf 1269903) (lf 1269903)) (node (lf 57729259986953) (lf 122610311200831) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788193594314408036) (lf 1099005860212703327) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424565) (lf 101166210711590) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 127555697705002) (lf 1597573)) (node (lf 12953329809) (lf 1117004867438575632) (lf 12953329809) (lf 12953329809)) (node (lf 12175328519692063694914) (lf 105015709597704) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040714415) (lf 828743704423596040) (lf 16040714415) (lf 16040714415))) (node (node (lf 900803497552822404) (lf 3277173) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16174817425) (lf 9298122869240100470812) (lf 16174817425) (lf 16174817425)) (node (lf 14832787605) (lf 882810540257738772) (lf 14832787605) (lf 14832787605)) (node (lf 16577880279) (lf 945830695786921992) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220629) (lf 1134990677303123992) (lf 1220629) (lf 1220629)) (node (lf 106115288719513) (lf 7379562419573154644020) (lf 106115288719513) (lf 106115288719513)) (node (lf 121510733389981) (lf 1004423674323501094) (lf 121510733389981) (lf 121510733389981)) (node (lf 974959) (lf 945837291111481364) (lf 974959) (lf 974959))) (node (node (lf 3959660571) (lf 963880284506996808) (lf 3959660571) (lf 3959660571)) (node (lf 1663171) (lf 963883583645859918) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 122608700719172) (lf 15638257863) (lf 15638257863)) (node (lf 3326229) (lf 1098976173398310948) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630618117) (lf 3244369) (lf 7748515314347014651954) (lf 4630618117)) (node (lf 1368103) (lf 95667712540696) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 122604674187272) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986896947) (lf 945830694041714696) (lf 7986896947) (lf 7986896947))) (node (node (lf 1206973497100812292) (lf 3506557) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 133603213631667) (lf 1116992771199516712) (lf 133603213631667) (lf 133603213631667)) (node (lf 65426781003847) (lf 1098959680724262932) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130805) (lf 91262015537164) (lf 16712130805) (lf 16712130805))) (node (node (lf 12147990677) (lf 109964249595944) (lf 12147990677) (lf 12147990677)) (node (lf 11585104751532957843482) (lf 918844287360761910) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 843843) (lf 122610311200810) (lf 843843) (lf 843843)) (node (lf 1958111) (lf 882786895388819476) (lf 1958111) (lf 1958111))) (node (node (lf 51129237069845) (lf 1080981569252753494) (lf 51129237069845) (lf 51129237069845)) (node (lf 15369543813) (lf 1135039061183922288) (lf 15369543813) (lf 15369543813)) (node (lf 66527500509225) (lf 1004418179181199434) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522847) (lf 1044943972181000228) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79187223900077411688054791) (lf 3490139) (lf 108864000065606) (lf 79187223900077411688054791)) (node (lf 8486322024707295297670) (lf 13691453464) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998051014) (lf 14966784012) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66528306159669) (lf 891787497708011528) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 11745222791) (lf 878285499884830736) (lf 11745222791) (lf 11745222791)) (node (lf 12148170901) (lf 113263388508200) (lf 12148170901) (lf 12148170901)) (node (lf 2039961) (lf 108858027065380) (lf 2039961) (lf 2039961)) (node (lf 8389615723) (lf 91266713174028) (lf 8389615723) (lf 8389615723))) (node (node (lf 12282159251) (lf 900827139937992756) (lf 12282159251) (lf 12282159251)) (node (lf 1581213) (lf 117660227125306) (lf 1581213) (lf 1581213)) (node (lf 1925315) (lf 122607492759602) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 9002893894868871446548) (lf 3162371) (lf 3162371))) (node (node (lf 221207) (lf 6641512492847125954576) (lf 221207) (lf 221207)) (node (lf 127007486173319) (lf 138555109113976) (lf 127007486173319) (lf 127007486173319)) (node (lf 1117024664621449416) (lf 1044956072647655516) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3309867) (lf 1098969576328478758) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40133852274697) (lf 3211625) (lf 9003056050843736145988) (lf 40133852274697)) (node (lf 61026049810471) (lf 10469310492) (lf 61026049810471) (lf 61026049810471)) (node (lf 50033618214931) (lf 134153237331980) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114357) (lf 101164197445640) (lf 16712114357) (lf 16712114357))) (node (node (lf 5570207763) (lf 107212584583192) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 98967723868206) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 134148203995172) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084845) (lf 1044942872669356044) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10268893333) (lf 963872585778118714) (lf 10268893333) (lf 10268893333)) (node (lf 1581121) (lf 138551351017536) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 134152767570015) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 1044926379994693668) (lf 3293449) (lf 3293449))) (node (node (lf 1826967) (lf 7379508356586416799760) (lf 1826967) (lf 1826967)) (node (lf 7047028745) (lf 74773166129160) (lf 7047028745) (lf 7047028745)) (node (lf 1639378441600868452) (lf 134155384815724) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3522871) (lf 9002920926362240368678) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90119) (lf 3506491) (lf 1044926380263669798) (lf 90119)) (node (lf 2214830105) (lf 105562780467216) (lf 2214830105) (lf 2214830105)) (node (lf 15638012103) (lf 1004384089891045384) (lf 15638012103) (lf 15638012103)) (node (lf 7449960527) (lf 882780298318807048) (lf 7449960527) (lf 7449960527))) (node (node (lf 79791760605869319544422404) (lf 3195245) (lf 1098987168515063878) (lf 79791760605869319544422404)) (node (lf 16040452239) (lf 7379535384781250838556) (lf 16040452239) (lf 16040452239)) (node (lf 12470512453668770955282) (lf 122605478903828) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2023543) (lf 9002893888271801679880) (lf 2023543) (lf 2023543))) (node (node (lf 82814444134824463330082835) (lf 900827138058944536) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 100617327796375) (lf 918844286823890990) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 801731999512805414) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227553884) (lf 115455969345548) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 101715631349909) (lf 112163072270400) (lf 101715631349909) (lf 101715631349909)) (node (lf 1581241) (lf 1080976074177642568) (lf 1581241) (lf 1581241)) (node (lf 1892455) (lf 1004413780731969604) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 107756703268900) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204363) (lf 3227975) (lf 107759387836458) (lf 1204363)) (node (lf 352291) (lf 131951059927056) (lf 352291) (lf 352291)) (node (lf 129206509478091) (lf 1004413776705437704) (lf 129206509478091) (lf 129206509478091)) (node (lf 70926084186217) (lf 8117233999950018412552) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5033271307) (lf 3424633) (lf 5033271307) (lf 5033271307)) (node (lf 63225878454323) (lf 11677319208) (lf 63225878454323) (lf 63225878454323)) (node (lf 2007261) (lf 1004413777510744084) (lf 2007261) (lf 2007261)) (node (lf 9150697582724241866934) (lf 1044909887589253128) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182728842672787832836) (lf 963859940924637212) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136902151184537) (lf 13691682868) (lf 136902151184537) (lf 136902151184537)) (node (lf 1826911) (lf 1098983323579875366) (lf 1826911) (lf 1826911)) (node (lf 2105591) (lf 747678904822841364) (lf 2105591) (lf 2105591))) (node (node (lf 10537361547) (lf 1080973872671359048) (lf 10537361547) (lf 10537361547)) (node (lf 11953940559313576148996) (lf 981902380201885782) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781927) (lf 945864779774967878) (lf 16577781927) (lf 16577781927)) (node (lf 3490073) (lf 120958627840036) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221568645) (lf 3195219) (lf 9003001997752602951730) (lf 13221568645)) (node (lf 56627600613383) (lf 100065759117336) (lf 56627600613383) (lf 56627600613383)) (node (lf 14765629642) (lf 105013292728332) (lf 14765629642) (lf 14765629642)) (node (lf 16846332147) (lf 747672307753074696) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301739535) (lf 3441023) (lf 5301739535) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 900825483422728232) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104422856248573974) (lf 6375686180) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249018101) (lf 108856349065228) (lf 17249018101) (lf 17249018101))) (node (node (lf 1677910023) (lf 117660831105064) (lf 1677910023) (lf 1677910023)) (node (lf 1126004372998078618) (lf 13691699254) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 106994141370981130044981282) (lf 134153237332010) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 7305712375291212873748) (lf 8658067577) (lf 8658067577))) (node (node (lf 10477894764999764770828) (lf 14631329882) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 56630687948871) (lf 136353267253326) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789404873) (lf 1099000918181838922) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309861) (lf 115455969345572) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3293533) (lf 1044956072177893468) (lf 11208351879)) (node (lf 1333088032240467976) (lf 117657945423896) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7583948873) (lf 122608834625548) (lf 7583948873) (lf 7583948873)) (node (lf 13724936101522781798452) (lf 1098953083654062088) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9346855575561) (lf 878301992559493136) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025301) (lf 138552156323880) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133398278171) (lf 122609640030244) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599027) (lf 1098976173398310924) (lf 16980599027) (lf 16980599027))) (node (node (lf 7896026202252887867526) (lf 1080962877555081268) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2072733) (lf 927853686309896256) (lf 2072733) (lf 2072733)) (node (lf 8929278100447367282850) (lf 115461540216914) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260675) (lf 945837292856688660) (lf 3260675) (lf 3260675))) (node (node (lf 86441664369572614215221262) (lf 918820095554453520) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 122606687084582) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255266891) (lf 122610311331932) (lf 8255266891) (lf 8255266891)) (node (lf 3457327) (lf 8560090982201348735014) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 286739) (lf 3408193) (lf 882803388063301674) (lf 286739)) (node (lf 4362346521) (lf 109960827043856) (lf 4362346521) (lf 4362346521)) (node (lf 13490495625) (lf 122604673597448) (lf 13490495625) (lf 13490495625)) (node (lf 16175194343) (lf 1044909887320064008) (lf 16175194343) (lf 16175194343))) (node (node (lf 84122371432581) (lf 3342701) (lf 1044950569519480914) (lf 84122371432581)) (node (lf 1433745) (lf 9150485866255372320796) (lf 1433745) (lf 1433745)) (node (lf 14698569875) (lf 81370236141588) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 891787500258377736) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 10939990040) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 13691633710) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 191323345494106) (lf 882810541465698342) (lf 191323345494106) (lf 191323345494106)) (node (lf 17249050845) (lf 1099005860212703244) (lf 17249050845) (lf 17249050845))) (node (node (lf 12416393365) (lf 12886237248) (lf 12416393365) (lf 12416393365)) (node (lf 1597507) (lf 117661166649416) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 990899676537126980) (lf 7047274535) (lf 7047274535)) (node (lf 3490065) (lf 7248101412) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1089541) (lf 3162443) (lf 120953527566378) (lf 1089541)) (node (lf 29139809902597) (lf 85772107743256) (lf 29139809902597) (lf 29139809902597)) (node (lf 129207314800843) (lf 990896930509520904) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194345) (lf 747672307484622856) (lf 16175194345) (lf 16175194345))) (node (node (lf 5033517067) (lf 3539321) (lf 5033517067) (lf 5033517067)) (node (lf 92487031301390908245950482) (lf 900818886352863272) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2007189) (lf 990873288258060308) (lf 2007189) (lf 2007189)) (node (lf 13872528070710259515496) (lf 747678904554258444) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10182836931263069331460) (lf 1134996726765027356) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1116994424628740248) (lf 131953475846196) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1827035) (lf 14966784042) (lf 1827035) (lf 1827035)) (node (lf 2056439) (lf 7748380189865518874644) (lf 2056439) (lf 2056439))) (node (node (lf 14698111123) (lf 1671235) (lf 14698111123) (lf 14698111123)) (node (lf 125907840344261) (lf 14631403610) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642343) (lf 1044943978019749958) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490077) (lf 891820483057057828) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006706695) (lf 3342675) (lf 945863686236028996) (lf 1006706695)) (node (lf 88859811084653856798556166) (lf 918844285347495960) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214727) (lf 6375637004) (lf 5302214727) (lf 5302214727)) (node (lf 16577880243) (lf 7748380183268449107976) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723143) (lf 89620667195420) (lf 5301723143) (lf 5301723143)) (node (lf 64324987412501) (lf 1135012667535654952) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798001593970114710) (lf 12819300388) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018089) (lf 134148203511820) (lf 17249018089) (lf 17249018089))) (node (node (lf 5838659603) (lf 131954482479144) (lf 5838659603) (lf 5838659603)) (node (lf 1532085) (lf 918839889582620730) (lf 1532085) (lf 1532085)) (node (lf 1876163) (lf 1004410480989077554) (lf 1876163) (lf 1876163)) (node (lf 8658034753) (lf 882806691967041556) (lf 8658034753) (lf 8658034753))) (node (node (lf 14832345243) (lf 16644595832) (lf 14832345243) (lf 14832345243)) (node (lf 98530627489893313900199942) (lf 136353804124246) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835899593) (lf 1044950569250971730) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375401) (lf 127550597431332) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13356032135) (lf 3195235) (lf 1099005864776204392) (lf 13356032135)) (node (lf 32438747488267) (lf 136349643374616) (lf 32438747488267) (lf 32438747488267)) (node (lf 184725470298184) (lf 120952655151116) (lf 184725470298184) (lf 184725470298184)) (node (lf 136905641320629) (lf 9002812823478508863496) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10035172900632860393480) (lf 900827137522073616) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 30239992635415) (lf 1135026961187029032) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 127556167467044) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 115461069619212) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330320810210796666888) (lf 900819991971561526) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516155) (lf 1117004870659801152) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 120958627864668) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 1098959680724369428) (lf 3326211) (lf 3326211))) (node (node (lf 1564833) (lf 819734300642836496) (lf 1564833) (lf 1564833)) (node (lf 40136939708425) (lf 122608834625599) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250187) (lf 127550597431391) (lf 16846250187) (lf 16846250187)) (node (lf 3227955) (lf 891813892429758502) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 111063023042602) (lf 1138821)) (node (lf 12953329821) (lf 963882480107700240) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 122604673646600) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 6124985639985762959368) (lf 16040943791) (lf 16040943791))) (node (node (lf 684626317392527492) (lf 3539313) (lf 9003056064037875679324) (lf 684626317392527492)) (node (lf 1581201) (lf 113260167282716) (lf 1581201) (lf 1581201)) (node (lf 2007251) (lf 101165002383380) (lf 2007251) (lf 2007251)) (node (lf 16712130791) (lf 9002920909869565952008) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 1116982327987077144) (lf 14161240211) (lf 14161240211)) (node (lf 106115288719541) (lf 136351119769646) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980353243) (lf 945860936248999974) (lf 16980353243) (lf 16980353243)) (node (lf 1056863) (lf 101165002162196) (lf 1056863) (lf 1056863))) (node (node (lf 12416393353) (lf 1135012670153392192) (lf 12416393353) (lf 12416393353)) (node (lf 680003) (lf 131954818023496) (lf 680003) (lf 680003)) (node (lf 108203214782563847118569510) (lf 1044957722250641476) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3227925) (lf 891810587452260388) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630585349) (lf 3293515) (lf 1044936280565940274) (lf 4630585349)) (node (lf 10773348921001831055364) (lf 112160386908184) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8043708269824413548682) (lf 1044909887320743944) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7852679251) (lf 882780298319003656) (lf 7852679251) (lf 7852679251))) (node (node (lf 111061010333835) (lf 3391869) (lf 111061010333835) (lf 111061010333835)) (node (lf 133602945179827) (lf 864791188308672552) (lf 133602945179827) (lf 133602945179827)) (node (lf 16443285653) (lf 105013293449236) (lf 16443285653) (lf 16443285653)) (node (lf 1693423836756623464) (lf 945837291111350284) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 99516071190661) (lf 105564055535656) (lf 99516071190661) (lf 99516071190661)) (node (lf 32439015923739) (lf 918839889314185270) (lf 32439015923739) (lf 32439015923739)) (node (lf 876645) (lf 108864469516330) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 9002758786880050085908) (lf 2023663) (lf 2023663))) (node (node (lf 8043618171440365453450) (lf 1080977171206242382) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15369609413) (lf 16644669560) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642313) (lf 122608834936902) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440927) (lf 107759387836452) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764852231) (lf 3359067) (lf 1098986073566904388) (lf 4764852231)) (node (lf 1035927981531652258) (lf 8855337958876459368472) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 131405532717255) (lf 105015306240012) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224480056519836713138) (lf 9002758780282980319240) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892722831) (lf 1597475) (lf 13892722831) (lf 13892722831)) (node (lf 12416622771) (lf 13422362664) (lf 12416622771) (lf 12416622771)) (node (lf 16711868569) (lf 107758515421220) (lf 16711868569) (lf 16711868569)) (node (lf 9445854497302812360888) (lf 945847186716147724) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10268893331) (lf 819754099167117364) (lf 10268893331) (lf 10268893331)) (node (lf 1581237) (lf 109963645616186) (lf 1581237) (lf 1581237)) (node (lf 1892547) (lf 1044940128856637490) (lf 1892547) (lf 1892547)) (node (lf 17249018097) (lf 1098979474081218580) (lf 17249018097) (lf 17249018097))) (node (node (lf 990879889489084564) (lf 1135039058432458864) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127007486189767) (lf 138553095848026) (lf 127007486189767) (lf 127007486189767)) (node (lf 1080992019110461640) (lf 122609640243282) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3195179) (lf 101166210170918) (lf 3195179) (lf 3195179)))) (node (node (node (lf 22541129293831) (lf 3424615) (lf 9002902928456405270596) (lf 22541129293831)) (node (lf 10994736881380117200906) (lf 900805692213231644) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 184725470248976) (lf 12818677772) (lf 184725470248976) (lf 184725470248976)) (node (lf 16980582645) (lf 945857085945036808) (lf 16980582645) (lf 16980582645))) (node (node (lf 1204243) (lf 1134996725959720976) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578662) (lf 1135039055815114792) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 138003542139083) (lf 7248535588) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846119099) (lf 134152767569932) (lf 16846119099) (lf 16846119099))) (node (node (lf 1261025489527668744) (lf 1116992774085738550) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1564859) (lf 119859653066816) (lf 1564859) (lf 1564859)) (node (lf 7315693605) (lf 12819300460) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 882796790993436708) (lf 3211529) (lf 3211529))) (node (node (lf 1564827) (lf 9664004112) (lf 1564827) (lf 1564827)) (node (lf 7047028805) (lf 127558314950719) (lf 7047028805) (lf 7047028805)) (node (lf 1639371844329750628) (lf 1099005867393450088) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3359031) (lf 1098979475289178150) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 12348915754) (lf 1138823)) (node (lf 864779649611399312) (lf 8043708236831480463376) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 12175256455500754599946) (lf 122607895642120) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8855513644349823500462) (lf 7231790284410349322248) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 900803498022609030) (lf 3309941) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 131954281660560) (lf 131951865233436) (lf 131954281660560) (lf 131954281660560)) (node (lf 16443400389) (lf 882786897200971796) (lf 16443400389) (lf 16443400389)) (node (lf 16577880247) (lf 9002956938666584981512) (lf 16577880247) (lf 16577880247))) (node (node (lf 15944596496403) (lf 85766403588124) (lf 15944596496403) (lf 15944596496403)) (node (lf 136902151184567) (lf 918839889179967540) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980353229) (lf 1044940128051331110) (lf 16980353229) (lf 16980353229)) (node (lf 974943) (lf 990873288056274964) (lf 974943) (lf 974943))) (node (node (lf 6107144219) (lf 981894675969933379) (lf 6107144219) (lf 6107144219)) (node (lf 1728707) (lf 981897982155374670) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 1098986074036666436) (lf 15638257831) (lf 15638257831)) (node (lf 3277079) (lf 107764488110116) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483200005) (lf 3260753) (lf 8560172053591711318066) (lf 2483200005)) (node (lf 30239724216359) (lf 7379508360984463310872) (lf 30239724216359) (lf 30239724216359)) (node (lf 121509793849541) (lf 1098953083654234120) (lf 121509793849541) (lf 121509793849541)) (node (lf 8255332435) (lf 990866690986508296) (lf 8255332435) (lf 8255332435))) (node (node (lf 1206980094371930122) (lf 3539325) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 6863008549520194945170) (lf 864793387331960872) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 47834326425623) (lf 1099000914557960212) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130793) (lf 2818867212) (lf 16712130793) (lf 16712130793))) (node (node (lf 12147925125) (lf 13691543592) (lf 12147925125) (lf 12147925125)) (node (lf 12550824091) (lf 7896107283534492270646) (lf 12550824091) (lf 12550824091)) (node (lf 843811) (lf 127556167467050) (lf 843811) (lf 843811)) (node (lf 1958079) (lf 990873288056324116) (lf 1958079) (lf 1958079))) (node (node (lf 18143888187405) (lf 1080981571400237142) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412634141899923931268) (lf 1135043459230433400) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751488355205487820872) (lf 1004423676739420234) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3178789) (lf 108858899480612) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597689991) (lf 3539291) (lf 1098987173078532166) (lf 9597689991)) (node (lf 22542605918217) (lf 1080976070956417048) (lf 22542605918217) (lf 22542605918217)) (node (lf 999912930287337614) (lf 107764957872140) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727329415221) (lf 909801896485928968) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13892706439) (lf 734172510832263184) (lf 13892706439) (lf 13892706439)) (node (lf 16443154611) (lf 117661435084840) (lf 16443154611) (lf 16443154611)) (node (lf 16711753881) (lf 122608834625572) (lf 16711753881) (lf 16711753881)) (node (lf 8389615707) (lf 1098969576328445964) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642899) (lf 112162266964020) (lf 14429642899) (lf 14429642899)) (node (lf 2072769) (lf 918844288031850560) (lf 2072769) (lf 2072769)) (node (lf 1925283) (lf 1099000916571226162) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 8560181044298291658772) (lf 3187075) (lf 3187075))) (node (node (lf 221199) (lf 918817896531165200) (lf 221199) (lf 221199)) (node (lf 8486466157489772093634) (lf 122604673818632) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925227) (lf 1044956066809110620) (lf 1925227) (lf 1925227)) (node (lf 3326251) (lf 828760199111524390) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40134926016521) (lf 3309929) (lf 1098986069003436100) (lf 40134926016521)) (node (lf 61026049810447) (lf 1080949679992406044) (lf 61026049810447) (lf 61026049810447)) (node (lf 63227757748243) (lf 134148203995148) (lf 63227757748243) (lf 63227757748243)) (node (lf 16980549861) (lf 1098979473275912200) (lf 16980549861) (lf 16980549861))) (node (node (lf 3422740499) (lf 810737553325326360) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957911) (lf 7379562416274619760686) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407790235) (lf 134155384815652) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926889558125) (lf 107759387836428) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 101715094462601) (lf 12483584058) (lf 101715094462601) (lf 101715094462601)) (node (lf 175926223028256) (lf 9298276011418640646208) (lf 175926223028256) (lf 175926223028256)) (node (lf 16443580645) (lf 134155385372788) (lf 16443580645) (lf 16443580645)) (node (lf 3326217) (lf 91266713174052) (lf 3326217) (lf 3326217))) (node (node (lf 1564815) (lf 98965710602256) (lf 1564815) (lf 1564815)) (node (lf 12101532526851584983048) (lf 122604673400840) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1957999) (lf 666607512983797768) (lf 1957999) (lf 1957999)) (node (lf 3359035) (lf 9002956955159259398182) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155655) (lf 3522875) (lf 9003056034351061729318) (lf 155655)) (node (lf 2214830097) (lf 918844284810625040) (lf 2214830097) (lf 2214830097)) (node (lf 13490512009) (lf 74771018842120) (lf 13490512009) (lf 13490512009)) (node (lf 7449927727) (lf 891787497707765768) (lf 7449927727) (lf 7449927727))) (node (node (lf 84122371432583) (lf 3244397) (lf 8560280153176907939914) (lf 84122371432583)) (node (lf 131403384938639) (lf 105563585773596) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698602707) (lf 860278798225293332) (lf 14698602707) (lf 14698602707)) (node (lf 8121147507) (lf 7453376393276635529224) (lf 8121147507) (lf 8121147507))) (node (node (lf 10134659219) (lf 927848735823216664) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418983) (lf 8043681231726390607918) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 1004400584578973734) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599029) (lf 1044956066809085964) (lf 16980599029) (lf 16980599029))) (node (node (lf 10805780629) (lf 112163273834560) (lf 10805780629) (lf 10805780629)) (node (lf 17248559289) (lf 1117004871196672072) (lf 17248559289) (lf 17248559289)) (node (lf 7449944167) (lf 945863686705791044) (lf 7449944167) (lf 7449944167)) (node (lf 3260685) (lf 115454224187428) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335435) (lf 3260743) (lf 1098986069003108394) (lf 1335435)) (node (lf 417827) (lf 136349106503696) (lf 417827) (lf 417827)) (node (lf 113813212455051) (lf 945830694914506760) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584194665) (lf 8559955857719852957704) (lf 7584194665) (lf 7584194665))) (node (node (lf 2885804043) (lf 3449251) (lf 2885804043) (lf 2885804043)) (node (lf 32439284424723) (lf 1116988373152940072) (lf 32439284424723) (lf 32439284424723)) (node (lf 1810581) (lf 945837291984273428) (lf 1810581) (lf 1810581)) (node (lf 2039929) (lf 9003056017858387312648) (lf 2039929) (lf 2039929))) (node (node (lf 10182836931263069331474) (lf 10940022812) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 864792845495992472) (lf 113261777895476) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778331) (lf 1099000915765919782) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 6567788569145960087572) (lf 2105583) (lf 2105583))) (node (node (lf 12550643867) (lf 1080973874818842696) (lf 12550643867) (lf 12550643867)) (node (lf 11953940559313576148996) (lf 14362968150) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15503777959) (lf 1004418178912763974) (lf 15503777959) (lf 15503777959)) (node (lf 3522841) (lf 127555697704996) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221666949) (lf 3227987) (lf 9003056040948131495986) (lf 13221666949)) (node (lf 30239724199943) (lf 102264782405656) (lf 30239724199943) (lf 30239724199943)) (node (lf 120960038027460) (lf 81370235961356) (lf 120960038027460) (lf 120960038027460)) (node (lf 16443662547) (lf 828753600028393480) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154239499) (lf 3473791) (lf 3154239499) (lf 3154239499)) (node (lf 1482805) (lf 112163071459368) (lf 1482805) (lf 1482805)) (node (lf 14430134471) (lf 14965620772) (lf 14430134471) (lf 14430134471)) (node (lf 16712114409) (lf 115454224138252) (lf 16712114409) (lf 16712114409))) (node (node (lf 3691192343) (lf 1335336) (lf 3691192343) (lf 3691192343)) (node (lf 1581243) (lf 113261912113206) (lf 1581243) (lf 1581243)) (node (lf 1892581) (lf 134155384815658) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 8560090972305744085012) (lf 8658067569) (lf 8658067569))) (node (node (lf 10478164982626875818004) (lf 16107462768) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 47834057990151) (lf 138552290541646) (lf 47834057990151) (lf 47834057990151)) (node (lf 136904835915977) (lf 990907373118521426) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326245) (lf 1044956066809085988) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 120958627971164) (lf 13355835527)) (node (lf 1333122667058085924) (lf 119856968712216) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 5302198289) (lf 115461539381260) (lf 5302198289) (lf 5302198289)) (node (lf 13724936103172250566708) (lf 828760197098258440) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 18143082815497) (lf 864780748316999696) (lf 18143082815497) (lf 18143082815497)) (node (lf 16443154581) (lf 13825065000) (lf 16443154581) (lf 16443154581)) (node (lf 67626206978123) (lf 120959097602084) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599019) (lf 107764488110092) (lf 16980599019) (lf 16980599019))) (node (node (lf 1253401) (lf 1135006073083625524) (lf 1253401) (lf 1253401)) (node (lf 1135012671697354908) (lf 963882483328925760) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1876069) (lf 115461069725778) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 990873289130475540) (lf 3285391) (lf 3285391))) (node (node (lf 1319067) (lf 85771570872336) (lf 1319067) (lf 1319067)) (node (lf 1646665) (lf 105014501302310) (lf 1646665) (lf 1646665)) (node (lf 7181262891) (lf 1098999263142862940) (lf 7181262891) (lf 7181262891)) (node (lf 3506479) (lf 801732000385220646) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 548883) (lf 3440961) (lf 1098976173398310954) (lf 548883)) (node (lf 4362346513) (lf 9150485859658302554128) (lf 4362346513) (lf 4362346513)) (node (lf 128106595131529) (lf 860278797419986952) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194319) (lf 74774038544392) (lf 16175194319) (lf 16175194319))) (node (node (lf 110510650499205) (lf 3285391) (lf 9003056058540317540434) (lf 110510650499205)) (node (lf 1974447) (lf 13691486236) (lf 1974447) (lf 1974447)) (node (lf 8929206034056095482002) (lf 122605478952980) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986798679) (lf 9002902895471056437256) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 13087473688) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 113261375242286) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 191321265094684) (lf 1004410480183771174) (lf 191321265094684) (lf 191321265094684)) (node (lf 16980549853) (lf 134148204101644) (lf 16980549853) (lf 16980549853))) (node (node (lf 101715631349897) (lf 1080969474624847936) (lf 101715631349897) (lf 101715631349897)) (node (lf 565315) (lf 9150548940839411433544) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 1004423676336767044) (lf 7986798663) (lf 7986798663)) (node (lf 3424531) (lf 134148203560996) (lf 3424531) (lf 3424531)))) (node (node (node (lf 872488965) (lf 3195211) (lf 882806693980307506) (lf 872488965)) (node (lf 55528894308389) (lf 9150287705672744402968) (lf 55528894308389) (lf 55528894308389)) (node (lf 120410416439435) (lf 990866691188293640) (lf 120410416439435) (lf 120410416439435)) (node (lf 17248952553) (lf 74769609555976) (lf 17248952553) (lf 17248952553))) (node (node (lf 80396297311661228071944203) (lf 3187075) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 92487031319405306755432466) (lf 963869282075574312) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443482309) (lf 1004423673115541524) (lf 16443482309) (lf 16443482309)) (node (lf 13872528070710259515496) (lf 801722100888010764) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 99516071190675) (lf 98960543219752) (lf 99516071190675) (lf 99516071190675)) (node (lf 1116998273120780440) (lf 136351522422836) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1827031) (lf 107764957872170) (lf 1827031) (lf 1827031)) (node (lf 2056431) (lf 8117315071340380995604) (lf 2056431) (lf 2056431))) (node (node (lf 12550627467) (lf 1671363) (lf 12550627467) (lf 12550627467)) (node (lf 112713432342661) (lf 1080983771027472474) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500755017) (lf 1044943972181205062) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522845) (lf 945863679390810148) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 990899682509815876) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 7896107267041817853976) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449731143) (lf 14965571596) (lf 7449731143) (lf 7449731143)) (node (lf 16846315731) (lf 8117315064743311228936) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985295) (lf 98966985793588) (lf 5301985295) (lf 5301985295)) (node (lf 64324987297813) (lf 112163608395816) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761481) (lf 12348809252) (lf 1761481) (lf 1761481)) (node (lf 141303956185273) (lf 801731996492808204) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5838659591) (lf 138546787147816) (lf 5838659591) (lf 5838659591)) (node (lf 12550840477) (lf 105565599039546) (lf 12550840477) (lf 12550840477)) (node (lf 1876131) (lf 1004411580500721714) (lf 1876131) (lf 1876131)) (node (lf 8657969217) (lf 891813891221798932) (lf 8657969217) (lf 8657969217))) (node (node (lf 10805813397) (lf 16912769148) (lf 10805813397) (lf 10805813397)) (node (lf 98531217785703672605851654) (lf 138552827412566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803273) (lf 1044957723190165586) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424553) (lf 1099005860212703268) (lf 3424553) (lf 3424553)))) (node (node (node (lf 7305658333200028598407) (lf 3228003) (lf 134152767570028) (lf 7305658333200028598407)) (node (lf 58827831894059) (lf 138548666662936) (lf 58827831894059) (lf 58827831894059)) (node (lf 184723188547600) (lf 122610311200780) (lf 184723188547600) (lf 184723188547600)) (node (lf 16980549875) (lf 882806691161735176) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731956873) (lf 10939924496) (lf 9731956873) (lf 9731956873)) (node (lf 65424633258023) (lf 16107044904) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357895706) (lf 127558314950692) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 120958627840012) (lf 16846315707) (lf 16846315707))) (node (node (lf 1261025489527685140) (lf 12215148598) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 516151) (lf 1135019269169315904) (lf 516151) (lf 516151)) (node (lf 7047258149) (lf 122610311954524) (lf 7047258149) (lf 7047258149)) (node (lf 3408135) (lf 91262283989028) (lf 3408135) (lf 3408135))) (node (node (lf 1826977) (lf 864770297587630096) (lf 1826977) (lf 1826977)) (node (lf 7047028807) (lf 122609103093823) (lf 7047028807) (lf 7047028807)) (node (lf 137454927306954) (lf 127558314983528) (lf 137454927306954) (lf 137454927306954)) (node (lf 3277107) (lf 990893084232089638) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 115461069619242) (lf 1204357)) (node (lf 10805780625) (lf 13691387920) (lf 10805780625) (lf 10805780625)) (node (lf 58829979639883) (lf 1004400582565707784) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911055) (lf 666607514460258312) (lf 16040911055) (lf 16040911055))) (node (node (lf 7379382255801213173892) (lf 3178869) (lf 1098999263142969436) (lf 7379382255801213173892)) (node (lf 1974465) (lf 9298086840443081441308) (lf 1974465) (lf 1974465)) (node (lf 1728661) (lf 105015709696020) (lf 1728661) (lf 1728661)) (node (lf 16712130775) (lf 8117513223126915891208) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161436819) (lf 1134990677302861848) (lf 14161436819) (lf 14161436819)) (node (lf 101717107974297) (lf 6863008549512073887796) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832853149) (lf 1004418176765280294) (lf 14832853149) (lf 14832853149)) (node (lf 1007735) (lf 882786895388770324) (lf 1007735) (lf 1007735))) (node (node (lf 6789122479188201341064) (lf 1135012667535679552) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1614019) (lf 136352864600136) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 107764958199876) (lf 16040927463) (lf 16040927463)) (node (lf 3277077) (lf 1044932977064558628) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3178833) (lf 101167016017970) (lf 1409392645)) (node (lf 88255274414891845003001860) (lf 10200875032) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8634004080183119200394) (lf 105012488142856) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7852679219) (lf 891787497707962376) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944059559947) (lf 3416479) (lf 15944059559947) (lf 15944059559947)) (node (lf 133603213615283) (lf 963870381587218472) (lf 133603213615283) (lf 133603213615283)) (node (lf 1098999269451923604) (lf 81371108990996) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1693423836756607080) (lf 81371108376588) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 12147957909) (lf 105557613084712) (lf 12147957909) (lf 12147957909)) (node (lf 67623924949035) (lf 105565330604086) (lf 67623924949035) (lf 67623924949035)) (node (lf 876647) (lf 122608834625578) (lf 876647) (lf 876647)) (node (lf 2023647) (lf 801722100888190996) (lf 2023647) (lf 2023647))) (node (node (lf 1286173) (lf 14362632278) (lf 1286173) (lf 1286173)) (node (lf 13758931077) (lf 16913105020) (lf 13758931077) (lf 13758931077)) (node (lf 66528037642281) (lf 1098987168514957382) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473695) (lf 1098986069003108388) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764917767) (lf 3391835) (lf 990900782021443654) (lf 4764917767)) (node (lf 1035923583015338118) (lf 9150485864056349065240) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113813078204559) (lf 122607492284428) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007157) (lf 101164196904968) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 136350381572163) (lf 11745222795) (lf 11745222795)) (node (lf 101716973740181) (lf 1117002666804314152) (lf 101716973740181) (lf 101716973740181)) (node (lf 2040009) (lf 122608700391460) (lf 2040009) (lf 2040009)) (node (lf 2056315) (lf 990883183660941324) (lf 2056315) (lf 2056315))) (node (node (lf 10268893319) (lf 819754092724666420) (lf 10268893319) (lf 10268893319)) (node (lf 12953493661) (lf 963882482926272570) (lf 12953493661) (lf 12953493661)) (node (lf 1892515) (lf 1044957721042681906) (lf 1892515) (lf 1892515)) (node (lf 17248952513) (lf 7305793440084505690132) (lf 17248952513) (lf 17248952513))) (node (node (lf 270359) (lf 1135043456478969976) (lf 270359) (lf 270359)) (node (lf 113812943986823) (lf 136355548954736) (lf 113812943986823) (lf 113812943986823)) (node (lf 1117020816129425608) (lf 1098993765584724050) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3244331) (lf 882796790993469478) (lf 3244331) (lf 3244331)))) (node (node (node (lf 22541666164743) (lf 3506535) (lf 8560280149878373056580) (lf 22541666164743)) (node (lf 1433647) (lf 927827290380107804) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 7248535564) (lf 1728595) (lf 1728595)) (node (lf 16712114405) (lf 990893082218823688) (lf 16712114405) (lf 16712114405))) (node (node (lf 1812111379) (lf 734172511369134104) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 1135043453861691432) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510733373595) (lf 14966161444) (lf 121510733373595) (lf 121510733373595)) (node (lf 9298289549712696230074) (lf 891820483057057804) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84122774184073) (lf 1135007172595253302) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564855) (lf 131954281152576) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 14966784108) (lf 7852564549) (lf 7852564549)) (node (lf 3227913) (lf 945847186716147748) (lf 3227913) (lf 3227913))) (node (node (lf 1826971) (lf 1116971880478474256) (lf 1826971) (lf 1826971)) (node (lf 4899512329) (lf 12818677855) (lf 4899512329) (lf 4899512329)) (node (lf 1639378441600868458) (lf 134153237332076) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3424567) (lf 882796793678037030) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 134152767569962) (lf 1204359)) (node (lf 1335331) (lf 113259361976336) (lf 1335331) (lf 1335331)) (node (lf 12175328513094792527882) (lf 882780300131205128) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974385) (lf 7305577260705321746440) (lf 1974385) (lf 1974385))) (node (node (lf 900803498022609028) (lf 3342709) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1466419) (lf 136349911810076) (lf 1466419) (lf 1466419)) (node (lf 14161584277) (lf 1004410478975811604) (lf 14161584277) (lf 14161584277)) (node (lf 16577781975) (lf 8560280116893024223240) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944596496389) (lf 819744752848519196) (lf 15944596496389) (lf 15944596496389)) (node (lf 136901614297241) (lf 105565196386356) (lf 136901614297241) (lf 136901614297241)) (node (lf 14832738461) (lf 1044957720237375526) (lf 14832738461) (lf 14832738461)) (node (lf 909407) (lf 1044916484390027284) (lf 909407) (lf 909407))) (node (node (lf 3959644179) (lf 13423108168) (lf 3959644179) (lf 3959644179)) (node (lf 1613893) (lf 13826097230) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1098986069003329604) (lf 16040911047) (lf 16040911047)) (node (lf 3375385) (lf 108863999754276) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630683653) (lf 3293521) (lf 882803390747803698) (lf 4630683653)) (node (lf 25841275035655) (lf 98966247473176) (lf 25841275035655) (lf 25841275035655)) (node (lf 120960038027460) (lf 1098983321566609416) (lf 120960038027460) (lf 120960038027460)) (node (lf 8255332403) (lf 1044909887320260616) (lf 8255332403) (lf 8255332403))) (node (node (lf 1206980094170578948) (lf 3359103) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8929061901273753084066) (lf 12482723880) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12618104422856248672326) (lf 105014500835364) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905775456441) (lf 97859890610188) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6641530511650192507012) (lf 113262784528424) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16845856947) (lf 109963377180726) (lf 16845856947) (lf 16845856947)) (node (lf 942187) (lf 127558314950698) (lf 942187) (lf 942187)) (node (lf 1827007) (lf 1098959680723828756) (lf 1827007) (lf 1827007))) (node (node (lf 51129505521685) (lf 1117010366271782998) (lf 51129505521685) (lf 51129505521685)) (node (lf 1630279) (lf 117661569302606) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 1044946171204460618) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195173) (lf 1098987168514752548) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134560903) (lf 3195229) (lf 1044946176573243466) (lf 10134560903)) (node (lf 57727112241189) (lf 1117004867975446552) (lf 57727112241189) (lf 57727112241189)) (node (lf 1071978770998050958) (lf 107758515421196) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727597867061) (lf 990866690986557448) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892968591) (lf 107212047712272) (lf 13892968591) (lf 13892968591)) (node (lf 134702322573461) (lf 1671208) (lf 134702322573461) (lf 134702322573461)) (node (lf 136353804779672) (lf 122609103093796) (lf 136353804779672) (lf 136353804779672)) (node (lf 8389615675) (lf 12348375052) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159239) (lf 927840490224205876) (lf 12282159239) (lf 12282159239)) (node (lf 1482909) (lf 109964048269376) (lf 1482909) (lf 1482909)) (node (lf 1990851) (lf 107764958822468) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 891794097328144404) (lf 3219847) (lf 3219847))) (node (node (lf 778267) (lf 83572547584016) (lf 778267) (lf 778267)) (node (lf 7896134315035445444742) (lf 12818571276) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742795) (lf 1044957723861254236) (lf 7315742795) (lf 7315742795)) (node (lf 3359023) (lf 7231925408891845099558) (lf 3359023) (lf 3359023)))) (node (node (node (lf 40134926082057) (lf 3342697) (lf 9003002008747719229510) (lf 40134926082057)) (node (lf 11142328850567594819598) (lf 1116978477548240924) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512453668972421186) (lf 134155384815628) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980549813) (lf 7305793433487435923464) (lf 16980549813) (lf 16980549813))) (node (node (lf 5570224147) (lf 819744752580083736) (lf 5570224147) (lf 5570224147)) (node (lf 135802102669491) (lf 918839888777314350) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 105014500868134) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 1098986069003108364) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10268893321) (lf 13087752250) (lf 10268893321) (lf 10268893321)) (node (lf 175930450911294) (lf 927853686846767176) (lf 175930450911294) (lf 175930450911294)) (node (lf 15638241477) (lf 891820484734795844) (lf 15638241477) (lf 15638241477)) (node (lf 3440907) (lf 1098969576328445988) (lf 3440907) (lf 3440907))) (node (node (lf 1826959) (lf 100065222246416) (lf 1826959) (lf 1826959)) (node (lf 13490512069) (lf 666607515869544456) (lf 13490512069) (lf 13490512069)) (node (lf 7584211047) (lf 74769206706184) (lf 7584211047) (lf 7584211047)) (node (lf 3391803) (lf 8560280133385698639910) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p34137 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15120f2c7b903c91e463db81e48f1f1eec0f2477f8f6a07923b8c7b103c9054e3ce8152820b1e44082476f8f1e0412057c77f015d016e3b7805a8edb1dc402d40118eda00423b4c76900211d963b280108ec31d84008475b8eb600428d8c44908710ce61b6833886770db419d44f18a4e13c2276c52709d912fe29484be898714a426144c18a521302262c529098910761c9841c88430e4c210441b8726106a242c3950909027e296809ea2db08a48b651218b4e44828a5c5e72295447e1cd911ea253194c89450d1871e43428cbc57521bd433e11590cea21b0db4886510187224402887c52d221d0a261bc828888c714c423143bd872e0ef227fc52d09fd10ee1cd843a886b0e6c21a4433873610ca22ec53108b9116e298845a88c314c4230430d86ee0c32188c37706210c4e1bb8312868b0dd41a242598452096212ac22904a9096e114825a857b08ac15e42c184560b02247c39d091d094e114825287c70e641f144cd8a5e1332185c37706150c3e1bb830e858b08ac16242bf84560afa161c22b05850f961cc83e487c30e641f043dd87320f721efc39907bd10de1cd843688730e6c21c45078a5a141a281c52d0a05140629685008a0b14b4282509f8736427a8c9c399232d45de18f91928ac7158c8bb50d386ee434a2fbc2290bed46be021916f027d1e8e45387a284af169c12b47b38f6607928d6c03f074d46ae07d917aa35315f42e991a78aa61a0a8d2c2ad0fd71fac45788970cc5468e40782650f9f229c3e751a18ff2214e43488528fef229c3fb519f8cc60e9c40f889ca33b03e48bd519b8f3222728ccc5a50b3a1b52143c741050e08028cbc06d0b4e0f9206dc0db01ae00aa1d3c38f074d46562aa8023222d464e1bb869902b20c3a8c8c209231f066c0e3518d8362034410047af902a1eba8c5c217032d46262ce85d6a30f18343058564a30b0ddc0ac830a914b229c45251838b3a174a8c0c061008602528bfd133102d45f6392872d0e2145ee1c7803f025245041d34a5794ae01e4507517994da2bc403c8a26a2ef15540118258a2eb079c0f88196a2e71784051854504e621cc3eec8090fb945c600d8023012945be00f8094a2db018412c516b8b4a16843a042ad844e0ab28b4c211032d44263a99108a2cf162c02885c1010a459643e877b90ce1dea8b1c0430316026a8b0c31102b2057c04d515f8452167412a515d818609fa8adc7450cbe1c0a8acd15122ad18662b685c08c2b186430a8564a2af08940518274a2ab0fe42b683a6a2a7178411280a3227609d48a8d0ad0f01453e3a38702a29b00ec1d4514b844a02b413a43a98ae60ea23aec5730bc20e3c11280a300761d7240fc867103d452607d803d059e432c8a3d0c502511e664338798a28b18bc3168740a2870e3c0e190d1220a4506410879b90121e6a89fc5510aa61bda851c5a72145224645a88b711210e063a48380874b0e3c2b983a4a27b03a450b513b814643a289cc5750bc2089405190df04e642b43de51378dca1d443a05135873214c429783e48d9f1afc3678740a26722bc3f55131842e44be06a80f2a25b3fac12e8f9ca25744ac2bc857520f944ae7da85711f6d44a608b848e85ef0dbc17b5127806a0e9404091258eea2062891c0350749095e114806d0506095a890c2fb2145447e0d481a50869447640587df91821f7a88dc1ed03fa03ca3d5c8b70f551b9637386e50ac944662f5861ca22f08a412b50a38452428a88ac5ed086e10cc01386ed0ac9444e0ce84eea223180c11e827e88bf14c406f845ea21f1bb42458502a21b1b8c0d08338a2170dd437991098c161d02883c52d06ea1bd43a050e38a8a438c2fc5105859a03e409551038ade08da880c59300b20f4287fc25d21fb08d487dc08321f31efc3bac8b10ee943de0b38084a1eb1bac3a050f38ea61c42878c7d30f8143be0b7884f11821e7a876c263046943ae37f85f8a1d300bc873c0e90175221e40d87638c4e1d8c44385f487430e3c1d050e58a8a438e44188af10d5438637f86648467088411950df844200e411c50dd871e0ea286dc5e10be943661d290d78bf2435640d87d39142221a0c1c1830fa51d9e3b3889b0cc91d7613a87d30eba205c1d450d38d46058c187482d905a060e457881682ef060c0bb8200a1a315dc01f83a8a19f194437a82c2a19b03ec09550cb8af20b3c11c50c9872a18d407d8484a18f04ac862c7c30f2f223c3cb46c3905a22bc3c046b98d721b0c3a050c382921a2c860c173217f1ad485ec7a510d222aa85dc411013942e61b781470d1a0be435a87f51182228a04fc6e90a05027604f8013013917ee35e86cd0e8117de2ce830100d2096229ac5fb0a6a17da85bc5df0bf142d629b85be820f0424083820088bf186c22f50b38a62117a858c61f0ba942be457882c90471d7441150ad915e1f4a855c385066121263b3884890f7162c1e7475f8ebe21ea3f7c7670fdd42a641688af11051f2e45887ca906b15f42bf8fb68ed71dac41a50a79e2e0b847ce47c9915e1f223f6c7ed0faf22843eb50a58d6a19820aec15d02c200aa0abc15f02b600aa0aac15702aa00aa851c06d04b142863fe88c111650e0e1b58382a13f06940d48438846b088411a509d88ca2e7a1d1c38f0745426e84d909d005e00cc755509da136384c01c8dfca13700c401b803d1bfd) (ReplayFast.packedGroup 6 0x1e243e9837506e617e405f86f9036e0d9a95fd2bf1a4a15e465f52bf997e15ec2548d0ca57304a43cb87c304714ade31b86629a3b15e431b8c0f8cc6227e44f8aaf8f8e08e245fc37706e634241938167197e4ae435392b7031a1b4c0ca84d5190e3474607803d0ade098c45f8aaf0d22054494492bda342131295dc4db064d4ae61bb837306523422959d2b31a060ddc1b982cb1a124ad469252b7a566340c1ba837706e632fc16482cb1a12321c6928327065204cc33a8366a56b1b2c19452b386ea0ddc15f92550c92321c69282cf197d4ac61bb8379255f018412952ad86da1b7c3dd52ab902621c2954cb95171611a450652a780824a961d092a3a3f608d2950ca2108ce2efa326c6510c994a7e36f87048d5b1a2c356529d8162110a87cc08521f208da94dc04f006a021489283a2a53306cc37a8502a52f0344069802aa52b06940d19293811a021c01551bfa37e0e0a948c19b251f1b7c19c528d8d420c4a945c3ab096d4a26348815105f14a1e0a4868b09854a162bd83a6a47f066c91f9206a507055c01582b3061d4a0624a84cca4ff051c34682f88677066c36f833aa4fb16d457b527b82c6133208ac68b0d61044608a8111040149e61068380a44f03743079226a4ef06a42148504a4eb147c1db8448a43301ec90c51ff8a3e47fc92d802aa4e72f5c5138469178949c630d80df08c149be3ff880c86771ff419d51e98dc647a2936ca27178a119c5cb523fa47e0722935c423087d17662ec85470bb549a60a8869103ca1fe417b5267809e093a932c121040a071a931c6dd0e09498691f81c6a4bf08ec14f8312a4bb0c2c34e82c2a4b7068c09881d4a4b305240f2525783ba0ce2929c15124a5495608582bca4a714a41b6869105420bdc3fdc7fb10e1494624784b6a49f121c3968502a49b0e741cd8500a497147c0f891c8a493007c09f523d884649123d0d23d02e507163d081c4a48f06b410052458e461c9c921c505248307cc859523f8f5a201291ec7a30efd48ee2778809100948e601d9237874e48d605d92338f162082918c7690fb548be3af8818a45b010c88a802aa457445404a52298f46203c1c1522787ae1182912c3830392488e3d68810a4431474224521f8c3e0a720a2d1fb074d050e0a28143055a48763f78764a437068c0d2802aa433051c0b9521784020c1414452158bf2484e3c5888c8d371a6c3a0464d8c9a1d02908c5c1241f1d7c3df520d807602fa905c19b0391482639a8288a40f066c36f833aa40b1d241c18705240721d4406520190d6214426251ff827207528fec23723f71f1c41051f983f2065a8fbc38323eb1e940b951f382ae0c428f8c6f50a0d22f60ac830e8f5f1ebc45e51ef83421b8c19d51ed8cde1c428f5c509237147a60d084eea3cf0eac22151e582b20c428f1c061222d47862ce9116a3bf065404e51dd829205ca8edc1a90a0947662d383e2a3af07cc07951d5833a142c8e9c6dd09dd474628e91b8a39f024c89851cd8aea472e8cb90f10bf14726108813303a9471e211845ea38b1e9c42e51c3841247063a78382a37f1e3440851bd8cfa1c428ddc57d0bad46e61d58448912b204c44a47a18f561e823d2c7a5102146de88a8098a36b0a5404e51b38c1209fa8c6c59d22d945ce424881ca2cf0d1c16151618dba13b28aec12b22ab002405f514990ea21ba8a1c81f0f39449e2f0915722471f743d8511580ba017c10051138ed21e72884c1e510d944163078460a207007404a50ff8aee467a870c38521b3136419850cb8c1e18c2465c6dd10f5232608b86530585231e38185710e090a1e1bc8286918b08948b948c3871e4362460c37722c122fe1f99166916f0e3c89348b5806643fa458c57121c122be2b890ea914f14b48c648a1806a4552373c6e72211226e1b8915c87030dac1c04893844245221d4c38f0751223e1c79122910300fc8a1487b8a4e444a43bc39110f521a601e90ca90cf0884881485b8736445240ac03f220908c6110823084e308941384275844a09d2139c22504e50f2e1c883ca87a30e441e842f986de0be2127c223049d0936111824c84ff0dc413f441f8726107a17ac36f05e908de11082368473088411c42af844e0aba1bfc36b06fd0df61b5837c89070e5424143cd87220f321e7c391079d11fe1ca847e89030e5424044ef8a4e13ba3c7c8150f1d204e40a8812900f205440347fb902a1fea3f4c8150fd11e9e40a87a683cb21a40f2410590d204123d6c8690f592026434885a8f1b21a43c647a590d21e92008c80900211f1e40487c68f1720243c5477d90121df23b4c8670ed121964338864907f219c41f478990ce1e22425c86710951db6449876c8fcb224c3f247d191261f422cac8a70b291dbe453876e8fe7229c3f94851914e2142415c8a7105517a645b85e890eb22dc45a4857916e215a3ffc8b70ffd1eee46087ba8ee323043b8485591822152427c8c1109d1ff646087fc8feb23043fa4153911e054a439c88f1135218e447886290c32284430483b914220ea418c8a110611e164508784907322c441c47b5915e1ed23adc8af0eb5210e45788428e43231c390487191961c82437c8c30e4121b6464872090d7231439047bb917e1c822f4c8810bd1165643a85948f7321dc2ca454590de15123dbc86d0a891ed643585448f6321cc2a2479d90e2)) (q (ReplayFast.packedGroup 6 0x453e05280fb0386138c0958793215e210c210853f090913ae0228ea9014a01140238e2b1c860ecc1dd802d002e004c27580bf187b070c2518ea28bb717542ed85530b2e0b0c19f86ce89d7177c2ba80a5044230f462083950f021e2c3c490af111a1f149a684210bea17e49a184e309d6187c3a38601229e3a9c2ea88b30b0a1eec31c879c98a302942ef8c50a6d70b0c199936aa6db166c1f0536ba5a639923c8c76d0f214da68639196a6cf18d407d81c309c6433424288430f254d9607d8e391c7a070c2719363890a143e42388610a1d449e2b882c7059a38c416183331c5e08948935361915e1bfc0e1888b10ca1442858c5790bae1a9c33088990fa642c429a535f87c6387a3f8c84b0fe14d7639a8630a6b7120c00383d0a6b343949a753438ade08e411a82c904be39b473e8e5505f64d0c9abc55304b14d562b49305241e08d29a9c0a501754d460c9818104014d3e31385f4a69b02942ef841ea6970b54161833325a6385a9a4c58b07e601441e7534785f609629a2c58d24cd4c461fd9310a6870b1c16082fb1cf94d063cd8128a28f451c8cb527b8d4649ea99fc01d086d4cf601c80331c094cee063837706e6097c12e8327065206243648c32a67315ec0208238988b312c62e8bdf18aa311499bc2c9197d4cd699486b0a66715e431b823726630ab4997d1330f7948961049224a65b040c3208484a65734644364cbf8af6010465f5329902622b2993c87311114c963a686b1115a204c1c153238e9a0e0a029c223014e014c008532189c61212670c49719c14c7e208818b01392f7e5ef8c4aa6374c6c44e531586ea0ddc98a4bdf853e2f7c2bd857925ce0b746ce531d8f8e21a298dc81f21a14c662a9854b0bad4c5e86e90d50be92d460208b50a62b192416e82be97bf317498b931517bd319e369832e97bf3114063804125be088c5ef8c6718b24c6c63d82cf263221a298dc37506ee192416c82bea63318d407d8395018e088c1b487bd0f8a1f0c421879910e6120c24290cd0252198c332868b02921b74285819d040a1d1435a90c31156013c40481e50eb602a4277531786ea0ddc16d925496a32d4411b51c5a38a05ca98acc5d0082031c12f9313846a2d465a887c4a623189c2df50b78fa642da987c5e1115d4c362718420a617070c96a423384664c2687885f4a60b162c3139304a16f108405f850b216d4c1e1bc837305394c161f785bea2cb020c8b285bea607113420f530181461f1497fc78921d14bf62c585bea423222c3c492e2818f031c90892b10e7a1cac97dc37906e6446c318829ca5f31f6c3c492d4a5ef0de41b9911b05394bd626f86350d4e198a8a5c0a31a5d448e01a83a7224a020a2f3c5e72246452a6c8cd910ade15b46694d919b2215ec67652f382061d6a978d0bd02dd4bbe0288084a5db1a9c1958d5ea5d7156434152e982ce4b320a2c041028a08da12dc2bf057a154c00f825aa5cf0dd41bb8d9d25ae352a972c5e11a794b8e05180baa5c3214c43652cfa41e16fa911c5e10f69484617380c69a4b179c20f4d218ade48444334d198a56033c0f24775810a1dd43df82349a2b03e416492ce9a1b15e46f84d098ed21f12681c73303ea124c251850285cf0ddc1bc915e818f031c1734cbfa1ba2abc4104c518f7a1f143e090af0f121f4c20f80bb08d217d25bed223038d265e2c583ca917f018c1f140c7a5c2265c3de91330f8621cc45f82c7197e00f43e28799025604a468680c716fa3492063c0c7041222fc1638c510cca198c3a483831a12203c16a87f71a0649fc1564d0d997e345468c857b0af234342578d24932f32fc01e88bf058e265c11c4d15997e08845be8d2510d22df46928c51117e0b1c3e188731a412f9e20585d896fb32fc01e88bf058e12a4686857b16fa1f1411c4b7d997e15ec01e8b51903e437259cc3f5074d2c0e0c6832e818f32fc06389978af615e468684a91a49031e65f82e7007a22fc16382390f8a4b8c6928d150f3222fc1638cbf007a4b840958129040a08845f3837506d20ddc1bc83730cf619fc5be899716a22ce4581927f0336051c3fc81e50196031c3b44d15a5c6349497288bf05ba340c32084951a294b969718d25197e22fc16382e7007a08e43e2881f0f321ef442192e10256129417392e1197e00f468c850b21ba1214686849d1a294b8e65f88bf058e0b9c01e82390f8621cc62892e31a3234864588d20a5c732fc45f82c705ce00f411c87c5103e43442518d0c98a318dc6288d02a5c303ec07c8d151a064b7e1ba83772397045c32982c499ff103c643c045077931461ba83770c6618d416281171a290b9e6288c87117e348496f8cbf05ce34942bc82db1a060b1c8cb91cb0f821bfc3e985f519fe465c3e287890f7a42b401c913922ae028c96a83350c0602ec103889b038e1eb43f351cba5be32fc45f82c723954b7e2f08cfea5bb08c496dc7c50f1202ea3f4c7e910e14b66094919b0cc54b5e32482bea5ab028c05f52d38bc2455a968c7850f8146868d09288a59f04a48628866a59b1a9c19552cb87e6162c02883d0a59300f4963c129218a08da962c4a90da94b0e1f5858b0c314a160209284a583166c1f152bf8c82040c24152b3846e198c58bc8730f8522fe65f92b306ee22fc1bc8af906ea2c5c65f92bf18a2348467f8039232e09bc13687c50f82) (ReplayFast.packedGroup 6 0x1f5e17d83268f6314bc29680f501f603e46348c570ca6123a3d5cc6918ae1db61ce91288d1f0a54198463f859e08da2f3cc652326314a2edc06307bd15162b9931689d70b3488644e18c7e1b7c15743c580da47621e1c75321e9092691785be848b079c8eb414f808a011c00a83b709d618d40a782451c2603ec2518e3d0386092471c843909c24d8a124c045008e384c2518635082a4d92122c14f09d6092412283c3059e15e431a83b7008a00b400a919726d21ef40e18843090a138421c84a318a23a421e1c02d049213ac2bc8245059e088431a8045072a21a444987bd0f8a1f0c421879910e6121424190cd0cca198c2938149037a06e40e187450dba1a2c38288b91176214440484c509de02943b4805503ca128c6154245849213ac2bc814f0c6a0edc0228047005a00541229107078509160228047048a386a1e1c3c30471091600a8047008a053c12484eb0af218d41db83b3077600b400c801700260e5c122823507871ef4421848509c210e471084e3078909166028c01078615943289347048a38521e1c5790c6a0e542a983c30872388416a85850aa6088416183330bce385a1e1c63509c2121442687dd269638a2124c4eb0af208840a78635076e0ecc1dd8045008e00b400b801500260e54004810301f6040470c82490f021ef44418239046a0b1c70d83c3086e10e48678e290bb6154c2c2934b0fae15142f08e168bb7301460085db1c4e097c9a38e148bb717542eb860f0d9d0f0e2bc82391c360b1c11a8e211c52301460085df26a622bc2fa80bf040e187c0e385db0f56389c1c2880d0b72470c5ae4249802a011c022814f01f6040c70c800709d60edc00b90ad0f9242bc4218249058e386c714934b0aa60f0c21c8e210bbe1a3a1e1c63507660eec0228047002e004c23b84e108fe12e41f18e1f0946389494c86ff057a42c417582fb1c4e38542c5825f049d092631a8579005a011c02280fb04721f0c43986650946389437f8e28829f13ac1d983bb008a011c01680170bba09240a7810301f638647098e2107861ef4857868f987a0f162518e24878715e46028c010ab2154411c82c705860b0470d833f05f6385411a824584be389c2eb85d50c5a1b3a0a7c4eb049215642ee863507660114023802d002e004c1ca814f1c2638841108579014a0f0c3de8239058e441c16182c11c360ccc17d8e171c2a455c11a85e70fb609143b443c38aa217741ca88430f6a1d6c24184b907924d7a0a7c4eb04920114016814f059a0f0c5ff8e38878713ac2bc814f059a089c2ee8635005a0e5443488930f7a1f143e188430f6a1e644398483219a1994331876d037a1d142c590c2829f01140a7868f180e4c746038579008a053c34782490aa2177431a83b70766004c1ca884d0f62120c25c83e30eda0f141e18b7f0c26116a3b6c3b30026154425c83e3059e0924022802d1d0e453c3b64c07808a09242ee86351c72301c4238831268630f6052930c980f011424284e326851a3e1108e40829f09242ac8635008a00b400b8395029e088429e8e39224e2ffa0a7c5710bba18d41ca814f0d1e1ed20a7c14f008a1ef44348e2e97ff453c9a1468f829e00b412485510c6a0ecc0228013072a210c24184b907c61a3c3ad83c91c6e3a1c16793670edb128c744468f814a39720a7c02d0ae2177431a8395044a053c02dc05b0f69053e11285dd0f7a21a40a7405b81460894856915700b609ca124c5dd0c6a0ecc0228047005a004c1ca876d053e1a3c7098e411c5e03ec2b8822501463a548ab8273029e016c3da414f808a220c9b5405b872a210c3ad84850906053c0658249079244343ff805a8d1f1db414f8013002e00b4023804507760ecc61e85dd0c6a0e5411085790d1e08e407d81010f7a1f0c6018bff1c52385c85687b510e644e48ab86650cc6181c36f87450d121e4643787ff06711db602280470f221a3c08180fb1c311a3e2bc8013002e00b4023804507760ecc61e863504721f0c43986630cca1d143e087d3044217741ca87bd0f6a210c2a884850906149c25c86dd07c6301c457868f0946397a347c68f0442028c89c875b06e2181c0a780cb04920f243b68720980f398c74680a307921d6a3c8c013002e00b4023804507760ecc61e85dd0c6a302c7098c071c8238bc71880fb0ae2089405187ed066a3a5413987910fa64dae4579343894638f23c8c0fb0c6a0e5442387950a8a1d8424190cd029e032c12483c9037a1e4274ac5510bba0e543ed87d710961da42a2848309720f2474a47ed855e1fb49694c3d987a441e88382cb059a384a883ce19059e38c261ec2c70ab2154431a839505860b041998375187a384c7208e2f01f6089405192d31c661f6c17d884b0ed238b4241805909723a561f18e36987b17b42f585510bba08841678579180a38a470b8e1b25a60bec3eb8e150a8a16349b78e2689d70edc1d983bb008a011c0168017002a004c7158e43188630fc2758e951d5230f43de919726860b1c1648ea71cda39f42ed91070aa217ac2f6936ea20f30fc62184370872183c86786cf0bae154c2cc82c30c5e441a61ec045008e38ac07d8e431d5213ac74a83b7002e00548568843187a0b1c1648e6d26e610e427084850c664daa9b9c55926d54dc619992d2987b011401680471c5603ec7218ea9187a4da29b7c6cf0bad))) (q (q (ReplayFast.packedGroup 6 0x1d6a6e7c53108822e7a6dec52f0a6238826cac441173936165fa84e30ed533be2b683f904c617023b5c4410a5a2eb2006c497015236146d08d8b0ad618d46ab8cef09c60e4c61e88330ed621243ce800d0909355e29785310b1a162c68791931b0134fe1df841289c3070407384e1017133be2ef8d9a89d313a427391089967010c0c48c7380c2026a62bc52f0a62349c8c98db88fbb14bc29687dc97ff042c1614bf5815212ac5fa84d71b1e11041fa8b8297eb36f4255852f0a6235bc0c684df17ea101c2208dab089a2e7a5fac4ab03fe07bc618844101e644f2534cd1b232636aa276c4ad195e32942768cb8922f15bc86f487b870a3262403c75f0b7913b605280a90ad2177c2768ca9093a327c01d90dd102e208440d90af0f1642da276c5df072630f48578817229a12a464f42df8c92042c16f82c2815313b46ca8cef0af631cc01d80a9100e4372054c4a50151201e43d8ddf196620843c588071a7d21ee25680a890bb20843c580be900f31cc2768d9500764c2a3bbd2d524660ea2288c8a510d513b625480a889c31ddc041445380b2164c1e7413b8c6a3a4486640a9815236546fa8c73095632cc2518ddf1a7e37bc2f09360815302a401d8c72815337d42bb90dd103a21cc270863509da02a45348662815304ec6fa84e10aee4374276811b08ee315c410878b073e12dc05481211a7e4b5463940a98a1204ec31a857721ba205c42180fb09061a2c0a4881d10e620843cd90af17ea14948668665040a1b743a286b5033a22ac451880903ca1eec43d80a908a6178c20f44ed9bea138431a857721ba20744398cb30a2213b43324511900e32cc6fa84e118ae15dc86e881d10c6205c1c7813b17ea1cc4394852f0a4a197c2538ddf09ca34fc288820510ba1c445e7485d844a0524345847b02de1e7c4278771098a029c02a875a900f32cc6fa84e10c6a15dc86e881d10e61984276c9171d0d138662b8df50aee437440e8873102e44cc410813b17ea14bc292852d1b9e0e748948d5717fe014e31b879b0aee0e3c166881501f219943318205033a138415782ad0a1613b40a3885910ba1fdc403878f24fe014c9034c579bea15dc86e881d10e620843cd881722660e3c09d8bf50a5e14b462b8dcf073a44a46ab82270c6e12446ef849719660b3440a80f90cc608140dd82ad233714bc292852d0a622f245e08151250e03348a7c8510efd315e6fa857721ba205c4218635090a03ec6598c571d0f129c6ef4c579bea315c6f74dc18d4e137a62bc5090e621ca429686ff0e222f5209dc13b19dd20c62ef8847109220c440e842100020ea209dce871b2a315c6ef919b1b9e04ec6e084e31bde177c02083a9102e42bc8a78420a337315c6ef8def1d0e3654297852d073a44a46ab8497196600fc07c83a910421e6c09281c318e5453e0528c729d13018c89a4e878926373c2548df5027637046f787310e5214b42518ddf0e22138c37f8bd49b6314bc2988db09cbb1d9c40e4db180c6100c1ef4a1d81d2113450e4d738aa60b021e4c0fb024904ee09d8dcf0f0e0f245ffc49719651e1e297852d0a6210d421980250ab2123a1e4cdef18e600dc69f80a30a5e14b41cd813b1b9e44a46ab80f90792365421e8ddf038602fc3c3879702490f2663980370a5e14b41cd813b1b9e44a46ab80f90a620e3c1e4843b004a123c3238df5229a0b343cad34110410f262b9838f1a7e17846398037014614bc296839b0276373c8948d5701f208945ff85510ab2123c00f914d0eba44d440b88211b621d6c3cd83c902520a943da413b98e633bc09d8795196604cc69f8795196637bc6b984ab1b2935ce1ca85e10aea45343ae882110360ccc3e387d3232e17e416386f906ce0e146b9491b8c920b0a3cacdef006e03ec48d8a631b2a12a4092879510c2128c6fa8ddf0dfe1442531c03701f60e5470c914c9237070c6ef891b094a37d248dc1c31bbe06dc01b80fb1d0e070c6ef891b1cba298a48dc1c31bbe10f46ca8a6912353a1e09d852d0df2148c21e8d9521a2136426d882121ea1e6c6d8812907d2197c5cb413b8276315e2538cb3094a37d42488dcf01f6128c6ca803f21a220843cd812914d30b3c67740cd819203343ad4a638946365248dc52f0a5a00fc2bb90d1104220743cd88730252199407a80fb0c66123c6e7413b9bbe14b47448e8703de07dc0ea84ad1bbe37d409d89178dfe37ba09dd14f1966377c2968e891d0e31cc09d8a3f1bea06dc5ff853114d2245c48d8a63026233bc16580391aae449c6e7847b09c637048cd82c30aa6156421d80a1003a44d469f8db125aa0f1c62b519b9bbe3a2429683511d0d04ee8a78cb31bbe14b4744813b1d0d453e0f78ddf0a5a3a2474381f702360752893c52f0a5a1db287ac52f0a5a14c41ee83df0aa2435e00e843a9d1335cc74487310e521c44867c35d0cea0cc2858c04126253a5612e929a9d133a246b94e91a3361992744c7310e520b8c3884e87945a299c2858a6e9cbb14b42988433086a31cc2ee8551003a37bc89a8db1072215cc86b914c9c730c4415f4e21880e176a70cd14102492ffe5ff873b0e5218c2632c5310a5e4a845c647778f0a1dda5ffcc2b17fd315e3c28760985707fc29781ef0a622efc5e5846508d22e34510809301e5301e3a7837e97ff14bc53248bba4061c0a3eec10d091d) (ReplayFast.packedGroup 6 0x13c87c476b801a3122354c2250ad2488a2f4d22902dd07fe0c58094801b07fc0068c8483ff07fc00680a9198e129c67585e90c3312ac66b45e98bc2028c2b4838f00760f1c67e849719ca45343ae88171042206c19988430f161f4c16f80bf0bf2332c285932c896748bc30c44a18dfe198223cc4ad18ad0f1e1c7930f21aa45320ffc00d19ed03962538448801b00341cd80a90a5e14b42b7803908f212cc65c85e903fe03946ea9129093e356c6cd84a1074e37ec41082cb0f8e245a0ffc52f0a6216342c581fe81cb17a401c86a918760f1c13184210f8a1dec07246a98a5a14c4110856f0ed61aa42ee84330bd200e43c182350f8a1efc3c4881f0ebe4b8c1d385bf01c6366c30f83ab25511e0e01c856f04be35dc69181891966460407192e30f1620841d383ab1b351dae01c856f0f021ef411a842104be30ec6bb8d23031246043b1c0e325c51b86012813e8d530e5485687b522ae190431a83331ab60b7c6fd45e987ce43d46da83eb0956366a2a1c04f116912ce25984790bc2028c01c80a90ade1cec394934f0c62220c44590ad0f1209cc971827701c621ec14e44b388f2003425985428bcb20843c592e28a8714b429884330aa210d4012801d002a02a42f0856f0a861d8c3e045438bc200e42b78235232e108412f82c7269e028c441888b215a1e2413992d504ee06dc88b813f1822062468544b388f2178401c80a90ade12cc96a878b111a4d3a259c00d08f202a425985e1014600e4054856f0e761ca43188627269e220c44590ad0f1209cc971827701c60a741ae83851ade150c5ec44ed870a0a72259c5e1007215bc110849b096610f427685e3910e2ce2276cd8b1b42355c1ca863526b111e60068c8f015215bc110852d0a6213b43c38435086634e400e85dd0aa244d469b858b072a350c054873b0e5214bc29686310c4e4d645d48479175d13b601c8d430152129c69d84ed0ade1cec39484490c62189c2a18535111a1f1c11a842104be30546968d01075632ca2a1c52d0a162f42276c0390ade14b429884ed0f8a1f043c487d3017e028421d85dd269d13b68cb82c71a5a0e1401c856f0a5e14c411a842104be305468080430312464c0308cb3012a0cc469b83e701c61a9c2c580c10f06189c40344e9831204fa273d2cf04691396226845289c3217486e44c39b62337225fc3f9111d114690990e8884315bc87644178ade08d21e8c56d16710f1e297853100a2013c0ffcdb52326348a073c1890129003600684a701cd07062c6858b020333048c98cdc81cf00340548ca501ce128c64f856d00760fac1d38817215e11349a68cb881ff065426f40eb809e03a489140e7801a02a4298852f1946464c6448dbd180a128c64f80e7094a32f2073c56b009e098401783f9074e20843be80e581d2020a006c0a90a5e149429884ed001a32bc6528be1197a0e4c052856b01ca327c01d90dd102e208440c87c9215e1df43c5875f01fe03ac21085430bc617940808ca3232636f46448c05009e0fe407382610eb61864042824f02961aa435587a702dd040665e8caf193e15ac01d90dd102e42bc05280eb089a1072075c0ff0ad600ec86e881d10e6205c411839317c214bc292852d09c6139c654839d2252324c113863701d61aa435587b50bc6105c4368853020212fc26183eb00ae0f3a080c52f0a622efa07fc52f0a6216342c58c892326328a075c6370cc21bfc65c40e58152124c65484e303fe07bc29680eb01fe328c6d88c0501e60fec07240ff8a5a14c41f7844d171103ae0ff81ef0a5a14c41ff840d194630140798a1c801b12ac00640e581d2282a006cbf509da02a424b800d071e15b401d80eb01ca36ec6e2863521ba205c07f87b50442337a07fc52f0a6216342c58d132326368a072c03b015215b41c784970a5e149429880a503822fc46ec810107f2228407288171042206441187c9215e1df43c5875f0842107c07384e7078e03fc6d391931a2e16340279345049a4a6c2e085bf0d1a180c0a386ab09d103fe2c5805108a203fc1e843c784c633920e0c03b187a20b486e4101815215b424b8c291b7a43746d38817215e4c0a075c49701d636ec2ef8dd481ff170404286a90d564b8494340e5807615b486e88210f160392075c53f0a6e2fd4276800d007602a42b6852f0a4a14c486e8817108636145f78dc50ed630941fc80eb265a11fc2428009000e040407f83c71a26464c27040e581ca02ea073c03b0382039c05c44e183fe07bc074844101e6104c50343c787f2205c3e4803b04c24d1412684e1019e49a207fc52d0a623652075c3f917de00ec2b690dd10321d7c40b87c9104614dc29785250a621b8427280eb2692368c8c98d13009e09849a2824d2536170489185bf0d1a180c0a386ab01ca039c88440eb89ca1b841fc803b0ada437440c8839102e20842a1838f01fe17a423d83c7019a028c07545e98a5e11045d343c78a5e14c423d83c70022368c02791931a2503ae3028bef0a4a11045c184d7176a1aa4355886d10de07942f480eb0c4e11d207fc8430a7e03fc241814908822e0c6e7c4d914b51dae2768d851b8a2fbc5fa800d007602a42b690dd102e210c411807103161dac3708dbd1b460fac6e786051bbe12ec25e84410a4a2e0c52d84d7176a1aac0b887a78f4e21c26efc53f0a6e4d6a1e3c47b078e)) (q (ReplayFast.packedGroup 6 0x2cfa61ec37d223a226a608c21301a608025f2cbe918222f941f78e80982330445f4c3f717d130465f28e7e97eb0fc47dd424d8b1a09325f7cbef05960b247b04bef9e8a0b3c8214bed97da411c1678f4697db0b2c1648f6a97d30fec1f8907097cb0fd41f48e8a97c3031c12f8d70973b19341614b898a6203541004b39841a05ba485c909121615924ecc209041e08344ec484790c2211a50ec6130ac9250e05984f7087122d6393872f0e21229e10b88a7252614b492348a1842644ba443c20924151f5e01e82cf0275194e31b82ac8c7b0b3c1668cca8c730fac8d6462581f64c8216cc8430905015e254805705b2366a2f3c6490d05162601e90c7046d0b662d587a700ae12a466b856f02d21624982887f0f8e130401e88671ac20b2436582d91a99162602b84a919ae358413186cb0ca6308202bc58902d20fac2b684c10b56179c02b86cb095a1dac01f80fb074e20843cd82e3094a0b64312833102ce06548bd81250c42098c1648c168c4b0e1402b4621989e070c675405799a216ac62d800d006e05a41f5856d074e206c3e988210f16205c856858901f62fa41c881c10a4a08846bb8d2d0d521784051875d25c64b5431c863d0bea09cc3ad819b037a189431080c300ae44222f3c7d7008205a41f585e68faf313c2d5800d023607bc0fb84a519d607540e18a7a8b1305a41f5856d092a13042d58c69001a00dc1d388210f8e35a436587d70b12339243dc84f114516262d5800d006e162411b47d78d96125467282631852194e0ca85628b130b1c16484e31aa10b6616c84e28ac70b8c85544e3870a1fe2260c5ab0982003462944c18982345c0b484e31a1e0fac2b1856d074e205c2c48d1b094a349c31a81690722070468086a91a4516262718d0f0ac605a41f5856d074e20843c58c5303864b5468044e38982345c2548d270c6a15ac2518d1b023605a41c881c103de07dc296853107de138c6898d0118a6075411281c30b1210cc2ee93591a4516261d58a8a89c714b4298844d09c62e249458b9c898313042498d0e8983194c1f38169072215b42b183a7103a21cc410879b102e44cc297852d073a44a4683822708ee16245f285250922125468d8d27059a18dc260465382d2124c687856d0ac60fac2498d0f0a5e14b41ce91291a0e162424a8d27059a18dc8bd919f0b67059c6e045898a5e14b407d80f91a2e1db468345638082330229cc385065105a60b481008a6703a405c44c1902a467c8bd82ad037606fc029919a85f30e143eb41018a5e14c408041698b560be429c85b3116a00cc131856f0a5e14c444382370f7a1f143e1913310861e6440f8873258e04ac50e887b02d2464c29985890ac62ce432984c12666125462b46538a5e250c45084931b0113068d084c08ac71904156848325121a4495e45338a6214bc8c985b3116a449c17d8b390ac60e544508d810952315c2998665090a142c2518daa8a7303ec07c85391672194c2c44a1d9a220e642d988b504c600cc2b782370f7e1d7c3e188730f8a207c29792c710f6059c50e83e709be1a9c3658c570a66198a50ec1c10a5e0e9c2e08d0f0d4e0ffc26f48878b6622d416382cf0592315c43d85890d96449c59c8395070a1fe444387c5103e22842548d0e910f16cc45a8421806610823fcc2fb06511aae8628bf08bcf15bc95245b38bce36f46888cdd0ade01842d5800d1b6a34dc05185e1269e220c44690ad0f8e09cc48b82770592094c2c482fb10f514e6297852d01ea03ec2478b388a6714bc29686350c6e2ce4894858888f316ec33142f9801a179a0e0c5ab0b0a16342c582f90a6622d474485390ed607042d98589059611e22d9c5850b1a162c29988b510f63a2460845398b1a162c29988b505f2161468881c1059216245fa887a8a6714cc29c8d57006a0fe40e082632546221a2c4c52f0a622fba29cc5ab0b0e162c2c685390952315a29cc2f9059e070217cc58b0b1a16142d58be105f2355c2d98d110a7a22d429c858789561daa29ec195081a011463945398b16163429e8c5705f2355c5f685890b0e14cc29c85250062070429d87bd0f8a1f0c421879910e61aac2498b388d5703ec2418129090a198c33281490d561b7490045b38a5e14c41ff83dc8a7b0be42548d568a77098c11b42f9987a00fc2c5858d17c22fb42c485330a7214ec29e85850a5e149429885b318ae0fd41d388171042210c3cd87f9232644d46de804b116a0be4683912705b22ce407d8485090645ec095875b033a0524262816b143a03248a747f9987a00fc2998be10b1616342d98c5707ea0e9c40b91330b1214e42c28d11189245b445a82f91a9e192416c82c1003e096217cc03f074e205c421913301f245ec156816905f21fe424a8853167213142414c4985d60bec6a780f9055916ce61e803f0b6607025f6c52f0a622fb48c98be48b6714cc29c85b2987b162c2c685330a7216ac3b581c1095a010462b85b38b66467c1d385b123f916ce29985390b5e16cc9594c25962e08da608cd1117eb01849a34bf1807a04a25f7cd4f2326341a5f0c58d0b1621ea59cc52f0a62345c8c98da6943b14c459348b58a5e14c461191931821221e29983a690f714bc2988d632326342a2f3c52f0a62179a414c25f04c630420e0c52f0a620702403c52f0a62176a3d3c4ad0ed51e1e3be88288f07) (q (ReplayFast.packedGroup 6 0x97c72354038b1a097c6905401a2f63f6a9ffc6370cc94ff67d98f7504c238d2722ce6104be39129fdc87327f318d4332441f905a107a9f5c25d27d54fde2db93bea7eb0cbc16a8beca7e7119456d53f18b7616e45dc53ef9eb20fdc7134fd99fb209841318f6e9fb33e2c12e8fd8a7ab4f5472c83f51cc14f561fd93d4a7db189c7c553eb809e15d487dc03321f608da88cc45522314fa601f90fea5bb028c96e53e7807a387290ac5e10146485405d53cb8ae644aa9cbd3cb272d4f9609b9174a5e34bc426f53e387ea0fbc82553bf8e9a4efc1c153e18d164e729efc20d14a5221e545888716a94f76106890ca7b708341048a2aa6ab2d7c9aa8b76a7b315bc98253d78af64a9a780c3ed1e014f561fb9022a7a71d3c31553d1884611729e7c74f0c5622548e053cd83d207e407953cb841a082451653c98912137a9a4d349058928be1068209145d4f1e5eb8bc508ca2e5a9d3c1ad274d4f1617b81db06714f0e28a8710a78306a48e453bfa6521aca9dec7ff25214eee464927aa773016412751098a521a2c88450a1a142481a9d6c74d27594ede1fa856d254d045632f8745041e0e04994811493c3083410289e0a76b39f41f690548ff70d343fd53b38d1a4e729d8cc5714094ebe2f088c2a3db1cbc39391eca75b1d145bd46b780721ada9d5ca5308ca298290cc73d0e761cd4189820124324d2639e873b021e4d229d4c5570aba18725c7d289171d4e9e2468506a74b3c841668f98a747192416053a181aa11729cfc74d16ed3d261658f48a73b1d34919539b81a601ba87ec03321f9491e3a69246a733167c1ee53958a8e4e5259ec149028e2cf29cbca4b040a2a1a9cac5490c394e4e33e88b4a72315cc891538f868a0d9a9c6c5eb086d4e2e089833d05794e2614f910ca53f144c27f50a1a1424a7a3d7c6dd0a1606743d7485390a620429b7c51726dd4e1e28e88b4a70b165c2ea538380420f829c0c71707e22fba9bfc20907054db618b936ca6fb154c2ac861ca60704841028383101e20443d187ad26051ebe0e387af22b534660cd8d18a6f74ab44055335861e0c340af9116a4f349e432f9334a6f3122c21184fea4d304849345377845208ac1865303a60605ba9bac5970ba54986948819b24c14dce01990fb0841287630b8a1ca6df122c6ca50bda17a2ce29b6c2b511794dae0358312a6d33eec1f68fb28d6f15d411a46b38d6e1c4c35953678d161ad23b2c1a903a9054e0a987648e071b740ce87030f5e071a9b2c14923ed45268a49262a6c7147c2244d3f80e234fa380c65f0e014b2e96584dea6c303ec2c452f189261332965c48724f549a697886b09f2b009400f80e097db058c189478786b22fbc1f9871686b32fb47ca83591f9d020e02892cb0f0e020a38bc17524d11c0638087170d611fee16282e886b30b341678f9686970d2c1ac82c28d230dbc34887fb2511131634584c49f2b2fb478f4bef97de3e520e2c205038a05ba9afd19308254d6e1fc83f31f594d6602090dca6ab11945b8534f8e9247da9a5c20d024248a40b85349822608029a3c68d028e43029a2c57d0afe3a129a0c48709bd4cf607d8482a67705cc85e86b0a667058c188532d87ee3a92990c041046d4c76752907907da420298bcf2705963cd2988c1132431215e42b880ca61b147c8e4530580724c14971530b80720004982d2d10469441e36985d883af04840b64175a20e38ac1648e6c82e305d40eb8170a607076c0e352e1859e32fa967c6a70bb1344e93f806d0c36344a963c6d509bd4af626f849109994ace3a691f6a553142422452a580d20962951cf9d07ee38ca8fbc20d23ed3efe1668f129f2b3efc78c82cd1f294a865568a33024229d228cc5190e214a1e0d98344a4ff01b488b527785c643b63658330a17f1a3485f90ec906b15f441a83f71c8549a68838e42a48f0834919c38326521ad2917ce8f1d4e0fac742522380d6132c1f15219867a0b0a905c7450cbe1ac2901c015003a026a900c68d028e44228fec06100be0c4a8decf9d237a38ca8ecc2cd1ee1475e86a83a8a37b0fb47cf51b1892649ea8d0c3c1098941ce08582c0820f041c09f40c187e60fe483940bd8d1a1ad2000c0c1000202f28cfc40900c64db2892d125111d144628886b4a33718dc07c82ae849309241d3517b81f2194a8a7c8a30d6108ce2ba8232a29b00e49b451478072451a89ec52924d144d62f591b0918715cc4614c3d841e30f2894c03926a912862b884a0a23b00fc86e51118ad24c4287cc569269d345601e8d14a1db082c90c453b8ade14ea86fc039046918e62b6863887870dd41e142e585ca4cea863c03b21b942de2b493049a330dc468c50718a3a46f27a3c20b06f93d161b891109d2309849a24e8980824cf2743c51b24ed39fe10483809c430e3c8a64869844221a26fac0d52209347e2608d1e897f15b425f4def814617841394ddf884e036422e4dc180c6101c8b14db58b2e16643a04cff8afe33fa6d1c5171b450bde34682f69b47121c6ca4d859b0a2e426a1cd43255136560d485029b0b288c2338bc09aaf1cd43978655230d252e2dd85b51295354603583de9a9f07c40f481d49a87350c233846b1785350e50f8465144934de2f5843a9a27167c1f04d0b80ce0802680ca1708ce2e7a652ca1708d62eca62bcb7108ce2d7a624cb4708ce) (ReplayFast.packedGroup 6 0x210c23f8d9f022e010c0ff4117821a367c29581171906434440c883908da313430f90ad198a37bc13b829d070a333a08bc10d0a964a1441087c7083a045c0bb441d90d2329a0bbd28510421f1c4348c46822f465c43482c70596324408b82c306661d74646410d9b3e159c67a80411af64a1440b8821215e1f1c4118dd31b6e04344348cb6821b2fdc2a7854d0a56149c2928043021a00ac050841d1b8602cc0588177012936de29585290096018c1e68db29b3f038c2b38d309af70e9c8b9847e9a6314ac2378cdba8e20e8223cc2cf08f2219a650c4a7193911fe31a85270a5211fa63ecc7d1b3233542b38ca10f8a1f043c487d318be00e466d8cfba5c634c266dc46b1977436c6984ca19b3233544348c9d094e363442384971b11211e29385290c6a1434423847e8a1b149c2864c7d87ce0fdc1f48c7d0a4e328460580411882309c24b8c0321a2207443184910a1a30ba620c5270a523102650c5270a5232ec66d804119423694620c63518820ea2650ccbf059e125c650450d8dfe143265dc547117e131c65d8ce30082151c45f84c700c60ea441087c710d2458c6534cbb8ace149c294863508fe212440e90dd1c4201046264c7d8ace151c29385291b6633d461c88bf0082131c6e9863521ba31068b9847e883714ac29385df083512062408c7d1b3d265e2958529132d12066208481250a33ea240c481188214ac29488171032208c41c846d1b6e37cc202841129091206a418cbb007e310429584810ace0e9c40c883908da187c6eb8df3220e35ea6ebcc410a56520c65d803f0902159c1d38819107211b46dbc6271bf11206a418cbb188212046eb852b0a52379c40b8819104620e4236861f1bf2189c6f9948f1b6e131c5c6548f8a5614a41e585850ba95236052841c9bcf520c65d8c41007e0e946fc4481807e0e8c8b984809883520c65d83e718fa367c01f83f707ea0fa46208df31b6e166c45f84c71bae1204424881d21ba15ec67d4c7d9bce31f2a45c52b107a11cc07180989bcf520c65d85270946124c6f38dd70386143c240c5270a5203ec240548988e6038ca285485988236dc02883cca9075214a4154878a565222a42ccfb290e3104a42852b250a206441c846f01d231f2a43d487008633ec2959285102e2064411883908de038c0c580950a5614a40258063079a36daa44d28528e211baa43c3e91b8236daa42c3f7290712ac6cf40aba15a02ac13a819f0eb5190632082aca903154c15f547f88d22c9aa3ec3770d321d029b4c20b00f2430a2d3c06d0b4d4d6e2e485c30ac93d0ea3e82cf05963d0a810c4ab03a928f6810902307e6396209dc1c3027528c6a3f935b26d127ae4f5807b146127ee51e807913f5169e2d383e0a8ff38fc71a83eb1c6d276e03f807d13b551f678b82cd1f2551ee2a885490bad303e32682be952f15e46074a2b94ea01e4515464f87822a5a325c64f0c961d02a3cc41123bd51de2ce8258a8eb081410389dc949b29345038079159d51ce23a94719076206a321c6450c861d029bcc6ed26f11fc631b81030ca61fc424151b38b9e18c234ac0cf23651a4e34a86930ac951be18f91e4a8db07e423046c3a6a61b0c9a644c5829213123d2c7a523811c4e38983828dcb171c2e686e4a8d71d44388546987a649c2a33ceab059a3afa7dfcfbf1f0151960138438a8c7168c3a054619b6a17429dad3b520b92ace2da8ab2a41308a41444ad9a4120c4a56bcad715b1019e03383dea8bf083c1c152d1a5a24b523f4c52b06e218243f4827ea18b05640cb4123a18a048aa2ec20f277d516e107939ca8b316d435a53838aae4e0a56bcad71559515e04c805d00c6118256bcad115ae27c408a8ac4a8ab0f74a29c3e300ce42caa28c0630131513e2f68432a89b19d436a544b8b92170c372412d82b20cc2093c0570151000e0968003024d3426110825d009e3424118503b81f603e481d544997a22f642858a9ca81b2bac579850b14f54f8e9f1905107d241623ebc5790fad4e7e2bd940c93c3082c4f0536f8e964e7a29dc0330a754db634e936ca6671bb49b7527f8d464cca90bc5a724fd3a1e3788e869a270de490b4143828e050a2d0c5a11a25511e2818d36a88b16dc2dd8b94a88743541d045e58bca0e9aa20c03904be4b72a1fcff504be3eaaa1ecfef20ca097c7d2543b802e007c04d54398b2e15fc2ea543784d250d63e7880ea8670064010809aa13b42745d9543182e650be3d2837ca85b0184a0441458e5e1cd426681f10a0504ae2bd81448173070c0958009017150ae83d825f1ff150a678b8f2b04be3d62a0eced31d86097c77d4e4f9c9e3ffea0e826304ba3ffaa13c5a104a950960a38149169104f609e8048a02b177c2f09014a8333ea473d825d1fe5454607c9146a00b44ec8a88dee9ca7394c8028fcd04ba3a92729d4191c82097c729541984c6506274fc46515cd381e70383eb1c1934961fc83ed210502b60568d249c9f393c71e825f1d3d3b66764825d1db1508e12e8ff4a227016488954219c02097c706541f9d92098475d541d9f8e09847bc541b8146070c05c54199efa09847e651fba67247ec942541790e61f62a0ac56f2131504ea088e33280b501473c5411a81e3dcc1308fa6a81f098c12e8ff0a81b15cc2b68fcca81715bc2ba857b20f150262d09116a80f16841419116a80b))))) (q (q (q (ReplayFast.packedGroup 6 0x165630b83d908c111e623c83f507de35fa192c325053914360d6802a885310a494f45078c1e4e1224dc1f308ae141a245d4650ac912060fc84cc88ff07cc283441d89fe1404397924084e331448cb4105836647c2057c1050a4e122c26780af1722134c2688a67083a2f4a057c48b099e041429580af1716134c2688a6109362f12057c0af04e2122c23f90b308b607cc1cc84c70b2a140428989aa88ff02bc138848b099e041424085270a4a1c9c397873d0c1e1344243946109fe36fc6e684a308fe364c4188dec891714a4286852904e214ac5df8527179202bc5c6848b2166116c06a80dd14420f8c235859b174e2f2c28992450c61122e29489b70a562efc2938bc913721cbc50e848b09fe177e2898ba68b2b116c85984c707b207cc283850f8dda1bc42b2441b8c1e42ca138c50f04e2041426984d1099e296c5da8b8308362b7a287c52904e22e9a286c10509b2135c5328bcd0a5214345b981e3052a288403c8ae88a1b1c740ec8715246509c6294852b04e2108c5df850d04e2108c29584d1178914362678271020a108c2958b8b09a6298424dc41b15cd11e66d783e91b2509c6293827103be041426984cf14ce149c5e98b91083b2bac20dc07f03c50eee06a846084e313440ef41e38e3a07640f087152181045e39a8455099904361fb8c34820b09c42408105021a317c1388481020a04342b581170936335208bc271022e078c2408105021a0eec66a43cd851a485a1ddc10d194204341fd8c1f07760f9c313852b10d21f1441f948887770434313856b0086327443487c10fa632ea138c4a3022f078c08b83ff020a189c240852b04e2124c6e3847f108a20e4236847307f6038c6b691df185d09c60828627090214ac1dd83fb04e10eee24081050c4e211c0f1852b0a1a217c41c847301c621841ff804500c6025c24981951acd045e0f18481020a0434313856b0a52363442386ff1b12106c2638d8307760fec60f8117174d0eee24083cd0209078e2408105021a189c29581e307761ee46bf43bb83c6041431384810a56124c1dd85f083c7078c2408105021a0fbc6bf8da9108e218a0f1c481020a04340f183ef0839078e2408105021a078c20ec4a31afd078e0828481021a265c41388490922128c20e410d8ad60fd40f14105890204142b58d9907ea0e8440b8823108611e423f8db31ba6131c0ef8491021911e61f78996822f101c2938529098e176c2118bc8820b045c240852718ee11e40828dc3087a378c2558493196e374c0e1850f08fd11e6240883310921c621ddc8231086265c23f8da4822f0eec23c811688df20fc2374479815e14a423c83bd099e2e9a23cc3b31705045e1dd84810ad6149c2948d9918ee00ec23c8d7b074e370c6e98817022e208c6f1899709e636cc2638ba4822f15ac2848117074111e601d8105105a0e9a1e5c0a304e50eee05783e707ea0fec6cc83bd190e2fec0a78860815f12042a380af0afe0f2c1f383bb1bda0fbc1fd8db3187201140318595117d0eee1dd857f0926373442384a31bb9106e2ef841b215217ca1ddc62707f60fbc1f3854708f20eec430883d10c7124c6d2483d80c622fc251883d0a1a218ca4548618926309a41ec4c71b8d11e62b3883d094618d423f884d10861f1c44b884708f212ac6564479807a11e241ec4a3092633a44238ce2905f20e4417483b8eaa18c2412c60f28ad1ee64cb8825107611b238fc0630806026a38cc47f0926374a2f8c83708d914de022840328a1126e295862708da210441c883f0f8e221443e91970bea14d429b865f0b790f2e05783b507622e0a0ffc0430316025a057c0af03fe120462f83cb0936160a2cac4d30135126e66a8c7d093603a460f8c7d0a4e144c2088b90893700e4295846f10821e2c67d43cb815e120463e852b079611bc420878b19aa00e467d441d88fe36221e5c0af0902160c63e8b8301d2104460f41ff815e12046c6841d1b26366462f84490936366463e86ff0ace14ac2fc8537079607fc23743cb8a5614a40748c1f170610246bf83cb0a1a2184412449b91162194286441d815e120463e8d8d1b320f36295862704e311b40ffc83d10c614320f1ccdb03c5045e40b8819104620e44cb81e31ba636cc26381df021b043421f8423022d078e295862708d9077e2938529179105de167853a822f14ac2948bbe821b14a45d340af815e16ac2c141058a56149ca4640af890231f408681ff104205dc3e380af1872302c0208c41184e126c4348c02815f206441c852b022e11bc23680e9189a159c0578075254d02be41087c710d2205c2b38035103a21cc410877d0b2a17c4042825d0f8e02bc1659338815f1f8c0f1871f04fe200429488230a560f343e38221215e106c2b38d7b215a0e3c38c81df03c20ce420e8105002202bc2f08270883b1c7c38e88ab0f7210725fbc65b0f6916562b385950be301e49534595914a14a4411852b079a00d43e3877d0e3e1c74042825d0b2a10761108567071e4ce420e87b50be21c7438a90a4883b14fc32e88c283ff159c4478c39181601041d24177903a218c0bb8c390a1a30ba0bbc81d10c6159c08b850d1a6203a4636411799ea521c0748c76821b120463e810d0ace14ac29481770096018c1d08817103a208c4218863079a11fc2868da51b52126c08b41778ace05dc40b83a082ef) (ReplayFast.packedGroup 6 0x15fc2cd84010bad016e3a68149217a4d9a007c373018e2fac1118cd3001e0b1c1af83611a5e31746cb914b007217848cb91390f7a1f1413d90ad226609d41558d9d00b6357c1708c9b01f2194c1778247047a1da448e8937129e06f41be86fd26f5016e1558d9d19a6317400782c71b2e465c3de85751a5e178401c914b018e088c1ba83771a96472c2fc8d87072a18d4684805a8557003c1718d5e801f003c3228cd31a5e31746cb92d3215a1ef48cb86b705920b2c64d8d9d05ca357a007c64519a60dd41b98c5d0072003c16482cb193636746af82e51a5e365c2ba86b70f8a1f043c487d305560d9c37c84c0855734bc6698039036e4b52007c00f018e334c1118d2f18ba365c8a5919722721ef41558247047a24bc3ad42ab99a631746cb91970f7a34bc89c914b018e088c1bb89570eb608fc554400f86f20ddc0638cd30c8a088c00782a705562be46978c5d1b2e09bc2ba91970f7a1ed41208aa88c8f097c68a464599a60dd41bb83731a964b9c8e58bdf24aa0afc6c38039193618cc44982cf02ce4bb454b45f981ea0dd41bb91cb057a0b6c6c380fb1935177e2ba93090d6d16562c685be8a1b1b1c8dd44ef841a083c4ef44c18bc217e2055c0ab19d511f690992d488f70894051875a88f3088c88943d98a5e14c4200810c817f10446a140ab98de00e40558c31098211e420880bf1b1e14340a6c449170502fe0558c3118de00e4260847919fe11140558c3118de00e42608479081e0114298919f1b560e44110852d082a34ec6f280a30aea17842ca919708fa187c86d8883111642b43c48275017602fc071819b18ca02646c2804b0dc61d6c27783d90546053423d876f10b111f669d8de50bc215d463780a3015630c401c84c108f215fc2078531233e36ac1c882210a5e14b42ea8d430aa2154c2c2859d01c610ec68d80bb004a480c02c8781091e30ac3ad87b508fa37222cac0a30a621f143e087890fa602ec86d80e30c3e350a260cc6f1bca1adc3e087d31a7617842ba85310bea4c142348ae6815731bc2608de90af202ac69d845981d24c12055cd3b014611642bc8595007208845f9852f0a4a14c412e8d1b232636ac1c880e90bbe02ec6f287810bc248549809153200a02ac3da86fd0df6465c15186070b1e1e422f8d235111d130626085958a5e14c4027805114d113066378d3b014616546c7849d1b920e542ef83d90981177e01c82210ec21e148734595807215ec2ca85d1911e20843c590e68b2b0f9c297853107f20fb4054810d1b55143629883f507d20fdc0548dab233e30c2260c4b5195d107e20f9284893715e461293f887b303ec07c83d888f302a4131825f1ade30c409384c11bd2116423c82cf152e16ec8fd853d1b1d11e60068c6e88b318dc31a83d99aa6449c6e441e38c6a12120f0c2a10d1a1b7c0f088a3241507863fa87fd2789076633b866b0ac904362cd83dc815f04342958529177e133c05741b183621432057c45903c614a4295810d177e02bc32b871d03b2078438a8b8b07b2131c26484a509a613445308bc50c8a14ac2938bc1136626c4292859b0a1e174428181f522891166086852b0a522efc269810d0a5611645c580af0cae1c740ec81e10e2a298423c8595178911e6086852b0a5213445df4459821a14ac29484cf177d0f6625480ae83c714ac08680af0b0220c42248b9e821b11640f180af021a129491e410d815e078c3628459021a1c9c39187250e3a07640f087150a522e9c4d589af0cae12542698da308f2107424d842d07b21a042b244598a4e14a45e484590bbe17c445688130a4e0764323932316e9191e0f185270eae2f442358295144517c605786570e3a1c5435845df83c602bc29386c517a504362ef852703c61c9439380af0c8e14a45e4841d07a61c7438a86c50be212a408645f18d8a2f4c3a9875717aa2dd42698a6724f219c4595410d8a4e2e442948bc9015e152c2a9871d03b2078438a85d1021a01c42698bd30cae4cec53345df815e191c0f187270e4611e421188311b2a14a45d380af0cd619c432b871d03b2078438a84d309372a3c52d8b2524d22ed2240ca8b14a60484590447988b6126c859441d890211820f1c831015e177c23c83d9083a149c0f189c30e2a149438e84550be20f4c5c889c50cae07640f084a909a613445338bd3175a10942b2857d0c8b0434038933a8be319c4337866b09a6190c5958bd517a6299c1b9927916e911e629381e30bbe02bc32b871d03b2078438a84790cd6133c2698bd31722299c2cac4a90be24cea23cc5df03c6149c23c841d138627140578a1d08c207e45d684250aca1a7c9404479815e149c2c0857d08f211662678b90883b149c0f180af175a12a421f41e38bbe078c243841c83c7177c21181e303e61164927871883c7108c21685df015e165441e872f0c8a11841e989ab073602bc2b285810afa209c5c18bb30cee04345da84d300e216d40f18a5a907b177c29284870a0607c40fa81170e82132423048338a1e159421685048bbf177c2948527179202bc5d38423092a10722efc5290a4e177c5e44831894a02ba416c59b117d209e2be86308be30fdc1f88d7e821b17c40868d928e3303540fe81f90a4a1d0438c839907b20f4c05789ab0a1e15f431887b9994a2e0a38cc4cd09f6116a376c88321b517c61fa83fb183d)) (q (ReplayFast.packedGroup 6 0x473c19846c5a6ce21ec26246bb8d761b143a0486d97322a2c2858b908fc70f145f691e48f4b16342b7825f0b811bce1678869007a048a2afc03f01f638641d3455b808a02622aac74911760dfa2a6c01b0dde1bcc9ad439d8b2611e21cdc0e911d50e6612e8944872f08241038a048537082410388e68527058c35192bc83bb08343d28b38823f15dc1d3410589b6026a00dc10503ba006a082c10509ae268a011c3f32095006e2ad89490736047c4e4801b004632ec4c3402387320a4c08285cf072e0e6426c91710825006e4e4855b12920e6c011811f00360a6c4d1854d07320a4e6fa829312e2254c11e8953020a0e641ce89b30d2a1f8c3d187f7251226e426a8697099a243c0a0820d02e50a6e4c38555053623b22aac98711d2008c2aa8259020a0e5c00d83990536239404c88e111e208f43698e4b1ca20fac724455b90da268c1cd801b0046038c2a6c099020a0e5c1cc8be50da6157a1cdc10509b6041426b839b0ab60a642a6455b873631f408286d3072e0e645f4439b8ab623ec46d8904823f04141cd8319063a261c4488399073a49ec43686cb0da6047c10688df137a25344d3814900fe50c246fc01b0046026c1cb839911be2f944ad48df8532261c10683970732237c40787a30ab605cc0b88149133628c4167922e8ab7156c47680791275237e4c3820d06f9156e03f807b11bd047e1cd810500362244011886d01361b4c08f439b912204141cd84d70a9b253448980230a9a0e5c2aa801b0732269c04d85d500fe2354737439b91220a64082855b0db6465461a917107320e7493d886d12520e6c478807f11b701f446d48f1872e0e642afce6f07d239c21cdc39b1209156e8b88399073a49ec2af854d0ab615540fc8c3110da24a41cd890b11b6241c482807d11e10e6e1cd807f00f223b21cdc39707320e6c7378e711ce60fa42268998925345c41cc88fb11be24ec49f807b1ce123c61e08e7091ab39c41f58e7891970fb41fc90589123136c082486d89ae04123dbc3f920511b6e34c83108daf00d4637452b8db61b643db44ff8b6e4e72082c10518ba26ba1c6cf131e6e0b2c79f41c982922ce2082c10509a626e426c89a3139a15342aa85d7039227240eec46b11e2317c23289b28393268c1cb839917ca268c4a485bb0046006c1cc839b032a026444889b307824162082c9af020a3144494411f872e0e645f28904820b274448789cd135e21b4478810512a6317c4d980cf0c121b5a082c86d11e21d141028c3911aa0e341cc839b073a30d447489b31cfe14ac407881110161e8c3d688091672047408f8293139232bc36b81dd019a1e040e489c5020a144c27f897f249a1cb495681f1099a1a2c4dc41c98a16232c9a981c890db30e41cb8399195a1b5c38d8caf139231344d9860912a623a492392b30b5601c403d841313451b5e3a28205187232dc1cc839b073a21b44e28513249a13fc0cc81f10e5a1b5c2669109137121b63a28205187232dc1cc839d0a4e1b740ce81e5240221b44b8868b132132b606280c31959333e2db9366998b18249954cbb853623c265bc36b06e223a44a94caf8c02180c656c9b3186a254a5becb7d28bd329e104819d038d32961039260994349bc9484c9d83ee1d0264dc57b26411fae2bb86370fd6040a648c699061922269fd88888ddb42b43764c8d8af642c2641c2c105d6093a4a2c0330aea4c2411a493f928a0f0449f4c7d8532269a63bc5730bea43544474c6fa24a0212636c20d238131962c993b898bf0e641cd93a098bb0e5c1cd851d087d31461cb839b0a3e11024c3c3970736110c4c34c4d87320e6c61748e9851a23a2623c30304b13106a0f82631db130e61cc839d028e05244b88991a4f626e2474c28b11d126263a585b726d123a61478c351312264423488e8986b186c1cc839b01be118a618c3990736183c2314c2f8c1e116a615c2b10555309e937910c984b1a64186919926691d961088764983f4a440cd86df2475302e9378e7e9807005c00a81cd03692feea38847097e70c445f6c5a30d4622fa5f5c1af01692f563a8944c97a302cc21d4bc189f612da335cf430cd52e962a492ea8ce7502c9cf8fb50ad23eca334c6690ce6159206bc37901ae02cc1004af980760e9a554ce21007648d2534c699062513ce279852294cb4e9c29144e985c213a24cbc03b0ada163412449579d92070c78f494fa266194a448c0d5083518ae448862a926f0564952492f8d462fb2259c3f9096612fa335c66b1f6d247697c92d287a70f4c1dd487d84324312432c01d002a0262431c4f5289d2186426848290bf128c8224859859e451a424c0c50a56203c40887a30f1a07940b68847837203b2422c69928dd20f6345945890634eec869482790424372125d133044618dc07c87b50eb6092c329469b8a5e1a6a3fac64d0589123631a80fb25b106b60d6848d0a011e4614091168f1f0cf416247858af6431a3b7c36f028e1e3a3b4c749033a142c91247618d3a0c4418982b506611c7613086b48e330f4c9d04715809e15b41fc912284e315d413846818aa2156416193348cef1a2c95688a326cd19060b8820d2451040e08186408ce31cd4a1683108cd73d0c82082c91eb519162bd856f20a117e62b9856d0aee4262138c03904e10bbe2a885490ba50b962ab854f0ba50aae34c830e848f) (ReplayFast.packedGroup 6 0x8fe96982a1232d08b607e82291da203a472341538a163fba07ec22d069a03f414c88e9047a08b40a9823f11d20dc4115822906c20d7c1aa8977130624b447a89e1132a24bc0cd80c306fa27044a58810847f0d844bb8c311231054e07e82970736135c11680fd053223a41af823d06e208ac1148153047e25ac49188e710d6240c497829b018601e44c585290e4108fe474823d045a03f414c835f02a60dc4115822911ba2764408823f12ea24544798981125624bc061819b129626fa11fc22d01fa0a64474835f11ba203c452880b047a054c3a4822b04521b14497833511ee08fc49243358e920cd411f89b6866b1ff447483710ac2153c2ae855712162404294868b0dbe256c903423f82921a2c38e40fd873608b4474823f047a09dc1b0835f06aa0d3414e833505c211e417286771862024c4b58977123e25a44b98be90e92082473f819b0c0609e4136881101fa202a33bc8e9047a11e41158229065e24bc33b88d113aa24644e089d70b6e08349f048d1815e08a4115892f0cee1d241bf880f101622944688685062605049e6807111b21a2c4e8890891b31ff44748371130224ac517819b12a6481a468c74911a224444dd89d302921c7638e91f691a323a430192ad1302333c4bd467791d2263c4ca89791326262c301874b0b6e14a433b4771931a2544114822b06fa02bc40588d906261a143b889d51232275c2db92468ee323a43a4897d138e180c956433591d208b411e854f0aae0cd42e98479939225ba19ac8e904ee08b41aa829d069a0d7c1b0839b058e08a4a09809309ae02bc114941111d208f41b8822b066a234447f896b12ee247c4b4897312ea470c3a782090336180c2db90351de2406c7d3880b014609e401c92ad0ee218ec0a1433591d209dc11582290aae24bc185933502821a14482833508f24acc2db898e920b2454518899288f30cd492389951246263c3a38205248e430c4c5439b845a153c2ab8c35045a23a411e839b02a730c44b740fd8dbe1ff419c8c3111a2059c4748371043e08a4a09909b064602bc4ba92ad03ca1a2c07e8152873723a411e896f286608b4114941305c2426c5f488f10146394c2f082e312920b1c4748241045600842ab892f07c630e414c839b08f2097c2b490f91c8638c471b8e1311060e44125439b920a0e6a23cc22b1cd638fc7538e271d1615d431b80f9072211e261cc0210aae08a4115892f07c617844748277053a038c971878b0f1222343e290f9232e267c5facbf51c7d30d62eb86c5139308ac11483191921234e1fa8af8845b08b41c2898d0d8a08b446988ef12c70e14474827712c60a7249fc60f127d258e107837d10161ff440887ad101e2294114822b125e258c4db89c9121a01e44e5c14914612726114822b02b2211418989cb0d0a1c9439687350e9a18c42d586af0cae197c4e7835306ca269c388892712fa270c28484eb2321234e362822d070a234c19889af11b305049e680711462243204fc09f06cd234e36282290456056418987350d0a0a64422892f0042155c26c83e307764f1c3a6837f101e22944cf85bb0d6908b611686c591d208f44b7422d91d2090413b822b0452155c497918519220c2c99a89c902821a141378299052a0b94a0880af066a25f4518895911a6264c4c5822d131d0cd617288e906e208ac4818915120224443a78c070c0616dc40587bb20360cdc81a426f845208ac64891850042153c2ab8019012a504c2e98297045608a48c280190042025464880af061605044e488e906e209bc48a899311e626041078f47018601e44088e571cce0cd40f2426f845208ac2ab91850032008404a94130b5623a413b93350d0a09bc481945b11b109be1158229230a006401080952826155c2d588e904ee4cd43429247131908b62db874b203640d47788fa70d8a09bc051822c986308ac1148317230930ae26986a4939323a413b822b0452155c4e44be9845229a67ec8e451c5d28c6106943093a327049a7898a939b0e1419349c986164cd40f8872d0689271628f91b8937b24bc19749b99faa097c80d49b39da2097c77849b183ea32724d7c22b045229a241ec74b1079269e37493c2934734045c1499ba81e501245dc1ab117521f618c8c2a8f1f044c3c7431b863621f2293c51326f1036e00d827711d2036a029c52700a502e601b80b88e031d1438047038a161c0a0a1c2270285266601c92dc9283098c9b946918a521a42041c3f3010524c61b7913c854b1d3405e422d845e08b415282a308f11f9e06a90b28f4308ac1148147029224c449789408e4305243d042f18fce1f940f282f10e4126463038c3c90d725e40cd892284fb09f44354987859634724bfc50b24c923763a4945f1cfe23724b8c0331a11256e13d87ba92a709e43b84951a7ba26324a6c1a90a2e47224a5c52924b118ae3a3862b24c525261148385282523a64a8828f11d124fe3aa91b292771d4c31848e99276254447489c7136211a4477493b851a2542494cff320d6244e12f8fa8912b4f4c44a8c06921f11142518442920f252c2dc89d2920b01f403f88d891f7408422448f1845223b662094211bfd23ae7688ec104ba380a474c0df0c364822376c6ed1bdd05b6105807902d9239611588e1826e0ba246fc4232485236e00d944b228922ee15c83449123131c1e2487b86c2))) (q (q (ReplayFast.packedGroup 6 0x38843328f750e8a12647bb823f872a4afc3da86070d2100a603b82eb045a0e14197816706520b841a6835f06c20b1c07e8229124624ac4668921125a00a4001874d06fe19641538793101e1bcc3e78f6f1efa099c2d886a8839308a40e4401980ee0bac11680fd04521a9c00c81b706be27340b38133047e07260e48f34847f08a40148637047e3dbc75d8f7d1e2200dc2b8839b066a12343bb8f791eee12647ba423f930e09bc01c8eac805308ac1148ecf1ee23f4c793803725a221a200cc22d01fa08ac014822900320aa411f84b508f23c9a25ac6a7005208a400c82f11e2211e617084db027d0e6e987932709410bc601482290032261c01c80331d5a13a4700423f80ee08b407e822b005208a400c8f7f1fd23b748048fdb1e6a08fc170813f031244ec72a42a980ee03f41158229066a0aa47bf8fe91dba40247ed829b01f238848a68ff90386128c80142a98d4e03f4115822905523b3c7f38f711fa600dc2f08cbf239a2a5c7ef86ff0c6a3f8c24c8fe0855303f4114863704de3dbc75d8f7d0ae2198c44e8899103e1f4c710930f1eea128c7bc426f807a261a0e4c335045608a47bf8fe91dba45448044077845a09bc03b831f12dd01de137807701fa08a476d8f7d007208ac7f3822d0d4e261c365900880ef08a4115822d01fa09bc1548029003201dc75d8ecf03923ab409f836503a63b5c1788edd0dfe0b2c4b341c981fa08a41158ecf1d7609bc08d82c905e219da03bc26f045a03f415480770d9607244864335845608a419a8f7f05923fa219ac22b04520b3c8ec41c9845a27344d781e903e20e1407e81c907360cd409089231a9e147c4c2439b870a00a400c813f03a623ec4c241c981fa08b44e689af03920cd4090820d06fa202c3fe892706a20d946a7851712fa273c28489c30dbe13ac2aa4335845608a498b8f10839308b4106837d101e1e8c4e689af0282046c59c407784de08b407e82a9139a08a4115892f070a25644b088fd041a0df440787a305e201dc08d81c885e31b2c116407781fa08b413782a911d20e144ac88fd041a0df440587df0d2a257c40787cf045208ac4e6892f119e1a9c03b8039232e1ef489990af269a0bc40818d1d0ac200a41148ffd1ff6123c211895c85e3465c3e28789007223a411582291fa61b149718603187901de07e822b043e08a47b78f711e223dfc13280a3006e03e403b921d0ca50aa6353822b04520b1c4e482e105c61c7433b84b507363dc2137c22d070a03f4137897505e20aa419a83310ac60b1c1708676866b03f4114822b1d9e3aec1168c31165e0b240c68eac85e309bc07e822d045208ac4ba8f7d1fce0bc46188b2f0592063479942f1870a0cc42b182c705c21c72154c22d04de0e144c9872110161ff44088229045625d449789bf0a5223a41b8847900720aa41988915058e0d841af834d029208348cb89d7125626043e2819b240e1e240f280c325c50aa607e8c310552038c14c82f105ca0cd45f442a998620aa44794479845a09bc1c280fd04521374198871b08f11c86603837d13a6083c14c88f28e372cbc114822b1ee215842a782cd1efe1a0c38783651ef2070c49544dd845208ac7b882c705c20b8c1cdcf111efe03e431b8571234909be116838501fa09bc4b58329065e1d341bf82c705c20b8c407871d0cee1f3c25a82670b761372137c22d070a03f4474827700420064137829d0c3e0e6c16382e105c630c404a871d0e3619de11582291d763b3c75686771db91c7611582291efa3f9c79990090cef03e433b88688e3708a43628f6f1efe38b42f085712276484c2fa46c5845608a42ba91970f7a1f0489987d321b63f4ca008f248cef18dc9984479831a3c421cdc8ef055308b41c28963131909be11480fd01c60a6417282a904de30c41788be911e2394c19ac575007217842b0822b0a9e08a490a92e30df21e2c3c48683111a1f1487c91971fca0b2c80342f1832a08b2137c299045a0e14198836104dd0aa614c82e5045a0e1407e88e904523dec48385b7134a263c3a6837f10161f7c34a89b510f6473c198826f869a1dc2116c0fd04523dcc07e822b04520bc41378fdd1faa3b447f9829b066a03f4114822d05e209bc7f985751faa1784768822b1fba23a413b91970f7a1f0485687d325a60aa41cd8479053a0b941aa8ff10b6e259223cc22908f23f521cdc8e9043e2cbc47988d706aa1ed44c8899285e303f407182291da23fcc1cd82f084df09bc11680fd0ac208ac2a7822912ea19dc14b835506ba25cc17289550d0616dc7f282cb20d919de47488e3045a25d407e82770ac208ac2a7822912d60a74107837d0e9a3f747688ff3187a203c25a871b0bfa229416382cb1fea1abc34185ab1275137626c896c896b15d401c8955232e0d841af8355069a1f143e08977123e25ac4b487890fa639fc40587fd240e1d8c4748277053a11e630f90da845b08a41158c91045a25ba1cdc22904563f747b9878b0f1220843e29197066b0b241658f291fea12d47108fea845b03f41158229045a3dcc7ee8fd51da23fcc01c92e3047f1e043c490ad0f8a08fa178c2291ee600e49718fd4854317841b880390aea465c8e687bd0f8a1f0485687890fa64b4c96a85f50dbe066c30187471e8a1f8417893bc845b038c0108019045a026426e80948537205c41090ad0f8e) (ReplayFast.packedGroup 6 0x15e416593fe81ef03dc12686190c7b4aa40d046198c3218962558cb88c330e4411085750956124c65e8c8919521bfc2c98635191e1784871439387822f1a07bc24d000e33f46608cf7190a15c407b82230b0e189466f863d07261e743da881f112e128435386190a5e0e841f388f309bd189667e8cf70dfe03dc2b886250ece3372312c58704461e52126c007049a33f46608cf70ae2088c37f85870cce189466f876719ba1e561c888fe8ecf101487a462599fa199c1118cf7082a18f431246678c6a18dc4858ce48c7b0684284859319ba0f6421f46258726161c67e85710f3a1ed442588970c4a22c467291270c79161e2f08cc6849b09342ba85791bf5093608d8007049a349c2c3912711ce32fc2498da08b0f00f408d81a10a1214bc25b928b0da6137c1ec8167032a36e4621825d046a1f143bd83f125dd093608d800703421424297824d08ee4a2c36984df02ce224a126c2cf007a093468b8d23224e341c31b889f11610936167803d0236001c0d085090b0e0eac945824d224e104412e8c3b1842305c31b887a8b0f0b3c01e811b000e1424297852d0b0e12dc12686d309be097498c8167032a123c61080f50f29161e167803d000e161c37f87671162199c29f86a70bb2187c2f987b1955e22323b3c2cf007a227a2c3c4931ba9001e0038d1e898714bc2968d5b0eda3752126c509096e449c4738b51046e36846cd8d4d0f861bfc31b876681ef18cc31a87dd19c9001e05488d9034214240f781f711ba0eac0038c4f001a070c08d81d501ee20a426180a907de2a2a07bc1a1075629d407b83fb181903de29785310f62130a003c0a90a1214bc0f781f70a62097c0038c7f001a070c08d81d50926376407d80f7145a161c1268c431b6236e43d8ca77078229e22c3c1a1075629d2126c07b261503de01c8167024a1e5c3e18234800f02a412f80070b0e06841d582cf007a1ec411b92c90f86059c43984930a5e4bd463440078152097c0e085090a5e07bc0fb800d038600e408d82cf03aa162411b800701f203dc3de87c50f921e643c4824d049e000c05c80c3041624c454c48dd81522364284890d04be24446d08c61001a070c08d82cf096e162489388dc9223243405488d9216124362848cfd19ae313c006811b110212dc485d12719952426012848e920f135c26c832e920b16d42dc8a7e92074aec19449018ada447247fc59321c51e56868803f0f2923ee1fc929a91ef0a2414e4829847620a41308c0c8c43188464248f18eda35a22f4c20d0bd121160c686e38da60cc20d0c1a116b20d4c1a888f0834323dc5928531173e23ec50b88450a5e2e9c47b8b2511f6285c0d08bb50d1614b45d686e306da14c45cf85250c1223fc14b8b69041e1d34955838291f714b45d686e30a622e7c2978ba703f61cdc14c828d052a2ecc5868b690c02033c3a79253180e2d1440587df0ffa09fc92f910c834314c45cf81a1108b2c3414788fa834314c45cf80c50a5a2eb40d0836d0a5e2e9c292860911fe0a5c5b48adf041e0df461e8811047608f40f28b450292211452d48ff8a6223f65cf88fb88d22eca47bc36106be23c2479c8f3190923d664c86d30ed523ce0c68cd091e314b4477cbb7175a142c54748e99bb20b3c67248e78c7a32f464282cb192518f631e8d5d059233f2471c04f00a205a246ec0f91a9923662b5856f19f9235e31a86371b16449c6a648d18a3a19d48be48cf86220c4c18b82c2919b13d45e048958b6e2252457cbe11999229e9d282cf1e9119e675b82cf1d9519b633c866d043d22661d58b9890f715dc37f8e5d075121ae541850b165504b6096831290673b0477a82cb1dc11fb61678f408fc31ba428c4771901247522e0c42100661ef43e287bf0f921dec3af8e9105d617022f4c1490bd11d8e0ce897e8d23142c34845c18b824ba404247218032251a38ec0191279173628d81a90d8901ae0358d0a8b8f17342e3821e8e3709bc0ea46e58ac20752362c21303a91aae11d916b0b3a049a349c0dd00551a460ce916110ae39fa33bc46913e9121607d84848cc715dc98d86628cd31cd439386d48c2b167ca31401b803619a20ecc01b03b1122e00d848a8acb006c419450f8036143a0d8c01b0361158600d921a89d7006c37244e98036512a26ec01b0d2512d600d91f2891b006c9ad44798036287219bc01b114d0cd600d8d5685eb006c94942f180364a52154c01b252d0a8600d92828537006c8ff427d80361852137c01b245908fe00d9186845b006c89b41578036055a0aac01b02a9057600d815c8057006c015421f803615920e4d4671d9903f637f853480ef199429f88ae805300f495c4019845a0e1403b82eb00320b8c95a401980ee0bac116838500320cbc0b3832905c20d7c16380fd11d208ac10f8229039200a47998f111e4e3ab479285e10ae20a6c8cb82f10c6e38843de87c30f823cac856884310e61f4c9698665261e1b7c3a28f2f093208fc7964029845a0e1403b82eb065e03f401489930e42203c3fb928909a626fa014c02900ee0bac1168385065e059c19482c701fa23a41b8822b04521a341378ecf1fce3dc46828fd305ea06f42f091cd05421fdc3a286fb04f909be07c826f0d5621a2137c0f90c6e23a410f82291ede3aec7be80370fda070c2f0857102520cdc7bc87930f2e1e64421881d113a)) (q (ReplayFast.packedGroup 6 0x14bc29881010c4a464c3ca8dbd1a3e02a431081c10b0e186425f83f91d2a205c40c81670f921d7c7488cef070a0bac9664587800e128c0554101801a09341ca8007015633f43338cdd02021e546de80a9181a23642c38817097e18f62518cd68b0f070411187b50b0e33da312c00d19460b3c6dc4621801a310c1678c048c3300346d082cf193d139e0fb82c709c5128631384e68737033464241f7801a35f466882cf037f033464c41a180264922082cc431b420fb46dc40cd800e129c055400d800e12940554007819a041408d800d000e316a082c1f702ce14bc066876b0152001c0d08d61120220643af839b09be0f9c08293d719a1041606680a9000e0414093825f19a10416066876b000e06846b081f702ce04146be9127037d0e6e06680070e521cdc35386d509ae049c66880070342358406680a9038233bc12f8c1d25860e6a0d0c1f702ce033400381a10e5214bc39b861883ef1284254800703ee033405484a1024e097c310856f007a4c4c6b04621800e03340068c5a8943001c62d80cd015207dc2b780070c4235849ac88210f361284006462183ee033400384ab0ed635f462d84a10f2e1f0c4344619875612a496344a1800e14bc29681c3006e049425080fb11e23522250c00701f204a41668d7c8737201c6b14393859a46720fbc00719a10416066800703421424394852f0e6e1b5494584de819b001c6bb8393000e18f425484ab019a35f431a81a1075614bc0f781fb032e137c35384a1113a1e2408283930c6a068431e83ab0a5e07bc0fd84ab000e03340cb84df0d4e0e6c60a4105800e34b489d8c5a819b18f4249810519ca0334082c795000e358c08283930c4a07dc3234393800e18f42498d68820b068431e83ab076e0ed408284a90c3104160308105231107de31e84a90e521cc4284871103420eac0038d7d01f614c431a82cf0fae22c40db88971096210c1c98482819b18f425487290e62142438886250c7a12ac0d083ab0f2a14240f781f719ba075431080cd1095191e312863d095612a46fd8cb919ee1f5c0e18c788c4b191c37f862519ed191e312863d095233f2312c63d0952001c32381671afa1bfc44986250c79191e0d0863d075614240fb84ab03de075425483b7000e07ec39b9203287631cc18886470ff618f425584a90a5a21ac16088e68c8f0684284852d0a6215642dfc43b0889157e8998102865b03a462741bf9a92220462d41bb837600fc01a8c048377327c0188c2082ef0a6404e413f808604fa07fc59d0ba9033629785310c9e2a6a064c4d9113d021617d832c800f237400340578aa2478a003c0070342142402b853d0891015e00380850152015c06484ab000e08ec0b4850903de07dc0ea83ef0a121cc4394871110950326003823b010a02a40b480570a120324066856d02ee310c0dd811b01fe12dc8938c168377001c04280a9047605a406480cd02ee00345fe4177810a02a42b683a110321d7c0e0800700ae14bc0bb876b031a137c3538cef121905de054856d074220843e38509023612dc89381bb1aba05dc66541bb8152001c11d81690ada0e8440b803500a20e4411380f90eb603fc6a380a318fd03fe1d0881d10e620843cd82cd0c6e205433281b70df2212a066c0850152001c11d81690192015c6d08c2100a2335c05480cd059e003463040cd84c600cc0e0852f10ce34843e286a70ef643dc26f40c987e60fac6104085800e015c0d085090a5e14b429886d30f3a462498c947b0afe12dc24780250109015e11d873f0e621ca4355850d024d001e297800711ba015c36580fe80af015c6068cc111ba001c29784ad0952125436584df190a335c6728167007e03ec06480a9105223ea064ccd7071e3304606804f04460684284852d0a6216fc66e83ed0746205c3ad947b0142021621d843e80af2374003822100ae02a42df8085019a157c25684a9092a03dc64f8d0f1b0230846c58167007a03ec02c825d07224bbc3b9877910461f243ad87972202114c63280c9024a2fc40dd81bf059224c22afc05707b202a21e4c2990ab5033602b80a907b2015c05488dd019a059c07b40cd8c8e0214003805701521b2446e857b0cae12b424a80cd1a2e32242af81c318a503362bd83a110421e6c40b882300820e3c11085252202114c74a8bdd180a30a41e480fb097a06ec0df80cd0efe22943598b968c8f021446e8057015216fc68883d901ee308c0b38e948b7f14bc298810c879330141e48c28810b015c05483d90f2a02142df8d8107ee308a2dfc05701520f643b680858952001a02bc0070952191c2b7800700ae097c0e088dd0a5e1b2c26f8167032a02141d0929b10321d7c2df86271875021646e852f000e1b2c26f819502ce191c3d3803d0ade015c12f81c11842013c042877d10fe16fc3138d9a8c8f1e9c003805711ba14bc36584df02ce065432388e907f63082474c56f00ae097c0e0852f0a620fac9ac8b5107f2205c1638c23182e1f241ef86490096007c64147a78b561e9c00348dda3d6068244fc6c90ac521ee644825d1809212e296886c8fbb1b4c58145d1806a17423cec18d01ed1db61f483f118410f66208819501ed0936296852f11ce1db44748ca881ef14bc36984de800f03dc12680070f3a1f741ec84ab19451f763ca8d808f3b0e7c31e47958a5e14c4202810c8ecf) (q (ReplayFast.packedGroup 6 0x204042803f07b20e8c41087c7000e37ec63f919719f9001e00380850aee0f6405480cd010214bc31a91ab082216cc9f44007800e130c042857707b200fc1d3881d10e620843cd8817226602a42d580cd00e20204297852d0c6e093407c8653102a4fa4332836f040a1d1402990c31791001e297852d015602fc00382250bc21eac042857707b200fc1d3881d10e6205c89980a90b5604141c780810c6e093407c865327d219943da8745048642e2003c0ab010a15dc1ec803f074e207443988210f36205c8998081000e03dc31b824d01f220541578665040a48fa07bc0f7017f02142bb83d9007e0e9c40e887310421e6c40b8843015216ac0668071010218d486693f923564cf49f482050dfa430a055c0850aee0f6401f83a710361f4c40e8873015203340408411024e05a437e80ab010a15dc1ec803f074e20843cd8817108602a42d580cd00e2020431a90cd23564cf49f481bd218502ae05f80aa82d317cc29f86648157001c05584911a71049e042857707b200fc1d388210f8e21a405480810c3e176435386670cc503de07b8d38817f02142bb83d9007e0e9c40d87d310421e2c29880cd0152028c86d861f0176038c05f40a9820a021401f80a907a2206c3e9812704be02142b68cc7038233da093c085007e02a41e8881b0fa615b409381691bf6351c0e0c62721b505a6042803f01520f4440d87d3020a05a40f18085007e02a41e888190ebe15b40e083d9010216f433186270c6e130a0f1c0850ada001c05585b7092234e486d8dd482d305a420a8085007e02a41e8881d10e620843cd8817108615b41ec80cd00e202040f14169810a00fc05483d1103a21cc410879b102e210c2b683d9019a01c40408007015605a41e781271b8a12446dd81e381f618d486681e327f246ac99e820523aa05248e243cf815205a4082825f19bd05a60548105019a0f3c0b4825f0b090f3e1e7873b0e52161a1e7c085007e02a41e888190ebe205c41181c1020a0f6404086270b6e33dc3d28169024e11346fd83cf0cc6001429f841e8b0f18c4042839f0a6211342218ba08a4b02140408cbe820b0f64042803f020a1494054856d074d16166de8cdc8a4b0f64292410587b2149408288190ebe161c2c280a9216e33da2c3cdbd019916160828cdc8a4b03342088ad487b30214066852f0a620f9c1f483f50bb602a41ec8d62820b021406680810a5e14c464d87c5103e04141f383e90bb600348688db8820b041404244e780c24782272cbcb08ca2efa042c5870109138e96d8916837f0a644d14085819a36f4042800d1b42235c6998d9b0bc206fc20880a903821aa444190f8837f366c0068da10ae234cc29881bf01c6350c30f90db09c6220a0dfcc61037e366c040848519ad138e6998d9b0bc200346d08571044a31840668dbd1b02021446b90ad0f6a37bc2c2859304ee478c6874485a32e00e496d44198aa6152c2ea432d967e08f458441ef8b261ed20dfc0a31a650416040812a819b001c05581050c7a04146068c4f03de02a43ca8cdd07da01440668c85071e00bc00380ab094a124467e8ce5037e047a0f7c0cd190a0e3c01780070156238c1fc856d09220e9c67281bf902e03ec23d8cc6820b06fc0f78419090a0334196839f000e02ac29783e707f20fb426f80a9094a12440b38795020a369c4498ca2890b00cc04086a70da602a40e0826307f2348220cc1ef0832161c63044198832161c6cd4419800e02ac2518081232e1f143c4913b1a6507be00380ab03de128c61041ef97fa02040f7878487271efc3af92fc83f70e1419741f78a96174a0f7c8210f8e4ce20dfc1fb03de30740df811b032e0e4c1f38007015612940fb439399a2161c6b0832d810247ea17cc03304ba1e0a126c577072507de6be8081000e02ac394852f0e6e124425384df1ad2326425186a70daa18d46b0879527d20fb46b141bb8c6a1aa2080d1e1051e460a07bd1271a5102161c783911b01020600380ab094e00340fb824d0202021467e8c8501021a9c36980a911b2070407d8be30cce0fbc2c38cd70c72205c40e8819108621cc3af8485090619842de84bb0e8e1b7400385250c46189c8a44081801a09340428c8501f633f43338101072a239c296853101ee0f9c0408411081a139c0548cd71982070446c803f0c72088c02c88170eb61ed441180a10bba139421d8cde8103021460680f707ce3214006824d19fa199c08088e703ee0b1c1c287f9198206ec0408167066106ee111803100a203ec1ca8007015614b429887730efa208c421875b1042114c24280a10832337c21a8cf7087a0ea466b4081820202146428c0d006201441f3832d010103de006824d010a321407d8cfd02020e540fb8007015614bc26f84a3032a06ec66b8c0d0aee01441f683a7102e331c23d8c4e810b040400688e703ee0b1c17c82cf0ed623d41ec85870c4218641f6808509c603da042c00d05f207dc167876b0b0e18642bc83d90376040431083ed074e205c3e488f511ce0b1c26c8085191221ec2c9926705d614e2271c1671d2a138c64442f9800e02ac251800d02020efc47381f70c320be436983d90c4204149eb800d03ee0b1c12e84e31a4d0be60068619197a040447381f7058e02a431c88210f8e108462181950c4a097c17c8d1e8c4b1864054810107d64f5a080c1f7058e) (ReplayFast.packedGroup 6 0x19d4a3549778e561cf4318497392e60fec1fb905092eb1c949ae49739cde0fd473c496fa8e62be24b6c0410b1a097c124496b8526137a4b3c1f10602259a4b4c4a9082505560ab8155065d1e5e130879692cf0cbc10b88fa8bcf0b742f349659f1e3c4c8bd8f8089ef10ec27b844892c702cc0d8843a92c30fec71b495f87de0fc471f495d92ba42041fd8e8c92bb0fbc1f88ea4900f201c1de495ba7ea0cc2417cbfb074911c619785ef11cd11362268471105e02b24acd17f0205255672083f11f79254e11e8b3a9103220402a4951a57a11224a5c377043e1a741169334873b0e441ce424b8496205a4a4c44d269a20bc2384947958a28c4519493d8946075240ac33110291a962cc86a492632cf4518492d845a1232495c69d061d249e34e88bc924b44fc9a084cc92471a7418943d1879e0f42490c74b0d69247e3a28bd8923315dc2bd93cb1fa10f662be870707b1245e2be83cf0d050fb65f7866b07da1c5a14dc0d10535216616a82e102311a7e42c8e7a81570dd405480ab0d3d1bbe37783448bdf1cb42f7491585c20caa488d0531cf60fb482d44f9a79204621a0c34109f2300a2f7c5ef0d391bd637a92868f5f04843d7490d884e42ca485cb1f0cbe2de2480cb631636197c5b048ff8756104a003c00707c523ee321825291eb1cb419f83128e1b1c2438648f38e5a0cfc18748f1863219b436a48e99f563e441668f1491b3236470383f91e010f7e00383de91cf0c4418988e385aa0cc243fcfa910fe3d4a46ec7510735236e07b825891b33bdc77d83f31c09235e18180a891a3087419783010109230608c802a8d3f1bbc10f469b8d361a7c10f48b186b20fd433543d187a212da44ec01b0cd11c3638680a89133074410e43eb87d63d6471383ed1eb90fae44c83f907d6387a44cce1d07e63d5a34ec6a10d3a087a44bc5ed015121fe164903690f706cc042486b9f3a3e9c1f58f9e8d831b0436880a890cf194437b485987ee414a425ce031dce0fb477448299cae0fdc8084815a4fe137a403c4a30889030698e80c11d060fac74647b7947a201c3db8e5a900f0fac1f68e608feb05ec0c380848f67169462347ab9c820fec7e647a78e5a1c8c36a47a58f4a38d41fd8fb28f4b0fd41fb8e3e82cb0594042479d821606ba26ec4dd019909262b6824882fb063c0be80848f2f013c2c691648f2b05fc0c880848f27042c01547858756350a3c1d15925c51dfe287873a8ef31de43e2477d816602123bdc1b10a051de601b87990f12457216cc2d90f2518fe2bc803d0c7d1dce35b876da1e203f233cd2e308f61e020a9c4a302a5192e33c8f0e835f08b4160415382a60a640d745bf814612120d7c15301e206bc32581690afe103c2ea8551003a33fc68185be8ed711945ec474188ca2a5239fcb21164e1194596473789fa1cea325c1f50afe103c39f87370e5a1664296864a8e7f18b49c2473783ea103c39b87230c5e14b42ec473783ea06bc00e8cff01521cdc222873b8bda10ea39bc1f5015213f42224153881e02740ca81528d9f1b24171853887830a5c1944153881e1cdc0d78061008a15fc2eb8599118202740c884a909a61b3c317919f19fe1cec1e1837306f21ccc6818711261a361438283c102a61aa239dc4a90956103c39b9319035e0184022857f0bae1664460801f0e760b14174947b0d9e18b4317801d19fe26c439f87050dd216fa39fc6f90dee0a5c0d483668e77103c04e8191008a15fc39b85d70d9e18bc1ba828706820f0a39bc40f0e63136c04e472991a2033238dc23d0e921826a1b838287832b545068b3f17162c2462b823d0c1230f20a9c153143e27fc51089f9078208f47f6415388ce31245878a95047a054a382c8990dcf2f1c2338a288d9f103c1e4809c8a9b0dd42a680a8814b029424246bb81f6216235cc1b1085602d2355cec11f4a070c78a41af881e011404d81af0793136c2ec41af881e0f220d5c1af035600aa23fc57f081e141c022847e8d5327d42338ae68ccf02cc21c466582b60462331c2a901e519860f591f88ca70ddc0ac80848c9f0fdc896447f8776515a231caef15aa11944fa83bb15cd10b621686f108fe118a326c4d3052510a624384288c9715fc20785d68c8f15ec9ac464380d2019404242af83e6447c84f861308c101562bb803b0c6e0e4407c90d1049a0b343108817103a081487f81b9226621cc8bd82af0cca051c36f87450e0a428443a847b00aa1eca31ec0370386433231cc0f1010918962bb91ac8c470b348bd4621902a450408f46198086041a196c37906ee0cb4063415d82ba04e46a7461581be44120ebc20903ad17ee16791fa8be710dc21a85ed0a0501ae08982f4800f001c03545bd800e48aa2d9c0070c29161e003871a8b0b001c46d4531800e1aea297c007181d041e003810681af001c06b452d800e17ea292c00726a1130e00387f4883f001c5ce43d9800e51821e8c0070c950f3e00386428787001c8db439b800e51f21b7c00718210a1e0038db484df001c8a24243800e0f0a116c0070c99044600381108403001c13741e3800e344a0b4c0072229049e0038286820b001c37340f7800e45aa073c0070d9d0336003822c817f001c35c40ab800e442a054c0070e81021600382008103010c0734053807200dc78a400d806203a4a0d4007800e14941cd4007801a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb1c238808f011203c4077829901c6101c1f3871d049e0eec53e8b86849f0cbc175807114ba1c7421a808502820c041278a5e8017103422485090822160c3398361069a0a3426b832f05d60b8416a82c708e2023c04480f101de0a64071840707ce01c43d087590a2612443d98bb1137600ac07a8987049e1a742ee800a849f19cc348824f23f602ec81180a31df5002e49a84bd180a47ec62980bb0f82001400587d30bea3bf433c9024897b015453b8faf1f5a3edc7c984bd0fe1093e33985ad0d2216dc8fd8c5301761ef400287c92266093c7eb89991381261e5e68a710d22261c60291fb17f929c649a814914e1261e3488c050c4e261a5d8c673014202cc05d80850d22050449acbb114d523e60388019126a28c447c4435836210d2238c471160b135c19847a180e2006449a88f90f4228c24c1cbeb005511c626b832f05aa03bc047808901e20a64146834d06c2103420884431306160c38e808508e206c43ac87b288e30cbc582847094bf2db45188a5e93071c7405a446f85fa0cf404243cb98160f2c23746918ce6302c23780a313061a447d9446f88de3b22605d3ed1f19260e23786910c4e3ed2348cc0b246d11be3138eca8177301462991fb0f7a1f14899878901763be40818ee2849719cc4c1869108de3e2c7e78fb31f9a3dec78f8f970bc20e3c605824b074d11be629846f0f89314e602823898a30504627cb69189b28c452d4c4792ea239a621c9d10885221642088390f8e2064442823907423e1486d8fb498830f54212821e987707440e680848bdf1cd42f74c398a8e469a5dcc2c326fa107a3d9c7b323c650b489f80a89687043c5a14ba9880e49ea52ecbb916d629744c08ba88b5318342d44ae383522b8a61acfbf1f1d2c8e19e81cd06cd2b8e28b86c495c33d447d382c9206925f644b8432904f1e2c41341138226043c4be82be95672cbc5598aad0b6e2c8a559c5bb15652a4e54993f115c216d45714c318872225e2f5889698534eac5354171824205c2611d42d0775308623c83ba983b17843c14c17a7e62b8260ad09d17053046596947f13f907660ec8668981f1c7c0a948dd91ba0c9a46dc39b11b530160208c048d431a848f14c0d8aa215242ea4c0b997e263e01d898e980b00e401e8eb2930f01548fd907d130e40fa5fecfb3207a261c83d40559f6a33c47de8f9919ea3f4476580551e4123f647e8a1695cf189c12f8aee94fb1cd453e46558e6a1cbc32a847895430bbc5e5439d8bc20e72548d32f0c451a463488a9083ef154c0fb474195161d0454e4a7d8e5e1952482c905154216ec53e467795de19dc5734b8788f21182549cacf170e16dc5c245e580761792548ca910b6e2a4a5ded13f01ed24963ac8924976328c45bb4baf802e45ba348cbaf0b6e2ef45b6869117612ebe5dd8b6b0d222eba582c735062515363aa854c8ba30fdc2e841c18ad20702467c159119d188601f8620923f15d4260477780761dda378c651160911fe3a5891e88531bc4214442d8c2610b20a9c47f02a520b6204882c81ef08ec07b4bfb8b4a02a2424c20b10912df61038b7c8be300d42f84bf38bc231da150d37705412fa622f921697c700548814be18bc229da119c2331f392f7600b83c289ef13dc2214bcb888610ec5e0c51308911e3e3c782e8977f0c4436988e6974347f44dd4b9d8f9e099a568cb7b16f21d145684b63861e4ddc0ab492b925608a41854ad1a72e292c5b98b0116f22d3c5b88a8716f61a2c0a4837115a12d865d38b6926ca296a5a8d3ad2605242e4858b7a8f5f4e5c5258b7b150e2dd43d78b7896930c2c188822b0d3912d69bb84b49687044c042492589be1a6c3968924956f08249d9939d0d162ada54bcb9914a62d7c5458a9716412cee5378a4b148e2ce636f920495a31b7c5684b3597322a2c5af8c0b1516481c5aa432d865a2b5257ecac515fa08f45994b2b87e2412a34dc69b01512c6e27480e6961f1844a134b05867e0afa21ac0b308692c0e32191168ccb1244253866495cb0cfc16a841e95bb485c2094ad183363312563c3ef1d1d2abe1a1841e9537484486d41358e9a0dfa097c135025e00aa54bc7492695244e4898ff295070fc47d64a798ca60bd605982f493870dd44e14a778ae6510c2fa4a45a0a632fc7d44a43818e306c12e8ccc947b44b47374a2fa42e2fca50fc4df0d464bc2271c03909c528762528448927b084c49e49e18c1618343368668847f4e4c11f49d98476095407bc0c701ed08fe8f6823e93a735444e949d7a42e166c9b583e293ab197c36e8554800f16cc00349d3a42e4a341ee49d18c62432c69b493d848a24f24e7c0b30055271e391872f0c611e5e2b58796856f0adc15d83268eff445c00e877e9387026c0d58794816b07c405a815693833b540818ece937f12b462249bb86ee055c015808502260c4a333c1b10ccd26de27a86f68fd31d1434580cf0fd126d673b906504c63e924d2c99513490a6e109911b279a0914079836f053526ce12286c4934b29144e58b48932b051c518416582d205924c9c23d0d29254e5678953160926460208ec0931f00fc755471f808a1c7a4c6cfeb1f3a097c828498b93663b024c2cb431486272c59a49479466251c0a48ad093072b945638ae3146a2b743a2936493030524959497f8c2250b24bec375010925ee159866492f3) (ReplayFast.packedGroup 6 0x3b9c76f8035132d008e82880231cdd270601d8544937700ec4cbc5e10a8908ce05884388157265ca0980ab0465265e14b80ab053216ac316862f09be49fc4dd899713ea2bc451b8ac915721d3485f4997947a290c32783e91c6639c465f859b132d26ee055861f11c5261651e864f1309238e4718ad484670a6430f8973046627c24cbc50d058e13c2354c6a915a926164c285448f5f43541d340ab81560f9c3d0d4130532187c11989f4849307e405a4233849208cc0748e6f132e391a119ce031dce00d41198ed0849339e40748ef08467163477882491dcd02ae05589c5046502ae055823387ce187c4718ade815708cc14b85cb0b8a18bc31685ab07ce1c8430f91d117820d9c055868511c62bc49cb939d0f5e2ac2119c3e7058e187c52282330bc2237c3d09010934b142c5e9498789de4e724c2c0411c65259e8288e6f04c63e724a3c28f242d19be337867d043d24d61fc93d6926315d498482388f3b39f41678e1a84671e741194925a05e3e74165905491f329344a98e468edb15d43b68234821b514c08648e391be50645f08a3c8f434f5c3d08a768467291453b823291bf3e0c7ea825d1cad23160078d2b1aea2fcc60d4643803e190a458c0f716050f762d383dc910b17842ef487ba4e2350a3f8ce031de2098c760461d81520a1c30e47c99f4e47ec82847b388c203748f047a18bc23e0a3ced41914ee28f22d1c57f23050f7693f83dd1aa2168c188476b8c361daa3b8c0e913e11dae06f82888ec301e450b4643803a06d4321430d8d3a0c32348d33522bd18662b6857320d517a65a182c48b5b144c46f4529a0de3ea416782cb1ea641cc81b44f5859e17a2278ce331cfa0b2c1678e670f3a386a25ed4231f5512ee23c87e688ef190c8f044718a16288a217ce770dfe39ea1e5c59b0ba90e365a182c284fb11e422d4279a3820e0c9b78bd68017002c1bb8327065e19ec0058377064e0b841af8361071a0a64071800b06ee0c9c163832f0da609f438f840d04f2031c21783cb07de34d4a208cd8885f31c41f78c6284f3031c1bb837915fa4f6c2688377018e0de457e837d10161f7c0388947126210bc51c8a4114aa330c13c8f44885f0ddc063837915fa01c44a3893104be10ba13ec00f04fa31141fa83cb99da37ac2df8d3c871b1cf43958379013a0a74208863084fb003c8fd827d0aee33e213ec00f23f6312c2f28cc284970e3461a82c9059e403a0aac449088613d439d400b8496158c125800b240650cc13e871f008a0cbc0aa8a1e84fb092c13e832f00160f2c49784de886b41dc65f8fc68797002c04e829904961764198858306c20d341469433242e259ca1691e30aa2249213ec8e304971b2c005809d01e203bca1d920328660f2c125861903960802125c00b013a0f2c193869901e203bca1d920300e21b4412589a706ca0d4c21a81b523fa021404d8141008a4884627424b89a21b44005809d07960c9c34c828d01e203bc14c943b240650cc038824b073e1c7c022853d00562e840b4829f03320cf413e82c3177217f42a593a1190e1054211847108ee292c5338a6b148e44349378c0688ef11dc5bd8b7316022d3c5bb8b7515921d1c29483710dbe16e48868801100a1ffc415880910de0ff425d84f088ef272c106837d10161ff45ad910d179111c60388b8d16be272c529424b8da21b4c005809d07960c9c34c80f101de50ec9018471049613440388a9711622ca458f89cb147d092e17e843510f6092a238c3270016027414680f101de0d44571824b23fa026c3d99275062605046a7850908e222c45924471813a0a640388b21172a0d645b4862727be28c459d424b9192092c25b443585fa021419e81b4885f28e4520871b14b10f2e005831909a2027407880ef287605941af834d2876480c0da83cb00e22da4217898487970274077829900e22f0438f93d126aa269461443ad985204843a0427d8da22abc360424f8ed62f1a06dc2991829002e00580558d96158a005cb05099e104402a84d70016101c127840d06c201c406d8361065e187c5f183e700e2110c5e089c5082a27440ef874304fa0d34623814103f244149cb8ad107060ab6518881114de299c3b88a2c84fb19cc1638be300c2478c04a8551005a2f2c442844b08d9093e147805481b72ed49d68b6080ab104402a840700160a7493888fc80ab002c14e84d7065e2ebc5f1872100aa01141d6809502ae036c030876104fa0a2202ac00b053a135c197843506c2135c3ac840700160a749388277065e0bac1638be307ce0b542248bcb0886142424885dd112e0c0c33992730cee093c156805508e20e8453b8817215a0f2a238cfb31f2650747ba8faf1f0a3edc2c68637072a2312156c67323f6314ca1594290f7a196481d9133055a40fc81e8ae71fbd10d65d78be30e42010c8c082d702ae036c56c442f932a296a127cbd9145211a45e3400b80162c12088c6f5022210cc39783ba84970bf4591808482230d1445d89ce801711c4047808901e203bc26b832f0016058c5d487a1010a04444e7400b89ae0cbc17082d5058e11c4047808901e203bc14c80e3080e0f9c038836106be002c2068411049e11dc088843508960eec39a94070626050447c802b014210bc125443581e203bc047808900e21e8421a8c510109093e208840d0b06002c26b82e105aa)) (q (ReplayFast.packedGroup 6 0x27e94c809e832f12ac0cb4119832a0464099893c88cb0f7c7e685711f9d0f7e2b7856b0ad23f4208cc18d02310ae67838fc721260294843422f969611945a34119852a23141ef890300320a6426c9107092606540c084db0946085c071912f048a426c60a93c70e821cfc9aa83b726de4dfc331880f02320ae43f9829f0ff20d9c4768e4f1ca629a437c81c3242a08bc16843df852a13644628493032a060426984a3042e240c1bb912f01e6091406883df0532038c2318c150e5e511c22248c5842e0654462912f01e6091414c84d90032124c0c0885905520edc60a48c589b2124c0ca818109a6085c146829901c6446c897824507be305423183b727522164331488195aa2bc453d8ac915de16d455b48499d4e389c1678e3e879715fc1e545f58456085c1b38b2305720aa4329454190da2664a228a7d068a24121e5c3cb02a5082e3d1885123ba34fc26241df89de077c1058a04874707e408c8692868b142c57540b589ae136405a829706610c565928a8f176a2da45a88a5a83bf13bc525415780f2212205dd475151d02d61a285cb0b8a101426c84d7052e0cbc1bb82eb062a0a3c26782c70c3e0f9c39080b51782271422481df043a129c248834d0092426c58b82d5074644ac05d80a102ae2efc34e85dd0bea40940518efc8177426c05d85f50a82178472c8f3b1fae3e1481d89708beb17d4498888b1f0a3b0c71a8789227502ee7418efd1f6a03a405d43a3a3f60e8c40b881b22661f4c44093cb21b62592440cfd11d963ef47cc8f2119e2220205ac3450b56135c26c8297062a0cbc3908c5705aa087405a8685130d02d61a685cb0b8a0ddc147829709b22d34137885b0a1e2c5c05a434585aa136426b8297065e0c54163861f16ce23fc4ba89c7128e0c4c0f884d71782479c22484150a12129c1a2909b16ca23125b3cadf05c2135c26c8297062a0b1c30f909b0826251c5b2ce5314d223b42f089c112624ff25a6c405244e441406f81f923c22efa57eca0515fa2dda484c909087106be5dc81ae930f2da44c38bb495ff070c90247e996de2d9c5b28b4d16da2bfc36f87e8930b478c4c292ae98b71844a044c5786b60d7c19848c18ac22302076c20f237e03b25fdc255284e44fc5fd485d90ba2be2282c72f0a090f561ea8b8695cb02c45c349c98826485c05545c18ade1702478c9c911e1269639189a48e6f02cc39b479384561e4a2e0c2610b811c1638289a294f3085c53c477f84521dfa1ecc70b07b123c634c88f0934b1cbc5724999934a2a7a370c0e913310f5e1eb8bc6827300543704131827204c40154c5184920c3a623c0e91c851a6e392869a90bb00ec42e4add95ba504a61acb430579302e022814f1d3238ec12f8e4c862b0c541974bbd977a2c82333cdff1bfa0b3c708455b80c2156a22ec1f30cce11725b8c45f242e2dc25fec69308f242ca5f9d31103a92fae1ac83fb0e2d2f860e1936097bb4e2c5ee82bc9273006449c4ba197420ca254ac1cf039605a22fcca950bf23edc2b58fb292c707cc230896297b30bfc19f80a8978f1a4c2304bbd965a11ac4fe4bb986ea0af2486c02b0d2624321efcb8907bd0e1e1c3875887d70b3c1f54b178c86445a4e9c92f13a5285658b83f507ee3a9a02dca031436016c50a49a5934a2f6a5d8c8c9096d096e17d825a9753098c9eb4ba18d3a04b25b8c45d08b60374a044b61947601e4552433d83e20cf418942fd85fa0bfc1a189b101092d6e753825d200d2cee131825f1ca92c5e74283fb20f52c0e7138b0184be385257ec46916e129864ef8a6108d229aa57ac05908f502d605a83128d270364349432186420a72573c4d307892b8e744857904722c5c3b34ad9831a0cc2096c12d06512b467cb8f7104c238c2557ce691fbe09747c94a9d84ba396254bc0e918110d0e042834307192a562fc85790ade41ea541cbbd222d214e42984c494fb49f457a45018352140253bc0790c8129c67db8e8504ba3fe252fce431f9e09847bf4a5d997e09aa52cc3e714ab0654522d1b5001528e6190832300151ce654e89e708d22a5234dc72d0e6a1ce434d411382260b0217acb4305e9288e93890a30ed50c5618b83150015272e09991688f5f1ebc2fa49858a8e15442a98bff124d24b69178d2520ea0fcc83d48f98c5a1532471d1d516e92356108917503a9232e34e91e4913b10e406c8460865b0cb461b4829a3ae14d2055c0ab0c3e238c34f88290bc2261444e48c595922afc5758af113ea1d34a2f885723d12276951869f0bbe272a3d0c7a1150638d23d0c3e907ee38da055c4d90155042e085841e8d0318c4305860d03b113c62a8933e8047008c46588d4865b273c60940ab815625cc3d0413d8e42182c306889c819b1d5439089e10c6102ae05585c90b861d54390862d0d7a153414780cd06ee1b6c4a5815b0d02225c05ac1f9027a02d2066c0ab0b9e03340078c1b07ee0cb2066c0ab118a0a643aa85cf0d8e18b4147861f019a23e456f869f105223ac51e864f0bc200ec71984f112610336055862d0e421af42a68297118a17242e180cd26c60d9a462c61f125a003c60d83f7118924b605582990c5a0b1c14785cf0c3e24b456f88f9283223ac51e88df00760fdc2f089311c6524b639087550d7a1b1c2248443094e225c49682e8939f178449843d189a20f4492849cb9c06) (ReplayFast.packedGroup 6 0x91a0a9c53702a525c602f94788c7303bc31c49658e4a1d5c0964831a4fe485c41844ef89de0e0a49ec74d0d5d24b604e80aa80f701ec4f940078992001a315c57f01fd18760e290dc8a2b1e9c38843dd87ba49ea17ed2d524261302089c2fd022506ee1ca81ba816b0a6405a4409882a479a1efc20d0d164c9202fc29900be102441684d10bb1036e65f824b25c63ac41678ef4810f225c30e405f8532104402f8087058e0a548838053181e03bc2d5807101c6014c14c88e515be2ecc06d84610bfa2da41be93cf101e18ac3e78a5c810f0a64208805f010e0eec60a408780a6017c14a80f1051a139c28a82990822176436686bd0832480ca1d80710e7a0f7c9d08c31010e0504157c053189d021e9d0829500a62e245df82af010d145614c84110bb21b3435e86c700a6480c02f80ef125a11849d0873d116a1454618492d8532104460a805f8532104460680532406017c6078bca92330e14005455d8aba009c21d42758bc209d2482c2e9271d1e3e82791fb1f490ab6156885d1d624b84760462b9f3a3b9c2df9010855b217477a405f8822017a0e2cc05131d06760298165852a002a02fc053148a017c0218053181e03bc2308299270a10642ec93a1082a1cf493884e727a203c42d5807102ca324436d81410f1e0e340e28351033a0dec0299397055a0df20e2c72f0e4e41c20cec33308c2112428485fd27a2014c14c8295163e2ddc5258a8716ea2dec090819d038a18ac79c875d1e991e3e36d814119220a7c2248509082a014c1b082b1052a0d7c3c78b4f150e2dd460f8b7a8f1f28c45168a6f148e1c6e6508e7e82cb017c02180ef08c20a649c2857d0832014ca1d87fb01de118414c93850afa176402f804300a6303c2248567083250ec39e927109ce377c9e8844b01e216ac03881132442147c2688165036a0ccc38d405f80a6026c0298a4501de118439e80f102d2014ca1d93d11bbe303c224851f036a0ccc02f829924424e142be8567083249c4273844b0b5601c433884a70f1e044c38dc2950e3621fc3358bef07d20e8412588170eba208c2298ed08e37014c9cb8afb16622ac458f871b163123965b4820d14b5238605482ff0a5d1dd60198774859b0b348cd48d7832a002a45ec017003e026202ec05d01c10e8e0f983a2914f3a5c0a78e0a819f2e2c0678b0891030ecc02447a1a42e274a38ec147167d121e24388ee8d4317bc18946658afe0ef21d6c05305320eb2331c4a3082517d62cf91188bb7176c1fd8ac68bb7420c1f88ea687d70fac4964151967a293c0a88a408ad31f8439d87108aaf0c2c35088bc8a9f16cc1f145418aea1192291d02f20aa3e741658b2487970f2c96242c181660b044d841198f424ed408c82cb07d240c227ec5570a9e1752266c8a720923f441648f6c88bb2464895444d8c4e113221ace2904c63c821efd39527090cde059843685e31b1c2ec42c189fa10e210bcfa71de241ac052905e812723b460e8a68811b0a0c46b40578d361332029c2c100a6015c04682f1039a0f7a046c2c1042e03bc14c809309b617640bf833700ae02340424337832a0b06029829909b22284122930d1829065e1af890282332cac73740e5a0f20fec741408786ce0b0437a4053810e03bc04380530532024c26d85d90232015c3ca808d801e22bc6468ccc810f065c08c808700ae0392043d3cd231501ae56a9445172d014e14a806b03e2014c26d82c7048a024c0fa81f300ae0a641b080870e3a0cda043c5d911de148c549843480d70464029824500ae112422184a50166239403588e080a7091404982990792136c1228093011a021c0f9811900ae458c22e86f90ce6488414c80e315263bc4835901b00a6485222ec3670e42270a08cc195031a04621efc4490e390bd61658ae285670f14144876b27310aa62bb8e5c82330a3426c829901c6065c898811927064ea400c8462832f136410b8181853244bc60a411980ae0464024824500ae060410b84490cc6124442c4119852a1c844818377053213640c08217023209145c48c148233240c1bb80570302012410b8245010a0aa422492210bea199202bc0570232085c0cb8087011a04cc25187210dc9065e09981970946353a02bc56901de024c02b8c870a8e0a641e5811909a60acc45f873d115e2202159c5690126321c2a785490a8e0a64046808709a61e5445f845d1829015e08c84a90956015c174834d06c2239416385690946134c26d83b50532024c1e5808d042e03bc146880707be0acc2a088af05ea1e52159c2b314f11506049808d010e085c0b382990bb6109c01580f5168624142a08d70920b32ac6358de1228e339a2edc29901c6176c231937d26910f7e0bf8d03066d015e25481190ad2128c26983b507be015a462d0651ea2070c77843df8456024c046808701de0a544e183df011a08ac043809313860a641e58217100e0d9c45a8881115e30d45a18a7891030a64071846287bf1f8ca4083e280af15a404683b5012612a408c84db0956201c0bf82990796021c0b380e301de0a541468057255e2204457801913161e544e180b3005603d41b386f907be2acc46243df80a60d64125887f07be4852440c1190ad20ed40bf828d00ae0a544404057a30a015c495488189b6134c14c856901262202462cf511f4e3bc48a3906a8ad3085c08c93cd032d))) (q (q (ReplayFast.packedGroup 6 0x14c9018c150e3e018c1f0855117951c4e74f829915dd139603882990112014c61484e5052a4d5410691dd0f46203c6368071053202240298c2909ca0a549aa8983041a47743d1880f0f3e213c0a48bc30e264682520d1c11729274e1d6873e930702240298299052a4d540388c29041a13948ee87a3101e25be6368b9489cb13945c641d7841a50bc0eb4097808a103404b46e584221b924b6c509088a23ba4b1ce2707ea38724a0cb970e9a2d7a43fc87f0e9e1d245dd487f96d61d1c5b745e3859e41ea2efc6ff05f914f67d383ef1f3d096e791853d1c56177c12d8f6a8a7b3db429e8f5b0ae621fc7b58f23008225b42f1425b84b63d522efc53d1eb60fe45d4453d8a7a102c7aa853d1282441a2b2d10f0ac914f675c8f6d1ed6258c7158f230bbe097c7aa853d1e69177e7b586271e46177c4b6c5e11e7d258e7b68f6b1d723c8c4abc26308421efc3af83fb11f125262b98a9a928b484c86d49419e7e3db42f08949128238ac30f89451e4525267aa894904b63daa4a4c9411c56098c79149419eaa0a5c46b425b92923db443f8e2b1e463ae479f8575128203a489d930504b61e024a4cf3f1eda09dc43f8e2b200a3ae2347c0530d1d250643f91531c55096e8568333014621fc715802f0bc209742428f35058e167412d809b242e25041518f61072211ea49ac2c70661244e030809891f315bc31390b50bbd21fe02f94791ea9054e02f815290c7098449a42438aa61c8434e928d04860b0a3cbc0e90f2d1fa684a8f0d03863daa3eec9571f8d1f260078c97199a4b846bc446793fa119c593477d83e607ac0ea42b3a73a2cba033c3c50ed6019c15947158e5e365469b46b9844e4bca291c0530539138e063823b06ee0dcc4c784ab0fba02aa270d2e51bd5113601d84e0864b014c19242af8d7a23e2156c2ad1c663e9c7ce87151ee50ab632293d71cde150c7f542a1818e333460d8d910a85085e029833082cb39f41658e6682272a747eb408980a605940444111845a044a06dc03925c5022620680888143097c89440898112017c1f380a11de23bcc7688ee70c4e036a083c5e121ca436a077c6271f4d0286044805f07ce038c08880ef020e0282088c0e30146406c808901d0ada189c4b74107a0a6189c82840ef8c3248e2050c67301423bc47688ee701b725b476040a1a47226348288f9d27b24042047c6271225022607880ef0112023c02f80e307ce4ac414692af23c6485c2d280db058e0a8405081070efa085c4a484e31dd23b7c779844d1dd5041e06d8361052a135c14c8759051a478c06d8361255e151c2a8892b02821694047822901120a841a680ef052a01c454186b9055d036e078828d23c616942a98551242e4abc26b8089280e4ac411480ef011e260c628896301b630e4383870b1161036e06d80f1051a4abc8f185a5011e022407792b10aa6260c1148c51280e485c230829509ae017c14c83e70eb203dc0838863087a129c0888b2f0f922cb42db8ab0822319cc335887f15c2092c0e285e10bc5041e06d805301e20a3495791e30b4a023c04480ef2562154c4c185470aa224ac0a0822918a2434ca03921708c20a5426b823b00e210342248111189a1fa206dc05301e20a3495791e30b4a023c04480ef2562154c4c18b630142501c02f83e706ca1c34083840d01c611243398523038a0e8415688210d561e2c06d498384522d0c3be898307191df61148b43060a1df401545e984b2154c2f449499f523b047cf8fa10c4e25224e1c2051a31261e203927092830014025827304ee445a3b8c3fb0ee117be03f820d0e9e16e43044249849217bc188492780c2103404c44a184c62b3a095c5d9231202aa04dcf9b01363fa40959047094239b41fd804f1dca03a44a044a18256411c250892707ea410402283ef208626c40ca903889433e6c4c384a09363018c20180968943026c7f4812b208e16347cd825f0ade1284824498780723b92493c12b208e249c821809b1fd23e6c12f8ee522524122493c987124e41024c3cf9b0256411c04d8fe904be4eda493c0530256411c49383fb0e3e39b2493c0530e3e3e6c071809b1fd204ac8238e6d009e250242fc59b08021752095c09b1fd2249c7368f9b04ba04ac82083f727ad04ae2558f4b01363fa47cd89271cda097409590411dca03a482485752616070c42f412b81363fa47cd825d07ee3a54095816720720b1c1c286d31361249e02f9479207111463698be687e70fdc57c409ba0920fcc736809b1dc90fce1f98451208e0a3c14690491f3646344c383e7081e41049428927102d261e2ec91770139026e228904707e6403c13b8f9b22720b1c04d4927a15a261c7724451a0920fcc80782771dca37bc856888303810fce228904707e6189c82443f3a072249c22890472092270c77243938ade098c21083f30725270e7cd900f0bc224642ef82631cd9249e7cd8451208e08a40b3921720861dd473691e3255e151c2a88195124d1dd62b7826307e601443ba445188a23b924d8c331207111462738e6d01361144824499986320aaa228c2c71f36465c3e2878909ce39b489d900e8137114404d903888a3412413b9005201d026e04d8f9b209215d44cc8385053a403c30f845121b52666051900e8137014c369868e81330264029809a931f017c98f498784ee37bc80745378da6) (ReplayFast.packedGroup 6 0x7d40078493095612a408e8011115e333462c8c971ad635e46b282a1059e2f82008c1fd054a00441b980c711ae30fa063cdf7023a37c421087bf0ebe031c12f858d2221004615282a10022047417382f904f630cc0198deb09c208d43e087d3054204740fa90eb1bb50be608e800f018e088c1b9800b0676059c6588a79112621a46d68dcb0f7a0e442c984e125be1ed431b8d5485cf0dcc46b82a505ce2fe417c8c01059e30dc01c862706590b9e1fd82a50066031c027825f05420de41b982e7046e43ec3df80e30ebe487c2ca42e7818e013c2c68373058e1702152c2a5189633e408e8ced018e302467981ed805e07b2008c011023a25da150c11d0ade343213dc11d018e097c12e8c3283db189c3cb4011801e0edc0078045002207b40c087b883fb12a4007411d85ce04740fac4a3001d047617c827b0e42003c2bf8011018e0dd439e81fd03ea0ddc19583bd0f72268c00a80170c3e1184859859b0aca10e42ee8559058a047412e82a11ab231d46a08cb505921b82150c399018d04761958011001e15fc1de801503fa1cf44d190b30e4207d4230859b0aca10e42ee82f90542004c96084d30f72187c13d909b186e0474498432ba60e0dd4222861f03da0be40fa81d5054209ec84d87210022003c399873d03fa0dcc1958a430d521184212859b048e13941b382c70cda08c448287c525be1e6469589cf1ba2378463a863d19690cae39983770d9e43cc13d873d06ee1b3c150800f03fa0cac29b84608657004400780c70d521c1412e8c37185a1bfc61f42f98956003a13dccf304f60a860a9800e84f7003c6258c09198644ec3c5888d0946003c673930f095233e208ecc01059e306c44f8c3e8023003c39e872b0022100420192fa80231cf4007872b0022102c97d401183fa1cf4230800f081e25dc0078089044d003e13d8011023a30cc1b9800f19620cec6b8400f801e047413d8ced25c237c498a93371aa904761b9811d11ae0a84008800f018e302412f83d7186d0a8608e801106e6311419d8bf8823b333413d88af191a003a008c00f006a09ec063837706e636440088bdf137e312c6228c7118f631541fc82cb05f2500c62c81670d4e2452008c11d01c6003c13d8d9108ee0044150411d801e09ec6c8847700e20e04008c0c704c20fe42c6804f006a0e3c111837706e611346798cc32722028c25f84b30dae217441086a702ce004408e832b05c2320223bc0c719da097464642a180e2003c1fc82a0889b218c0634381818e08ec1bc83730d710da62b688d28677062400542a586e6235a13dc00f054a15ec020827b06760da41c08a43046a1f1440f8d751c4231621ebc57b008208d43e2881f1c410e061bc837300be0a721b4c37705c2273402993068677138c13d42a5854a263c13d42ed8bc21942152c27b001e312c54b803b19860a949718577104d0a9601d80c706ea30246618cf9009e028c97182df0f0233241eb8ce084f7003c1bb81c504f61b3c17393070c3e35d44cb8d2a84f7003c0e2827b00be4c1c30f82a51986265c67942a5801e07141bb82a505da178449882c70f921b4c29c42ed99164b846a242a59bee4b8465a427b801e0714622827b054a0bb430f92f685db031c176825d1986252467942ed9826252461b42a584f6290c622800f06ee0dcc3698329058e32fc54b427b889a0a9405785ab018e0dd41b4837706f20dcc369832906be0d8413d8acb154e2bdc55d8ac114fe083c06183810e36066c40882ed03c909ee063837506d20ddc1bc837308ee2ad45668a7315462af434686df0e8a1ad428888a304f60cea23bc20f27662ae2226c0c7047602ac97b42a58b560ddc1b9844d00a627bc4f686d313ee04d499482a4889b0ddc1b98c6685cf017c88d42cd85ce11da117c59d0d21023e02f898d131608bc1fa803b00be038c494808f105e112c0a3422f80be262c0718fa7131a00ec80d822f25c5093690b8c228103018465980890101089e6a183ab11f904965e88444823f070c75040bd8f1214ca053c0a3089901ce8aa8124809b293403e807f13b900c61c78637006203e41138621049a18949f4811f02d6205c3a29133009a188c166819b0179013602680a70eb5004605b807300211dbe03c8a52807f00dc018803f1c0902f63b788ad01790aa61049322812b022404a411f8552047a515ca2b13c51e5e1fd879692c74fbc1fd896294fb10345224a7980c6100c04c41ef872207ba52ed21723c2104a527c11d0cf1291e301827e93630c6436d49a58eba1ddc65292e293070114489496f814615cc2e8496185ba246a35cc0ab05390f5e1ca86b8804300841eb43438e660d0a4afc04513611e460328790838b0e7c0e2484f8e6626923d7c05f01391c7e02f90ba8a530b1c29446518ae61eba1ebc01307ad0d0e3288342821b166c086471d9d824f5c773469788461f9a272c01b28d510ce21c8ae508650f865fa895f12c10f2e1e5905907e239e21e5c3ef07f639c2127c053064d08be3c588210c8d05ce1278b98828f0a640448c1509ca014c522828d2406051c1bb816324fe18e463991e3008a154427b414781120a6414a935500a630a41068a4509ca017c03883e102e64f8c117814723ea022414c838304f21d0c34b83ca82e7022414c829526aa014c614820d00e225bc40787a30e3a05ca1f0c0890532)) (q (ReplayFast.packedGroup 6 0x3ea2050c81f0c8d01d67588f1504423d440cf8e1b1ea601d47a68045054a3d3c05089271e5108860cf8e1b00ea054c7a6419f9ea63c542ba82211ea203a4017807100ea3d3479c8c1d014644ec8029305066612143c5827704ba223479490db23c2457c30f801f00d2168c1558961033d08867a989571e2901d67a982a3073e189c7a882211c3601d478a422184420a8c3138f510c3e0f9c1f487af0bb213547a742219e2a47ec79c8f15250a206c3e982c70546189c7a8861f073e088448f86f90d8e46a2151ceb11ea60e7c78a82a31ea60da47a8803b074a19442f08f38874b0f9c1f487951e9d0da67a9836910361f4c0e08f3886730a0ca1640759ea601d47a682a3997e088479c40759e9a00d403880750c3e02ac317862d0e423d4c2ce838107ee177432840758afa3d342bd8035071e3ac479c8f5301460f5c12e8f2901fe0f9c1d291fb0be2205c03a90ad08f64b4c07a8333054625847a0422184b63c547a680410d1a0a7c323882110361e2c3e9891f0dfe2694758419f84b615e414f8e1b08b2028c12d85791c3617447a680e90072088464a825d04c63ca47a887331e9e0e440288f530bc243a48a992150cf21e043c5865d0df61bf40cf888d0f6a0ce486d85ff0b1e1ffc3e44733928e07f2387c7bf18711c2e33084ab01551b5601d8035008237fa367c79d1c650016074857521be43f43e2800525fd1ae614c85cb0afe24b2341c40b015519f625280b482db01e4102880f10221e8c3c681e5108e05b2337c4e907f119063a686408c9350fc83640778dfe01da2f9cfdd04be40d22e0c0510cf115b614782528a171b543d3869913b112ee1c282d51379126e01993e688e314744d143e5807a0f92226c44d13cd119e7658eb71e1e426c1f28f04889b11c451443e58c7e1f143cc87bd10860b3c24d90c90a16433216fc46716410ab6252841109521b1c2be865726320ab434182990b560a5c1af8449176a2da416f945d041227921eecfa5197e413a16fcbb5277e2da2156c4110a1a1d4c36742498fbe1ff492b8a46824f435448f40af8c920b743878707045620bc0578053024e19f412486a30f7e11e441384950d1e0f72124c97909bd049e38580af05321c1c093857d050e1cca093c0af01120f9c38580e3105e192416e870704560d4c161801f12d20ffc226867d099e0f9425d84790cde1704087d413055902be32482dd06a60b0c00f802506ba4c443858707021e049c05783ce824f0b74867810f8c920b741a982c306ba0d94087856d043a043c32482dd06a60b0c00f835d105e4c4427084a90e161c1c09380f7060e445c14187be824f4794055873511ed043e32482dd06a60b0c00b82df105e4c440f5810f218a13641bc410f8e1607ac32482dd06a60b0c087882f26221c1c1248735024e0c42124c35d0e1e12a432482dd06a60b0c00b885d004a2324417931104561efc183867d049217cc22b9271175e1ae242ec4a90e1e1122417c2dd06a64b5a413c70f0e0e25e2207c699081d19be3858707045603dc18385370cdd0a1607b911681c312a405540af8b820a1414e860f01c100c605780308feb02bc95641e5815e07923f6c0af10e11f26057886e8f7702bc3dd47bf8e161c1c0544127824e161a3d9d0691f4a0b2c819469ba0ce189c832408d811a0cba214c4290d351e5e17d89d8870315f41c0821e8f2b166c2864779850e175a3b3c1c310d20b3c3bc476180760e9226ac4d510591d6e1ad829c8e7b15f4399c6c70ba5039e3fc828301cd1cae37f87668e5339bc9eb8e328e1b271c87946e19d463f2c3ba907e824700f409182388d9b101420582a1082202aa063c20f018d05c603f81708d931b242bf86cd0ea61b5e2eb86cf8e0e0a1a366c6c90bb11b067e081c31e351a36474868d04b61a46164809a8d1b0b2c3f646398aea18e2321c4211f05047e714811f1c1d18e62b88faa88ef0bec378417d83e205fc23b400f801e05f22f4c00f0bd118960078a94800f003c0034621801e18e22e0c00f11c1153e007854e8223003c088446f801e11ba046c00f011916f60078c348b67003c5ec4595801e2fea2c9c00f162d16360078bdc8217003c08543d1801e0f422c3c00f11610e36007838c8b0b003c3214577801e30c22b6c00f168515960078c3a8a6f003c44b4533801e25f2298c00f11b514be0078b1a8a5b003c38643d9801e0f62292c00f122d144600788d089c7003c3fa44e1801e1e5226ec00f0d81130e00788fa897f003c39444b3801e137223bc00f0b79113600785b2883f003c2c3440f801e1612201c00f0a611006007852e87f3003c29643cf801e14921e1c00f09850e66007841e8703003c1e74379801e0f0a1b7c00f06dd0a1e007828684df003c137422d801e08b2100c00f040105a6007816881cf003c07340bf801e02fa054c00f01510216007808486ef065448c413f827e46bc044943a86eb010c639808923010dce00787530dd20a1a082c00f0e4243cc082866e86772b544fa846b15dd0cb690b94090775021e00786cd010d06fe0df8c14865747045d942f9840e0824524805314050b9ea0b92b6854b011453c42a18c1e49c43d9427b8ec22b7a0fec57f10bd07d614191e0823b183c0868c2e818f16ec9ce40b9807215d417e400383860b3c3cd878b0f8e02e400180790c7d004660b8ace801f) (q (ReplayFast.packedGroup 6 0x38847ce8153200a38ca0b2c59d00d2096418491e1050605942be82c70d8e460c317826f0e0e14920b2c5f70b3a01a412c83050d1a24dc1ba816509564784253828d0396135c224804c83970a3c146868d094e17642029271089223f203dc1cb039e0212026ca4d009a01ec51a4287a27e0a1a18ac751134d0b6631b80f90739086e4ed89ea83db0a640fe414580de06fc013c06f004e128c24980030c1e11840f98145085a443c281872d0e46107486582990e42123414b8bb5142e2e0c5b48adf018f2e9c34580c6828b000c013860f08c230bc03782330aa215242f6814507f2175a0a2c4a900de009c0018c2f0c1e11841198549190e0ef4251849303e612ac0f581d50bda43cc47788a70aa21e447ff8ade80df009c39084a30956124c2548003081a102c1d984d709b201bc8828c2f0c2a489c0f981eb03f2036434981d5028a08cc4e885510e1a1d5c47781ed10b20cc20a2d2270e42271c3bd406f8006124c2518027081a102c26b84d90766051414c8bb50e420a3c14b89c7161a077c5b485030ef64c8c0f881f3101601bc3ef821a828b135c0138299176a12a425584a3081a102c26c870d051e0a5c56f8b0d03be2da4991880b0fbe051462b88ef1c9e086e11d8695173d05164da87f111de285c1af8144804f000c01387b9095212ac206840b04362b7a15aceef1dda3bd41f28ec0843723f49388a17053a0e141aa87f1028b2c9407486ce804f128c25584930006014c0a2840d08160ecc26783b109ae4f3412289b3004e0eec52d8a8f040a086c56f8019052a2da4483833104f2203c40588a50fbe0a3442c82d506c20ad411d83150e9e2ed42db82d8862b2f0c34a8b1285b34d9c5d342b98dfe2eaa15ad39b1c9e1a84491802b086223ba10dc9b3151e2b7c03a89b503861fc2013c4a30956051420682450816124c3978503004e086c4d98a8f00a6296c56f807502422c944da836112d9086e25184ab028a1034013840b09260e1456f82450e5e140c4d984d700a6038c19882c706c225b415c8bb50b6e2eca013c4a30926051420682450e5e140c3938735095626cc26b83b1081612a400185330bd615dc938912f0c2e009c10d848b0caa0b6410b82b5120d0b6600e872f0e4e1c4447781eda22e41a48338eef20ca39dc0f68fee828b0a540a2400b80a6002a0a2c4930946000c0df93a107761cd4393872f062a184c20a84ab09520514268866911ae1cbc4d988b505b10c5667f8665048a0054281857685b321fc547805311ca2da41c1880f10222edc52d8ba70f4620248ee91d500e22eb41228502828b1cd4029800309be4bc40a293cd240610e205ec0bd20c5067e237838c81fb02a419f8398817b3d4c0cf906e8007128c001400da42e393a001c78d0956124c07e84a9062a000c848908d001a0a9474d400d9f8a098c7e285791e0a00e47b281c3059e18fc2c487c5001202f2001c3ff000618843c683c507fe03f472985ff159d000e3c684ab062a124c07e84a909720a9400680031e16383c1318466800712a407e831507fe12ac25c82a50f1a00340018e291d520b3c07d863505b218f2001c0032132132c4d987328007000c2508f68800718d407d800310c100367658f211c823f4407d8635090621343c5800d1f19132e787825b03862a3a18ac49301fa0ffc2548f091f92425c845863509561e347b39093059e03ec18a84b9090621343e3853b1d420ddc833431581f60e547e48039078a18848008e4f1d42013c31f87bd08f640b207ec3ff095212ac251878d01fa06fc26587b921961d5432e8315078a137c0b3909b0f72158435d8a170dfe14fc36046bb8dca393c35d80e913e51aee71e8ea30d76389218ac7b90972134c2b083150d821b947e38e3d0e670fec0748a068d83285c37f8c471d990c563dc909b0ac20c5450b86ff0a7f14fc78686c11c2114fe12d85750c3e070c07482a31cc90c562ba87b9037e432c3ab87550e1a187c372853f058e0c5450b81b701d20a8c72f453fa32e24c44e787bd0a7e210c24180fb1e791b967058f070d830fec5c1465d87fe257c269862089970ffc3c6865d0992132c26882a515be06fc897821b00a60f34a0988e7065d19761ff81bf0f1a128c255849309520f1431088a10cba0f8c00983bd0ace2b7c47680e3151e426c72781c304b61bfc90a8a688cbb014c2a383bd15be23b46058b8300fe296a310cc870a8e22fa2b0c70d176d12861fd84a081fb1e3425184ab09260ffc254879501fa3b1c75a803d054a19741318e0881fb0ffc24984ab09461e3439080fd0d822a3c2b087330f0115866a7804500c61b942b0862112bd03f625484930956128c3c6879512ae03f41528e9681fb12a424984ab09461e343ca89570c4e03f41528e9c81fb03f444682a50f8e21a471147959f863c0c7b190890ece423a3c6c3ff0afe166c33285d700261344960465d8cba2b3a3c0cec71c763f0c0748627170a0a6450346b78d6e483c47c47339c760fec7e1465d87f6189c74b876d1d3917fe25487ab0946124c25585f307f6424c846909907ca3da22f9ce9b1c523aa41f28ea08be3237419845d19fde419c7d293eb1ced163e22d84d10219141e2cc826e89ab141c22d447d87e24212039c7890f32070c0394459867e26da1d2c58504b10da62218a8e854711f486d4221a74617ca0cfd06707ca) (ReplayFast.packedGroup 6 0x1c84297947b07be1d4c2be838106e6166c219862d07ce51ec39083810b3615f426a81be80e70f9c91086c90c5a1c84297875307ce48842bf87790dd61474222872d0bae091c0a9947b0c3e1be41c2810b21360d841948331025a0564121816701ea00942b4844b046a255429a888b08e60fc46ff8e3d00e6384a239cfb91e3201cc76242358df208d4239847d09660fc47af44b391261bcc84581c31e0911ce08f8e9b1c521f5c7544235a1361be42ba85351106222c44687c7047208d4239866709660b3c0398ea28967387c70a86171c2d11ce37c8535111620fc03e8472825b2324096410b82160b845d0401b803646ea1efc5530ab2152c259931880a31e8c42888a50c3a4774028874906d64d9c26283df0d1615ac97e858b0cb221e43af88230f6a14ac43b86050fd90b5e17187bf06cd042e16b810a80df0eac037463d8da20e1a1c5c38b0439153e031854e8c4b137c00191b0831f094c032818e8c431d5c86541238af6465c09187c500121e2490644cb869a4e3a1e4c71f08220f22200c7550d010bc6178840081a7084c0f980d101a6132a30ec20d10a64c8a30bc39115e916f69f18a5917c907fe0ff818b03410bc615e82f10b79185690b82a08bff1c8435f854c8bef277c2358a6a8bd714fc95744178086025431281a08103014c014400f801e0654837400fa0de003c522402986762094354400fa0de25c484c8fd1001e402412f83d907ce3c3c01c84170f8a207c57c840d20f9003e040825b1fa225c484c87211232059c007809b099a03e4040802904b50f662ba9414806b419473b9057006a413a1d6c07b0341020e8be867f095212b414c83d900a61cd426f84c9075900d601a8082875b4f8c237807507762c844d983ac8adf3b048fd8ee6805315bc01445558dbe1552073c2fb0de2039a2f4c0490745179e5ad8a5e8a434abc0d7853e850b161414244098c3e0eac33b852115d610241ae84090c3e19dc1aa89c514f60eac2908af3068a2ac48f386dd082a475442a88b322b6135c57844098812271430f83ab0cee2b2453d852115d6168c9108af28b4739fc42b91d48a43144c93541e18d8e143461c85990b2e1efa0e7c365129a2dd429081cf026613645af835f163e078459b831f16f2242c56493ad04b616ec1a885e70592168a2f3cb4f221a179c40045a3863e2de45af8ac90b76014c502807d04d61f4445486b283c30d7c58f8b7b0bd207842d14521894a14841b28b7a8a43084409981d5034e2d3c3b28b7509b62de40e782e3163e014c50281b70df230e456484d316e61a2c26c84a9032a14349058b5f114601f42dd87fd1c1a3a048f787771d49073e29084a5039d17a61a88b4e839f1484099821103aa496c0d3917509b613640e7896115922de45af85bb15c20d7c58f4521826608441af8b1f0a42136c26c8ac916f22d7c2dd85e906ca242a2f4d06d26322fcc346452186be134c5b985090a42145c5bd8b750dba136c5bd8b1f16f2456c34588b9114a482a2f3c8a50d5a134c5b945a389b62de217bc3672832237c1998c1c854f197c578414b854e052c17b4589894a0ba22bbd25d23c9158637090948abf1564352853682771bfc09d41e985c20b8c25b417d83d205f2233c57521b507be11181ee800f1cb400342c18a6e0b021eac54707a907160e28466839f10440e741858b9e061218ac6750629155e05785e68937010424d42f9840a0be2010c01f00410bc614c82f08487151c1214107844a041a0c4c18913090dee1cf861c84f30dec13c40078e4a001a28ac7510a2914fe0ac855687ab154c1ea453b85620c2a0d7c1af060e03f2299c42316e1149e14c8730887f1c846a18423035a0ed421f41ad884606b42938bfd076e1102077c0ef1f511496859872f23b5132e09881d4896b22fc1e280aa871b07a40fc838c89430e14778421b843627ec556416982d2025215bc2b70ddd08fe11f893a892f06fc1dd87b889171cb4479830f05b6042a0c2c05f0e6105e6255802e812f05e40c28084805f1b547448e35005e3b0a048c4db038a119c84d840d0952024424586691076022c152846f08c2037404b448b89b61c7c84d4091838a119c048909a88df0eec0a34467980a3b0c01b8f168863380c0558e6f0c3e251c73883e91cae00ec1768e7a885b4784a04863087634a74059808486871a6425a43098f7230bc4d142f18c22183c7ca418fa42e509c230400f85f6003a048c19514f9022e0a38d42801f022c0c782530502003c04885e884fb109413e41f5868609ba0e7c2ad05e102662cd81ce812b025404c4091811602440d54165872e2a1a0adc6870db219643a287bb229d04062ba905280d317dc080859d00d209640ad83b1060a4784146828f02ca135c1748bbc82b70ec403491e1051e0c242d1815b0e3e01220adc2290bee01a40b281f523c20a3c146859d04b2056c18283b102020ba40e78bc7182104062be80690d8e04021d8c59d00d24784147873d0b3a01a48f0828f04b20c14175827706120dd40b285f7039e12ac22e83b1092e0e741f392cf237a4ed442589112272404480587eb202d0ece0e591fb2022414c89c8ee687631b547448f9c873b0e747ce8fa31f2225641d3439d847247ec3de902f0abe4132184c59d126d073e202922282cb17dc03491e102ca072e7608f8304ee3ea46f787db103e))))) (q (q (q (ReplayFast.packedGroup 6 0xd5c1a4831d05e110ce14c861f08660e149d842058b7a10d4102844f05321c845cc8471047d113e0df922102e510d62de8a8b26c606fa102c5bd09a2136c21a861f1a860a549d582050c3e350c0db93551cfe203c4088b8b171a1e8c0a4816f09020a34584834d13862d5221ac4d109b610cc5ca8299052e4ec2219d3df1cfe203c5298b95171a1e8c14c91dd141a01e4354443193c6280450885a3141510762bc83d8881f49c40c743ed96be28345cb8b21022a2e321efc19b03c905a602281688657014c1b781a083b32b7c0ec88a1151e014c14a88e5279a296c14c807f16d226545d9832b168a17bc3a7880f04764d2c4528b25136205c41e8d27f05aa24ba0ecc299213905c65d98ba715be2ed43a78cce80172e0c14c800b220e002c14c83c901c606fc22593a1005e1a7c1e68adf0c9e23ac3618e728017002c2de89ab16d206fc06a90b30c26167c0ec805314b625cc26f80710672265493f8b44801706fc22f829900a623945b4832b101e1e8c0df85bd14b6038c00588a1242e2a3c56f93d511da394c3d281710b7d0ef60808fa88767154c2ce8e38874b0d74035439b8ec2223c70141cb9cf639bc0e58e02814b0b1c7528e0d1d26029471f4057a8f6091c02b43819d96098c7854379886a3da21b9ca5b02422a3a1aec5b50b722bc2194c45d00e619ca192c15d09bd0c363e58e9085ef0b8485542f58afe4622172c57f0bad093e12793cd06250ab61c282d505f61fe4193915f284e20ec1924243814648c46f742358eaa17fc8654209894e01d20dac8bd06f221940da41ef893608e20f0d345197e390a00ac01d002a02520c9c2f711d505ae49e93292645057e03c8af082b7304439c8a61024201d20a7c20f041227a2039c4a500e612a422440c98bda18bc13783070abd01ce06486c703c20b8c03985d8825704bc3304073819214342ce807281930324363857d02560a640a7412b81920d74095414f8e7a4dd42cc87be82571b1c32b85ab176a2da4a2e8a1681930324208814f0532373c13d812a829f032420286c70afa16ac8c182ef05ca13642568a5b0aae0c340a78bb515be23f45a2847f24e242e411e8b0c829f1b1c06484110cae16ac5da812b00ea05ac9df829516d104ae60c814f02560f9c73d86c7081610147378e710ae6064c40b881b10461f4c0af8e4708a6113c72b85e1098207bc0ad8bb482bf053c2ce815f0e79072e3bb8e5683271d84701412b8afa1b1c254812a829f12a40a78193075639ba0c9c39f1439057e0a28430829f15f4363812a823312bc701815f087a0464701857f029e201a0afc57f077a053c08cc4991ce9040673d85431fe503d62bd810081c316742eb801b80360d741b086e3003603848af91e106ba0d841a9836500a60c7c14e87530c5a03d2070c36100360d742a5854901c208a42e390d881c3006c1479106803701a41ae83610036172c070811923c2019429183ac82330d4c2a5836101c22ffc00d85cb07ce1be408c857f039647ec817905507920bd208cc119094e038208cc57f06a6152c1b080e117fe2494419803b00360f9c03485670df245f43d9830f074e14a440e88c310e617840e5901f0e56402a070c57f0ace167437c807501c2057c12c81c50506046434683070a5a072c167906f1dea407c83481c305f9046608c80e082bf0384128836106a6007c15e868d023309dc00d83e70afe0eca070c0750036152c1b083530afe159c27391e122be007c17582c301c21a348be803f07ce12441ce401b86c20d4c2a5859d00360a643c88947051e18b423091e122be007c16180e108e245f200dc3610bb2006c3a8835d06a615fc2ce8365023222d4a3586e9051a057ca3b83a5003e08740c383d082bf1764034848b17620aaa08cc3610bb2006c3a8870902be0a3408c415fa14616841cd411986c2176443d801a81c301a4187401b8a961d448f0915f184a007c11a40178d32457a003c36107ce001c2ce80170c5a0a5c3a9828f23c6485c00d91890afe51ec8af91e102be007c00e861506a60d942d5839901c22cbc07a830f0d0a45f428e843706d22c7417c939c81eb0c0c19880a903261ba42c240e1823221141f6401b800e0a3c8af8721081d005e390801b2376182c00b40bfa3c2185400e8154800f1c84316866f05320f9c00380e10afe02ac45e86b90c5a02fc39083df0ea603d44d384d3091d03d600380e10afe02ac4c783e70c5a02fc25b83610c5a14b400380e10afe1ae41f3862d0e420f7c2a380ab05320f9c45e80f5046b0d4c16140f5a30a30aa070c3e7000e18b405f87530ef2175c2cd80e10e12112422284ab02a61ba4396947b05321c841ef8361092603d421d82df004a03f49c040f58bae166c3908b87083a1c2c26f40e187ce175c2cd87530ef21ba4a3d862d05321c841ef8433061102fe3a9857d002e1b5a039c2ad01c1005e39084e9017d001e07a807307ce18b4390852f28f61d4c00384a30cca15fc3888017070a213c1b08ba08217250c11983ce800f042c07a807306c20f9c31682990e4214bc2968599094e1c241c291df28f614e42f886a305fe064c00393811649001e003894328a9042e07a807307ce18b4390852f28f60f7c3a987110dd20e14085812d85c22112085c62d05320f9c085859b096e131c484945482170f9c0df889d061103d603983e70c5a) (ReplayFast.packedGroup 6 0x441e6829901c609240fe830f805e00140c9871c849300440eed41315a906b600883cd03590546102824905322e5402984d102a20c3c5198ac503ba0d84950430f89a200441e68299282623ac60681fd2582166c1b683152442007421c9454840b0924008828d0532081433a8751061e0cac1a488eb06da125c1dd8361244212ac031436d853250e400243498532038c56f938708c50cae008829901c619a4a098462861f457c2854205849200441468245279a0c3c129915f04aa063c00f8553040a0cac33d84ab0ff50c3e00880e3061e2b544758367000a506446f83330bc21e0c196c4ab21350c3e00881ad9272038c1638147000a004414c80e3094612ac0a285d100ea0ed443681c3035a1d02002c01101c60ca4187800511be179451e424980220a3412293cd05321a6436d824917aa006e07f807300350926155829f0db6092443e832b80a608ec1a487df09022c2403a869506560cb45c5434980a64e5c14c880b14822d7a124c053272e2d7c11d8299172a1d3c1c1880b17320a645ca8b550ffa1b7c948824915010226008808907ea4cb2044c01101c9001600887290e3a0014044430f8022038c34f83bc858b00449e6831085870db41ef429ba82601cc25e8e7c845f0b5423b409d80220272020c0410dfe029a00bc017045d0a161c791430ec109360398974840702d426f420182b200b44e541eb8ea608040f589750c62271c306808b037d07ae10781eb0706203c452820109a616ac14c926d26ce2e32100c1eb041e0e0c40788a509a61d4c86585ab04022e5c3458b8c84031ad45cb41eb8ea61c840f5860f0cde432a0f5c721037e07ac2e485c309d212fc0df8735011507ae101835316a9067609a837d041e283a0bbc011053505a614d82130301014610693231302203c409807900a1055621185050d2d051e7018ec11da24fac779410187562f2a07ac3811c1d03ae008806f0825023e2b380110532038c2bf85d907ce1c743948089000a0402044cf7301d63e72031c0750532274a02fc01d179500660ec8011828e05540448053236a0674008805f003219a43d387e708de0d2420a8063011e1d4404a8adf084649d4078cac915e62bac2d18a7a803302240ce815500a60a340a3824d286650ec00a80f10022017c14c84df24fe05dc2de816901ea07c4100801882ef0554044819d00220a646e0808f00322b7a0b4c089033a0a340a3824d00a6137c93f815500be0a642de846f01ea1cd44a8415580a602240ce80f10022017c152816903e211bc39a866925e10046044828d0952067414c817703b607ac008824d02a907ae0298a5b011246d402f80710532023c2de8b8516ba31b4106880f0f4647742688b80811f0f3404741db895228720aac29915de067425481550c4e414c9db8fa882ef12a450e828d0112051c1268299152605560ce805f095241440478127991a3e9a07ac95315263fc2043c6bd0532110c0aa8086814f049c1d4402d805a147c01680a703b60a6407a8299117a21940bb86a906ca07ac9e0844505e2054c2ad84a91a6e20ec324865f24d907ae0bb821102660d7c390835106ca107c9e084470e6e44d421d855905861a342018ba483b70d7c28f829905be03d6224860f008a515a053c4d902ed00b60bb84d9037e183c14c9457053222f40bb817f037e183c432821102660d440a2835f0e4200b4053841f09c2129406f8b83164a1a342c68399145e18bc2de40a7836e06a40a2861f014e414c7ce8ee7202203d415140a7828a187c0ed901d1f523bcc07a80a683b715142ee8439202905de0bb835f05321c84203829706ca2ebc5f181db0c1e24fc23081f303d60d4420f8509138a2c945b48bb516b22edc32f855483b705dc4e2817705322b7c14b8b6917c6077c208828f06ca25d420683e706be01c41a88417038a0a1441d8bb506fa296c407880b132a28c410587fd168a05040ed8bb7061e20c414f928f16ad0a1630f8339271a263449490150ca1064630c91ac820b16ec304408b8a3a041200cc0190322022c174868d177906460309407079a11ba045c01900c202740c884490886022c299842509a64d8c91083c524e2445c2a9829d08b20d1c1c48284803317641d2847308fa027404588bd003205fc269847f0ed60a741a383550aee0b1223fc08b013a22f42a985590a9622fc4659271053a0d1c1aa82bc88fb023c1d2c33b052a014c5788aef0e9601c426f927f26c64e5c1d28ab9268e28da239c2e908e61a34559905088e70ba43468ab30d1a32fc7d344718c0e517c61e880b0b221fd222dc31712d5110620580b4847f1c8411f44338b02155a200c28f09cd0c9628d840126664f047438433085611046ca87150e5a1c8c4e2845b0e4218c45e0848d048e0c94978445b8a36271421f851b0b9a113e25584488883146c21ac493089110ce28d850109261102200c51b084614042928441093e1df2095c3ed17310376390860f1bbe118406e812a87c70f141504357826623521a4c407015213242a743358bee294a18ec01f09a20f8a178c6e7173108565f4845a8407080c102883b09a24e62101c1bf076a1c8414c84011076271c26d84d1094612a4249870d066a1c1414f8433151636546c282f1040608549d88749184e0e0a178c29f05320bc49d881df0e920e0c40587fd06a244345aa42f18eaa)) (q (ReplayFast.packedGroup 6 0x110c000801b070a002c20a80f100220ca416380e31ca623b453485e5014612149fe402580020e14005811680370044000800b048a4f340298385139a0d9c10b89af056e0a3401280cb0b06485c47a801b08f2137200dc00b00020e141b3833300360a3406592170126135c01a4025801600041c2801b051a0d9c19984ab004a0ab4047809301aa0ffc01a40d58002002c1c283670666006c14684ab004a0ab404980110002014c1c293970016091456f8a7b15622b2451b8af306fa20443d680870ec62baa049c0110126394a047c0110002014c4e6838500160d9c10b84ab004a0a34156801b048a0adc19993cd135e023c61084d700c6257404983b515bd023e19984d70022018c01a809312b900960008011070a085c02989cd0d32002c12293cd06264e3c1e6872f0776135c008829900c62fac39f401b802205e484d400b80220004029808f06c2273400580d50cea006c19681008037004404793cd0cea51ac37488b50d3226bc3a88353053213ac0f6801b0776125c18984450732009439d4101811e135c1b080d5000200440478053139a1a64255800b116a4f3414c806302020c4c5f583cd07761cfa080c06306c2035400080110956002c1a9828d055a23240808e530f5629ec2f98ab107f6192c7b481c321250406047800100a60d84268828d055a035400584ab052a1be414c8541019e2bbc53d8ab10c52189c3f48ac9146e2ba427a87dc81ab002c008808f0892135c0ec80628017023c00086d30946002a067c01101c629a490a88ec8017023c000805306c2273434c852d052a0a3414c80cb0bea110c26b800a804f00041dd889103d2009c1db890c811f023c00040cb802216f420980638532018c5ca40938022038c04940ad842e0002047c3610d1d018e0008299052a023c9aa8053185208348e0880b0fbe203c3f98b8b0c022b5414680cf1612264c13f8b3f0476032c5c680ad0632018a056c053053230a40a4823b002206fc9e68ad500020a549aa899f16421a3c34c831302ee0a7c3a08481015a075a065c00107a21344347408f802222840008053052a4e5c5af91c110161ff440887ad1516294c04782c702421a3c193869901960c5433a8b9106a6329c5aa84d10a12443445a829f07760f1412740cb8022014c14a808f11422a2c529939716be470440887ad048a2e643b18b91010e2e0a047c011051a2c2430188a10002014c14a939716be470440887ad10161d3c5458a53134209140718b2106c20b841a68b99166a426c5aa826d0e361fd431d81430586032c06a8509011e21b206acb55151626848c78a4f110d02b612e82d0811f05545c140878a260552041c3b70091018e00080530976137a025c0ad1dd500d63898ad4800b0a643f0842302e500060088299052a00041f380050bb20f2c1e6941300220a5400083e7053200142ec80350956091425186c515de2bc42da88c514f5001601a84a90022001401a8299009607f41e6866900c6053434b87e7087a1454a098aef281a1a6a031c011052a000401a8299009607f41e694130e25012e01a8011000a0a5400083e700a60a6407183cb0afe13f420c8073287230842318c2900fe39f408c842f088a05cc1b283610ea215a409c8062806b001422485090886004414a80010d3e006401a864f07ee0fc41e6904a806b0a54000801112e601cc7378e331cfa4b841044019882a014c14c8aef1d3e18a40a68423159228dc53d8aeb2606168c558836115e5001614a80190003054401a83ab00220a3412293cd006a00041b78a5d000a23ac38e4001806a0004008828d0532012c1e68a5d082600740438aa080030a3401a814d075600040c7804b8022040404180e3061d000601a81010022479c21283ab0892053406a828d00a6038c26b808f04520f3452e83d50cc6012c0d084a502d201d422e86cf021e0dec45b882102421e2c0008ef5059e3b02087cf9d059e4152047c011279a0c2c162822b0d3a0044080808301c600bc0c9808f021d04060808151810600d408bc29916d2014c52d820d10fe0e0c40788a509ae133c0b84101858e00d400881ad0202104c1e68150820300d40d6828d022e0b1c14c815123c2007404382ef020106b61d58034822f020c01a829909ae1d6408b801101aa0b1c1d591e70892129c25282e904560f540b488ff0b06310422a822c82d30a6407185d30ace06b42b785e502d2414a0d6cf8323f640420b4c0a30bca12147ce41518022038c0028146822f00d404182c7029a004408b828d028a2b7c56e84d700a605140a6829917662b7c5479397058e01cc20283bb0bfa0d340a883dd094e0ba414f8bb716d21c6c5ac4151976a2da427f93f7112a1a2c15c411780224f3414c83d30e32045c279848717661a6c205878e829b00444504083806a474401a8361164a014c1b28a5b151e048403a81a10022051425384ad22fa0d4c0419255058a0a3452e408380220a3452e8005106500d6008893902d2004414c8b9500a6038c0a884df0bb212e40d68083029a043c1e680350a3a2e0a01ac01101c626d401a414d89461a6a041c011279a053428482990bb20044029808325e20f340ee414d8a1205320d6c011053205442ec805309be24e414693cd172a1d6412483cd035a1a6c5c1886d08920ed421492f0835b0a4c95e872d13b105461028151035a) (q (ReplayFast.packedGroup 6 0xfec49981071cc904560d381bf032e1e8418f8133052e235c1b2835f034a1124254829504fe095c1628787010e04542698b8c834f065c099877d06be06943078461063e485c4b290ca832f0a5c0cb41a58c5e0594108813306ca07543be93c1034a0a1c369947b05ca11240df8439083505960998211034e075209cc29504fe197c162400b8272002c0b240fd871203f2093c12720a1012e0258ede8403428c20741f5875e01220c3c4110d05057e18b8200803f0af415f801f26ad04be832906d00ea41841f28fa68213265c059c9b91f05011e30f9053202226347ce88851dcd008626c8021025a1b32010c06f004100ae30f8ea11c7a273c72f4021927e133c01085630405008626786210c1e24ec49f861f0042129422480468043008426780b324ea183c4e385ad0c42077c49d92a900560c2c0388443082a036606c8b7323ba292a06cc79f10aa2dec4718a868057183c31887430c42077c1c1880f0f4600ac03a85f90896187c1f3846d106e210441c88430f3620641d0904f20aa124482680fb0c6a120c185807123ba3e740878bf08167183c310893b127e187c023c04714b501463d1820b02be4772023c3e7176a26b45b489a9174e2edc02880308043183c0108095061500ae3078021041e00ac0218047061100ae0c381f50eae1d4c391860f004200ac06c841b0c1e00840fa87230ea61d5c0c3802b01b202cc271402b82661e4c015812f02124e3a0c3c20f0c1e00840c384ab0617183c010830981560a3c52e420f83ea1d5c49f82e115b107d6307806d0c61067603980b4830f010c04a417b8d0a09ba096c073088101b603984ab01ae02d44c784ab015608ec06b82970b9e01b42d581df00b7046c25384cf0892296c5b48adf176a016c3a680790c11035e14b812d131e12ac03680730c3e129c224804d005e39ec73e8e6f033a39da036c98f095606340bd8187015616741078b710542185436680df096a01b485180d70d46434c09781f4841f12ac107428388860ec427b420f894e136422481be807b0a0c06a400b841e002a002c03d0009067637f8828800300040ce42f1800210c216fc00107d904ae000812a80af1c8402b42d180020cd2162c00105e1053e000814e836b00040da415b8002056a10dc00104350b0e00084ec857300041c542b7800217da014c00100510abe000843e83ff00040ff42ad8e4217a214ec00108110a660008308852b0004936427d8e4209f20b2c00102c90a4e000844c851b1c84337427b800209ea13fc00105bd09b6000875a82fb00040be425780024ec2127c72109c9089e00082268493000451541ab8e4206aa122c721055d08b60008320845700043b8412f8e4204ba114c0011179087e00084ee80bb000402e41df8002077a05dc0010175087639083a2842f000457e41898e420622109c0011779016e000805a840b00043dc41fd8e422f1a0f6c721121907a6390869283bb000453041d980020cea0d8c0010d510136000804c835b000452b41a18e422e1a0c9c00111f9063e390852e830300045d74179800221920bbc72113c105ce390894a82e3000444c4169800214420aec7210d390556000878482a31c842a6414d8e4205720a1c7210cd904e6000839682631c8428741198e4206c208bc00115ad04060008d8481e700046a140eb800249ca071c00122f10356000829c81a7000410e40d1800227f2015c7210055033e390821e819700044fc40ad8002289a049c0011401023e00089f081130004503408780022832031c001144101560008a0880a7000451240358002284a018c001142d009e0008a1a804b00044fa401b800227fa00cc001141d004600089de801700044f3400980022862001ca050003002426b80030426000400893cd048a03cc1b7872101a2034c1c28131092202b444082d5118100260018011001222840bb890f064a1572004c003042600440c040058f62247a001c0010532000c22886d3220e10141f380730b56014c14a868f065e0bac163800500020b8416a83290012002c8fd8ecd1d7a3afc0188eaa80173b0c77f8eb31dc62a446294009858e0014008800105c20b54194802f01c600240058c530f7a1f14899878925c6403479d8623204d002e07190a71f0a3e4c7d680f907221702004c0e307e648e42f291fb102e00247c0894f1f1d0016008832901c6001400585e523f638ba005c01101c638d474185bf1cb100160088e0523f637fa001c0030002014c02a400380224f34000801b05aa0e140128999120e00040018011011e006c1c282c701c6018c3d28089000a23b424280a327a9001656f80190885000e001802700c6002c14c8001002218f49e6801b05aa00944cc8385048a014c25184d1028a243c00c8035010e0014614935500fe1d24a1291f6806b000400d854100220d3414693cd05aa00944cc82e12136002c14c8595019e393c37f94490b72179a00cc0630016004412280350032021ca064003804e018c000801b00220d341468053070a4e5c005824512ba485c0018e5314f600d45648af3157e021c1a28b38804f0004008801b279a0b540128999070a241a012c01b004a023c0378026811f0f340654027800200441708053048a4f3416a84f9070a0cbc181822925e2095c03685a70946009a012c00100a6006c25d84df01d60ffc1f380251782) (ReplayFast.packedGroup 6 0x1040588297015216f44a38975038d031e26980c6815300845c140418162183c0108173052e042c02081a3031e0c8c1b34041828a18bc058802102e6042c14b800b16d251ec03985ab0c1e01b40548685008102a605482c1079e23341194173852e1b4c52d8b69041a02c4010804d051e185403985ab0412183c197947b06620bac16382f705aa0df484d8173101e1a142cc815d0f9e061c172856704d608e43de81e1197e44cc70e8623155d05ce0fd895b11ce275ca3640b1837e05cc05882e30101061e578939d16d105ce0c384d902e6005421b85dd00e2061c1f380b1058e187c022803b0ca247ec7d44187841205ce13e8173030e0896104821082e7100405881bf0b96102c11240b1816206fa0b5c5a523c504d630f8ee91de20e4c76040b1826a09cc13e813504e60a3c56f807107ce002401d80b10c3e17742a8865123c624a2058c437066e02c411b413587ce0a1413985ab0b96173c2e2885b046a01c40a9803915be2ed4147838f00762a3c586862d00e618bc137829708ba1a145b482f9074e1d3409a816b102e18244078223048208f43e78b4504d605cc8fd85dd17ed08d614282730b9e102c54780ab0b96171442d85ab051e0a5c039826f046a2da417c8685060e01b434682b2850b09cc14281bf0b96171442d802d081602ac03489cb0b9e16ac52d829704de2da4342924717690a16139802d04fb06fc1478145139109ce1398297066209d626b81be84e713640df423789c2005211ac25509e2094a112c073051e02ac2ce915f0efe09bc183806d05d108261048527018e0a5c5b440c7976a2e0c56f80c700610826269809c840f0274085802c816b054c05a4203828e50320e7c00b04ae0a549d9801a83971d5418c89d8838f49dc4ad8202831307a420d414790da01f414940ff82160d5a072ca4b039e2a1a05bc9452275020603780b480970ed40674047939e0392020d39d176900ce02080731dea3b0405c80331de615d42bf81450956102c03a82cf008e08dc3de87c1215e1f4c76f84670982187c37f80ff1dde051c21e84690095011e76080731dea12ac03a82cf081602e401988eb0c56187c4e78ede808301cc77a8ec11de63b9c76f80410bf60824777403b80762642022c0b90052002401ccee7079201cc8298f9d0c3e00e40878044807300e44e79010808b263c03a4009817200a402280470012027482890530c4e2e5457385bc808f41444c68aef0c4e414a022c0091f3a011c0228913008601d40bc828f23c615442a98bcb0886112404e81670452108c269848f094a41344499054808b251c2de8b8280133e7432290510396414c31380810672071c7738039040e002441d8631176a1d0c3ab89470b622da4005904b264640441c8880f139e041c45286870cb61ac2004c1cb1f3a0204322905320a2189c7738039040e2a3c00480b7202207042f08189139e220c82782c7215a070c1398275008a01d2103cee7036e0a8c8084081a0a2414c1f38f9d131a02020e5d053038e26347738449202206267ce803920a2189c23389cf11060b1c85692d31bde0ccc13b818900ea129408741c7a0a2414c7ce83e701031adc7734029817200a4040404584ee0ccc0c44029838e072c0a980291f4e051421e8ef120ca1d9c25580748053072c206804502a6189c152809d1306062c03a8207172a05140168029087a2a2c4c581c32879081e313814507de14f421e8fed04be14f4774877320ad072e20684a9008a054c4c186490051071e48781448103020405c419b859e01d2040c40d02a6011404e89831252020205cce031cf638cc2ba8e57038e39dc01c819b00ea070c05c82a3085e189c73e80731cf1066e0cd84ab1cdd071e0cd8e6f095e066c73784b11c06066c7378e7b1c661b3c1388e73087a05120cdce7b073e066c73e80731cde38cc11a899b1919066e13e8e571cde380c1e380a30bc208942b98e2113821d740e58aa9102e206c103819b215a1f4c0e38def09821ea406186030e8e49843ef87f50c6e291c2c8846b050909f673792e11c6508d611d8e6f0ae6380c11a861f04fa16ac03980690b3a39f43c892e100ea395c1eb82690f9a1f7c05082770c0603548f0889b055a0f9c2f242ad8bb20d5426d83ac814337bc05087da84fb189c73c42359c0639bc4dd8e5684230514055420fa496272a105c6750ea214620ead35f015507360ac8576834f2d84065401b9892006a0d2c4a30cf9068e3078234832f15240cb400f801e3aa20cfc2af040906260c48374832f156413e411d89b2067a088c36507ce042c1af8195023a065c26d84a9033e1d6410980f3026608443be83e706be042c5f581110c360b0a0cfc10b220d065e08e83e702161124102411d87ce042c28f8204822b0764085c35f022a145c0b281bf032a136c08a81cd026608440db84d307822b7c32984a5028a1244085861f0bf2426c15682fb11da394c1518a68821751ec085811c82cb147c08a4117a20a09fc14a8257020227541624115851e04cc14b88d7042207540d1819927821df41b2835f034a059430f81b7032e0c7c08a829f033e0bec4b086332136045c53488ed1ca61504151411795e2069c2698116834f073c09a880b0ffa082c94781a71555082e561910d15d9069e32f880f101620343f988a50ffa21d4169920b0e021acc94783d90d12)))) (q (q (ReplayFast.packedGroup 6 0xec1cf8013006e2bc42528ad50922049c86e8c8d0b5e205c7d48fab1f0606ec7d1405580e201141cf804b8892003201bc20700e2001c30f8031131624a40ff8075006e0424022403182a6004c04e829700e2001c00680450076134c4169221025600660a9861f00720fa4809899720b5001e14b8031002616ac1e08815023a002c00389410096134c00c81eb16bd0066049801927c20152025c0130782001c4a08031102a04740ac807328f6003430f836701062e6402588f508861124225860f082a108c28482f101120bfc0ae8ad51642132c2b3819903e611845f6802f012e0e9c40c883908d9025e538866b1202197c08d8b7d1519022600983c10062205408e815906ce23d413740078062004c1e08815023a0564006800706ce23d402580830886112420a84230a12183c0038367001601cc2d58013078218bc13787790b661a14265819903e611845f68089165e4e7458f4089801616ac0448a8716f24eb44858b7b16ea026c41a82c90e0502261be881110124e745ed91d317a5020e00983c1102a0564018811d06ce23d4026c50705c9012e00983c1102a0564018811d06ce23d400585ab04ae0a5409c874d0706203c452817b0d5d00d600990aa8063004c018810b18ad00c600983c100620a5c40a403194aa004c1e0800d02b20a5c4ba89c7062602240188083088a012c38685a906ce013445d82bb0c1e109401a81fc8107020c006408980260f040ac8975062610cc018c031001a112452a802f0c3e06342528b2115aa394c534801d004e0bb416793fc806329540188047805e003430f84490f4a12940c693d5142a258c97082cf008d00c6018800d0096020e21e805d921e0032025c013078205644ba83130866271c14b8a55001a11148798367067a22ec15d804d08ae025c041800d088a109430781ed07b6012a026c1b102720072018c29700260f040ac8a55001a00c421e8975062616a421989c70026003487985db06ce22ec15d81390c1e07f40cb80358772033a018ca550026003430f83e112ba30bc2228575052a06c425884af0b7623b453480b7109209fa009c2970025006e10380fe8027004c41d8031003606c200eca5f1676179a00dc01d058e004c0bb860d0c161d5447880310e5e18440e581431472394c2a088ed0c3e0b840488a69139e02dc3768e2d047a006a00ec0310c221cbc0098755006a013400e833306a24e3c044809d02f2017427040898362187c04488ed1ca629a42f0915722a642b4441846721f238fa044c1b10c221cbc2d3879707961fc405c808181d2021a00ec03104ae09fc02682c503621d241bf880d10ea00d43978013001a187c1b381b7040e0204224801d1b2a127c464849d01220d6426687170496150413182a3039100760268013006206c412b82c506ce081c00680350e920dfc4068875010203fc2228449036e202c3fe87350eaa04044e8801d18b623b4a098e5314d20c9c25580911a9e24749c483128103081c0db803104ae1d240d886110e5e004c3aa800d0c3e14240e981d10a3602442c3810111da394c53486dd118e0a8a026c60d0e5e1cd4020c08b001900d6308860b0c1a1cbc0098031001a079c0f881f30506136c01a8365027a0d4c127820b064e10f460185932432152c40340358062182c006803506ce06cc5e8890e806b07cc0f8800d0352159409240138c5a004a00bc0650759004e018828d0d7a0fe40a880130da6061405585c90956170c09886bd00e61d54006801710ce14dc487401785d200d2009c3f90b92170c0188755002e0a3c216877f0026201a00bc5c30b920fe409886bd02a21b4c146804110ce0a3c00b40418d7a1d540068537088500d6346827e80631d5486586d30eaa003486581850b92170c307828d07f209140988031088602ac21282a10402219c04c82aa8063124c3aa800d219601cc0c285c90b86183c14680d707f2091409884db121e0edc2688425084e0f8c4338343043a118418e83c305d21a3410d80b8805b0034123843d185d009e30f88ed1ca629a42a080b71606384a006c035001a13640068297018e2da2006c297006200b4006802706610036006835f151d003600680358062009e3aa90cb04e900360068027005a158c0404027889606fa006c00d052e009c010828f1615009e0168331058e235c0268adf015200b419784df0d4618940208b71038d003656f8a5b052e2da401a804d005a0cc4163832f11ae00c402080a90c4a003405280270b760222006c27701862ed401881b700821d3453b80ed0532046c0e189c706c2106c006804914ca07a2054c03100822dfc5d185bb1d4a383474982711c7d00d61b88021006a2e8c56d80c3055205b40a484cf173500c60368145006218b40168041009202a414c81bf021a106c0c481f309a6163c2448297065e25ec19840a9833a00b2018c02d00e602d4104402d852e02a426780310162296c0d1818f005a002c020814506d202a40108adf00e22da41b58b9f174e05240eb8157164a4c8c0668bb4834702a4208818f816202e40c3c27b14b502c626c80a9808208945b881be808302c40108209008208444a380a9054202c2054c0b10042051402082090156251c02080b1004208240a280231705010605480b10082183c41d41738c1e251c17d846103e64e3a054c1450162008414b8b69018e) (ReplayFast.packedGroup 6 0x2f340a48156804f001c1f3800d002e11240d28019094e01d4267801f00e200240c888191072187c23a800d000e006400b8bc108920694267801f00e2135c22184150026002c0159323004e203c5378051179d00ae00580d8804f187c006800707ce11240d28019094e01d4267801f00e200240c88819107211b40628bc1002a310c3a184d708861054009932301da203c4088027145a014454c402786d606e42d181e514ce05245e44023801a005c221841500262f04078401f8032001c01081d48033001c26c8297000e04b4147800d000e005c2218021099e004c0698449272e173c2d583e7003202ac11d803300d20b3402d84a509220bac1d884f700ea00fc064845d0d1a0e7200cc411000d005e00383ab0019004e00689c5000f003400b80230032081c0038449015616743c880690ac9001e003802300320d8c317801305ca007c1a78286803f008c00f857f0032004c006851b2782111421584fb09be053402b4019852e0a3c0138013004651ec00b802b09be056400c857f05ea2d2200cc013004e00ac26f8167001a001c1b08017004601cc03682e9056218bca3d82c708922f042488867050e09bc3bc84b5060e159c05581c5007201d400c91fb23563e8a015c023002e004c006927f0d460bd405f826e804f008c00b828f004e457c04e802c804f008c00b806d00e6004c98c8007051e009c11487fa804f008c00b85ab000e004c006915f0156091c06e81ce80470a5c015839f0046005c003801300120d7c01a8031004e06c40e784ab04c60fec3558a8a806b128c0154031802e00ac1cf8009001a001c1b0835f040611147779065082a03a41fd82f08057008c00b8007058e187c1478033015601c404e8137038a011465f8fa71f520fd41768f828047005c009802b24fe251c32680170056134c04e927f000e058c009894706c20d7c50f92cb004621b44da8ad48057005c01880550062003421a8013002e137c00393e5026e05649b6897b006a0f1429d802a806b00d400b83ca806b004c00b84df000e04dc330831b27ca00c49b6815f001a08fc4ba89c7088a11245cc91e50a0610541da83c5034200d2018c017000e004c26f813700ea057c006851d0922144c25184a50bf200c414b80b901560f1406e80231732021c12b8a8b020203a43b440318026005c26f8167000e0b1c03887e3001232fc7d1886b235500ae4ba88ce804f003491e90ca803f004c02640178026005c14b832f032a001c1b0834d001a004c00b8297065e059400f80270b560b942bf82470c5e0a1c0e7842309a9009e00382e121360b8c14b800d0026005c19781650016059c163802b004e095c14a82c52646203c408880b0fee1eb43fe803115162cfc5aa86df240e052c02080f515fe0de2020c61f0a82436c44587990252096c37f918e80630a5c0068013002e0cbc0b282950b76073a013c00705c2426c171800d002e007c30f820100ba23b47298a69004e007421e85710546070c727402b800e426c0068013002e0a5c1978165003e0b1c0d8805d082a10f4211940d005600c41fd8f0701d20092018c00d0026005c14b832f02ca2b1453a8b990b462b4a00fc0170026003414b832f02ca00345e08013002e0cbc018800d0892001c00f844306c20a3c009841505e22e644a08509001611741a68b5f0026187c1c18811101620243fe8041133a2d4c5838b931512481c59c855508e2196408340418b4647a454240358202095c2d18a8a8067003412a82530402154402f4031800e0d8400b800700262954269804728f64c64352826f069a1bda00fc4a50095006e3b78086802f001c16a8007062e004c26f892f128e004c003831709be058c006845b0061001e003801b0069001e1478017000e007c18283070036004c0069217257a00c650f8448803f005c00d801321a6137a00bc01b013a001c00983c1161e02e410d801f002e1a3414782550b4a1c3a00bc01b0026137c003856d02c2005a00fc01b000e007c9c5834706a20a3c06984c28037001c009800d00360f04181803105ea09bc14780be80630a3c00d8297001a0594005800700260f0417d823b242e271c01887430ea60d9c0b9938f0dea095c0d8829503e6045c4368147020900c64e3801b052e001c90b800d02ca004c1e082fb085a432c31880f700ca182c0188367271e1bd45e8896d022d00c6009801b138e0f0400383030081006e14b828f010200c400d800700260034041803300e612b425484a5174a30e424a90cb22ea111c88b809f21ad00ce018801b01060d9c14780070102004c006803305ea18b406b8089017e45d44824033851e001c90b8031006502260d7833f11762762041c0810106001c00980890e0e03843864089800e003407b808b049a43ca041c51d0019020614780808037003428f801a8103001c90b80310c5e00ce1e580310172020409a4031800e004c1148983006200cc3a9828f242e139c2de80379732134c16f4033800e08a44bf828f0a4100c64bf875705221482003c0330062001c0559413073e01142548493094612ac097807504560ad2019c007006200b600980ab048e0e7c30f8045006e00cc03984ab213606c41f8802d20b63e7c82e876d20ad00de055839f008a187ca0c88eb00e618e405b88de80670e7c022808f01d200ca018c031000e015403880450c32)) (q (ReplayFast.packedGroup 6 0xb1c03a82cf0592014481a80730135014603880450452020c0289166810741b4250906b12360ccc3ae901a80ff41e405f8efa80fb00248fd4077873e02c40388195008901a61349435009f0df4603809880630a2c018402581162b7c012846b053a2b5201ec28b003100ee04e8a53010e2b5403c80b880332a9401e803b00322c5201dc02b09ae0e1404e81a70171006601e86a70076006451d80cb1312133c58840439e3e3cc412e8e26807b136c26c803b80122c2201cc355005500c60ac8013063614fc3388015045200c40b580fc80630d1c0e6402da4e201b2002c40b008201cc0028ef500e601040028fab00d201cc01682c709560104249800504b6054c14d909b04621f143c480311d3a44ec815403184621ef405c8ff501f60e54027847b203d00160348041095601cc249815309460014a0c80bc800b128c02084ab005a124c018815321360b1c0028eef0af208e43e087d30f8621cc03b4005808212ac03a84a300d20104255807300ba00b4249803106aa054c84d82c7053e1d9c80c857904721f143c487bd215a00144e7913925a64b5406d86fb0dfa0dc4301871b252206e40de80c3100a200c3ff81e50fca1f240a0889b08d61a1418882f3166500c60208fa90956054c84d802d058e00e46ff8e1300624d0a01cc0411d8215c40a984ab2136010401682c700d200e47898f1b09463c7437f8889261d00e6018803909463f0201cc39501f600e47b9804f01d219e201cc4a31f1100c62b886ff038604ec17e8f86805b15fc0168041095601cc02e85530b2e00e419f83f9006100e62cc838d0765005e2db81ac8027129c2558449002612ac2248039002e0efc08d8a5b0176003426784d7174e2ed40a490ef098900e62558449001a135c26784ab089204cc08d8a5b06b6077c5b48053101e1e8c0b78149174d00be7c28fb11f6a177c7614017807200bc00b803b05162c1201dc08f0073005c01780150956129c05c8449030d00be00684a7089d005e26c84ab006a04cc0c6818b0072129c25684db02ce00bc01d86f9002d00ee0108b99010621b44da82a70ac100e626d8008806b136c018401f8ed600d200bc6730172005c04b888f20a1005e04a80b8801300241f38039013a005c01e80310112015403f83851cf100261f38039013a002400b803d0062002c01580032646007c407882b1c7e022401a92710c820efc9df92e107f900e600b803b0006031401c802b0012002c01e83e7006a037c30d8043004601f4304823b0511010e01d8009002e002c0019323101e229441e846b09a6018a01dc3e700aa0f9c06382190012005c01e838500e2011401d80311f4e41ac1aa83470042406c021906d0cbe029a021c02100e201141cf8031001a08a44b08ae11782010c0da40c787ce00c41c2828b2826485c1e540c587ce015202fc3550041004603e807f002100261ad801707ce00c401e8009013a007c62b80b8803f022403f8054801306dc1f3816702660444006906b06a23bc4107807500e200247d38a630246418416388c915c1003e0078e29059e3902001c00309ae0312001c01f0006059c0728b79159216dc02f80c5005651a45b9868b1242017c22f841516d2471c5ba88ab101247548e88b7a8007000c5bc8ac900be0314525898916e651a401540c596be000c235801e817f44e481140a98ce612a4232403d8d4e00f200bc0a9002d02de7d4819b20dd0176174868d0043017401040b5802a02e2059c0b90163005404e405d81622cbc26b805c8163034402e84cf00ba2ca405884d9147d02c64c48ab0815b1dac047403d8b7600f204bc095074e3e743ba904a812b208440d87c70fa60254260906b08423ea204ac643203501ee6f7835501550056056833900c2103403d844309b206041bb8407002a065c4c384230402118401591e303f2151c2a9892b06960e2407b88f31505005603d84d9002a10340568061012a0ce422484a706ee4d8c5e08bcb012e15441aa834d222e1e4412c81711806078c2c440ad87ce02b420684110ce601ec22484a7038a0ddc4c683a710361f4c410878b00ea262c49484d90162015c05981c125aa3e9c09091fa81630f9c056840d082219cc03d8449094e07141bb898d074e206c3e988210f8e205c41180751252101c22580b1094a1922058c869016607047bd84531f7502b6045829d00f502062f18f5880f71364026898700560ddc1aa804d164a01ec021808080f706040be81e9010201ec09f408180ea02041b940ab84ee00aa054c46b015900f61ae808a800f001c01e40a5800e2e5204fc00705a10266003814e812f001c0ad4093800e0f22047c0070585022e0038aee8113001c15b4083800e067a040c00704d901b6003822680d7001c1164069800e18aa032c00700d5017e003821680bb001c109405b800e0e1a02bc00703b9015600381d880a7001c13c4051800e1062026c0070325012e00381f6808f001c0aa4041800e441a01fc00705dd00e6003936e806b001c0794033800e03aa018c0070bb100b600385d48057001c06a4027800e29aa011c00700a500860038b2c803f001c5bb4019800e2c4a00bc00717ad004e26c800d840a001e006800723a20a5c00384d9001a001c01084d7002e2f0401184490026002c00c81a5099e007c00a8c430e86009c54f8b7906d60e0c53680ad178a) (q (ReplayFast.packedGroup 6 0x5c163909b0052012448184db0012007c003828100f60c0c12883cf003a06ac16b40298056006c26980670059009e00782c7002600ac876807b04ee092c38b84cd200a0722011c00f005e3eda010c7770391006e1c2801a803b003c16381c90cd61334125801d0ec21be440b8367215a4dc200ec66b099a4ebc125401b89ae005c16390d8802f0ddc1c28025001e00ac13b800300420b54171835f0152013c40787cf006e008c00b86a7003608ec72988ed14d22b4400e82e71bdd006e00782650022006a00bc35f0006013c40787cf05c2426c17182d5005609dc004832f05d6005c11d8e5311da29a425d8def00ce1f54018830d0051005e00780a504ca005c133402389ae003c010802b07ce00dc1af82e305c20b5413b832f05d6008c72988ed14d22b4400e8def0fb61f64856881f0fde220c3b0862302064c3c9fe8f1d09323c6a011c00f0006013c40787cf04760994133802700f2038c2db8022804f009c2db8a6c806f00841af8003009e203c17182e105aa00ac18b83230012136426987cf213609dc0338031006e08ec130802911d900de00780a50fee1f3c13385b7171e2d02014c00f08ca3f347c580a3005100c6007909b1bfe09947208e311c2638bc71b822300b203e41c882428053003c1338fcf1f2e3c7c7c582d91f75003e012800f005201a41638044805300c4014800500e63a2422e82390f7a42b4010803904ee32fc00780371dcd00a60078021007209dc02e8024801f00a41c2802b001e010420292710099003e1c2802b04ee003c01082e10062426c1718025083a08e43de90ad0096014402180550632428c2de91fa80ab008417082e30062426c20e82390f7a42b41c2802b04ee01f4021405180520512007c2c7002601440028073001d01461c2802500ea49dc012807500521b2c00484d91705003e1c2802b04ee003a01fc4cd0c4e0d62014c03100aa3a2401f802907ce009402d82c723f60144039845d00c208e202dc03f004a01a4022c071004100fe022803f00d609dc012802907ce0b1c8fd803105c20b8c02a845d03de1ef485686d30085012e0188076807f00a41f38045058e47ec01882e105c60d7c1a68361011e426c0fa827700aa117411c87bd215a017c040802503f6010c12e807f04a2012c01f8281070a016c0b4808d02321bda040c4d9005101fe01881131fee37bc769407794d2394c6f788ec808b01dc26b8028801f003c022866b0496133412d82cb01423aba03bd0e1005101d6007803106b2098c0ba4055875600a603a82c7005200c41aa802b04ee009402e800500e63a2422e82390f7a42b465f805480bb00c402e80b880eb0084014802500d201c6009807080d300c413180b8808f004401240298082023c13b803100ea0b1c1af82e105c60d8484d841d04721ef48568029008e019c03484d1001101a68fd80430049011e13b8031008e23640608def0f6d011e13b91fb00862b52014c03105c2426c16382e3083a08e43e28789011e011c03384d1004a0024052808f00ce0e14001804f1022202401882e1213601fc056861b042a01dc11d843d005201a203fc5a709a612ea03bcb99015a288c30d82150a660c5c20a824905e2475403c8a50808f023c938804680eb004c0ed8021001e00c438b835904c60092038c00f0d1a01cc5704037a02237bc82940298c4e383c08f92d51cc5003e00784a9001e01c40148021095601ec0188005006e0b3c00e8024806f001401b802480e300a4010800f0026001401886cf016e01d41678ef512ae41b2014c00f000a0b1c16a8355005609dc014802500bb00c43f8826320d644e480d4037806200da021c03100be098c03f40378086098c580400f801e0b6c009400f801e017416e8385006e1364876403780ba0e1400780af0d960b7493b8009006d0176038800f00e6017401887f10172098c835896f20350176038805d27ad01c6007807300a2009202ec00f00e600c44b9400f80e2017416a8021070a01dc1f38081005609dc00793d704ba039c041408180ee0f9c040407780ba010403b408381063ab479980a11e49020e1678edd201225bc7ed400f805609dc007407780ee020602e807105aa0084018807b0102020c131808681074f5c03840818062212404093d680ef017403882d50042010403b400f8062003c3338e21102e42b46f78e17059e399203bc07722420fdc041408780860b3c00e4083806221246468081803a097c9708e1480e30174038802480f70e1416a808280e30e1416a802100e2098c12e802b0102039c03d4083800e1fe411784dc80f73fe41678f2a80ef00c41f54071806238741678e8480c31ef4856805480bb00c402e86cf00ea02dc167810f1dea25bc80f405f9c0a3a0c6f78e5880bb008422e8c530f7a1f14856881f0c8e0156773905300f64042028c03112cd011616786908063005402a8093002a0ddc01880770162062c03a804500420b3c0288649094a0172028c18b02fe00ac038806106720a0448984e100a20176224800c80a300ac140823b000615941a0806900a214c4201875116460172028c00900c901160388377008a0b1c65f40318162065400a822900be0b1c05880510b56097c0c58075059e0b24018808304423fd2041c0b100be0b1c01880150452020c6b9916c810702c414585ea80a302c40c5801500be) (ReplayFast.packedGroup 4 0x140008003007600140128001002202ca002c003006a000400184db0012003c0524001800601040004003800e000c00280b50026007c006896f0039000e1c28007000604743698c568007000c36980068007000c00385ab0156101400c800b00a6203c3e788a509b2009400b80570066133c03c874d26ce018a003c015000e009401e801b00de0082007c00f01dd008613b8adc803349c400c401f801e3e7200ec00f1d81005e007826a8027003c7d4400d801e3e0a003c01507ce00040378673001e00ac13b8fa91f063b047ce8def03060e6a000c01b14aa0e14007801d002e006c00382c70026024405486cb06a206dc0068001096e008c46484cd0042092a000c0170002009c056806c803b000400e400d8a3e0032000c4db0036001c0078111022a000c0158001003e203c11d80651739001e00b82c70026001a00ec935002d001e003801d0052006c00f802a8053003c11d8003004a011c8d1804e803b007400380290cea006c0528017058e00ac193801f05f600fa014c01b000e005c00780a517321d1c16383670572000c0158025064e087c00f880f102208ec14082fb06021f3c3d68265010a1bd412481990406499404f401d802e0b1c1988007802e0b1c009802b0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34137 : (runProg 6 (evenMask 217) (s34137,get4 s34137 0) p34137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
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
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h38 h40 h48 h84 h86 h88 h94 h106 h108 h112
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34137 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,(R Z7393 u118 118),(R u1 Z4 1)⟩,⟨(R u79 Z757 79),Z4849,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1847,Z5958,Z1847,Z1847⟩,⟨(R u63 Z2814 63),(R Z6715 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z163,Z3803,(R Z7794 u118 118),Z163⟩,⟨(R u88 Z1161 88),Z5092,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2105 u42 42),(R Z6102 u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3011 106),Z6845,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u1 Z424 1),Z4074,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1375,(R (R Z5460 u48 48) u112 112),Z1375,Z1375⟩,⟨Z2343,(R Z6236 u85 85),Z2343,Z2343⟩,⟨(R Z3199 u30 30),(R Z7006 u70 70),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u108 Z601 108),Z4506,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R (R Z1629 u28 28) u30 30),(R Z5755 u38 38),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u113 Z2575 113),Z6536,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3372,(R (R Z7189 u82 82) u85 85),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3641,(R Z7444 u85 85),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4890 u48 48) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1896 u38 38),Z5992,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2860,Z6740,Z2860,Z2860⟩⟩,⟨⟨Z194,Z3854,Z194,Z194⟩,⟨Z1236,Z5190,Z1236,Z1236⟩,⟨(R u106 Z2172 106),Z6135,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3062 127),(R Z6879 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z471,Z4142,Z471,Z471⟩,⟨Z1433,(R (R Z5547 u48 48) u112 112),Z1433,Z1433⟩,⟨(R u106 Z2393 106),(R Z6286 u118 118),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3247 63),(R (R Z7051 u82 82) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4575 u48 48) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5793 u38 38),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2633 113),Z6568,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3433,(R (R Z7230 u28 28) u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,Z7596,(R u1 Z45 1)⟩,⟨Z924,Z4981,Z924,Z924⟩,⟨(R (R Z1972 u70 70) u104 104),Z6027,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u49 Z2932 49),(R (R Z6762 u82 82) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3881,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1285,(R Z5256 u84 84),Z1285,Z1285⟩,⟨(R Z2211 u44 44),(R Z6172 u82 82),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u108 Z3107 108),(R (R (R Z6905 u28 28) u70 70) u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z512,(R Z4230 u84 84),Z512,Z512⟩,⟨(R u94 Z1483 94),Z5615,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2519 49),(R (R Z6342 u85 85) u118 118),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3263 127),(R Z7095 u28 28),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z686,Z4690,Z686,Z686⟩,⟨Z1770,(R (R Z5828 u48 48) u112 112),Z1770,Z1770⟩,⟨Z2671,Z6620,Z2671,Z2671⟩,⟨Z3491,(R Z7279 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3745,(R Z7675 u28 28),(R u65 Z117 65)⟩,⟨Z980,(R (R Z5032 u48 48) u112 112),Z980,Z980⟩,⟨(R Z2028 u104 104),(R Z6064 u70 70),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2986 u42 42),(R Z6790 u85 85),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z349,Z3992,Z349,Z349⟩,⟨(R u94 Z1326 94),(R (R Z5282 u38 38) u84 84),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2295,(R Z6210 u82 82),Z2295,Z2295⟩,⟨(R u63 Z3138 63),(R (R Z6959 u28 28) u70 70),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4398,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5715,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u113 Z2538 113),(R Z6456 u28 28),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3321,Z7144,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z737 15),Z4757,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1814,Z5882,Z1814,Z1814⟩,⟨(R u49 Z2707 49),(R Z6694 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3538,Z7326,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R Z7397 u118 118),(R u1 Z12 1)⟩,⟨(R u15 Z761 15),Z4862,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1854,(R Z5962 u82 82),Z1854,Z1854⟩,⟨(R u63 Z2826 63),(R Z6725 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z174,Z3814,Z7837,Z174⟩,⟨(R Z1181 u85 85),Z5152,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u106 Z2113 106),Z6108,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3023 63),Z6852,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4098,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1387,(R (R Z5469 u48 48) u112 112),Z1387,Z1387⟩,⟨Z2348,(R Z6246 u28 28),Z2348,Z2348⟩,⟨(R u94 Z3213 94),(R (R Z7032 u70 70) u118 118),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z605,Z4524,Z605,Z605⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5763,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2596 49),Z6547,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3378,(R (R Z7198 u82 82) u85 85),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R Z7458 u85 85),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4900 u48 48) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1905,Z6008,Z1905,Z1905⟩,⟨(R u40 Z2873 40),(R Z6746 u118 118),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u1 Z207 1),Z3862,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1248,(R Z5222 u84 84),Z1248,Z1248⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6148,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3073,(R Z6883 u118 118),Z3073,Z3073⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4176 u48 48) u112 112),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1442 u84 84),(R (R Z5573 u48 48) u112 112),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6300 u85 85),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R Z7056 u28 28),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4605 u38 38) u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5804 u38 38),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2645,Z6587,Z2645,Z2645⟩,⟨Z3451,(R (R (R Z7236 u28 28) u82 82) u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3703,(R Z7632 u118 118),(R (R Z87 u70 70) u82 82)⟩,⟨Z936,(R Z5003 u38 38),Z936,Z936⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z6032 u70 70),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2947 113),Z6769,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3885,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1296,(R (R (R Z5264 u48 48) u84 84) u112 112),Z1296,Z1296⟩,⟨(R u108 Z2223 108),(R Z6182 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3112,(R (R Z6914 u70 70) u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4240 u48 48) u84 84) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1529 94),(R (R Z5639 u48 48) u112 112),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2526 113),(R Z6404 u28 28),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),(R Z7105 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4712 u48 48) u112 112),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1785,(R (R Z5853 u48 48) u112 112),Z1785,Z1785⟩,⟨Z2684,Z6660,Z2684,Z2684⟩,⟨Z3498,(R (R Z7288 u82 82) u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R Z7684 u28 28),(R u65 Z128 65)⟩,⟨(R (R Z995 u24 24) u28 28),Z5050,(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R u40 Z2040 40),(R Z6080 u70 70),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2992,Z6808,Z2992,Z2992⟩⟩,⟨⟨(R u40 Z366 40),Z4008,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R Z1338 u82 82),(R (R (R Z5299 u48 48) u84 84) u112 112),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2304,(R Z6219 u82 82),Z2304,Z2304⟩,⟨(R u127 Z3153 127),(R (R Z6973 u28 28) u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z567,Z4422,Z567,Z567⟩,⟨Z1553,(R (R (R Z5721 u38 38) u48 48) u112 112),Z1553,Z1553⟩,⟨(R u49 Z2542 49),(R Z6472 u28 28),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,(R Z7170 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z743 79),Z4765,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z1819 40),(R Z5906 u28 28),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2724,Z6700,Z2724,Z2724⟩,⟨Z3543,Z7331,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R (R Z7424 u28 28) u85 85),(R u1 Z18 1)⟩,⟨(R u79 Z785 79),Z4867,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u108 Z1864 108),Z5968,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u127 Z2841 127),(R Z6730 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z182,Z3827,(R Z7842 u118 118),Z182⟩,⟨(R u88 Z1217 88),(R Z5162 u38 38),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6119,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u63 Z3037 63),Z6859,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4110,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,(R (R Z5495 u48 48) u112 112),Z1392,Z1392⟩,⟨(R (R (R Z2374 u38 38) u42 42) u48 48),Z6260,(R (R (R Z2374 u38 38) u42 42) u48 48),(R (R (R Z2374 u38 38) u42 42) u48 48)⟩,⟨(R Z3224 u118 118),(R Z7037 u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u108 Z609 108),Z4544,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5779 u48 48) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2609 49),Z6558,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3408,(R (R Z7215 u28 28) u82 82),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3665,(R Z7569 u28 28),(R u1 Z37 1)⟩,⟨(R Z885 u22 22),(R Z4923 u84 84),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1917,Z6016,Z1917,Z1917⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6751 u82 82),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1262,(R (R (R Z5231 u48 48) u84 84) u112 112),Z1262,Z1262⟩,⟨(R u106 Z2180 106),Z6158,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R Z6889 u28 28) u70 70),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4202 u84 84),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1446 u84 84),(R (R Z5583 u48 48) u112 112),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6311 u85 85),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3255 127),Z7065,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4634 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u106 Z1752 106),(R Z5809 u38 38),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2656,Z6592,Z2656,Z2656⟩,⟨Z3460,(R Z7253 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,(R Z7649 u28 28),(R u1 Z92 1)⟩,⟨Z960,Z5016,Z960,Z960⟩,⟨Z1989,(R Z6038 u70 70),Z1989,Z1989⟩,⟨(R u113 Z2956 113),Z6776,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3923,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5271 u84 84),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z6188 u28 28) u82 82),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u108 Z3116 108),(R (R Z6920 u28 28) u70 70),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4354 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5662,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 Z2530 113),Z6428,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3291 127),(R Z7115 u28 28),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4720 u48 48) u112 112),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1789,(R (R Z5863 u48 48) u112 112),Z1789,Z1789⟩,⟨Z2694,(R Z6666 u118 118),Z2694,Z2694⟩,⟨Z3512,(R (R Z7292 u82 82) u118 118),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z141,Z3773,Z7738,Z141⟩,⟨(R Z1045 u22 22),Z5054,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u40 (R Z2053 u38 38) 40),(R Z6090 u70 70),(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨(R u106 Z3001 106),(R Z6820 u28 28),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4036 u48 48) u112 112),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1357,(R (R (R Z5308 u48 48) u84 84) u112 112),Z1357,Z1357⟩,⟨Z2321,(R (R Z6225 u82 82) u118 118),Z2321,Z2321⟩,⟨(R u127 Z3164 127),(R (R Z6979 u28 28) u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R Z4456 u48 48) u112 112),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5728 u48 48) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6482 u28 28),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3345,(R Z7175 u82 82),Z3345,Z3345⟩⟩,⟨⟨(R u79 Z747 79),(R Z4774 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1825 40),Z5930,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2755,Z6706,Z2755,Z2755⟩,⟨Z3560,(R Z7340 u28 28),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R (R Z7430 u28 28) u85 85),(R u65 Z22 65)⟩,⟨(R u79 Z790 79),(R Z4873 u38 38),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1886,(R Z5981 u28 28),Z1886,Z1886⟩,⟨(R u127 Z2850 127),Z6735,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z190 u84 84),Z3845,(R Z7852 u118 118),(R Z190 u84 84)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5179 u48 48) u112 112),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 Z2167 106),(R Z6124 u28 28),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3051 127),Z6871,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z455,Z4118,Z455,Z455⟩,⟨Z1424,(R (R Z5517 u48 48) u112 112),Z1424,Z1424⟩,⟨Z2382,Z6278,Z2382,Z2382⟩,⟨(R u63 Z3239 63),(R Z7044 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z618,Z4560,Z618,Z618⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5785 u48 48) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),(R Z6563 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3418,(R (R Z7225 u82 82) u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,(R Z7577 u28 28),(R u1 Z41 1)⟩,⟨(R Z889 u22 22),Z4956,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1922,(R Z6023 u118 118),Z1922,Z1922⟩,⟨(R u49 Z2926 49),(R Z6756 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3876,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1273,(R (R (R Z5243 u48 48) u84 84) u112 112),Z1273,Z1273⟩,⟨Z2189,(R Z6164 u118 118),Z2189,Z2189⟩,⟨Z3099,(R Z6900 u70 70),Z3099,Z3099⟩⟩,⟨⟨(R u106 Z503 106),(R Z4214 u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1470 u30 30),Z5607,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2515 49),(R Z6328 u85 85),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),(R (R Z7070 u28 28) u85 85),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z676,(R (R Z4680 u48 48) u112 112),Z676,Z676⟩,⟨Z1757,(R Z5814 u38 38),Z1757,Z1757⟩,⟨Z2666,Z6600,Z2666,Z2666⟩,⟨Z3465,(R Z7261 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3737,(R Z7657 u28 28),(R u1 Z104 1)⟩,⟨(R Z967 u84 84),Z5020,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2019,(R (R Z6054 u28 28) u70 70),Z2019,Z2019⟩,⟨Z2966,(R Z6783 u85 85),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z341 79),Z3974,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1318,(R Z5276 u84 84),Z1318,Z1318⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z6198 u82 82),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u63 Z3125 63),(R Z6929 u70 70),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4378,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 Z1539 94),(R (R (R Z5676 u38 38) u48 48) u112 112),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u113 Z2534 113),(R Z6442 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3316 u112 112),Z7134,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z730 15),Z4733,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1808,(R (R Z5870 u48 48) u112 112),Z1808,Z1808⟩,⟨(R Z2698 u84 84),Z6672,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3522,(R Z7304 u85 85),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z158,Z3793,(R Z7766 u118 118),Z158⟩,⟨Z1141,(R Z5067 u84 84),Z1141,Z1141⟩,⟨Z2095,(R (R Z6096 u70 70) u118 118),Z2095,Z2095⟩,⟨Z3006,(R Z6826 u28 28),Z3006,Z3006⟩⟩,⟨⟨(R u1 Z414 1),(R Z4054 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1366 u28 28),Z5418,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2331,(R Z6230 u82 82),Z2331,Z2331⟩,⟨Z3177,(R Z6995 u70 70),Z3177,Z3177⟩⟩,⟨⟨Z594,Z4470,Z594,Z594⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5748 u48 48) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2550 49),(R Z6490 u28 28),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3355,(R Z7184 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4809 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1834,(R Z5954 u70 70),Z1834,Z1834⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6711 u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3578,Z7361,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3594,Z7394,(R u1 Z5 1)⟩,⟨Z758,(R Z4850 u38 38),Z758,Z758⟩,⟨Z1848,Z5959,Z1848,Z1848⟩,⟨(R u63 Z2815 63),(R (R Z6719 u28 28) u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z164,Z3810,Z7795,Z164⟩,⟨(R u88 Z1162 88),(R (R Z5111 u48 48) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2107 u42 42),(R Z6103 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3013,(R Z6846 u118 118),Z3013,Z3013⟩⟩,⟨⟨(R u1 Z426 1),Z4078,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1376,Z5463,Z1376,Z1376⟩,⟨Z2344,Z6242,Z2344,Z2344⟩,⟨(R Z3200 u30 30),(R Z7024 u70 70),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z602,Z4510,Z602,Z602⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R (R Z5757 u38 38) u48 48) u112 112),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6539,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3373,(R (R (R Z7190 u28 28) u82 82) u85 85),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,(R Z7450 u85 85),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4894 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1899,Z5996,Z1899,Z1899⟩,⟨(R u40 Z2865 40),Z6742,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u1 Z200 1),Z3858,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1241,(R Z5211 u84 84),Z1241,Z1241⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6136,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u127 Z3063 127),Z6880,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z480,Z4146,Z480,Z480⟩,⟨Z1436,Z5548,Z1436,Z1436⟩,⟨(R Z2398 u112 112),(R Z6288 u118 118),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3248 127),(R Z7052 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4576 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5794 u38 38),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2634 113),Z6572,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3434,(R (R Z7232 u28 28) u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3697,Z7604,(R u65 Z63 65)⟩,⟨Z926,(R Z4982 u38 38),Z926,Z926⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z6028,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2940 113),(R Z6763 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3882,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1286,(R Z5257 u84 84),Z1286,Z1286⟩,⟨(R Z2212 u44 44),(R (R Z6174 u82 82) u85 85),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3108,(R (R Z6907 u70 70) u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z513 15),(R Z4231 u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1492,(R Z5619 u38 38),Z1492,Z1492⟩,⟨(R u49 Z2520 49),(R (R Z6344 u85 85) u118 118),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3264,Z7097,Z3264,Z3264⟩⟩,⟨⟨Z689,(R (R Z4694 u48 48) u112 112),Z689,Z689⟩,⟨Z1773,(R (R Z5832 u48 48) u112 112),Z1773,Z1773⟩,⟨Z2678,(R Z6623 u118 118),Z2678,Z2678⟩,⟨Z3493,(R Z7280 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3746,(R (R Z7676 u28 28) u118 118),(R u65 Z118 65)⟩,⟨Z986,Z5035,Z986,Z986⟩,⟨Z2029,(R Z6066 u70 70),Z2029,Z2029⟩,⟨(R Z2989 u42 42),(R (R Z6791 u85 85) u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z353,Z3998,Z353,Z353⟩,⟨(R u94 Z1327 94),(R (R Z5283 u38 38) u84 84),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2300,(R Z6211 u82 82),Z2300,Z2300⟩,⟨(R u63 Z3140 63),(R Z6961 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4406 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1545 94),Z5716,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2539 113),(R Z6460 u28 28),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3322,Z7160,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z739 15),Z4758,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1815,(R Z5886 u82 82),Z1815,Z1815⟩,⟨(R u49 Z2712 49),(R Z6695 u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3539,Z7328,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3614,(R (R Z7411 u28 28) u85 85),(R u1 Z14 1)⟩,⟨(R u15 Z763 15),Z4863,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 Z1858 108),(R Z5963 u82 82),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u127 Z2834 127),(R Z6727 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z176,Z3816,(R Z7838 u118 118),Z176⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5153 u48 48) u112 112),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 Z2115 106),(R Z6110 u85 85),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3024 63),Z6853,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4100,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,(R Z5473 u38 38),Z1388,Z1388⟩,⟨Z2358,(R Z6248 u28 28),Z2358,Z2358⟩,⟨(R u94 Z3216 94),(R (R Z7034 u70 70) u118 118),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u108 Z606 108),Z4530,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u88 Z1649 88),(R (R Z5764 u48 48) u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2597 49),Z6548,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3380,(R (R Z7199 u82 82) u85 85),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3654,(R Z7478 u85 85),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4911,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1906,Z6013,Z1906,Z1906⟩,⟨(R Z2881 u24 24),Z6747,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z211 1),Z3863,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1254,(R Z5223 u84 84),Z1254,Z1254⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6154,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3082,(R (R Z6884 u70 70) u82 82),Z3082,Z3082⟩⟩,⟨⟨(R Z484 u42 42),Z4182,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1443,(R (R Z5577 u48 48) u112 112),Z1443,Z1443⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6302 u28 28) u85 85),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),Z7058,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4606 u38 38) u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u106 Z1749 106),(R Z5806 u38 38),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2647,Z6588,Z2647,Z2647⟩,⟨Z3452,(R (R Z7237 u28 28) u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3704,(R Z7643 u28 28),Z88⟩,⟨Z937,(R (R Z5008 u48 48) u112 112),Z937,Z937⟩,⟨Z1977,(R (R Z6034 u70 70) u82 82),Z1977,Z1977⟩,⟨(R u113 Z2952 113),Z6770,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3886,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1297,(R Z5266 u84 84),Z1297,Z1297⟩,⟨(R u108 Z2224 108),(R Z6184 u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3113 108),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4242 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u94 Z1530 94),(R (R Z5647 u48 48) u112 112),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2527 113),Z6410,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),Z7106,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4714 u48 48) u112 112),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1786,(R (R Z5857 u48 48) u112 112),Z1786,Z1786⟩,⟨Z2685,Z6662,Z2685,Z2685⟩,⟨Z3500,(R Z7289 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R (R Z7685 u28 28) u118 118),(R u65 Z129 65)⟩,⟨(R (R Z996 u24 24) u28 28),(R (R Z5051 u48 48) u112 112),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R u40 Z2049 40),(R Z6086 u70 70),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u106 Z2994 106),Z6815,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u40 Z368 40),Z4010,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1341,(R (R (R Z5303 u48 48) u84 84) u112 112),Z1341,Z1341⟩,⟨Z2312,(R Z6220 u82 82),Z2312,Z2312⟩,⟨(R u127 Z3154 127),(R (R Z6974 u28 28) u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z576,Z4426,Z576,Z576⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5722 u38 38),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6478 u28 28),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,Z7171,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z744 79),(R Z4770 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1821,Z5915,Z1821,Z1821⟩,⟨(R u113 Z2738 113),(R Z6702 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3553,(R Z7333 u28 28),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R (R Z7425 u28 28) u85 85),(R u65 Z19 65)⟩,⟨(R u79 Z786 79),(R Z4868 u38 38),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1867 u104 104),(R Z5970 u85 85),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u127 Z2846 127),(R Z6731 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z185,Z3830,(R Z7849 u118 118),Z185⟩,⟨(R u88 Z1218 88),(R Z5163 u38 38),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6120,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3045 127),Z6860,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4112,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,(R (R Z5503 u48 48) u112 112),Z1393,Z1393⟩,⟨(R u106 Z2379 106),Z6264,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3233 63),(R (R Z7038 u82 82) u85 85),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u108 Z610 108),Z4546,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5781,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),Z6559,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3412,(R Z7217 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3666,(R Z7574 u28 28),(R u1 Z38 1)⟩,⟨(R Z886 u22 22),(R Z4927 u84 84),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1918,Z6018,Z1918,Z1918⟩,⟨Z2912,(R (R Z6752 u28 28) u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z238 65),Z3873,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1264,(R Z5232 u84 84),Z1264,Z1264⟩,⟨(R u106 Z2181 106),Z6160,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z6891 u70 70),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4207 u84 84),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1447,Z5598,Z1447,Z1447⟩,⟨(R u49 Z2509 49),(R Z6312 u85 85),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),(R Z7066 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4636 u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u106 Z1753 106),(R (R (R Z5811 u38 38) u48 48) u112 112),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2657,(R Z6595 u118 118),Z2657,Z2657⟩,⟨Z3462,(R Z7254 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3722,(R (R Z7650 u28 28) u118 118),(R u1 Z100 1)⟩,⟨(R Z964 u84 84),(R (R Z5017 u48 48) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1993,(R Z6040 u70 70),Z1993,Z1993⟩,⟨(R u113 Z2958 113),(R Z6777 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3931,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5272 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6194 u82 82),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u108 Z3117 108),(R Z6922 u70 70),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z536,(R (R Z4356 u48 48) u112 112),Z536,Z536⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5667,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2531 113),Z6436,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),(R (R Z7116 u28 28) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4722,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1796,(R (R Z5864 u48 48) u112 112),Z1796,Z1796⟩,⟨(R Z2695 u84 84),(R Z6667 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3517,(R Z7294 u85 85),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z146,Z3774,(R Z7739 u118 118),Z146⟩,⟨(R Z1046 u22 22),(R Z5062 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R u40 (R Z2054 u38 38) 40) u48 48),(R Z6092 u70 70),(R (R u40 (R Z2054 u38 38) 40) u48 48),(R (R u40 (R Z2054 u38 38) 40) u48 48)⟩,⟨Z3002,(R Z6821 u28 28),Z3002,Z3002⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4042,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1361,(R (R (R Z5309 u48 48) u84 84) u112 112),Z1361,Z1361⟩,⟨Z2326,(R (R Z6226 u82 82) u118 118),Z2326,Z2326⟩,⟨(R u127 Z3165 127),(R (R (R Z6980 u28 28) u70 70) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4458,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5739 u48 48) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6484 u28 28),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3351,(R (R Z7176 u28 28) u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4775 u38 38) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1828,Z5938,Z1828,Z1828⟩,⟨(R Z2774 u38 38),Z6707,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3566,(R (R Z7341 u28 28) u118 118),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R (R Z7431 u28 28) u85 85),(R u65 Z23 65)⟩,⟨(R u79 Z792 79),(R Z4874 u38 38),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1892 u38 38),(R Z5982 u28 28),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2852 127),(R Z6736 u28 28),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z191 u84 84),Z3847,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 Z1228 88),Z5182,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2169 106),Z6130,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3056 127),(R Z6872 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z459,Z4119,Z459,Z459⟩,⟨Z1426,Z5532,Z1426,Z1426⟩,⟨Z2383,Z6280,Z2383,Z2383⟩,⟨(R u63 Z3241 63),(R Z7047 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4568,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5790 u38 38),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),(R Z6564 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3420,(R Z7226 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,Z7591,(R u1 Z42 1)⟩,⟨Z917,(R (R Z4962 u48 48) u112 112),Z917,Z917⟩,⟨Z1923,(R Z6024 u118 118),Z1923,Z1923⟩,⟨(R u49 Z2927 49),(R Z6758 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3878,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1274,(R Z5245 u84 84),Z1274,Z1274⟩,⟨Z2203,Z6167,Z2203,Z2203⟩,⟨(R u108 Z3100 108),(R (R Z6901 u70 70) u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4216 u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1471 u30 30),(R Z5608 u38 38),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2516 49),(R Z6336 u85 85),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3260 127),(R Z7072 u85 85),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z678,Z4682,Z678,Z678⟩,⟨(R u106 Z1758 106),(R Z5815 u38 38),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2667,Z6608,Z2667,Z2667⟩,⟨Z3467,(R Z7262 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z113,Z3739,(R (R Z7658 u28 28) u118 118),Z113⟩,⟨Z969,(R (R (R Z5025 u38 38) u48 48) u112 112),Z969,Z969⟩,⟨(R Z2024 u104 104),(R (R Z6056 u28 28) u70 70),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2969,(R Z6784 u85 85),Z2969,Z2969⟩⟩,⟨⟨(R u79 Z343 79),Z3976,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 Z1320 94),(R (R Z5277 u38 38) u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6199 u82 82),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3126 63),(R (R Z6930 u70 70) u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4384,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R (R Z5694 u48 48) u112 112),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2535 113),(R Z6444 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,Z7136,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z731 15),Z4737,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1810,(R (R Z5871 u48 48) u112 112),Z1810,Z1810⟩,⟨(R Z2699 u84 84),Z6690,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3524,(R Z7306 u85 85),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z159,Z3794,Z7767,Z159⟩,⟨Z1142,(R (R (R Z5069 u48 48) u84 84) u112 112),Z1142,Z1142⟩,⟨Z2096,(R Z6098 u70 70),Z2096,Z2096⟩,⟨(R u106 Z3007 106),(R (R Z6827 u28 28) u118 118),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4056 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,(R (R Z5427 u48 48) u112 112),Z1369,Z1369⟩,⟨Z2338,(R Z6231 u82 82),Z2338,Z2338⟩,⟨Z3182,(R Z6998 u70 70),Z3182,Z3182⟩⟩,⟨⟨(R u108 Z595 108),Z4490,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1606,(R (R Z5749 u48 48) u112 112),Z1606,Z1606⟩,⟨(R u49 Z2551 49),(R Z6491 u28 28),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3357,(R Z7185 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z753 79),Z4816,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1837 40),(R Z5955 u70 70),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6712 u118 118),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3579,Z7376,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3595,(R Z7395 u118 118),(R u1 Z8 1)⟩,⟨(R u15 Z759 15),(R (R Z4855 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 Z1852 108),Z5960,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u63 Z2820 63),(R Z6721 u70 70),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z165,Z3811,(R Z7796 u118 118),Z165⟩,⟨(R u88 Z1165 88),Z5128,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2108 u42 42),(R Z6104 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3018,Z6847,Z3018,Z3018⟩⟩,⟨⟨Z429,Z4084,Z429,Z429⟩,⟨Z1381,(R Z5464 u38 38),Z1381,Z1381⟩,⟨Z2345,Z6243,Z2345,Z2345⟩,⟨(R Z3201 u30 30),(R (R Z7025 u70 70) u118 118),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z603,(R Z4518 u38 38),Z603,Z603⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5758 u38 38),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2594,Z6540,Z2594,Z2594⟩,⟨Z3375,(R (R Z7192 u82 82) u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3645,(R (R Z7451 u85 85) u118 118),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4898 u48 48) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1900,Z6000,Z1900,Z1900⟩,⟨Z2870,Z6744,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z201 1),Z3860,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1242,(R (R (R Z5218 u48 48) u84 84) u112 112),Z1242,Z1242⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6140,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3068,(R Z6881 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R Z481 u42 42),Z4166,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1439,(R (R (R Z5555 u38 38) u48 48) u112 112),Z1439,Z1439⟩,⟨Z2401,Z6290,Z2401,Z2401⟩,⟨(R u127 Z3249 127),(R Z7053 u85 85),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4578,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1735 u38 38),(R Z5802 u38 38),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2635 113),Z6579,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3437,(R (R Z7234 u28 28) u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3699,Z7629,(R u65 Z65 65)⟩,⟨Z927,(R (R Z4987 u48 48) u112 112),Z927,Z927⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z6030 u70 70),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2943 113),(R Z6764 u85 85),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3883,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1287,(R Z5258 u84 84),Z1287,Z1287⟩,⟨(R Z2214 u44 44),(R (R Z6175 u82 82) u85 85),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3109 108),(R (R Z6908 u70 70) u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4232 u84 84),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1499 u85 85),(R (R (R Z5621 u38 38) u48 48) u112 112),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u49 Z2524 49),(R Z6346 u85 85),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),Z7098,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4696 u48 48) u112 112),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1782,(R (R Z5833 u48 48) u112 112),Z1782,Z1782⟩,⟨Z2679,Z6628,Z2679,Z2679⟩,⟨Z3495,(R (R Z7281 u82 82) u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3747,(R Z7682 u28 28),(R u65 Z126 65)⟩,⟨(R (R Z991 u24 24) u28 28),(R (R Z5043 u48 48) u112 112),(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨(R u40 Z2036 40),(R Z6068 u70 70),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R Z2990 u42 42),(R Z6792 u85 85),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z354,Z4000,Z354,Z354⟩,⟨Z1330,(R (R Z5284 u38 38) u84 84),Z1330,Z1330⟩,⟨Z2302,(R Z6212 u82 82),Z2302,Z2302⟩,⟨(R u127 Z3151 127),(R Z6970 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z562,Z4410,Z562,Z562⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5717 u38 38),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2540 113),(R Z6470 u28 28),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3323,(R Z7161 u118 118),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z741 15),(R Z4759 u38 38),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1817,Z5890,Z1817,Z1817⟩,⟨(R u49 Z2717 49),(R Z6696 u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3540,Z7329,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,(R Z7413 u85 85),(R u1 Z15 1)⟩,⟨(R u15 Z764 15),(R (R Z4864 u48 48) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u108 Z1859 108),(R Z5964 u82 82),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u127 Z2837 127),(R Z6728 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z178,Z3817,(R Z7840 u118 118),Z178⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5155,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u106 Z2116 106),(R Z6111 u85 85),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3025 63),(R Z6854 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4106 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,(R (R (R Z5477 u38 38) u48 48) u112 112),Z1389,Z1389⟩,⟨(R (R (R Z2369 u38 38) u42 42) u48 48),Z6254,(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R (R Z2369 u38 38) u42 42) u48 48)⟩,⟨(R u94 Z3219 94),(R Z7035 u70 70),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4538 u48 48) u112 112),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1659,(R (R Z5775 u48 48) u112 112),Z1659,Z1659⟩,⟨(R u49 Z2598 49),Z6555,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3397,(R (R (R Z7200 u82 82) u85 85) u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z35,Z3661,(R (R Z7484 u85 85) u118 118),Z35⟩,⟨Z878,(R (R Z4917 u48 48) u112 112),Z878,Z878⟩,⟨Z1911,Z6014,Z1911,Z1911⟩,⟨(R u88 Z2892 88),(R Z6748 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z213 1),Z3864,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1259,(R Z5225 u84 84),Z1259,Z1259⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6155,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R Z3092 u44 44),(R Z6885 u70 70),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z485 u42 42),Z4186,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1444 u84 84),(R (R Z5581 u48 48) u112 112),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6304 u28 28) u85 85),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3253 127),Z7062,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4607 u38 38) u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1750,(R (R (R Z5807 u38 38) u48 48) u112 112),Z1750,Z1750⟩,⟨Z2652,Z6590,Z2652,Z2652⟩,⟨Z3456,(R Z7248 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3706,(R Z7646 u28 28),(R u1 Z89 1)⟩,⟨Z940,(R Z5012 u38 38),Z940,Z940⟩,⟨(R u40 Z1978 40),(R (R Z6035 u70 70) u82 82),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2953 113),Z6773,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3903,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1298,(R Z5267 u84 84),Z1298,Z1298⟩,⟨Z2241,(R (R Z6186 u28 28) u82 82),Z2241,Z2241⟩,⟨(R u108 Z3114 108),(R (R Z6916 u70 70) u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4244 u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z5654 u38 38),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u113 Z2528 113),Z6412,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3271 63),(R Z7108 u28 28),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4716 u48 48) u112 112),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1787,(R (R Z5858 u48 48) u112 112),Z1787,Z1787⟩,⟨Z2687,Z6663,Z2687,Z2687⟩,⟨Z3508,(R (R Z7290 u82 82) u118 118),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,(R Z7686 u28 28),(R u65 Z130 65)⟩,⟨Z1037,(R (R Z5052 u48 48) u112 112),Z1037,Z1037⟩,⟨(R (R u40 (R Z2051 u38 38) 40) u48 48),(R Z6087 u70 70),(R (R u40 (R Z2051 u38 38) 40) u48 48),(R (R u40 (R Z2051 u38 38) 40) u48 48)⟩,⟨Z2995,Z6817,Z2995,Z2995⟩⟩,⟨⟨(R Z374 u24 24),Z4012,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1355,(R Z5306 u84 84),Z1355,Z1355⟩,⟨Z2318,(R Z6222 u82 82),Z2318,Z2318⟩,⟨(R u127 Z3162 127),(R (R Z6976 u28 28) u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z586 u28 28),Z4430,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5723 u38 38),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6479 u28 28),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,(R Z7172 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z745 79),(R Z4771 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1822,Z5918,Z1822,Z1822⟩,⟨(R u113 Z2743 113),(R Z6703 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3557,(R Z7334 u28 28),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R (R Z7426 u28 28) u85 85),(R u65 Z20 65)⟩,⟨(R u79 Z787 79),(R Z4870 u38 38),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1871,(R Z5972 u85 85),Z1871,Z1871⟩,⟨(R u127 Z2847 127),Z6732,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z188 u84 84),Z3832,Z7850,(R Z188 u84 84)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5168 u48 48) u112 112),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6121 u28 28),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3049 127),Z6862,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4114,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1421,(R (R Z5504 u48 48) u112 112),Z1421,Z1421⟩,⟨(R u106 Z2380 106),Z6270,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3235 63),(R (R Z7041 u28 28) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4550,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5783 u48 48) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2619,Z6560,Z2619,Z2619⟩,⟨Z3415,(R Z7218 u82 82),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3668,(R Z7575 u28 28),(R u1 Z39 1)⟩,⟨(R Z887 u22 22),(R (R Z4928 u38 38) u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1919,Z6019,Z1919,Z1919⟩,⟨(R u49 Z2920 49),(R Z6754 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3874,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1265,(R Z5236 u84 84),Z1265,Z1265⟩,⟨(R u106 Z2182 106),(R Z6162 u118 118),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z6895 u70 70),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨Z499,(R Z4210 u84 84),Z499,Z499⟩,⟨Z1464,(R Z5599 u38 38),Z1464,Z1464⟩,⟨(R u49 Z2510 49),(R Z6314 u85 85),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),Z7067,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z669,Z4638,Z669,Z669⟩,⟨(R u106 Z1755 106),(R (R (R Z5812 u38 38) u48 48) u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2664,(R Z6596 u118 118),Z2664,Z2664⟩,⟨Z3463,(R (R Z7255 u82 82) u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3733,(R Z7651 u28 28),(R u1 Z101 1)⟩,⟨(R Z965 u84 84),Z5018,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2015,(R Z6050 u70 70),Z2015,Z2015⟩,⟨Z2961,Z6778,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z3958 u48 48) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 Z1315 94),(R (R (R Z5273 u48 48) u84 84) u112 112),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u108 Z2278 108),(R Z6195 u82 82),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3119,(R Z6926 u70 70),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z539 79),Z4370,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R (R Z5668 u48 48) u112 112),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u113 Z2532 113),Z6438,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3295 127),(R Z7117 u28 28),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z719 u70 70),Z4726,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1797,(R (R Z5865 u48 48) u112 112),Z1797,Z1797⟩,⟨(R Z2696 u84 84),(R Z6668 u118 118),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3519,(R (R Z7295 u28 28) u85 85),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z147,Z3787,Z7740,Z147⟩,⟨(R Z1048 u22 22),(R Z5063 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R u40 (R Z2056 u38 38) 40) u48 48),(R (R Z6094 u70 70) u118 118),(R (R u40 (R Z2056 u38 38) 40) u48 48),(R (R u40 (R Z2056 u38 38) 40) u48 48)⟩,⟨(R u106 Z3003 106),(R Z6823 u28 28),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z406,Z4046,Z406,Z406⟩,⟨(R Z1363 u28 28),(R Z5311 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2329,(R (R Z6227 u82 82) u118 118),Z2329,Z2329⟩,⟨(R u127 Z3166 127),(R (R Z6981 u28 28) u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4462,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5743 u48 48) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2548 49),(R (R Z6486 u28 28) u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3352,(R Z7178 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4780 u48 48) u84 84) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z1830 40),Z5942,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6708,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3572,(R Z7342 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R (R (R Z7432 u28 28) u85 85) u118 118),(R u65 Z24 65)⟩,⟨(R Z810 u112 112),Z4878,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R Z1893 u38 38),(R Z5984 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2855,Z6738,Z2855,Z2855⟩⟩,⟨⟨(R Z192 u84 84),Z3848,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5187 u48 48) u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 Z2170 106),Z6131,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3057 127),Z6873,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z460,(R Z4123 u84 84),Z460,Z460⟩,⟨Z1427,(R Z5533 u38 38),Z1427,Z1427⟩,⟨(R u106 Z2391 106),Z6282,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3242 63),(R Z7049 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4571,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5791 u38 38),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),Z6566,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3427,(R (R Z7228 u28 28) u82 82),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3692,Z7594,(R u1 Z43 1)⟩,⟨Z922,Z4969,Z922,Z922⟩,⟨Z1955,Z6025,Z1955,Z1955⟩,⟨(R u49 Z2929 49),(R Z6760 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3879,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1282,(R Z5247 u84 84),Z1282,Z1282⟩,⟨Z2204,Z6168,Z2204,Z2204⟩,⟨(R u108 Z3105 108),(R (R (R Z6902 u70 70) u82 82) u85 85),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4218 u38 38) u84 84),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u94 Z1479 94),Z5611,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2517 49),(R Z6338 u85 85),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3261 127),(R Z7078 u85 85),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z682,Z4684,Z682,Z682⟩,⟨Z1761,(R Z5816 u38 38),Z1761,Z1761⟩,⟨Z2668,Z6616,Z2668,Z2668⟩,⟨Z3488,(R (R Z7263 u82 82) u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3741,(R Z7659 u28 28),(R u65 Z115 65)⟩,⟨Z973,(R Z5026 u38 38),Z973,Z973⟩,⟨(R Z2025 u104 104),(R Z6062 u70 70),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2972,(R Z6785 u85 85),Z2972,Z2972⟩⟩,⟨⟨(R u79 Z344 79),Z3978,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 Z1321 94),(R (R Z5279 u38 38) u84 84),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u108 Z2288 108),(R Z6200 u82 82),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u63 Z3127 63),(R Z6931 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4386 u38 38),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5708 u38 38),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2536 113),Z6448,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,Z7142,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z732 15),(R Z4742 u38 38),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1812,Z5874,Z1812,Z1812⟩,⟨Z2700,Z6691,Z2700,Z2700⟩,⟨Z3525,(R Z7320 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z160,Z3799,(R Z7768 u118 118),Z160⟩,⟨Z1145,(R Z5070 u84 84),Z1145,Z1145⟩,⟨Z2099,(R Z6099 u70 70),Z2099,Z2099⟩,⟨(R u106 Z3008 106),(R Z6828 u28 28),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z420 1),Z4066,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1370,Z5454,Z1370,Z1370⟩,⟨Z2341,(R Z6232 u82 82),Z2341,Z2341⟩,⟨Z3188,(R (R Z6999 u70 70) u118 118),Z3188,Z3188⟩⟩,⟨⟨Z599,(R (R Z4498 u48 48) u112 112),Z599,Z599⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),Z5752,(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R u113 Z2569 113),(R Z6492 u28 28),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3359,(R (R Z7186 u82 82) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4822 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1842 u44 44),(R Z5956 u70 70),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2806,(R Z6713 u70 70),Z2806,Z2806⟩,⟨Z3589,Z7387,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3596,Z7396,(R u1 Z9 1)⟩,⟨(R u15 Z760 15),(R Z4859 u38 38),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 Z1853 108),(R Z5961 u82 82),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u63 Z2824 63),(R Z6722 u70 70),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z172,Z3813,Z7812,Z172⟩,⟨Z1174,(R (R Z5144 u48 48) u112 112),Z1174,Z1174⟩,⟨(R u106 Z2110 106),Z6106,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3019 63),Z6848,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4092,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1382,Z5468,Z1382,Z1382⟩,⟨Z2347,Z6244,Z2347,Z2347⟩,⟨(R u94 Z3210 94),(R Z7031 u70 70),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4520 u38 38),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u94 Z1645 94),(R Z5759 u38 38),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2595 49),Z6546,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3376,(R (R Z7196 u82 82) u85 85),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,(R Z7452 u85 85),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4899 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1901,Z6007,Z1901,Z1901⟩,⟨(R u40 Z2871 40),Z6745,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u1 Z206 1),Z3861,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1247,(R Z5220 u84 84),Z1247,Z1247⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6147,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3071,Z6882,Z3071,Z3071⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4174 u48 48) u112 112),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1441 u84 84),(R (R Z5562 u48 48) u112 112),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6292,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),Z7055,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4580,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1736 u42 42),(R (R (R Z5803 u38 38) u48 48) u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2636 113),Z6580,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3439,(R (R Z7235 u28 28) u82 82),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3701,Z7631,(R u65 Z70 65)⟩,⟨Z934,(R (R Z4998 u48 48) u112 112),Z934,Z934⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z6031 u70 70),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u113 Z2946 113),(R Z6767 u28 28),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3884,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1288,(R (R Z5259 u38 38) u84 84),Z1288,Z1288⟩,⟨(R u108 Z2217 108),(R (R Z6176 u82 82) u85 85),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3111 108),(R (R Z6911 u70 70) u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4238 u48 48) u84 84) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R Z5628 u48 48) u112 112),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u113 Z2525 113),(R Z6348 u85 85),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),Z7104,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4710 u48 48) u112 112),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1783,(R (R Z5834 u48 48) u112 112),Z1783,Z1783⟩,⟨Z2681,Z6659,Z2681,Z2681⟩,⟨Z3496,(R Z7287 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R (R Z7683 u28 28) u118 118),(R u65 Z127 65)⟩,⟨(R (R Z992 u24 24) u28 28),(R (R Z5047 u48 48) u112 112),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R u40 Z2037 40),(R Z6078 u70 70),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R Z2991 u42 42),(R Z6806 u28 28),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z364,Z4006,Z364,Z364⟩,⟨(R u94 Z1333 94),(R (R (R Z5288 u48 48) u84 84) u112 112),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2303,(R Z6218 u82 82),Z2303,Z2303⟩,⟨(R u127 Z3152 127),(R (R Z6972 u28 28) u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z565,Z4418,Z565,Z565⟩,⟨(R u94 Z1549 94),(R Z5719 u38 38),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2541,(R Z6471 u28 28),Z2541,Z2541⟩,⟨Z3324,(R Z7168 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4764 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1818,Z5891,Z1818,Z1818⟩,⟨(R u49 Z2719 49),Z6699,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3542,(R Z7330 u118 118),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3616,(R Z7422 u85 85),(R u1 Z16 1)⟩,⟨(R u15 Z766 15),Z4866,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1860,Z5966,Z1860,Z1860⟩,⟨(R u127 Z2840 127),(R (R Z6729 u70 70) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z180,Z3823,Z7841,Z180⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R (R Z5161 u38 38) u48 48) u112 112),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2135,(R Z6112 u85 85),Z2135,Z2135⟩,⟨(R u63 Z3035 63),Z6855,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4108 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,(R (R Z5484 u48 48) u112 112),Z1390,Z1390⟩,⟨(R (R (R Z2370 u38 38) u42 42) u48 48),Z6256,(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R (R Z2370 u38 38) u42 42) u48 48)⟩,⟨(R u94 Z3222 94),(R (R Z7036 u70 70) u118 118),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z608,Z4542,Z608,Z608⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5777,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2608 49),Z6556,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3405,(R (R Z7201 u82 82) u85 85),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,(R Z7568 u28 28),(R u1 Z36 1)⟩,⟨Z879,Z4919,Z879,Z879⟩,⟨Z1912,Z6015,Z1912,Z1912⟩,⟨(R u88 Z2903 88),(R (R Z6749 u82 82) u85 85),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z218,Z3866,Z218,Z218⟩,⟨Z1260,(R Z5229 u84 84),Z1260,Z1260⟩,⟨(R u106 Z2179 106),Z6156,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z3093 u28 28),(R Z6888 u70 70),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z488,(R Z4199 u84 84),Z488,Z488⟩,⟨(R Z1445 u84 84),(R (R Z5582 u48 48) u112 112),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6310 u85 85),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3254 127),Z7064,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4608 u38 38) u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1751,(R Z5808 u38 38),Z1751,Z1751⟩,⟨Z2655,Z6591,Z2655,Z2655⟩,⟨Z3458,(R Z7251 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R Z7648 u28 28),(R u1 Z91 1)⟩,⟨Z941,Z5015,Z941,Z941⟩,⟨(R u40 Z1983 40),(R (R Z6036 u70 70) u82 82),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2955 113),Z6775,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3919,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1308,(R (R Z5268 u38 38) u84 84),Z1308,Z1308⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z6187 u28 28) u82 82),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3115,(R Z6919 u70 70),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z530 15),(R Z4251 u84 84),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u94 Z1532 94),(R (R Z5659 u48 48) u112 112),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u113 Z2529 113),Z6416,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3273 63),(R Z7109 u28 28),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4718 u48 48) u112 112),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1788,(R (R Z5859 u48 48) u112 112),Z1788,Z1788⟩,⟨Z2690,Z6664,Z2690,Z2690⟩,⟨Z3510,(R Z7291 u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z139,Z3769,(R (R Z7687 u28 28) u118 118),Z139⟩,⟨Z1038,(R (R Z5053 u48 48) u112 112),Z1038,Z1038⟩,⟨(R (R u40 (R Z2052 u38 38) 40) u48 48),(R Z6088 u70 70),(R (R u40 (R Z2052 u38 38) 40) u48 48),(R (R u40 (R Z2052 u38 38) 40) u48 48)⟩,⟨(R u106 Z2997 106),(R Z6819 u28 28),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4034 u48 48) u112 112),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1356,(R (R (R Z5307 u48 48) u84 84) u112 112),Z1356,Z1356⟩,⟨Z2319,(R Z6224 u82 82),Z2319,Z2319⟩,⟨(R u127 Z3163 127),(R (R Z6978 u28 28) u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z4454 u48 48) u112 112),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5724 u38 38),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2545 49),(R Z6480 u28 28),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3342,(R (R Z7173 u82 82) u85 85),Z3342,Z3342⟩⟩,⟨⟨(R u79 Z746 79),(R Z4773 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 Z1824 40),Z5922,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6704 u118 118),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3559,(R Z7339 u28 28),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R (R Z7428 u28 28) u85 85),(R u65 Z21 65)⟩,⟨(R u79 Z789 79),(R (R (R Z4872 u38 38) u48 48) u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1885,Z5980,Z1885,Z1885⟩,⟨(R u127 Z2849 127),(R Z6733 u85 85),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z189,Z3842,(R Z7851 u118 118),Z189⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5171,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6122 u28 28),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3050 127),Z6870,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4117,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1423,Z5509,Z1423,Z1423⟩,⟨(R u106 Z2381 106),Z6272,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3237 63),(R Z7043 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z612,Z4551,Z612,Z612⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5784 u48 48) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2621 113),(R Z6562 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3417,(R Z7224 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,(R (R Z7576 u28 28) u118 118),(R u1 Z40 1)⟩,⟨Z888,(R (R (R Z4933 u48 48) u84 84) u112 112),Z888,Z888⟩,⟨Z1920,(R Z6022 u118 118),Z1920,Z1920⟩,⟨(R u49 Z2921 49),(R Z6755 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z249,Z3875,Z249,Z249⟩,⟨Z1268,(R Z5241 u84 84),Z1268,Z1268⟩,⟨(R u106 Z2187 106),(R Z6163 u118 118),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R Z3097 u28 28) u44 44),(R (R Z6899 u70 70) u118 118),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4211 u84 84),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1465,(R (R Z5604 u48 48) u112 112),Z1465,Z1465⟩,⟨(R u49 Z2514 49),(R Z6316 u85 85),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3258 127),(R Z7069 u85 85),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z671,(R (R Z4678 u48 48) u112 112),Z671,Z671⟩,⟨(R u106 Z1756 106),(R (R (R Z5813 u38 38) u48 48) u112 112),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2665,Z6599,Z2665,Z2665⟩,⟨Z3464,(R Z7256 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3735,(R Z7656 u28 28),(R u1 Z103 1)⟩,⟨(R Z966 u84 84),Z5019,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2016,(R Z6052 u70 70),Z2016,Z2016⟩,⟨Z2965,(R (R Z6781 u28 28) u85 85),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z340 79),Z3967,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1317,(R Z5275 u84 84),Z1317,Z1317⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6196 u82 82),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3124,(R Z6928 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z543 79),Z4371,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 Z1538 94),(R Z5674 u38 38),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u113 Z2533 113),Z6440,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3299 127),Z7128,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4730,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1798,(R (R Z5869 u48 48) u112 112),Z1798,Z1798⟩,⟨(R Z2697 u84 84),Z6671,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3521,(R Z7297 u85 85),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z149,Z3791,Z7763,Z149⟩,⟨Z1129,(R Z5065 u84 84),Z1129,Z1129⟩,⟨Z2083,(R (R Z6095 u70 70) u118 118),Z2083,Z2083⟩,⟨(R u106 Z3005 106),(R Z6825 u28 28),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z411 1),Z4050,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1364 u28 28),(R Z5312 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2330,(R (R Z6228 u82 82) u118 118),Z2330,Z2330⟩,⟨Z3175,(R Z6992 u70 70),Z3175,Z3175⟩⟩,⟨⟨Z593,Z4466,Z593,Z593⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5747 u48 48) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2549 49),(R (R Z6488 u28 28) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3353,(R Z7182 u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z750 79),(R Z4782 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1831 40),(R Z5947 u118 118),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6710 u118 118),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3575,(R Z7360 u118 118),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R (R Z7433 u28 28) u85 85),(R u65 Z25 65)⟩,⟨Z811,(R (R Z4879 u48 48) u112 112),Z811,Z811⟩,⟨(R Z1894 u38 38),Z5991,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2859,Z6739,Z2859,Z2859⟩⟩,⟨⟨(R Z193 u84 84),Z3849,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1235,(R (R Z5188 u48 48) u112 112),Z1235,Z1235⟩,⟨(R u106 Z2171 106),Z6132,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3061 127),Z6878,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z470,Z4138,Z470,Z470⟩,⟨Z1430,(R (R Z5538 u48 48) u112 112),Z1430,Z1430⟩,⟨(R u106 Z2392 106),Z6284,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3244 63),(R Z7050 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4574 u48 48) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1712,(R (R (R Z5792 u38 38) u48 48) u112 112),Z1712,Z1712⟩,⟨(R u113 Z2632 113),Z6567,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3432,(R (R Z7229 u28 28) u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3694,(R Z7595 u118 118),(R u1 Z44 1)⟩,⟨Z923,(R (R Z4975 u48 48) u112 112),Z923,Z923⟩,⟨(R (R Z1971 u104 104) u118 118),Z6026,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u49 Z2930 49),(R Z6761 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3880,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1283,(R (R (R Z5254 u48 48) u84 84) u112 112),Z1283,Z1283⟩,⟨(R Z2210 u44 44),(R Z6170 u82 82),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3106,(R (R Z6904 u70 70) u82 82),Z3106,Z3106⟩⟩,⟨⟨Z506,(R Z4224 u84 84),Z506,Z506⟩,⟨(R u94 Z1480 94),(R (R Z5613 u48 48) u112 112),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2518 49),(R Z6340 u85 85),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3262 127),(R Z7081 u85 85),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z684,Z4686,Z684,Z684⟩,⟨Z1765,(R (R Z5824 u48 48) u112 112),Z1765,Z1765⟩,⟨Z2670,Z6619,Z2670,Z2670⟩,⟨Z3489,(R Z7264 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3743,(R Z7664 u28 28),(R u65 Z116 65)⟩,⟨Z974,(R Z5027 u38 38),Z974,Z974⟩,⟨(R Z2027 u104 104),(R Z6063 u70 70),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2978,(R Z6789 u85 85),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z346 79),(R Z3984 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1324,(R (R (R (R Z5281 u38 38) u48 48) u84 84) u112 112),Z1324,Z1324⟩,⟨(R (R u108 Z2293 108) u112 112),(R Z6204 u82 82),(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨(R u63 Z3128 63),(R (R (R Z6934 u28 28) u70 70) u85 85),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4390,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R (R Z5713 u48 48) u112 112),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u113 Z2537 113),(R Z6454 u28 28),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,(R Z7143 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4747 u48 48) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1813,(R Z5879 u70 70),Z1813,Z1813⟩,⟨(R u49 Z2706 49),Z6692,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3536,Z7322,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z161,Z3800,Z7793,Z161⟩,⟨(R Z1154 u24 24),(R Z5071 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2104 u42 42),(R Z6100 u70 70),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3010 106),Z6839,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z421 1),Z4070,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1371,(R Z5455 u38 38),Z1371,Z1371⟩,⟨Z2342,(R Z6234 u85 85),Z2342,Z2342⟩,⟨Z3194,(R Z7000 u70 70),Z3194,Z3194⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4500 u48 48) u112 112),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),(R Z5753 u38 38),(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨(R u113 Z2570 113),Z6535,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3365,(R Z7187 u82 82),Z3365,Z3365⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4834 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u108 Z1846 108),Z5957,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u63 Z2811 63),(R (R Z6714 u70 70) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3591,Z7392,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34137 ok34137)
