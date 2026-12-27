import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1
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
private def s29388 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (node (lf 4362346513) (lf 9150449837458353291292) (lf 4362346513) (lf 4362346513)) (node (lf 761869) (lf 1098983323848310826) (lf 761869) (lf 761869)) (node (lf 1990771) (lf 8707664924895688933396) (lf 1990771) (lf 1990771))) (node (node (lf 11476885643) (lf 1135014318145765392) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122137102) (lf 7084387493895012302902) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832804051) (lf 1098983325056270396) (lf 14832804051) (lf 14832804051)) (node (lf 17249018041) (lf 6936777505910978658346) (lf 17249018041) (lf 17249018041))) (node (node (lf 12013707411) (lf 981897981551394894) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 131956025983066) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053766869) (lf 8560036922513145774088) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056439) (lf 7748524321546269409330) (lf 2056439) (lf 2056439))) (node (node (lf 10537361547) (lf 954846689523728408) (lf 10537361547) (lf 10537361547)) (node (lf 516151) (lf 909832137485139980) (lf 516151) (lf 516151)) (node (lf 1925227) (lf 7305712370893166362636) (lf 1925227) (lf 1925227)) (node (lf 3424553) (lf 8707854105766852788298) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1409359877) (lf 3211631) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 837765192095219752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113813078204559) (lf 127550328922160) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867123) (lf 8707773011286746021908) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3154255887) (lf 963877533110681628) (lf 3154255887) (lf 3154255887)) (node (lf 62126769446953) (lf 8043744286519220420662) (lf 62126769446953) (lf 62126769446953)) (node (lf 16577650899) (lf 1098989372571549770) (lf 16577650899) (lf 16577650899)) (node (lf 16846250203) (lf 891813885987192880) (lf 16846250203) (lf 16846250203))) (node (node (lf 86321931657363) (lf 5756068777307456864272) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416639129) (lf 9298140915524447191126) (lf 12416639129) (lf 12416639129)) (node (lf 2105553) (lf 7674647250169005228040) (lf 2105553) (lf 2105553)) (node (lf 17249050817) (lf 9003074055346641010738) (lf 17249050817) (lf 17249050817))) (node (node (lf 85837127537679366701088780) (lf 102264782405656) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9445602264933595545760) (lf 860280997248581652) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13429788193594314408036) (lf 7674755338759085572108) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359035))) (node (node (node (lf 13355835527) (lf 3424633) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 1135009369000722472) (lf 57727112241161) (lf 57727112241161)) (node (lf 132505178595473) (lf 1062954527366152242) (lf 132505178595473) (lf 132505178595473)) (node (lf 2023543) (lf 9003074038853966594068) (lf 2023543) (lf 2023543))) (node (node (lf 44531361898509) (lf 963877534318641198) (lf 44531361898509) (lf 44531361898509)) (node (lf 102816619585683) (lf 9298276008120105762874) (lf 102816619585683) (lf 102816619585683)) (node (lf 50033349713947) (lf 1098999268176199772) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067245805) (lf 990900775847247920) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159239) (lf 1134986279256391696) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109979) (lf 765686709819359240) (lf 138001260109979) (lf 138001260109979)) (node (lf 860261) (lf 8707773004689676255240) (lf 860261) (lf 860261)) (node (lf 3227913) (lf 8560280143281303289912) (lf 3227913) (lf 3227913))) (node (node (lf 6936696433977169445004) (lf 7822347312344609701912) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 127007486173319) (lf 990873288258060308) (lf 127007486173319) (lf 127007486173319)) (node (lf 16175194287) (lf 9003056020057410568204) (lf 16175194287) (lf 16175194287)) (lf 3195205))) (node (node (node (lf 83572548509830) (lf 3506559) (lf 83572548509830) (lf 83572548509830)) (node (lf 1053944579064422538) (lf 1135023662652096552) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8929206034056162730178) (lf 1062950674377728056) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2039929) (lf 8560136018197622521894) (lf 2039929) (lf 2039929))) (node (node (lf 114908697043081) (lf 981891933633462330) (lf 114908697043081) (lf 114908697043081)) (node (lf 2007189) (lf 9298276011418640646208) (lf 2007189) (lf 2007189)) (node (lf 1126020867820175514) (lf 8559919828922833928200) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 9335178535360133824700) (lf 1062964968028782640) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10268893321) (lf 131951059927056) (lf 10268893321) (lf 10268893321)) (node (lf 16980091067) (lf 1098983321566609416) (lf 16980091067) (lf 16980091067)) (node (lf 16040911015) (lf 8117234002149041668108) (lf 16040911015) (lf 16040911015)) (node (lf 3375385) (lf 8707854098070271393852) (lf 3375385) (lf 3375385))) (node (node (lf 1319067) (lf 95667980976156) (lf 1319067) (lf 1319067)) (node (lf 1053962173398212802) (lf 1062954526560845862) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 111225898279995991998988336) (lf 828743699055116308) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3490127)))) (node (node (node (node (lf 90119) (lf 3260771) (lf 90119) (lf 90119)) (node (lf 1319069) (lf 117658213859356) (lf 1319069) (lf 1319069)) (node (lf 1695823) (lf 105015977410608) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 8117396136133673811988) (lf 7718199347) (lf 7718199347))) (node (node (lf 1155085) (lf 878307490654584856) (lf 1155085) (lf 1155085)) (node (lf 855780147877691534) (lf 8043645207327418089526) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510330785941) (lf 1044943972181205062) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615731) (lf 8707709972986590625834) (lf 8389615731) (lf 8389615731))) (node (node (lf 12013756563) (lf 963886881576763476) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558553) (lf 138554572243056) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832803997) (lf 801715503818473480) (lf 14832803997) (lf 14832803997)) (node (lf 2023615) (lf 8707773027779420438578) (lf 2023615) (lf 2023615))) (node (node (lf 14698111123) (lf 7084333434206809341976) (lf 14698111123) (lf 14698111123)) (node (lf 1564855) (lf 945860934504169484) (lf 1564855) (lf 1564855)) (node (lf 16040960235) (lf 7674674273965792755724) (lf 16040960235) (lf 16040960235)) (node (lf 3359023) (lf 9002956978249003581520) (lf 3359023) (lf 3359023)))) (node (node (node (lf 172037) (lf 3457393) (lf 172037) (lf 172037)) (node (lf 127005338427527) (lf 1116988373152940072) (lf 127005338427527) (lf 127005338427527)) (node (lf 936862535504150670) (lf 134148203995184) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 13724918087124272316500) (lf 8560226080294565445652) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5301985295) (lf 107214061027368) (lf 5301985295) (lf 5301985295)) (node (lf 32439284424723) (lf 8855301948771138011194) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804116164807) (lf 1044949469739343952) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072701) (lf 990893079265738800) (lf 2072701) (lf 2072701))) (node (node (lf 14295441557) (lf 6862891436130552741904) (lf 14295441557) (lf 14295441557)) (node (lf 16711688377) (lf 105015306608690) (lf 16711688377) (lf 16711688377)) (node (lf 942183) (lf 9002812823478508863496) (lf 942183) (lf 942183)) (node (lf 2105585) (lf 8560136028093227171896) (lf 2105585) (lf 2105585))) (node (node (lf 85837127663781805736230924) (lf 7822284261949826400280) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1663171) (lf 801722103908155412) (lf 1663171) (lf 1663171)) (node (lf 16980517101) (lf 8707773006888699510796) (lf 16980517101) (lf 16980517101)) (lf 3522875))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999369) (lf 1116998268757737512) (lf 57728185999369) (lf 57728185999369)) (node (lf 50033618231379) (lf 891817741928415288) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147447) (lf 846767993437683750) (lf 8121147447) (lf 8121147447))) (node (node (lf 44533509398541) (lf 878304194132918326) (lf 44533509398541) (lf 44533509398541)) (node (lf 1548467) (lf 119859653066816) (lf 1548467) (lf 1548467)) (node (lf 138003542139091) (lf 1099005865245966440) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719085) (lf 945866977925742640) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1253401) (lf 7822203192758487072784) (lf 1253401) (lf 1253401)) (node (lf 9224227824150619963546) (lf 860288693024784392) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892455) (lf 8560235080896750436360) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 9003074058645175894072) (lf 3244301) (lf 3244301))) (node (node (lf 8117414155484147122316) (lf 9298113859841822457880) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035941177349128326) (lf 1062930883168428052) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911023) (lf 8707610881700160389140) (lf 16040911023) (lf 16040911023)) (lf 3342661))) (node (node (node (lf 10201727113) (lf 117660831105059) (lf 10201727113) (lf 10201727113)) (node (lf 15906201741) (lf 102266258800686) (lf 15906201741) (lf 15906201741)) (node (lf 8929206034056095482002) (lf 909830485197799484) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872496543863466164280) (lf 9002947947960004640806) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7674566190327676371080) (lf 1080971125838446656) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 93694038668630720082395158) (lf 131955220676686) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718605909) (lf 666607514862911496) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056879) (lf 1098999263142838320) (lf 1056879) (lf 1056879))) (node (node (lf 10268876937) (lf 7896161305839299887120) (lf 10268876937) (lf 10268876937)) (node (lf 1581245) (lf 860278797688422412) (lf 1581245) (lf 1581245)) (node (lf 9076870068535266164902) (lf 6789149493632830849036) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 7748542346939895201862) (lf 3391773) (lf 3391773))) (node (node (lf 1269911) (lf 7084369465202851627036) (lf 1269911) (lf 1269911)) (node (lf 8634058124478159274122) (lf 105014769352746) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192107217) (lf 936830091722620948) (lf 132507192107217) (lf 132507192107217)) (lf 3195219)))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 1138823) (lf 1138823)) (node (lf 12953329809) (lf 138548935098396) (lf 12953329809) (lf 12953329809)) (node (lf 100949364644900102929465358) (lf 114354578513968) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 8117414150532183326740) (lf 16443662515) (lf 16443662515))) (node (node (lf 86321394720907) (lf 981891931351760920) (lf 86321394720907) (lf 86321394720907)) (node (lf 8781505959233624260750) (lf 116560447045686) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443416725) (lf 936859785985917002) (lf 16443416725) (lf 16443416725)) (node (lf 8255266907) (lf 828760191729549360) (lf 8255266907) (lf 8255266907))) (node (node (lf 1220629) (lf 981902379597906006) (lf 1220629) (lf 1220629)) (node (lf 66524279136281) (lf 9150539936938691559502) (lf 66524279136281) (lf 66524279136281)) (node (lf 778331) (lf 936823494652854280) (lf 778331) (lf 778331)) (node (lf 8658067569) (lf 8707800049377184710706) (lf 8658067569) (lf 8658067569))) (node (node (lf 8043618171440365453450) (lf 7084369463003828371480) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96716463925156082222497824) (lf 1044940126306500620) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16040943819) (lf 9002839847275296391180) (lf 16040943819) (lf 16040943819)) (node (lf 3227955) (lf 9003074071839315427408) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2617319431) (lf 3178869) (lf 2617319431) (lf 2617319431)) (node (lf 126455515504774) (lf 12214255656) (lf 126455515504774) (lf 126455515504774)) (node (lf 1712209) (lf 846774592856358962) (lf 1712209) (lf 1712209)) (node (lf 16712114419) (lf 8560235087493820203028) (lf 16712114419) (lf 16712114419))) (node (node (lf 13892722831) (lf 119859854393384) (lf 13892722831) (lf 13892722831)) (node (lf 11289920813158002606098) (lf 117660227125306) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 2040023) (lf 1044950575089516626) (lf 2040023) (lf 2040023)) (node (lf 68727329366109) (lf 909830483788398640) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691192343) (lf 783705503087001616) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 129755190755423) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 8560117987306438590472) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 8117477220718175928376) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230797) (lf 9298023787849274884120) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630279) (lf 846758100181942292) (lf 1630279) (lf 1630279)) (node (lf 7584210991) (lf 8560226075896518934540) (lf 7584210991) (lf 7584210991)) (lf 3375425))) (node (node (node (lf 22541666164741) (lf 3416479) (lf 22541666164741) (lf 22541666164741)) (node (lf 10994736881380318601250) (lf 14362001448) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12470512453668972429395) (lf 936849883938816056) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16712130791) (lf 1044926379994775590) (lf 16712130791) (lf 16712130791))) (node (node (lf 82209907429028706310520840) (lf 954870335600754742) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 16443138197) (lf 7896134310629814681664) (lf 16443138197) (lf 16443138197)) (node (lf 138003542139035) (lf 6124949611188743929864) (lf 138003542139035) (lf 138003542139035)) (node (lf 139104664527069) (lf 1098989367538040880) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 31337759285257) (lf 102264245534736) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311931) (lf 936823495659749384) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449927751) (lf 9003001974662858768392) (lf 7449927751) (lf 7449927751)) (node (lf 3457297) (lf 8707773033276978577468) (lf 3457297) (lf 3457297))) (node (node (lf 270351) (lf 864776894657396764) (lf 270351) (lf 270351)) (node (lf 6107553867) (lf 860285396503117862) (lf 6107553867) (lf 6107553867)) (node (lf 62129856946281) (lf 7453250299084138692628) (lf 62129856946281) (lf 62129856946281)) (lf 3293511))) (node (node (node (lf 2885902347) (lf 878297594512916496) (lf 2885902347) (lf 2885902347)) (node (lf 15906349197) (lf 105564793733166) (lf 15906349197) (lf 15906349197)) (node (lf 51132995624981) (lf 945859282216828988) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130793) (lf 9003056034351061729318) (lf 16712130793) (lf 16712130793))) (node (node (lf 936836693155217544) (lf 14362894422) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 101717107957927) (lf 119860995244116) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 7748299118475156291592) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007711) (lf 9002839868166017318962) (lf 1007711) (lf 1007711))) (node (node (lf 12416393353) (lf 6862891440528599253016) (lf 12416393353) (lf 12416393353)) (node (lf 16980123837) (lf 105012756086796) (lf 16980123837) (lf 16980123837)) (node (lf 13282160193960349040680) (lf 846753699786522636) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3440927) (lf 7748569370736682729546) (lf 3440927) (lf 3440927))) (node (node (lf 1564823) (lf 102265050841116) (lf 1564823) (lf 1564823)) (node (lf 893003) (lf 891806191083634730) (lf 893003) (lf 893003)) (node (lf 141303419347153) (lf 1062930883168043028) (lf 141303419347153) (lf 141303419347153)) (lf 3359063)))) (node (node (node (node (lf 1597579) (lf 3178861) (lf 1597579) (lf 1597579)) (node (lf 352291) (lf 8855419025868775440412) (lf 352291) (lf 352291)) (node (lf 131405666967751) (lf 115455096930352) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315699) (lf 8707754996888236507156) (lf 16846315699) (lf 16846315699))) (node (node (lf 85771571798154) (lf 878304192388087836) (lf 85771571798154) (lf 85771571798154)) (node (lf 35737416622097) (lf 136351656640566) (lf 35737416622097) (lf 35737416622097)) (node (lf 12618104422856248672278) (lf 1044946177043005514) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599003) (lf 1044932977064558640) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182981046451145187346) (lf 1117012567442522202) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 66524279021593) (lf 9298276019115222040654) (lf 66524279021593) (lf 66524279021593)) (node (lf 2105565) (lf 1062924286098276360) (lf 2105565) (lf 2105565)) (node (lf 8657969217) (lf 8560280139982768406578) (lf 8657969217) (lf 8657969217))) (node (node (lf 33537050976269) (lf 8043600154838469885976) (lf 33537050976269) (lf 33537050976269)) (node (lf 96718788228421268019740704) (lf 1098983321835044876) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15772246187) (lf 8560136003903971360780) (lf 15772246187) (lf 15772246187)) (node (lf 3359031) (lf 9003056064037875679324) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134560903) (lf 3342709) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663433) (lf 1135007169977434152) (lf 26940786663433) (lf 26940786663433)) (node (lf 7583965201) (lf 945860937054306354) (lf 7583965201) (lf 7583965201)) (node (lf 16980582645) (lf 8707854076080038838292) (lf 16980582645) (lf 16980582645))) (node (node (lf 13892706439) (lf 878307492130979886) (lf 13892706439) (lf 13892706439)) (node (lf 16308953267) (lf 138550948364346) (lf 16308953267) (lf 16308953267)) (node (lf 1745049) (lf 1098993765584724050) (lf 1745049) (lf 1745049)) (node (lf 114852675792889672658419804) (lf 1044938474622779440) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10268893319) (lf 9664004112) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550665754) (lf 666607518017028104) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990851) (lf 8117414143935113560072) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 8707800052675719594040) (lf 3293443) (lf 3293443))) (node (node (lf 103914654638221) (lf 119856968712216) (lf 103914654638221) (lf 103914654638221)) (node (lf 1468229559387742214) (lf 909808494965243924) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 110620845065368920025317422) (lf 8560280119092047478796) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3506497))) (node (node (node (lf 9740061028098481635332) (lf 3359103) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11745452171) (lf 16912449576) (lf 11745452171) (lf 11745452171)) (node (lf 12470512453668972421138) (lf 990893079467360312) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16577781975) (lf 7674674288259443916838) (lf 16577781975) (lf 16577781975))) (node (node (lf 79724190736521) (lf 1135014320695902262) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443187349) (lf 9150539929242110165056) (lf 16443187349) (lf 16443187349)) (node (lf 138003407790235) (lf 6936606350433440595976) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445872513900345131228) (lf 1062963868517138480) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10330428900450345598984) (lf 113259361976336) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1423205656265465884) (lf 1044909887320743944) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 16577798375) (lf 666609713886167052) (lf 16577798375) (lf 16577798375)) (node (lf 3195157) (lf 8707800054874742849596) (lf 3195157) (lf 3195157))) (node (node (lf 778267) (lf 1080949679992406044) (lf 778267) (lf 778267)) (node (lf 12175328519692063694858) (lf 909818390569893926) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 62129454063665) (lf 8560054943508725055508) (lf 62129454063665) (lf 62129454063665)) (lf 3342667))) (node (node (node (lf 11476770955) (lf 927848735286345744) (lf 11476770955) (lf 11476770955)) (node (lf 61026184060971) (lf 131953073193006) (lf 61026184060971) (lf 61026184060971)) (node (lf 7852499029) (lf 1044938474623066172) (lf 7852499029) (lf 7852499029)) (node (lf 16712114409) (lf 936842186350526506) (lf 16712114409) (lf 16712114409))) (node (node (lf 5570207763) (lf 16644595832) (lf 5570207763) (lf 5570207763)) (node (lf 135801968418983) (lf 119861129461846) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369885) (lf 9002677715489687502856) (lf 8389369885) (lf 8389369885)) (node (lf 2105595) (lf 8117414167024857743410) (lf 2105595) (lf 2105595))) (node (node (lf 6107144219) (lf 783709901133512728) (lf 6107144219) (lf 6107144219)) (node (lf 16980091037) (lf 828739303625916428) (lf 16980091037) (lf 16980091037)) (node (lf 136355549880550) (lf 1044912086343614476) (lf 136355549880550) (lf 136355549880550)) (node (lf 3162407) (lf 9002947967751213940810) (lf 3162407) (lf 3162407))) (node (node (lf 2214830097) (lf 105563585773596) (lf 2214830097) (lf 2214830097)) (node (lf 761937) (lf 1044940128319766570) (lf 761937) (lf 761937)) (node (lf 1085498367919587536) (lf 7674647256766074994708) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3359067))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 90117) (lf 90117)) (node (lf 10805813401) (lf 9298023790048298139676) (lf 10805813401) (lf 10805813401)) (node (lf 892941) (lf 1098971775352168490) (lf 892941) (lf 892941)) (node (lf 7986913395) (lf 9002812830075578630164) (lf 7986913395) (lf 7986913395))) (node (node (lf 13624369291) (lf 107212584583192) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943849737030778894) (lf 9150422830154240180278) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16443416787) (lf 936857580520210502) (lf 16443416787) (lf 16443416787)) (node (lf 16712016057) (lf 8707664936990316838954) (lf 16712016057) (lf 16712016057))) (node (node (lf 14161191059) (lf 1080977173353726030) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 136354072559706) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733455517) (lf 765686706665242632) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056431) (lf 8117459203021131530290) (lf 2056431) (lf 2056431))) (node (node (lf 12550643867) (lf 1080947480969150488) (lf 12550643867) (lf 12550643867)) (node (lf 516143) (lf 909804096918732812) (lf 516143) (lf 516143)) (node (lf 7449976939) (lf 8707664920497642422284) (lf 7449976939) (lf 7449976939)) (node (lf 3162411) (lf 9003002010946742485066) (lf 3162411) (lf 3162411)))) (node (node (node (lf 73733) (lf 3285391) (lf 73733) (lf 73733)) (node (lf 88859811120682653817520134) (lf 864786790262095912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405532717199) (lf 129755190755376) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727597867093) (lf 9002920916466635718676) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301739535) (lf 981891931620196380) (lf 5301739535) (lf 5301739535)) (node (lf 62125695639569) (lf 105565599039546) (lf 62125695639569) (lf 62125695639569)) (node (lf 14430134423) (lf 1098989367538212938) (lf 14430134423) (lf 14430134423)) (node (lf 16846250171) (lf 909828284765110320) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268876947) (lf 7084234350616960499728) (lf 10268876947) (lf 10268876947)) (node (lf 16711622839) (lf 105012488036360) (lf 16711622839) (lf 16711622839)) (node (lf 1712289) (lf 7748434226463977652232) (lf 1712289) (lf 1712289)) (node (lf 17249018097) (lf 7453331383668640809016) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127663781805736280084) (lf 9297996766251510611992) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1153027620231151776) (lf 765693306889125908) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 139104396091627) (lf 7748542315054057996300) (lf 139104396091627) (lf 139104396091627)) (lf 3391803))) (node (node (node (lf 11208417415) (lf 3449251) (lf 11208417415) (lf 11208417415)) (node (lf 31339370061833) (lf 12885426216) (lf 31339370061833) (lf 31339370061833)) (node (lf 16174948497) (lf 1062947375842844722) (lf 16174948497) (lf 16174948497)) (node (lf 8121147507) (lf 9002776811174164250662) (lf 8121147507) (lf 8121147507))) (node (node (lf 26939175854089) (lf 981891932828155950) (lf 26939175854089) (lf 26939175854089)) (node (lf 1089973376620322962) (lf 113262583201856) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 104576584825608357357961242) (lf 1098999263142862940) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245789) (lf 1062958370958917680) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642887) (lf 6862972500923845558288) (lf 14429642887) (lf 14429642887)) (node (lf 7010609527555859234970) (lf 105012487651336) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852630117) (lf 9002920909869565952008) (lf 7852630117) (lf 7852630117)) (node (lf 3260681) (lf 8707854095871248138296) (lf 3260681) (lf 3260681))) (node (node (lf 8117288054694580748428) (lf 7896134288639582126104) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127008023044231) (lf 1044940126843371540) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943823) (lf 9003074034455920082956) (lf 16040943823) (lf 16040943823)) (lf 3227973))) (node (node (node (lf 83572548509830) (lf 3539327) (lf 83572548509830) (lf 83572548509830)) (node (lf 1400973) (lf 1117024657037197352) (lf 1400973) (lf 1400973)) (node (lf 8043744303020015894674) (lf 1098983324787834936) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528440295481) (lf 8560181054193896308774) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 114909770817677) (lf 1116999922454822970) (lf 114909770817677) (lf 114909770817677)) (node (lf 1098981675520901268) (lf 116562057658446) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1126020317460381850) (lf 8707493781512778776584) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9445872510601273245884) (lf 1098993765584617520) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12416393367) (lf 136349106503696) (lf 12416393367) (lf 12416393367)) (node (lf 12685107357) (lf 1098953083654496264) (lf 12685107357) (lf 12685107357)) (node (lf 16577781959) (lf 8559955859918876213260) (lf 16577781959) (lf 16577781959)) (node (lf 3424537) (lf 9003002003250161090620) (lf 3424537) (lf 3424537))) (node (node (lf 1319063) (lf 7822203199355556839452) (lf 1319063) (lf 1319063)) (node (lf 981897982089117834) (lf 1062940778773078054) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 111225898279995991730552880) (lf 846758097833033748) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3539279)))) (node (node (node (node (lf 155655) (lf 3309923) (lf 155655) (lf 155655)) (node (lf 10805780625) (lf 119857237147676) (lf 10805780625) (lf 10805780625)) (node (lf 44535523139655) (lf 108864469516336) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577896691) (lf 8707691946493453205524) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946263563) (lf 13087473688) (lf 1946263563) (lf 1946263563)) (node (lf 1071961176664260774) (lf 9150449851752004452406) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470319253) (lf 1062958370959122502) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389615723) (lf 9002947950159027896362) (lf 8389615723) (lf 8389615723))) (node (node (lf 14161240211) (lf 981901280086278228) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023607) (lf 138555109113976) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353181) (lf 828737101985349640) (lf 16980353181) (lf 16980353181)) (node (lf 1958079) (lf 7748569357542543196210) (lf 1958079) (lf 1958079))) (node (node (lf 12550627467) (lf 95667712540696) (lf 12550627467) (lf 12550627467)) (node (lf 1564847) (lf 945832893937762316) (lf 1564847) (lf 1564847)) (node (lf 16846266603) (lf 8117396131735627300876) (lf 16846266603) (lf 16846266603)) (node (lf 3440943) (lf 8707854109065387671632) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 127005875298439) (lf 1135002771930857512) (lf 127005875298439) (lf 127005875298439)) (node (lf 1071971074416656526) (lf 860288695843356722) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 13724936101522781798484) (lf 8707800032884510294036) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9731956875) (lf 107214597963816) (lf 9731956875) (lf 9731956875)) (node (lf 63225878470707) (lf 9150449853951027707962) (lf 63225878470707) (lf 63225878470707)) (node (lf 1108003719927611542) (lf 1062963868517261392) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727732084845) (lf 1044936275599491120) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14295474325) (lf 7084252365015470014480) (lf 14295474325) (lf 14295474325)) (node (lf 16711622809) (lf 105015709261880) (lf 16711622809) (lf 16711622809)) (node (lf 942187) (lf 6936804508817045258248) (lf 942187) (lf 942187)) (node (lf 17248952513) (lf 8707709980683172020280) (lf 17248952513) (lf 17248952513))) (node (node (lf 86322065875085) (lf 8043645190834743672856) (lf 86322065875085) (lf 86322065875085)) (node (lf 1728707) (lf 860288693830090772) (lf 1728707) (lf 1728707)) (node (lf 138554573168874) (lf 9002920912068589207564) (lf 138554573168874) (lf 138554573168874)) (lf 3178813))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678582280) (lf 1135012667535654952) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 47834460741651) (lf 891813887665029176) (lf 47834460741651) (lf 47834460741651)) (node (lf 7986896983) (lf 891803990382477350) (lf 7986896983) (lf 7986896983))) (node (node (lf 26940249612297) (lf 878307492667850806) (lf 26940249612297) (lf 26940249612297)) (node (lf 16443220147) (lf 131954281152576) (lf 16443220147) (lf 16443220147)) (node (lf 121510733439131) (lf 1099008064269221996) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719069) (lf 990902974870536240) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 13745439023113) (lf 9297942718657935556624) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227823600260169882) (lf 860290892048072712) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449944167) (lf 8707809033486695284744) (lf 7449944167) (lf 7449944167)) (node (lf 3375377) (lf 9002902924058358759484) (lf 3375377) (lf 3375377))) (node (node (lf 8117414157133615890572) (lf 8043744270026546003992) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1035945575395639430) (lf 1098983322371915796) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040714415) (lf 9002758786880050085908) (lf 16040714415) (lf 16040714415)) (lf 3162439))) (node (node (node (lf 1138699) (lf 878285499884830736) (lf 1138699) (lf 1138699)) (node (lf 1548429) (lf 7822257252446690033710) (lf 1548429) (lf 1548429)) (node (lf 1744981) (lf 936853738470637628) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259417144) (lf 8560235097389424853030) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 936828446616682632) (lf 1116999922857476160) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730989123407855654) (lf 136353267253326) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398294557) (lf 6567707497755597504520) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056863) (lf 1062977062656868400) (lf 1056863) (lf 1056863))) (node (node (lf 12416393365) (lf 8855391997673941401616) (lf 12416393365) (lf 12416393365)) (node (lf 12953559197) (lf 747674510333100044) (lf 12953559197) (lf 12953559197)) (node (lf 1908841) (lf 8560036924712169029644) (lf 1908841) (lf 1908841)) (node (lf 3490077) (lf 9002920943954426413126) (lf 3490077) (lf 3490077))) (node (node (lf 1269903) (lf 100066027552796) (lf 1269903) (lf 1269903)) (node (lf 663627) (lf 860285396771553322) (lf 663627) (lf 663627)) (node (lf 132507192074449) (lf 945837291111579668) (lf 132507192074449) (lf 132507192074449)) (lf 3277139)))) (node (node (node (node (lf 1204359) (lf 3260777) (lf 1204359) (lf 1204359)) (node (lf 1319057) (lf 7896134290838605381660) (lf 1319057) (lf 1319057)) (node (lf 114912858300615) (lf 114362027737136) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880275) (lf 8560136008302017871892) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940491) (lf 1116999920173121560) (lf 9731940491) (lf 9731940491)) (node (lf 35737416622121) (lf 117659958689846) (lf 35737416622121) (lf 35737416622121)) (node (lf 1098999269653364884) (lf 936859779543466058) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8255135803) (lf 846774590507466800) (lf 8255135803) (lf 8255135803))) (node (node (lf 15944596496403) (lf 1080981571400237142) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953443865) (lf 9298113889528636407886) (lf 35737953443865) (lf 35737953443865)) (node (lf 778327) (lf 945830694041813000) (lf 778327) (lf 778327)) (node (lf 8658067521) (lf 9002947954557074407474) (lf 8658067521) (lf 8658067521))) (node (node (lf 1286173) (lf 100065759117336) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288241712) (lf 1044912086343999500) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040943787) (lf 7453331359479384997900) (lf 16040943787) (lf 16040943787)) (node (lf 3277107) (lf 9003002015344788996178) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4764803079) (lf 3195253) (lf 4764803079) (lf 4764803079)) (node (lf 126456052375686) (lf 954863182198259752) (lf 126456052375686) (lf 126456052375686)) (node (lf 7583965263) (lf 891817741525762098) (lf 7583965263) (lf 7583965263)) (node (lf 139104664576213) (lf 8707809040083765051412) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11745222795) (lf 131954482479144) (lf 11745222795) (lf 11745222795)) (node (lf 11289920815357025861650) (lf 119859250413626) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1761433) (lf 1044950569250971730) (lf 1761433) (lf 1761433)) (node (lf 68727329366077) (lf 936852081955274800) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838675991) (lf 819734300642836496) (lf 5838675991) (lf 5838675991)) (node (lf 33539064487979) (lf 860264503768612872) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892547) (lf 8707691939896383438856) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 8707773031077955321912) (lf 3195139) (lf 3195139))) (node (node (lf 121508719730843) (lf 113259898847256) (lf 121508719730843) (lf 121508719730843)) (node (lf 1468229559387799623) (lf 891817739512496148) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 7449960527) (lf 8707800028486463782924) (lf 7449960527) (lf 7449960527)) (lf 3408193))) (node (node (node (lf 22541666230281) (lf 3441021) (lf 22541666230281) (lf 22541666230281)) (node (lf 10994736874783047434250) (lf 14630469672) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12470404365078758055954) (lf 945860937456959544) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16712130743) (lf 1098969576328527910) (lf 16712130743) (lf 16712130743))) (node (node (lf 82209907429036952849072140) (lf 963877534855512118) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1548473) (lf 9298086860234290741312) (lf 1548473) (lf 1548473)) (node (lf 138003407855819) (lf 630578717843881992) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664527037) (lf 945870276460675120) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 31338296188937) (lf 105562780467216) (lf 31338296188937) (lf 31338296188937)) (node (lf 68723570860061) (lf 945830694914506760) (lf 68723570860061) (lf 68723570860061)) (node (lf 7986798663) (lf 8707908112678497615880) (lf 7986798663) (lf 7986798663)) (node (lf 3490065) (lf 9002920938456868274236) (lf 3490065) (lf 3490065))) (node (node (lf 778273) (lf 10469310492) (lf 778273) (lf 778273)) (node (lf 7181295691) (lf 860288695038050342) (lf 7181295691) (lf 7181295691)) (node (lf 62129722695761) (lf 7674611227969055965204) (lf 62129722695761) (lf 62129722695761)) (lf 3342663))) (node (node (node (lf 5033517067) (lf 878307490117713936) (lf 5033517067) (lf 5033517067)) (node (lf 129754989936780) (lf 7822284274044454305838) (lf 129754989936780) (lf 129754989936780)) (node (lf 7852433491) (lf 990896933999181884) (lf 7852433491) (lf 7852433491)) (node (lf 136905775456441) (lf 9003074048749571244070) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1204243) (lf 14631329882) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 131955623329876) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369941) (lf 8117233999950018412552) (lf 8389369941) (lf 8389369941)) (node (lf 974959) (lf 7305757427780161077298) (lf 974959) (lf 974959))) (node (node (lf 6789122479188201341064) (lf 7084252369413516525592) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 139101174472861) (lf 76972189679628) (lf 139101174472861) (lf 139101174472861)) (node (lf 13282196222757368004648) (lf 909804095509233676) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3473695) (lf 8117504252211544850506) (lf 3473695) (lf 3473695))) (node (node (lf 1564815) (lf 7822257242551085383708) (lf 1564815) (lf 1564815)) (node (lf 614413) (lf 909820589593149482) (lf 614413) (lf 614413)) (node (lf 141303419314385) (lf 1098959680723877908) (lf 141303419314385) (lf 141303419314385)) (lf 3408215)))) (node (node (node (node (lf 1597587) (lf 3244397) (lf 1597587) (lf 1597587)) (node (lf 417827) (lf 9298239962830412316700) (lf 417827) (lf 417827)) (node (lf 114912858267791) (lf 120959097602096) (lf 114912858267791) (lf 114912858267791)) (node (lf 16309182643) (lf 9002902902068126203924) (lf 16309182643) (lf 16309182643))) (node (node (lf 1171471) (lf 13087506460) (lf 1171471) (lf 1171471)) (node (lf 62126769446959) (lf 138550679928886) (lf 62126769446959) (lf 62126769446959)) (node (lf 12618104422856248573974) (lf 1044946171204460618) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980598971) (lf 1062947375842476080) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182981044251920580612) (lf 1135026965952036954) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11511056563710617518104) (lf 8855401042256591503444) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1810593) (lf 1098953083654111240) (lf 1810593) (lf 1810593)) (node (lf 17249050873) (lf 8707854092572713254962) (lf 17249050873) (lf 17249050873))) (node (node (lf 51129237020685) (lf 9150404799263056248856) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557171361) (lf 1098955282677751820) (lf 106115557171361) (lf 106115557171361)) (node (lf 9224444023324234301610) (lf 8707709956493916209164) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424567) (lf 9003074078436385194076) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128487) (lf 864793387331960872) (lf 57727649128487) (lf 57727649128487)) (node (lf 1513271052884099088) (lf 990889780932476978) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16712114389) (lf 9003001981259928535060) (lf 16712114389) (lf 16712114389))) (node (node (lf 13892968591) (lf 13087653934) (lf 13892968591) (lf 13892968591)) (node (lf 12550824083) (lf 9298113878533520130106) (lf 12550824083) (lf 12550824083)) (node (lf 2039961) (lf 1044956072647655516) (lf 2039961) (lf 2039961)) (node (lf 114852675792889672658288700) (lf 1062952873400696880) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282175639) (lf 954842291477217296) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124558541550600218) (lf 860278797419986952) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 133056612319426) (lf 8707709954294892953608) (lf 133056612319426) (lf 133056612319426)) (node (lf 3326211) (lf 9002947957855609290808) (lf 3326211) (lf 3326211))) (node (node (lf 121506840682637) (lf 131951596797976) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736550504854511622) (lf 936830092729516052) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16175194347) (lf 8707854071681992327180) (lf 16175194347) (lf 16175194347)) (lf 3522881))) (node (node (node (lf 9740061028098951421958) (lf 3383707) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 15772016811) (lf 1117005965339246632) (lf 15772016811) (lf 15772016811)) (node (lf 120410953392339) (lf 1044940129259290680) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577781943) (lf 8117396146029278461990) (lf 16577781943) (lf 16577781943))) (node (node (lf 114908697059469) (lf 13087752250) (lf 114908697059469) (lf 114908697059469)) (node (lf 1548437) (lf 9298113881832055013440) (lf 1548437) (lf 1548437)) (node (lf 1126020867820241098) (lf 7453115184498247565320) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 9445872513900345131196) (lf 1098992666072973360) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10330428900450345582600) (lf 116557896908816) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12953559227) (lf 1062954524547579912) (lf 12953559227) (lf 12953559227)) (node (lf 15638257863) (lf 6789068428839538032652) (lf 15638257863) (lf 15638257863)) (node (lf 3277077) (lf 9002947960054632546364) (lf 3277077) (lf 3277077))) (node (node (lf 188431) (lf 1134992876326158364) (lf 188431) (lf 188431)) (node (lf 129207314800843) (lf 936839988334166054) (lf 129207314800843) (lf 129207314800843)) (node (lf 111225898279995991999184976) (lf 8707628896098669903892) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3391821))) (node (node (node (lf 13624254603) (lf 954870333050617872) (lf 13624254603) (lf 13624254603)) (node (lf 25841409253391) (lf 138550143057966) (lf 25841409253391) (lf 25841409253391)) (node (lf 6241820693) (lf 1062952873400721468) (lf 6241820693) (lf 6241820693)) (node (lf 16712114361) (lf 990885382684278826) (lf 16712114361) (lf 16712114361))) (node (node (lf 5570453523) (lf 16913031292) (lf 5570453523) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 131955757547606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853205) (lf 747672308155727880) (lf 14832853205) (lf 14832853205)) (node (lf 2105591) (lf 8707709977384637136946) (lf 2105591) (lf 2105591))) (node (node (lf 3959644179) (lf 819738698689347608) (lf 3959644179) (lf 3959644179)) (node (lf 16980091037) (lf 860290892316508172) (lf 16980091037) (lf 16980091037)) (node (lf 16108036326) (lf 1062926485121531916) (lf 16108036326) (lf 16108036326)) (node (lf 3211559) (lf 8117513259410799607882) (lf 3211559) (lf 3211559))) (node (node (lf 4362346525) (lf 7600923335263932383260) (lf 4362346525) (lf 4362346525)) (node (lf 893009) (lf 1044928579018416170) (lf 893009) (lf 893009)) (node (lf 1153054011731837136) (lf 7748434233061047418900) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3391835))))) (node (node (node (node (node (lf 155653) (lf 3162467) (lf 155653) (lf 155653)) (node (lf 10805813393) (lf 113260167282716) (lf 10805813393) (lf 10805813393)) (node (lf 7315628045) (lf 105015306240048) (lf 7315628045) (lf 7315628045)) (node (lf 7852679251) (lf 7674674278363839266836) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624500363) (lf 878301993096364056) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 105565330604086) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916693) (lf 990900776048754758) (lf 14295916693) (lf 14295916693)) (node (lf 9445854497302812360888) (lf 7453313361573549899818) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12013723795) (lf 1117005970372755534) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 138553095848026) (lf 1515577) (lf 1515577)) (node (lf 139103053766813) (lf 8707628889501600137224) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056383) (lf 8707755013380910923826) (lf 2056383) (lf 2056383))) (node (node (lf 14698127515) (lf 1116976278524985368) (lf 14698127515) (lf 14698127515)) (node (lf 1581247) (lf 936853735249412108) (lf 1581247) (lf 1581247)) (node (lf 7315742763) (lf 9002812825677532119052) (lf 7315742763) (lf 7315742763)) (node (lf 3244331) (lf 9003056054142271029322) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 3375473) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360903) (lf 11677319208) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532684431) (lf 129749620613168) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724936103172250681444) (lf 7748569341049868779540) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301723147) (lf 1080971123422527516) (lf 5301723147) (lf 5301723147)) (node (lf 62126769446929) (lf 7600923351756606799930) (lf 62126769446929) (lf 62126769446929)) (node (lf 16577650887) (lf 945870277333106768) (lf 16577650887) (lf 16577650887)) (node (lf 16846119099) (lf 936849882931986480) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537312403) (lf 83572547584016) (lf 10537312403) (lf 10537312403)) (node (lf 136901614297241) (lf 105012756471820) (lf 136901614297241) (lf 136901614297241)) (node (lf 140752254009504) (lf 8117369107938839773192) (lf 140752254009504) (lf 140752254009504)) (node (lf 2105593) (lf 7674692312553558081592) (lf 2105593) (lf 2105593))) (node (node (lf 85837127663781805736280076) (lf 105563317338136) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231119008) (lf 105013292957716) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175177963) (lf 8117477196528920117260) (lf 16175177963) (lf 16175177963)) (lf 3440955))) (node (node (node (lf 13355901063) (lf 3506553) (lf 13355901063) (lf 13355901063)) (node (lf 57728186064937) (lf 954868679756480552) (lf 57728186064937) (lf 57728186064937)) (node (lf 131955422773392) (lf 1098983324385181746) (lf 131955422773392) (lf 131955422773392)) (node (lf 8121147495) (lf 801731996492890150) (lf 8121147495) (lf 8121147495))) (node (node (lf 26939175837705) (lf 1080971124630487086) (lf 26939175837705) (lf 26939175837705)) (node (lf 12685090995) (lf 116561118134336) (lf 12685090995) (lf 12685090995)) (node (lf 104576584825608357357895706) (lf 1062977068226936936) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245757) (lf 1098987168514752560) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14429905047) (lf 7084333429808762830864) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029098) (lf 74773166424072) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 893029) (lf 9002947931467330224136) (lf 893029) (lf 893029)) (node (lf 3293449) (lf 9003002001051137835064) (lf 3293449) (lf 3293449))) (node (node (lf 8117414157133615939732) (lf 9150512885654113337368) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1035945575865442498) (lf 1044916484390510612) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943791) (lf 747678905225494548) (lf 16040943791) (lf 16040943791)) (lf 3260741))) (node (node (node (lf 9664798854) (lf 107214597963811) (lf 9664798854) (lf 9664798854)) (node (lf 1941675) (lf 1135039055815114792) (lf 1941675) (lf 1941675)) (node (lf 8929188018558074372242) (lf 1098979471933562936) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528306077753) (lf 9002920926362240368678) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 114909770817673) (lf 1135014320964337722) (lf 114909770817673) (lf 114909770817673)) (node (lf 1499191) (lf 117661569302606) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 9002641686692668473352) (lf 1810525) (lf 1810525)) (node (lf 1056891) (lf 1044956066809086000) (lf 1056891) (lf 1056891))) (node (node (lf 88520954912905) (lf 138548129792016) (lf 88520954912905) (lf 88520954912905)) (node (lf 16980091067) (lf 860268902083624972) (lf 16980091067) (lf 16980091067)) (node (lf 16577781927) (lf 8707529812508821061644) (lf 16577781927) (lf 16577781927)) (node (lf 3490073) (lf 8707908141265799938108) (lf 3490073) (lf 3490073))) (node (node (lf 1319055) (lf 8043564128240474112028) (lf 1319055) (lf 1319055)) (node (lf 1053955576127045770) (lf 1098983323579875366) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 111225898279994892218925104) (lf 891794094777827348) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3211601)))) (node (node (node (node (lf 155659) (lf 3342691) (lf 155659) (lf 155659)) (node (lf 12953329817) (lf 131951865233436) (lf 12953329817) (lf 12953329817)) (node (lf 61028331806791) (lf 108858027065392) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846332147) (lf 9002839851673342902292) (lf 16846332147) (lf 16846332147))) (node (node (lf 1946296333) (lf 927848735823216664) (lf 1946296333) (lf 1946296333)) (node (lf 1071961176664260750) (lf 9298023804341949300790) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443482325) (lf 1098987173548294214) (lf 16443482325) (lf 16443482325)) (node (lf 8389615707) (lf 9003001993354556440618) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161436819) (lf 1080980471888609364) (lf 14161436819) (lf 14161436819)) (node (lf 31339772715033) (lf 7896161339924160348238) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103053717661) (lf 846751500763267080) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153058960071049406) (lf 8117504239017405317170) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 14698111115) (lf 8855220865286147522584) (lf 14698111115) (lf 14698111115)) (node (lf 1581121) (lf 990896930777956364) (lf 1581121) (lf 1581121)) (node (lf 15906726091) (lf 8560117989505461846028) (lf 15906726091) (lf 15906726091)) (node (lf 3506479) (lf 8707908152260916215888) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1006706695) (lf 3506545) (lf 1006706695) (lf 1006706695)) (node (lf 100067236438150) (lf 837769590141796392) (lf 100067236438150) (lf 100067236438150)) (node (lf 1071971074416623758) (lf 846774590708875314) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 13724936103172250566740) (lf 9002947938064399990804) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 9731956871) (lf 107215269134376) (lf 9731956871) (lf 9731956871)) (node (lf 11289668611578869858322) (lf 9298023806540972556346) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1761493) (lf 1098992666073096272) (lf 1761493) (lf 1761493)) (node (lf 68727732084797) (lf 1062950674377408560) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 954848893111279762) (lf 85771570872336) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 136902151184537) (lf 115461539487826) (lf 136902151184537) (lf 136902151184537)) (node (lf 13060808272824844976162) (lf 7674674271766769500168) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 2105537) (lf 9002857885863061717048) (lf 2105537) (lf 2105537))) (node (node (lf 121506572230805) (lf 8855301930079440338968) (lf 121506572230805) (lf 121506572230805)) (node (lf 827477) (lf 828743701672427540) (lf 827477) (lf 827477)) (node (lf 1957999) (lf 7748569336651822268428) (lf 1957999) (lf 1957999)) (lf 3326269))) (node (node (node (lf 13745036271623) (lf 3375485) (lf 13745036271623) (lf 13745036271623)) (node (lf 1400875) (lf 13825065000) (lf 1400875) (lf 1400875)) (node (lf 63228026216531) (lf 909832140437930040) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986667575) (lf 936839987327270950) (lf 7986667575) (lf 7986667575))) (node (node (lf 44533509398537) (lf 13087719478) (lf 44533509398537) (lf 44533509398537)) (node (lf 1466517) (lf 136352327729216) (lf 1466517) (lf 1466517)) (node (lf 138003542139083) (lf 1099008059235991647) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719037) (lf 1044946171204288560) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 31337759301641) (lf 100065222246416) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548349) (lf 891787499385962504) (lf 1548349) (lf 1548349)) (node (lf 7047274567) (lf 9002956938666584981512) (lf 7047274567) (lf 7047274567)) (node (lf 3408145) (lf 7674755365147364638780) (lf 3408145) (lf 3408145))) (node (node (lf 270363) (lf 819740897712603164) (lf 270363) (lf 270363)) (node (lf 8486466157489704943750) (lf 860280998456541222) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8855513644349823500462) (lf 765693303735009300) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3211591))) (node (node (node (lf 2885787659) (lf 878287698908119056) (lf 2885787659) (lf 2885787659)) (node (lf 1941693) (lf 8855274920576303972398) (lf 1941693) (lf 1941693)) (node (lf 6241820755) (lf 936852082962071612) (lf 6241820755) (lf 6241820755)) (node (lf 13872528070710125199416) (lf 9002956955159259398182) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 936836693155233932) (lf 13826023502) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 93696104730989123407855638) (lf 138552290541646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369947) (lf 6936642379230459625480) (lf 8389369947) (lf 8389369947)) (node (lf 1007735) (lf 1099005860212703280) (lf 1007735) (lf 1007735))) (node (node (lf 10805780617) (lf 9298113855443775946768) (lf 10805780617) (lf 10805780617)) (node (lf 16980123837) (lf 860280996711710732) (lf 16980123837) (lf 16980123837)) (node (lf 66528037642281) (lf 9002758782482003574796) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522845) (lf 9003002008747719229510) (lf 3522845) (lf 3522845))) (node (node (lf 1564827) (lf 9150404801462079504412) (lf 1564827) (lf 1564827)) (node (lf 5436432397) (lf 860288695306485802) (lf 5436432397) (lf 5436432397)) (node (lf 141303419347177) (lf 990873288056373268) (lf 141303419347177) (lf 141303419347177)) (lf 3293523)))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 1597575) (lf 1597575)) (node (lf 1581217) (lf 9298113862040845713436) (lf 1581217) (lf 1581217)) (node (lf 131405666967755) (lf 114355585286192) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577880243) (lf 8707709960891962720276) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537246859) (lf 878297595318222876) (lf 10537246859) (lf 10537246859)) (node (lf 26941189333009) (lf 119858981978166) (lf 26941189333009) (lf 26941189333009)) (node (lf 1761367) (lf 945866978798223434) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 936846584397054000) (lf 16980599027) (lf 16980599027))) (node (node (lf 46731190542357) (lf 1135024766928781398) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524816023593) (lf 9150548944137946316878) (lf 66524816023593) (lf 66524816023593)) (node (lf 778319) (lf 990866690986606600) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 8707809056576439468082) (lf 8658034801) (lf 8658034801))) (node (node (lf 33537051025429) (lf 7600878297068635340824) (lf 33537051025429) (lf 33537051025429)) (node (lf 96718788228421268288241696) (lf 1062954524816015372) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846250187) (lf 7674692288364302270476) (lf 16846250187) (lf 16846250187)) (node (lf 3309875) (lf 9003056058540317540434) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981531652230) (lf 1080963973643681832) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465169) (lf 909832140035276850) (lf 5436465169) (lf 5436465169)) (node (lf 16980549875) (lf 9002956945263654748180) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892706443) (lf 136352529055784) (lf 13892706443) (lf 13892706443)) (node (lf 12550856883) (lf 131953878499386) (lf 12550856883) (lf 12550856883)) (node (lf 16711868569) (lf 1062964968028889170) (lf 16711868569) (lf 16711868569)) (node (lf 68727329235005) (lf 945859281344233520) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838921751) (lf 837748699420753936) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487963) (lf 630578720997998600) (lf 33539064487963) (lf 33539064487963)) (node (lf 1990891) (lf 7453331357280361742344) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 8117504242315940200504) (lf 3219847) (lf 3219847))) (node (node (lf 88521223348365) (lf 116558433779736) (lf 88521223348365) (lf 88521223348365)) (node (lf 1468220762757849094) (lf 891794096455729172) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 7449927759) (lf 9002947933666353479692) (lf 7449927759) (lf 7449927759)) (lf 3440961))) (node (node (node (lf 9739988966106397196292) (lf 3506557) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10994736881380117200906) (lf 16107044904) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12470512451469814947858) (lf 945857083193573432) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16577880279) (lf 6936777503711955402790) (lf 16577880279) (lf 16577880279))) (node (node (lf 82209907429036952849072136) (lf 981891933365026870) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1515669) (lf 7896161332227578953792) (lf 1515669) (lf 1515669)) (node (lf 120410684874907) (lf 6567671468958578475016) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664395965) (lf 990906273405468720) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10330428900450345598996) (lf 7822284257551779889168) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723839311901) (lf 990866691188293640) (lf 68723839311901) (lf 68723839311901)) (node (lf 6912794663) (lf 9003056017858387312648) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 7748569363040101335100) (lf 3522833) (lf 3522833))) (node (node (lf 221207) (lf 927827290380107804) (lf 221207) (lf 221207)) (node (lf 5302214667) (lf 860290894061338662) (lf 5302214667) (lf 5302214667)) (node (lf 62129722695729) (lf 7748398204264028389396) (lf 62129722695729) (lf 62129722695729)) (lf 3162443))) (node (node (node (lf 9597722763) (lf 9663963152) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 9298023799943902789678) (lf 1433647) (lf 1433647)) (node (lf 5704933397) (lf 990895278490615868) (lf 5704933397) (lf 5704933397)) (node (lf 16712130745) (lf 828755793683021866) (lf 16712130745) (lf 16712130745))) (node (node (lf 1812111379) (lf 16107044899) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 136353669906516) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820701) (lf 8559955857719852957704) (lf 6241820701) (lf 6241820701)) (node (lf 974943) (lf 7674692309255023198258) (lf 974943) (lf 974943))) (node (node (lf 1269787) (lf 85772107743256) (lf 1269787) (lf 1269787)) (node (lf 1548445) (lf 860285394758287372) (lf 1548445) (lf 1548445)) (node (lf 136905372803303) (lf 936825693676109836) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490079) (lf 8560226109981379395658) (lf 3490079) (lf 3490079))) (node (node (lf 855771900466610318) (lf 8855274910680699322396) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 6241738765) (lf 936842187357421610) (lf 6241738765) (lf 6241738765)) (node (lf 9445818464107210014928) (lf 7305712375291212873748) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3424599)))) (node (node (node (node (lf 106662426919046) (lf 3260781) (lf 106662426919046) (lf 106662426919046)) (node (lf 1368103) (lf 9298275991627431346204) (lf 1368103) (lf 1368103)) (node (lf 131405666967695) (lf 120952655151152) (lf 131405666967695) (lf 131405666967695)) (node (lf 9224480056519836713138) (lf 7748542319452104507412) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140973579) (lf 927848736091652124) (lf 1140973579) (lf 1140973579)) (node (lf 62125695688721) (lf 7896134305132256542774) (lf 62125695688721) (lf 62125695688721)) (node (lf 103367511432038389123694614) (lf 1062960575552520266) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16846315739) (lf 1098976173398310960) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981046450943836164) (lf 1117024662070427760) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11511308765289750265880) (lf 8855419057754612645974) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 17248788689) (lf 6936777487219280986120) (lf 17248788689) (lf 17248788689)) (node (lf 17249050865) (lf 9003001997752602951730) (lf 17249050865) (lf 17249050865))) (node (node (lf 51131384569877) (lf 9297978751853001097240) (lf 51131384569877) (lf 51131384569877)) (node (lf 869299194305118368) (lf 860278798225293332) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1941613) (lf 9002857861673805905932) (lf 1941613) (lf 1941613)) (node (lf 3211577) (lf 9003074085033454960744) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13355786375) (lf 3375481) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174537) (lf 12482723880) (lf 31338833174537) (lf 31338833174537)) (node (lf 16174948559) (lf 1044940128856637490) (lf 16174948559) (lf 16174948559)) (node (lf 16980549845) (lf 8707908119275567382548) (lf 16980549845) (lf 16980549845))) (node (node (lf 7600842263877932630150) (lf 927848737299611694) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16308986035) (lf 8043744288718243676218) (lf 16308986035) (lf 16308986035)) (node (lf 136353804877976) (lf 1044956066809110620) (lf 136353804877976) (lf 136353804877976)) (node (lf 114852675792889672121417788) (lf 1098981670956531760) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282159251) (lf 1080943082922639376) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 747672311309844488) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315726437) (lf 9002857859474782650376) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 8117513249515194957880) (lf 3178761) (lf 3178761))) (node (node (lf 121506572181645) (lf 136349643374616) (lf 121506572181645) (lf 121506572181645)) (node (lf 127008023109831) (lf 945860935041040404) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194343) (lf 9003001976861882023948) (lf 16175194343) (lf 16175194343)) (lf 3547567))) (node (node (node (lf 9740061028098951421956) (lf 3408255) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 12550758539) (lf 1080980466318344232) (lf 12550758539) (lf 12550758539)) (node (lf 133605092909203) (lf 1044936275599810616) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577650871) (lf 8560118003799113007142) (lf 16577650871) (lf 16577650871))) (node (node (lf 114908697059465) (lf 927848738104918074) (lf 114908697059465) (lf 114908697059465)) (node (lf 2007229) (lf 8043744292016778559552) (lf 2007229) (lf 2007229)) (node (lf 990912328639266970) (lf 7748263089678137262088) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 9445872513900345000124) (lf 990907372917112880) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 84122774184073) (lf 117657408552976) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548475) (lf 1062924286098661384) (lf 1548475) (lf 1548475)) (node (lf 15638257831) (lf 6936642381429482881036) (lf 15638257831) (lf 15638257831)) (node (lf 3293461) (lf 9002956967253887303740) (lf 3293461) (lf 3293461))) (node (node (lf 778263) (lf 6862972507520915324956) (lf 778263) (lf 778263)) (node (lf 120410416439435) (lf 990883183862710310) (lf 120410416439435) (lf 120410416439435)) (node (lf 111225898279995991999184944) (lf 9002776801278559600660) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3359055))) (node (node (node (lf 11476787339) (lf 981891930814890000) (lf 11476787339) (lf 11476787339)) (node (lf 61026049777679) (lf 8855392014166615818286) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327672045589) (lf 1062954528037240892) (lf 64327672045589) (lf 64327672045589)) (node (lf 17249018089) (lf 1044928579018031146) (lf 17249018089) (lf 17249018089))) (node (node (lf 10134659219) (lf 954876383787122766) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 136353804124246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353243) (lf 6789149491433807593480) (lf 16980353243) (lf 16980353243)) (node (lf 2105583) (lf 9002857882564526833714) (lf 2105583) (lf 2105583))) (node (node (lf 6107389979) (lf 864774695634141208) (lf 6107389979) (lf 6107389979)) (node (lf 532543) (lf 846753702135431180) (lf 532543) (lf 532543)) (node (lf 16644907238) (lf 1098955282677366796) (lf 16644907238) (lf 16644907238)) (node (lf 3260711) (lf 9002956974950468698186) (lf 3260711) (lf 3260711))) (node (node (lf 2214797329) (lf 7822284264148849655836) (lf 2214797329) (lf 2214797329)) (node (lf 663565) (lf 1062954526829281322) (lf 663565) (lf 663565)) (node (lf 1153054011731804368) (lf 8117369114535909539860) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3490139))))) (node (node (node (node (node (lf 286725) (lf 3195235) (lf 286725) (lf 286725)) (node (lf 12953329821) (lf 116558702215196) (lf 12953329821) (lf 12953329821)) (node (lf 12249124504285802479628) (lf 105015708942384) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7852679219) (lf 7748461254658811691028) (lf 7852679219) (lf 7852679219))) (node (node (lf 7453250302387237781643) (lf 878304192119652376) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 7822284278442500816950) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007206611) (lf 1044943978019749958) (lf 134705007206611) (lf 134705007206611)) (node (lf 2056315) (lf 7674674290458467172394) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 1135020368882270286) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558569) (lf 136355548954736) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353237) (lf 9002776794681489833992) (lf 16980353237) (lf 16980353237)) (node (lf 2023663) (lf 8117477217419641045042) (lf 2023663) (lf 2023663))) (node (node (lf 12550627475) (lf 1134990677302902808) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 936825694683004940) (lf 1564859) (lf 1564859)) (node (lf 7181262891) (lf 7453313345080875483148) (lf 7181262891) (lf 7181262891)) (node (lf 3326251) (lf 9003074068540780544074) (lf 3326251) (lf 3326251)))) (node (node (node (lf 106501) (lf 3441009) (lf 106501) (lf 106501)) (node (lf 127005875364007) (lf 954858784151683112) (lf 127005875364007) (lf 127005875364007)) (node (lf 1071971074416656582) (lf 134153237332016) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 13724936103172250681428) (lf 8117504222524730900500) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5301723143) (lf 1135014318951071772) (lf 5301723143) (lf 5301723143)) (node (lf 1466419) (lf 7822284280641524072506) (lf 1466419) (lf 1466419)) (node (lf 14430036119) (lf 990906273606893648) (lf 14430036119) (lf 14430036119)) (node (lf 9298289549712696230074) (lf 945857082320945200) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537345173) (lf 702640709391581200) (lf 10537345173) (lf 10537345173)) (node (lf 12953526425) (lf 105013293342740) (lf 12953526425) (lf 12953526425)) (node (lf 942181) (lf 8707664918298619166728) (lf 942181) (lf 942181)) (node (lf 17249018049) (lf 8117414170323392626744) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127663780156267462668) (lf 7600923333064909127704) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630403) (lf 860285395295158292) (lf 1630403) (lf 1630403)) (node (lf 16980484331) (lf 8560199054298754662412) (lf 16980484331) (lf 16980484331)) (lf 3506491))) (node (node (node (lf 13356032135) (lf 3539321) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128457) (lf 1080969471201902632) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728595) (lf 860290895269298232) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 828753594659766310) (lf 8121147479) (lf 8121147479))) (node (node (lf 44531361882121) (lf 1135014320159031342) (lf 44531361882121) (lf 44531361882121)) (node (lf 1515699) (lf 117660629778496) (lf 1515699) (lf 1515699)) (node (lf 121510733439179) (lf 1062977062656868447) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180253) (lf 936859778536783920) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 7896026202252887867526) (lf 95667175669776) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227824150620029082) (lf 860285394489851912) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 958565) (lf 8117513223126915891208) (lf 958565) (lf 958565)) (node (lf 3326217) (lf 8707908139066776682552) (lf 3326217) (lf 3326217))) (node (node (lf 8117414157133615939724) (lf 9298086838244058185752) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 963883583311200390) (lf 1062954525352886292) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911055) (lf 7748380189865518874644) (lf 16040911055) (lf 16040911055)) (lf 3293509))) (node (node (node (lf 10201669766) (lf 1597475) (lf 10201669766) (lf 10201669766)) (node (lf 15906349227) (lf 7084387489496965791790) (lf 15906349227) (lf 15906349227)) (node (lf 8929206032956583854226) (lf 891816086688284732) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872528070710259515448) (lf 8560226090190170095654) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 720655664502898824) (lf 13087801408) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772796967) (lf 119860592590926) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241869909) (lf 6124985639985762959368) (lf 6241869909) (lf 6241869909)) (node (lf 1056887) (lf 1062970465587003440) (lf 1056887) (lf 1056887))) (node (node (lf 10805780629) (lf 7822347307946563190800) (lf 10805780629) (lf 10805780629)) (node (lf 139100906021021) (lf 666609717040283660) (lf 139100906021021) (lf 139100906021021)) (node (lf 15503777959) (lf 9002677717688710758412) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 9003074060844199149628) (lf 3375389) (lf 3375389))) (node (node (lf 1564833) (lf 9297942725255005323292) (lf 1564833) (lf 1564833)) (node (lf 1053962173196812426) (lf 1098969576328912934) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507192107241) (lf 909808493555744788) (lf 132507192107241) (lf 132507192107241)) (lf 3162451)))) (node (node (node (node (lf 9518673074317735018500) (lf 3178857) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 1319065) (lf 136349911810076) (lf 1319065) (lf 1319065)) (node (lf 61028197523471) (lf 111063492804656) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443662547) (lf 7674692292762348781588) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887580933094851559428) (lf 963877532842246168) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1071961176664227982) (lf 113261912113206) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832803989) (lf 1098987168514957382) (lf 14832803989) (lf 14832803989)) (node (lf 8389615675) (lf 9003074050948594499626) (lf 8389615675) (lf 8389615675))) (node (node (lf 7748434236364146507923) (lf 1135023667417153620) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 8043735292514105196622) (lf 66524279136297) (lf 66524279136297)) (node (lf 1135028616763703452) (lf 909801896485978120) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067577) (lf 8560226096787239862322) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698373275) (lf 6863008534118911098904) (lf 14698373275) (lf 14698373275)) (node (lf 35738222010417) (lf 990868890211549196) (lf 35738222010417) (lf 35738222010417)) (node (lf 15906726059) (lf 8707691942095406694412) (lf 15906726059) (lf 15906726059)) (node (lf 3162419) (lf 9003056057440805912656) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1543577607) (lf 3539313) (lf 1543577607) (lf 1543577607)) (node (lf 126456052433063) (lf 864791188308672552) (lf 126456052433063) (lf 126456052433063)) (node (lf 1071970524325265550) (lf 860290894866645042) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 139104933028083) (lf 8117513229723985657876) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745239183) (lf 1597480) (lf 11745239183) (lf 11745239183)) (node (lf 11289920815357227327522) (lf 116560715481146) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 14430150809) (lf 990907373118521426) (lf 14430150809) (lf 14430150809)) (node (lf 70926889558125) (lf 1098979471933243440) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1237015) (lf 9297861653864642740240) (lf 1237015) (lf 1237015)) (node (lf 1116998273120780440) (lf 127556167467103) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1925351) (lf 8117396129536604045320) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 7674755362948341383224) (lf 3162371) (lf 3162371))) (node (node (lf 103914386186381) (lf 9150449835259330035736) (lf 103914386186381) (lf 103914386186381)) (node (lf 178127595274244) (lf 860290892853379092) (lf 178127595274244) (lf 178127595274244)) (node (lf 7584211023) (lf 8117504218126684389388) (lf 7584211023) (lf 7584211023)) (lf 3350935))) (node (node (node (lf 22541666164743) (lf 3391869) (lf 22541666164743) (lf 22541666164743)) (node (lf 32438747488267) (lf 14227767336) (lf 32438747488267) (lf 32438747488267)) (node (lf 63227757748243) (lf 936853738202202168) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130803) (lf 945847186716229670) (lf 16712130803) (lf 16712130803))) (node (node (lf 82208726765350394861289480) (lf 927848737836482614) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 2007219) (lf 138551351017536) (lf 2007219) (lf 2007219)) (node (lf 121510733373595) (lf 5460866824533992112136) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224653533) (lf 1062960569982206000) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 18143619751945) (lf 7084387473004291375120) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738222026781) (lf 909801897895477256) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274535) (lf 8707854069482969071624) (lf 7047274535) (lf 7047274535)) (node (lf 3440913) (lf 8117477222917199183932) (lf 3440913) (lf 3440913))) (node (node (lf 270359) (lf 837755296490520604) (lf 270359) (lf 270359)) (node (lf 1663051) (lf 105014500917286) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 6567806583544469602324) (lf 1974385) (lf 1974385)) (lf 3260743))) (node (node (node (lf 2885804043) (lf 107212047712272) (lf 2885804043) (lf 2885804043)) (node (lf 1941645) (lf 9297996778346138517550) (lf 1941645) (lf 1941645)) (node (lf 64327672045651) (lf 945860937725395004) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130805) (lf 9003001991155533185062) (lf 16712130805) (lf 16712130805))) (node (node (lf 936836693155233928) (lf 14228676692) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 93696104730989123407757334) (lf 117661971955796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241869853) (lf 7674512142180183867400) (lf 6241869853) (lf 6241869853)) (node (lf 1007727) (lf 1099008059235991600) (lf 1007727) (lf 1007727))) (node (node (lf 12416458905) (lf 9298239956233342550032) (lf 12416458905) (lf 12416458905)) (node (lf 12953559197) (lf 765688908842614796) (lf 12953559197) (lf 12953559197)) (node (lf 13282196226605860044900) (lf 828739301008605196) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359007) (lf 9003074066341757288518) (lf 3359007) (lf 3359007))) (node (node (lf 1237135) (lf 7084387479601361141788) (lf 1237135) (lf 1237135)) (node (lf 761931) (lf 860290894329774122) (lf 761931) (lf 761931)) (node (lf 132507057856721) (lf 1044916484390125588) (lf 132507057856721) (lf 132507057856721)) (lf 3342675)))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 8043744272225569259548) (lf 319523) (lf 319523)) (node (lf 114912858300559) (lf 115461539381296) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846315731) (lf 9002857866071852417044) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537279629) (lf 878301993364799516) (lf 10537279629) (lf 10537279629)) (node (lf 62125695688745) (lf 131953610063926) (lf 62125695688745) (lf 62125695688745)) (node (lf 65426781003847) (lf 990902975072010314) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599019) (lf 990889780730806320) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182728842672787832836) (lf 1080983770423492698) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524816023577) (lf 9298122896727891165262) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810641) (lf 1044909887320358920) (lf 1810641) (lf 1810641)) (node (lf 8658034753) (lf 9002956961756329164850) (lf 8658034753) (lf 8658034753))) (node (node (lf 33537319477269) (lf 7822239225953552613400) (lf 33537319477269) (lf 33537319477269)) (node (lf 96718788228421268288176160) (lf 1062926485121916940) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16846250155) (lf 8117414146134136815628) (lf 16846250155) (lf 16846250155)) (node (lf 3326259) (lf 8707908158857985982556) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9597689991) (lf 3309941) (lf 9597689991) (lf 9597689991)) (node (lf 31339370061863) (lf 1116992771199516712) (lf 31339370061863) (lf 31339370061863)) (node (lf 62127843434513) (lf 936846585403932722) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662549) (lf 8560280123490093989908) (lf 16443662549) (lf 16443662549))) (node (node (lf 11745222791) (lf 878304193596047406) (lf 11745222791) (lf 11745222791)) (node (lf 12282388627) (lf 136351925076026) (lf 12282388627) (lf 12282388627)) (node (lf 2040021) (lf 1098993770618060882) (lf 2040021) (lf 2040021)) (node (lf 68726792364093) (lf 990895278289027120) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10268893331) (lf 864770297587630096) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550665770) (lf 860268901815189512) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925315) (lf 7674692286165279014920) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 8560226100085774745656) (lf 3285391) (lf 3285391))) (node (node (lf 121506840682645) (lf 117657945423896) (lf 121506840682645) (lf 121506840682645)) (node (lf 1468229558850871302) (lf 909832138022010900) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 7449731119) (lf 8117513225325939146764) (lf 7449731119) (lf 7449731119)) (lf 3473729))) (node (node (node (lf 9740061023700435124228) (lf 3539325) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12550791339) (lf 16643981352) (lf 12550791339) (lf 12550791339)) (node (lf 12470512453668838203410) (lf 990896933730746424) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16577880247) (lf 6936804525309719674918) (lf 16577880247) (lf 16577880247))) (node (node (lf 82209907429036952849055752) (lf 1116999922186387510) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 2007225) (lf 8855392024062220468288) (lf 2007225) (lf 2007225)) (node (lf 138003407855771) (lf 6789032397843495747592) (lf 138003407855771) (lf 138003407855771)) (node (lf 139104127525053) (lf 1044949469739221040) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10330428896601853558792) (lf 9298023783451228373008) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1423205656265465914) (lf 1044940126038065160) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16040927463) (lf 9003074032256896827400) (lf 16040927463) (lf 16040927463)) (node (lf 3178773) (lf 8560226102284798001212) (lf 3178773) (lf 3178773))) (node (node (lf 221199) (lf 954848888546983964) (lf 221199) (lf 221199)) (node (lf 7181393995) (lf 891803992060379174) (lf 7181393995) (lf 7181393995)) (node (lf 62129722499121) (lf 8117333085738890510356) (lf 62129722499121) (lf 62129722499121)) (lf 3195211))) (node (node (node (lf 10403029131) (lf 13087408144) (lf 10403029131) (lf 10403029131)) (node (lf 26941189349415) (lf 116559910174766) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158293) (lf 1044940129527726140) (lf 64327135158293) (lf 64327135158293)) (node (lf 17249018101) (lf 846770192460939306) (lf 17249018101) (lf 17249018101))) (node (node (lf 3422724115) (lf 16107724912) (lf 3422724115) (lf 3422724115)) (node (lf 100617327796375) (lf 138552693194836) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718556701) (lf 8707529810309797806088) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138689183988937637950) (lf 7748479285549995622450) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959660571) (lf 9297861658262689251352) (lf 3959660571) (lf 3959660571)) (node (lf 2072765) (lf 860288693293219852) (lf 2072765) (lf 2072765)) (node (lf 136355549880550) (lf 990868890009862156) (lf 136355549880550) (lf 136355549880550)) (node (lf 3522847) (lf 8707800062571324244042) (lf 3522847) (lf 3522847))) (node (node (lf 2214830105) (lf 9150422815860589019164) (lf 2214830105) (lf 2214830105)) (node (lf 7315480589) (lf 945860936517435434) (lf 7315480589) (lf 7315480589)) (node (lf 1153054011731837160) (lf 7453286327881157722132) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3490135)))) (node (node (node (node (lf 872488965) (lf 3309933) (lf 872488965) (lf 872488965)) (node (lf 30239724216359) (lf 819750793317302312) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405532717255) (lf 127556167467056) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 8117477200926966628372) (lf 2007157) (lf 2007157))) (node (node (lf 1140973575) (lf 954870333855924252) (lf 1140973575) (lf 1140973575)) (node (lf 35737416572945) (lf 9150539923744552026166) (lf 35737416572945) (lf 35737416572945)) (node (lf 14430134471) (lf 1062960569982378058) (lf 14430134471) (lf 14430134471)) (node (lf 16846315707) (lf 846777889042399280) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981046451145187332) (lf 1135039060579942512) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12953526455) (lf 9150566962934502342742) (lf 12953526455) (lf 12953526455)) (node (lf 14832771233) (lf 7453286321284087955464) (lf 14832771233) (lf 14832771233)) (node (lf 2105597) (lf 8707908135768241799218) (lf 2105597) (lf 2105597))) (node (node (lf 51131384569869) (lf 7084387477402337886232) (lf 51131384569869) (lf 51131384569869)) (node (lf 1153027620231151800) (lf 747678908379611156) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8389533805) (lf 9002902897670079692812) (lf 8389533805) (lf 8389533805)) (lf 3277113))) (node (node (node (lf 11208351879) (lf 3408249) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999399) (lf 1080966172666970152) (lf 57728185999399) (lf 57728185999399)) (node (lf 14027448465) (lf 1062947375842582578) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982863572) (lf 9003056024455457079316) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1187857) (lf 954870335063883822) (lf 1187857) (lf 1187857)) (node (lf 16308920467) (lf 9298239979323086733370) (lf 16308920467) (lf 16308920467)) (node (lf 1794139) (lf 1062970465587028060) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 936857579513495600) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14429642899) (lf 1116971880478474256) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109995) (lf 860280996443275272) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852597349) (lf 8117477194329896861704) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 9002956965054864048184) (lf 3211529) (lf 3211529))) (node (node (lf 121508719730829) (lf 138548666662936) (lf 121508719730829) (lf 121508719730829)) (node (lf 118211393151111) (lf 990896931314827284) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194319) (lf 8707908114877520871436) (lf 16175194319) (lf 16175194319)) (lf 3178821))) (node (node (node (lf 84122371432583) (lf 3441023) (lf 84122371432583) (lf 84122371432583)) (node (lf 15772115115) (lf 1117009263874179112) (lf 15772115115) (lf 15772115115)) (node (lf 133605361344659) (lf 1062954527768805432) (lf 133605361344659) (lf 133605361344659)) (node (lf 9150697582724241866934) (lf 8707691956389057855526) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88520417976457) (lf 963877535123947578) (lf 88520417976457) (lf 88520417976457)) (node (lf 16443220117) (lf 9298239982621621616704) (lf 16443220117) (lf 16443220117)) (node (lf 1126020867820241050) (lf 8117197971152999383048) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 9445872513899808129212) (lf 1044950569250865200) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10268893333) (lf 119856431841296) (lf 10268893333) (lf 10268893333)) (node (lf 12685107357) (lf 1098953083654234120) (lf 12685107357) (lf 12685107357)) (node (lf 16040911047) (lf 7674512144379207122956) (lf 16040911047) (lf 16040911047)) (node (lf 3326229) (lf 8560280145480326545468) (lf 3326229) (lf 3326229))) (node (node (lf 86441664369572614215221262) (lf 7084333436405832597532) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129207314768011) (lf 1044926379995160614) (lf 129207314768011) (lf 129207314768011)) (node (lf 111225344864161882050265136) (lf 801722100888240148) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3408207))) (node (node (node (lf 13624270987) (lf 1080971122617221136) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 9298239972726016966702) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7852433429) (lf 1062952873400983612) (lf 7852433429) (lf 7852433429)) (node (lf 141303956185273) (lf 1098971775351783466) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10403094675) (lf 963883583041880142) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 138552827412566) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853149) (lf 6936723444023752441864) (lf 14832853149) (lf 14832853149)) (node (lf 2105535) (lf 7453376416366379712562) (lf 2105535) (lf 2105535))) (node (node (lf 10537361555) (lf 10200875032) (lf 10537361555) (lf 10537361555)) (node (lf 516155) (lf 891789698409218060) (lf 516155) (lf 516155)) (node (lf 16644964585) (lf 6936777489418304241676) (lf 16644964585) (lf 16644964585)) (node (lf 3309863) (lf 8560280153176907939914) (lf 3309863) (lf 3309863))) (node (node (lf 4362346521) (lf 8855301932278463594524) (lf 4362346521) (lf 4362346521)) (node (lf 893021) (lf 1062942977796333610) (lf 893021) (lf 893021)) (node (lf 1153054011597586640) (lf 8560090972305744085012) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3539291))))))
set_option maxRecDepth 524288 in
private def p29388 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe2417e430187120c02181c389060511861d5846086970e1c1a54345870e0d121a1c387068511a61d5846888c70eac23143cb874e0f2a17dc38905f50bfe1c482fe87930e9c1e443c5874e0f121e3c3a7078d0f961d483e487cf0ea41f344678756119a1cfc385073d0e861c283a0873b0e141ce4fb187523ec21e6c3a707990dce10383729fef0e247fb50d98b8217f286bc0f7056240e408e50d581de00fc118476390861d8a146c22d0466158414650d3851202dc0578060a1a300a41d750cf933604723c0c8430f011fde40187f68f37210c3cd50cd9d5a1acc75750cb8b8217da864c2570685431e0298d0aa18b082c07750c383060702860c629217f0ebc85ec7c7106d3d7607b90909b8f371c7ae50bb841a0e8a85cc75d106d42de01f90b3046142d60c68fe4850f1c3414381f4879b011c2b383cca16702dc059801ca16314cc00a8230a15b37b475b81991aed264e856899312fe0c2451849938626264a857c6990a0a1b72856c9a5150a0c345214465875611926e3c47308fe371a855c38b015e3f9a854c1fb069e05dc0d150a7831a02ac0fa476d8f7a1db2852c17d0d26112426150a3841605ca850c69b0689427e2ae857ca13b16f42dd853aa1330e2409d82fa9083210c4204991932242644be830b12f5426618b8311145d264618c830f062a2642441d09911060c5c456509986320c544444cf3812e072266fd09919be06740cf8cce99bf33cc0cc8cdea13715742bc509999da33640cd8d38a12f0fc42018daaa12b03c43df50939c7611d47c950918052046c4cdd04d075d119630d8464930b266c4c2508f830202540e0508d8e3a16a436d4f5d9b9611d47364e179c2e11d47ae508b9be611d47714465821a1192545c9bd00a6258a45ac8b511d60c4c4494a378a6600541194347870e0d1a4d7c1e103d205ca3c3c7af0f0d266e4cd8313061228da4cdca49061a2a2a4c2c99b130a0c1c4d750898206119a843c01500c142160098060a10715942b0870ca103095c1a242b184360ac283fc20302e541f61d5810308c941ee34d8346a0f31c841d05077875611924c9c993060e269283ac5a70a7541ce2a680330ae60164838c8150e8b20043a2506f82d2019a836c30102760504033506b9b3e36ac2058db48fab157411747898faa1e22834c0a105010d261c38348a0cf0e1c34d8348a0cb060c0e35063840a025c076428f87160a3a830c385040e0e7282fc5410ae5417614585c58b92171429d505b843201b412a43a58e5a0e9282bd05720b60fc46dd505b87de415a82cc541075d415e6d483ff1b49415682a8d0b018e35ba82ac0c9019a335a829c3870c1a18441a25051843201cc12a47c790021f1a3aec8010eb9413e18c8628a09b1f243afc7af0ebd412e29785310d4d3eee2b38fbaa09315748135047887e02c42155045870a1cb410a83a0a0871cb410a83a2a08302bc076437386e640fe39083a2a07b1c4c1ca503b84220e8a371c097012a1b8c01f801ca07303c43ab5037a04e1c6c386502584264092339c6730cfe1c323c7c07304a503c6424878e81d703c40f280ea928b0a5c1508944a06b02c407450338a7618bc2d55031821a11a2176c38105d940be39f87c0a05b01ec1f1502b830a06041f1502990b61e223b4c8510ed1409e34b86950a75409605780eea04701ec1f250219db20fc47634db3a0420fcc1f88db2a0433ddc2018da0a03f16541f0869d0a7540761c283a4a037075c06950198d32141436f501782f213127eac0bb1fa9405603d83e6a0270dec370501187fe10046d9500f9b5e100c7c5500d842203ba805c69302fa0ce2804c3870d4a1c320e5c0af0422039a0e4c1c903c2072a803c47f01ee0472802c555006a0ee239fc84b0e7d400e2e085faa0031a6c3864fff8e3a1b627fec7f110b61d827fdc7310f7d1f0e3e1881b9076206a7fcc6b30c551cde39b88350c553fde32e814505fd3fd62f685e70e193fce23b80f902393fc630280f908ad1d6e411875a9fdf04cc3238fed82b219ac7f5c765100621127f4c5bf0bf53f9e2e0828e9fcb1a6426f4fe38aee3f86338867d0e193f761d48fdc9fbf0bcc2ffc043046517e62fc86fd0bfd3f762cc808507c93f6e35183449fb314ec2e6860d0e193f5e07f80fd03e93f2e3c7884910611de67e587789fab172c2154fd387160a327cfc5cb085d1b8e0d581b5012a07d407e8f9e8dc31b8437c86e29f3f026400e81ab036a3e7a7e8c13b064205ca7e7c77f0fa320043e847d590b620923e5c8490fa91cc639887ca9f9b1f2c7e5c849101d1e0e42487828fd71cdc3f548118a9a0eda39ac73510211e4e39b87928f9b1cd43e6477b90961dea7e4cd7104da35ea144c38b05113f1e42487789f8b1e443c2c83b0f091d4641587509f8704fc0a1801c9f83050409e801c9f7f04e409b801c87470e141d14fbd830a137a7ddc04704653ee63d0885b10990e5e1be83969f6f17642eb8f469f6b078c0f481c69f6710041f98f309f6306040c283e69f5f1bf41d383a9085d3eb61f984031e653eae1d483f308063d427d4c1e503d6071a7d1c47908da3cfa43fc6ff0df2060c1a3487390fe23a4439829d117121fe7d188c5053221fa7d3cfa70bae174c75c4fa79d7617647b24fa59f4a3a6c2ec8f1e9f4b175c2e98e989f470a6c15288709f4300fc7cfc04303e9) (ReplayFast.packedGroup 6 0x191c099849aa3d308341ce51e7831e1a9426f51e5815602b400e51e3830205fc8f0c05f0039477e8758398a3bb05dc8edc68f0671466610a9198a3b3196c181436f86de0e8a8e2c64d026a0bba0e5c211015e072c8e28fd2a3af04cc3238498a3ab13e488751cd842247328e9c3290e4e4072887c353221d47467e0801d056e0bfa8e2c6fd2389072e13181caa39f0c44098864905dd47361b4839ca397051425551c78c8e199a0e5c1cb238e02bc37e828f007608441b4839d064e019a7c0d05707e6100c7c051c98216041c0fa51c7842247161b483a2a3870044033503f86da40fa8e0c18306be07028dfc387030607d28dec4ff0a4946ee0c18348a373172c05d842ca33f04d48cf51b786761e8c3d9506786ce419a8dac69322114196285820920c945c60fc8711011a45c280dc1f90ea61dac80d51b3816e089414747738ee6034a8d8c0310445468e2e591a2a35f432422251ad8d1a1af28d5c29d0bc146a638086570cba41f426f51a7a1660a3a8d2c3ab075213728d1c0bb051d46860c181c4a33f1934176519d8ede05623f1c7710fc5466e0c481f4a3331cb429251978df21bf427081eb0855465688681a4a21f05dc347910f03491dbe3b1876ea327443435d519184b23f4a8c7c1790985463639a8806a317095c864c0bb219146261349002a30f1c1436f5139841244e28c2d03d0039460e0f580eea3031d8c3da8398a2ff061427f81c6a2fb02ac076517b831e0d1a8bcc39722ef06948bac76b0f7145ce05180d2a2e3167c80850fb8e3e43ea8b7c71d0b52400a8b6c703222945ae395903aa2d3145c36f51678a2e34528b2c11102a944ee0bb913aa2c705fc0c0801ca2770d4c89d51618262056281fc211207d457e0c281c685ef07d417b82908ee71d443b947df8ff61f7a833c18320cd457637d87010dbd456e6bb83ef1ae5456632a870ca2af0f448aac5b70821185630a870ca2a7081c8a8c72b074509fe2db827ea27b060c89e514f807a018a8a6c40107e63b2a8a5c6a30691452634c84fd0dbd404605085b12021451e12b911503d6419a8a2c177069e06928a1c3550e260e5a8a0d0dd01a544fe050829901a544f612b91150e060d2289dc68f067544e63948524a26f1c4c89ac39722671af4898c8350f6544be090801ca25b075c88c512b83de05ca262c69307a21312894c395224f43840ac51259f820c02891c6a509c54486049801ca23f082c073511d82760bfa88dc299014244661cb90eb01a5444e2d8829b2225445e057911584ae3f4a889d0ef105e1782888c7f90ecd443e35e910d8eda215a885c213016203ba884c17d0989441e09d8300a20b00ec118501ba0360692881c55d046144060b88068a1ff43ac1cb50fd8266056287dc2090a16149287cc5bf016217f4840842ca1ef061427050f58ace0f2a879c1eb01d143c60bc84f10dd31a3426245e5822a068a2efc5e50dd2177a877c1fb21db1c641cb50eb8ea61ee2874c0af1fa5439e05790daa1cb20a42f150e387fa35da417c7bb105d43863b287b8a1bf40f403250dd8fba1d2a86dc5c11fa543262e58fd2a14b16dc14050818ab615f2836c7eb0f890e961c283a4a0d31f1c3ba505d8f0e1dda82cc207203940f601b803903e9407e106901ca02f077c406501181a61784807c755105d401e2df842c80c3004403049858a8e43024a2c5bf0be922d634688009107028c06a486381660a22430c5c105150a1e1c5828690bf0e24836485d8716417242dd011201d21661c390c890a31444852484f80464162425c883116921261c1906890870e2c840483b93222612415c2a31289200e1be903c8f1f161c3c748018a22405a3fec3a9203d1ef60149006855b086c156439986fa0e6213fc38304fd094610c825084ab086412a42538432094a177c38105dd088e10b82228443085c110428187060a02175c38105d50ba61c082e8866f0dfc19b428387060a0a159c21b05650abe10d82ae872b0df41ca439386fa0e4a1c8c37d0721131628884c48823145420847718f7a1dc23ddc7bd0f751ea63de87a88eab1ef43aa41df9006077a3b5c8030ed51f8640187e08f5f200c3fe475390061d4a3b2c8030ec9003e3d7800e8f5b1ebc3d647478f5e1d1a3cbc7af0f2d1ce640087388fdb20043f64829905620a23fac8430fe920d6428884e8ff721443fd47db90a21f6a3d1c8510f45202642d88088e77216c39d47f990b61fe23f8c85b0fe11f7642d87dc8f43216c3d0479990b61e62411c82310691e7e411879e8e9320ec3a445b9909616e23f2c84b0fc91e76425879c900b2124402472f90921cba3f3c8490fcd1bde43186f69043217437b480d90c21bda405c85f0ded202642c86f68b7320842dc452d901214b2403c8070a592016402852c8eef20342964775901614b20efc77503bd1dce3b981de8ee31ddc0ef476f8ee2077a39dc76f03bd003e39d800e8e731ce400747338e66003a397c72f001d0ce61bf833886770dfc19d44c38a22130a24cc51309311276289849c8937144c24d50a1870e428283cc38520f10e9610a83a4a0f70e1c83d508987564222828c58720a140ae1d4902aa05b0ea481650318c3640c280ac3a92029402e1bf900aa0470ea48114fe787163f9a7edc3871fb50a2e1c5828a85230e2c14843e987520fa21f1c3a907c50f861d483e085fb)) (q (ReplayFast.packedGroup 6 0x2efc5de8467098e2edc5d083330e81264630f8387071609846248bed17560b8c23f826d075e484c3df481784360e1c1c5826105aa0b8416d8c4917da318c623860706661d0462683e507ce102440887d30e621e5c3df82b3075e03ec23c8c530e73131c62b42ab8436008c90691fb070e0e2c1c4822f0a5e08b400882610a9200ac0f881e702920aac6248bed02e60b8416d8c63188e181c1998741189a0f9420488110fa61d1c02c8247180d0aae0a4920d07160e24117822d0026004401582d505ae0b4c1558bb324423232155c21b00460e1c297838b04c215241558ba1175e2f2c19986070e7203ec5de8741176e0f941f384c708122efc40884790d6a1d2639b87ce8e83161c82e90508e730e1c1c582611742086c15987950fa21ce41db807308120f945db42ab829214c407b909108d611d423f8cb7096641da154c023241a0e1c1c58389045e14bc116801104c2152429880130056483c045898f0e0a07b46198c2b17d60b5416b8219174e311423f83af0f7e1cc41db83b9081212541f28c350b0e01cc402872f089e30e4127d07708d21204270408b811e263c8fd920d0dfe0e24384838b070a0c14116822f241e00ac008852f0a92022c6198b470046092412790730292054441d8741174d093e18281f103ce0e241c2866513221d24622408b870e0e2c130830503e2079c1c4838504362ccc011824916ae022c12780590e7a1d1c40b905f0cca2644185817314760b841558b99191a30041379212849f0924011821b060a0e1c37f83890e120e2c1c2814902a20c44184883b20be288c51d8685101e0aa4170872f049e2e825abc3891461022e124802304360c140f8838703ce0e241c28b5700b21cf43a3881720be26441858173024e28ec4e882a901161cba5abc2490046086c18283870dfe0e2438483850292054418883091076417c51d8685101e0aa4170872f00da2e8259fc24900461f243e087470e6a0164188905e96672cfc5ab8b33070e0e145a1824516b609b45a5838f066628ea5adc40316b52d5e1c3870b0dfe09bc13585f716b62d2c5a185d50666091451f474985c205ca3a0c2e10d09023e90c8bf9241a321c8fd8b570066008c0f981e7070a32c4662826d04de31dc5c88c1f01ce01b40628cbb00ae1d043a4808f03322f0c16a8c5b071e24da65dcb9123f62d5c0628c77070e079c0f68243241e316c61e82d506662f0c0e08199125132c64c7921917f208649068c8723f62d5c019838907161614116822f241e00442978549187a0fc464c83e507ce10241db87cd100e18241ff8cb1098e32ea90cd219193209941f88cc4931f15042a385451992331416b898f04ca2fe24c7c5410a8e33249068c8723f62d5c011852718b62d5c0f8838703ce0e241c282cf05ba0b8461e8c77178605cc199815101ee267c4c782b3060e1e543a2921ea467067408e52318a5e16aa917c63f245b14d42d5522b82d2018a424cfeb02a91e2614e91ab0f12212254fc307153d48a62c69022a44f1b4431f52258c0e208c3145223898e1182910c47f1eb9487e0198058a41f0e1c1c4838b045a08bc009920ea43b00cc0a88058a43714bc2a4902308120eda90cc3870716485e2cc808504c148562ea8570a427153439888051022161c2c2840907ca32728c6d18d0ae5484629783e4a41f14c4161520d87120e2c905c567008e08d2827c58d20292f960318be1802202625eac4131fb92f4e2a683b297a3131c80a4bcf893e2f3601e83ca973b05ac1974b3b8c1e18fa53ac387071229be086861b0585280e2c685aa9037206c2d049df8006001412a8fc50565110622080ee93bb1c141c386ff07160e144ee826304de09ac5e78bcd17c22f544ef8bd305ae0b1c5f286db17a21acc1998a4114de0a4c55649df93ba09ac5ea8263179a2f3c13783870e161bfc1c58385071e280c1678bd10666299c51d8295052e090c4a789df1551280e5ea8bcf071e2f84382870b0dfe0e2c1c28be50db61acc53a8a4b052a0a5c121895715be277e59d80e10bf5277690589dd13be2f541368a0317c12da6185830913cd280e2018b6893df181c07b89ef05621e54078875d1062413c08d49ef861a0c3c4f3c11b217218a24efcbd3179e2e745b481e703da0e141a68199071e07044fc49dd979e482c5ce8b690e0a0e1c0f381ed07160e1416982d7058e2f540e08be517a206644ee89d113de277c1998297179a27fc132908d14062f824eecbd5070e0e2c4f38265179a0ccc4e7829313b9279e5f28bd50e0a1bfc1c58be10db61acc4f3829313b5280e3598a02a4172f3c16d8bd5059a2f4416a8bd305c20e1c1c48385071e482c906920f04ca2f341998a81061a05a44cf520f97aa2f4c5f287050dfe0e241c28be10db61acc546830d02d226c2906c2db17aa0b345e882e117ca1c141c386ff070a28ec1998bcd04ca2f8436d86b31495482e5b481f303ce0e1459d80e7018a090c49b520986660aca903c54d240b00cc1dc52038a9a417a900c49f0ab60f2a8ffc60901f611528fec60f211147ee1c4838b23f300ec11651ab8b6246aa803c441200d47de1bf868f101147d638c8201054a446222ec45d095547ce22483d109ce3dea30ac6190c2947c634786bca32300748599190a3df02340fc81a4a3db1ca410984430a4945560549154a3d71bec38385f68937) (ReplayFast.packedGroup 6 0x4a8693080af0b994a7e324866aa53b060c1a345db8bb619ac94dc841104d4a660578288a52f1a0c2bf4b6596ca047294ac1e103d6039a949cf8707e6370a922c023006248f49228056a52308140e0528f882a408a946c02908fe181c4c2528b807a0f22944c60701ee0aca943c0f724a14a1614e8570a46b11dc91a4bc38a822f0a808c29d202144661009118966714fc599524988e24922879c53d21e51e262d88788a2e310e48b851138e32444a88dc20122354a0e2a090d0a0030e1c8005039804a40e28abc0a922ad44f61b1913c898b05f4262513f840244fa8fec72b2039117632a845ca3bb0d4c8ee51bd841246f28a1c1fb228545fe104917e8f1f08643c7448b891647f2803c0b1200d4a060f081eb01d949fe26383e6a4fb19e484f527b8aae1564386436f840e0dba176c64905d949e612b915aa4ef13fc89c407980f201d47e95275802e038c0dd8098a4e71c1c381861d213949c602283c6a4df07a40f181c2a4db162429d526b8abe0f22934c04103e9499e23c847f1c6d4996191822ea4c7153c1105261816207d292fc1ff02a9223e447853a924307ec10081ff12413d3e1ff83f11e9d49762e1853aa4b714940f081e509c21c0c21552598c2218fa92bc083099e0f9a8cdc20b214e466c8f052558426110c0765253840e0e828a2c1fb2289494630382b0a49f0d340e0521d80424872926c4770c51492e0b88066a493067435a9234a48f00a41d787bf01e203dc15891cf212149167e3873ca4871d1c3e9524181f618243bb523f81f60aca91ec54f00620904110523b8c120b9c15847e38fc6104291cc03b00cd48de01a8555076d48d630290b91fe51cde39b87c4a43314d423440a7810a16641f440a5814a029c3975213908219aa872c2a521c942e685c862aa41f0de436e427f815209fa906c37b0dbd439638c85af040210dc1cc90e50f6d482689886baa0630eac81851cb8b1a0f828bcc03d078d44b627c8439011a07e43888355054a44b48bc515b8d4a063c1a4499f86aa0d4c4cf51358e261a3489a514da29a456a87ac04721e941ee1b0907aa0031c7480050f3848e4852860c1e121e541c601a8220a0cb1a0c2be505b8fda1e5281cc1991fe540be34c84da9ff3196429d4cc18b1a0f9265dc52f046132de2cc83e6996305bc0b181f4994317546f34c8d8a9a00cc1db4c878a9a15ca63ec77b0e6531be2cf8af298c71fbc3af811a98af19748e54c5380220f92626c36720c9097612e818b068531261ca8b990ccd30e635586af186b2024619c83d0cd52e561f88b94982f07ec8bc4bfd85ce317a5fbc0fb0c12115a5e7c00d05652ef638b866707322e663dd8846971b208c40e477785661e5c3bb4b898e2e0e625c2c5350c7d2db607b8029023640e41584b698ab62f3a4bdc15112f52d96397875694eb2db41668bbd14ea00ac10b82c9058e2e645b28bab18a62ddc623847f0c0a03e41318b5717da20c42c287e7100a11542a48555092a31241fd83f1078a313c2098c4c96cb2e641648b6d059e0b345de8a7516d22d945d782631742277c5d24b698dfe167438286db17122da40148b7b16ae20dc3ae8ff3033a0fec5c6851717092da6015838504c62da45f78be90d6608dc1c78a4a96d303e4302847f005200ac1c5838517ee302411b827717fa2da45114bfd87120e2c50f4bf780522d5c4ef88370eba3fcc0ce83fb177f306c28b8c1297132e246378263182e277c5fb4b99858e0b241678b991902318c1318bbf18012f0e0a89090977f277c6134b6d96da2e541638c5f059231f41318bfd1846277e1c7802b046e0e2c1c289de96db09bc5b682c716ed2db6164826516da00ac1c5838516f62dc411b8277071e288a5dec5470a8a0b3c5cc826f19952ede00b809897670d4c5404b5b8a2e03b25abc4770c0a3fe259bc4730c512cce332862893bf09dc51149dd80ae41c42b849918666277a4c7c54d0ae1205e01d922a8e73183c83b42ab8bf615da015c9dd07120e2c3ea802a855314d4130424f8cf215da047d02f075d022e01183af205e015a015c9dd0116023c4c791fb241a0e241c5822d045e483c0158011002614bc2988549049e2d245a382d505ae2cdc5b0802901ee11fc4c881492121093e1c3838b071208bc297822d002209842a48531002600ac907808b011e263c906802305520aac40b8991166614ac3048b5718922fb45d58c6318a60b746238333049e1f4c39887870f7e416c82883af16ee313423d873920292d5e1c3838b071208bc297822d002209842a48531002600ac90682d705a62f2c6468c01190232dc199824f0fa61cc43c387bf20b641441d78b99194211ec80a84c71981093e38281ed076e0ee4204849507ca093a599c21b070e0e2c1c4822f0a5e08b400882610a9200ac9068b33075e1efc39880f1100a2d5c16b82d31796300464080f724112d5e1c3838b04c231245f683b70b0e10241f28c4c9667086c1c3838b071208bc297822d002209842a48531002600ac906846b166631245f68bab08f611d462b8c5320ee119c2638495189a0ee42c387758fa21dd2599c46b04360e1c1c58389045e14bc116801104c21524298801305ae0b4c5e58c01190211ec23a8333198232dc3a08467098e32824c8c81704360e1c1c5826107120e14303899105a60cbc33090c108d611fc23c8473175e))) (q (q (ReplayFast.packedGroup 6 0xddc36d863905ae0b848519309132634c49d1498984de23a4812826f1312024c04b87030dfa0ddc36d86390c7a4cd4986903f042603bc05682d705c2428c9848ecd13263ab475285d32745262613785cb269e0ddc98c48e98e061bf41bb916891730a5c4c448b3947e0d3c4ec48ad915a22cc4748297117122ce1508293118922b645988a9053622b29d3ca2514860a6c52a53a594aa10cc526539d869e4e72972cf371cb209046964a8f958628145718a8f15d64b944d953a39596283457989bb160e4b9454b53a191ee17129cfc5070a494e26014847f13094dae30d936a9d9b3bac1f88ecca6331c0c37e86db0c6a4972074c20b01d24e2498c539d82ee305a9cdc70b2733472423152e5822a4b920e6c70b0399224e44288929c5f11cc71753978e061bf416982d70db9232e38187071195222638c8398910b221418b8888a72b1c642f0539388e637aa94dc1010259177694d85dca7231c642ee538f8dfa1c1c9c6c6390d094e2e41790eca713078c0f780e8a70f060c1b18348a21b0ddc12b82bd21411af688686bc9583040c30e4a1d86ee1c0c37e86db11af18d42e2489391ae224a4fbca1d06a20d544fb4a1d943a0d3c560538587e63cba80cc37b20314e0e0f481ef010e3efa130c591082a0f8203ec70b0b2609849a3807d03e91b6628086d8a0af415c2008f80a70336240628d2ca6ff00d4111494f825607222f2c4f70bc924ae9be892b06a6253a89dc59f23e13ee67dc913aa1ef13fc87b537d86a20d54494537b8bb2175c7ce4b999732471a9bcc4ab09794dde7c885171f354dd638186fd26a7141c9a9537383fe07dc49553718b1216aa9b7c35d06914db638186fd04de09ac36d533f8e064cfc84e536b821a119a9b4c12720fd4cae381870706ba0ad49958346a58b00d496252af84ee4aba9b3c1e10a494d9645d829911cd4d7e1df8048a6bb4d7c9ae53638ed6056a9b0c95312c20a6c4a3535f854a0a74538535d94f20a64565523f8c0e48fa497c19f125d23ae1ba812503812216444830b1109235e475830911ad4d6e1f784011b4d4b2e1ae82b504b9041608292caa41b1c0c37e920ca6b3084c058843f01d94d1e0409346a6af1c5c1ca534f874e4d3a9aac10302594d4e31e86dc93e30d444f853519eb217547ab534f87524c1c9a6c0b1085119b633691d6a6971534879534995962c1c18b89baa68f164c1305345840a025c07352a98abe0f12554c1e3255105060568141009127fe56f89ff06a62aa299dd33b13f14d0e1d5925ca68304cc0988a92a67f0ddc31a908ca61b078c986533d8e2e1c64583533b941a0a6c4f0533984e60d1c13053078a664c1a99bc7030dfa145c36e53358b220f92999c70b266301dc03a81f4a65f01041e453159f7e4c5400e500b854e402a8c1c1e123054cb615a907b265707a417f5329802e04b2993c48d090249ca992c50923d94c2e0f1930a9f733ee48f8532386da410a990c7f70f714c7e18f83a4a53b0af494e48cb8c6a1872444c8890622232a98ec32907494c6e2ab857aa63305cc09191e4a62f0c9c1d25315824605ca619c3211865200e0fd835510062e6497d53138a6214d42e6531186d6410a980c515098a1a4c98041d583ee07541ca52e583fe1c5c38186fd02624c4492f861f25c907563da87b90ec61dac0ea531182621924424517b857a45ea987c2ff05fa0504118530d83de03ba985c1ef01d94c2638587030dfa1c1c18091d121064c1e29b85cca483086c920530583060d7c981c2b5068d4a9e31e92a683ab07540aa53018ff6208297fc2c90db5381628b8e04a5fb155c2bb525d8b8e497297dc70f0c46199a97cc70b1faf3f5c096520d8a164832972d2e50db54bde16b86daa5eb0ae417e52f38756186c29d52f185720bfa977c321223930ce15c911c8cdb1fc461946698cda1b9c33452ed8c8e19aa975c18503854ba61a8868f25cf188c35d47df898a1f7c8ab510da21a068a86ad10521a91afe38786230d7d4b963b1834d0f6a0e52971c11502b5141628290f69093212433352e1802e004c05e52df856a3fda96ec1450605454e1b59152a5b70c9c80e52d9864e407a09ac13509314b5e01992072486015a957d2af20e14b5629281e109bd3ff67fe8158a53f0c2c94f4feb82620c447f5929ea5a70ad483d42ed82620bb2399c0570e7e1cca968c4e109b6062483b45db8e2a176a967c4fd09c14b3632483110cd51afe27986be8edf1dbc0aa52cb821207d2964c0b125913fae7f58158a59301dc03d9261256a10a27d6cfad1b1e0fc46c352c78d6e1acc7a252c58aaa0eea961c18f030e119a960c1591fd6199a95fc145060141c62aa9070a57b0ca495252bb83f60d5440151958426039a0e7c7fb0f6507368e48466835305e48ca91ac834f3d8428b8f5882b7069c0e681a882af056c0e7815683ab07540d151298ef2011c2e5926a9f6f1c5c8944d319f6e3ce42ea8f3699fb3974698823b19f9397612382391cb944a60ff9128a57300e4255434b831e0d2a3bcc047046115c62a7923d0ef215c2953c7030dfa4a9a95ac045094e0f2a715d2b51c554ade9338e3ea56b17642eb8e3c9c5738ac2ea8e28a56719240989016a56300ec01c8302a55f1dfc3e89004a55b0fdc20852ab8f364712909d2130f694aa60f780e6a54f141c36c52a584224072951d1c908d1) (ReplayFast.packedGroup 6 0x4ec0b953c38e0e0c0287fc20121fe033a9e0c60f08c14efe76a847b1bd14ef62988576a65f14c49974e5d9cba3ba423f8deca76b2b8c57a895b15e62b14527856d21c94ec60328037007a10b29d6c43723e94e9e1e5804108554e8601e8064a73f3b7c23a8deea427484c1cc538f9dba11d46f6537383ca07ac04b88eb23c94ce62ca83e0a66f1c0c37c85f6a60f3e9c75952ff8c724a861bb86e09cc31c0c37c85fa8f1b15d4813427f84fe45543f0878c823f1c8c2fe4119823e001408c4d318ab615ea5adc0330baa14f4123854d13b92a9623d84751b6d093e2ab824e946f0d444e74a1b8336067c6f149fb86d2410a474ca3d13a60d3c52148d793f62a941a98ad28bb7274452583531475164e1a88a1a81d308dc1228e60804b4a8407486fd0e060ddc01286df041609cc97f85930a2e03b494080af01564ce2074c0e901c20ddc4ec8025260e1bf438186db0c6a2d6c9c792a1275e05842ed89830dfa1c0c1bb8a370db5176e9c98d31274249b2012c0e92542009407084310b5216745ad837713b24e3c9d7870702d2235c85f9107087e145c4c181c90b5a49b44748e9f1bc235bc0cc85daa5e335bc1f98ea291af4a84105870b01d2009406e816103ea05a41bb80e116b61c0c38385cb0a2e4cdc0e484b3097218d446b82750032006c0c8932d04ae4ed2012d2a101d2169c2d48b5b06ee27649c7805f04164ebc35486fd0e0e05a40b0826f01da4a0489490b5015e02c4055853106020f9425984b925724e4423086d1130649b40124e67846e09147334b578a862d5a8b8c29d22e149860de9260a59f1c7c9cf52bf83fa4dca95cc699259d4a7634f929ca563195c97842ed86220bb28bdc6a522f530ce32b8c328a0b1a64282528f8cba4afa3bcc5670ef111762c8928e827f04fc22e47e38a2a1f8a3bbc21b0eed0bde1c582f6a5430ddc95089d98e061bf42ab93a513b21b6a950c3770e061bf495085170dbe2d6c1bb80e9254210fc28b80e123864ebc38385a919824cdc31a82cf04ca019c95893b524da4532950cb5b271e03a497b83770e061bf438392a10db61b7c31a863d09fa12f42338067007a4ae2950c21301d209bc03380ad01d944a63859281254203b24c1c98315332a641878315150915862b0912895332a641838acca4d7106493553a58bce4c6a6d9cead080635ba6d4cdb307f636a29d1d3a307f6100c6c453a39e720ff46c75397875217129c9cead07f63a929c8c2130a4900967578eab1d3e35bc6f08ea70a7e00949d6538388020fe46c4530781c217e297bc01300cd2d6e5ad92f6922f244c48b8449121936a61fe83eb1b514b4688685c496b709bc0748171272e019c0568b5aa4db4e9c9368a7905262b2a936c297054229c25adc21316b545a62af841f251542fe01d934e9b430fbc6d04a6b810613540c849e394d629cc1a789e29f2b3e5423a8e3ea16b41049a750a38a8e00a423f90bf0c59422e8b493932115397623d84791be529f614982a114f923a652a8a4313a64e949df40e991d203a422180ea951f17ac0754a1d8bd203aa0e6c377211903a64748213276e40d49899307277a0ddc9ba87030dfa073425980e90a2e4cdc36f827504c20b841329383214527ae1858a3284eb4b44660801720ee42d20e6d3bd11d2084c9db903526364e3c989837726ea1c1c25e8275241a142c87d917f1f6a3ea42c481cd272212aa13ad3bd11d2084c9db903526364e3c81f870726264c1c4f5837726ea12f495f883b0e061bf450e82750dbe145c97293a308662a3a13ad26d277a23a410993b7206a4c6c989930713d628749c7903f0e0e0ddc9ba84bd257e20ec9d882750a2e4cdc1708e5d19bd49b650e93bd11d2084c9db903526364e3c81f870726264c1c4f5837726ea12f495f883b0e061bf499d82750dbe145c9dc92e484eb4ef44748213276e40d498d8589276209949c88274943b4ef44748213276e40d498d938f207e1c1c989930713d60ddc9ba84bd257e20ec38186fd0b5a274c9d884310a2e1b7c2ce93a7278127ae2b0926d1439176e4f58a0f141a19242b685daa783290c52a93bf83f64e529ded3b10a2e4e5a9ddc2c706054ee65028433141940d6109843f20694ede05780e6943b1c0c37e83770db628749a7905d008628da82ec561045d28de38382cf05fd20be417888884eb162473a8d0b1d423aac10c82410a9a15047238561046628dc2e680110b8a09d466086011d46161c82e878ea76b4a6451b85c49307290c52b830b146125f65218a57062e25fa4bcc98312fa0a6c4bc5395a72a2222523c2b5214122ce4598a4699c3342c75582411c8d3346670823f19a1075608a81d4a5ff1c0c37e82cf25fd4bde38186fd05a64bda9c8c55f08321732417c82f27214ece8769395905e4e529d8c8e901d54ebe108836d20f14eb60cc9234a48b09dc92253ab944e291414d8a5c9c0f38342398e06a75311cc4c2534f8ac208c2999ceef08fe37c298cc02313094c262429354a48b09049224f3f88fe11d479f52a78c0a181c6914cf1a54e33c42398cf8a54f11fc23a8d4ca4c312249aa516988fe422a766cde707de37b24c4c6050c5523a647489890aae1c0c1bb908d13b318e42be4989a63623a6474826f088617e2474c26f11d24c348c1898904de40fc38587030dfa084c953920d204a03bc9309333015a)) (q (ReplayFast.packedGroup 6 0x74c3758a0f137a2c2c55b811506a60fec35e4849855611ac258843108563fb42df922f27e5093e155846b049e10c430f86f50a22074c0ee86eb096212cc58189b910920b2e1828a95062e2b2410a82cb074121264248115141643ec31f48cb8b8e0ef4216424f849e1bac0ee81d30a221bc437a88cb05552c9e30786110c021444289802b165a2ca459380fb08b20b643f78b2b0f2e48ea465c6110a6a187c25984b113722c0c54a88490cce044408a883f141620d431a8209160a40547d884f3249e1aea127c2ab0c1e184430f86f50de214443758431085616fc1278b9b160212cc25885d313722c0c54a8667107e20d44658b0509e61ae254ac30506223fdc54a47e587521f929f9c3fb26a9195634e870d085619541ed853a98df31bc57b536783d610842715133a2660e5295cc42708521c1c0f784aaa24706340c4801c8d43156c255443b831e448a155c51308760aac25b86a115dd496e2188fed24b51a8615584bb0d413fb638f8fec97370fac64d42ab8876144c1558c2509fa13ec57792b91736188c92d52b98a262bf292dc51315fd0aae21d85110a262be415584312572465c92d52b99ff210ee21d84b30d413fb627e936725711a861558b9b07f211cc1fe83eb08fe325c5c18bb924c2325221dc4b1096612b4155843b0a2a144421893f30a322b8c57888ef1fda13f41c29435084e12941de870d0d3b1a74350853aa86b10ec381870b0b7e4dc49b083fb198d4fce21d84ad096612c421891991fd9442e2df842a9fdb2bd437a851503a61bac2188ae3136a2b1418b866b1fda211c02587bb07320334885895a85570fe415583fb07fa32fc1378b8ea0db11ac2888513086241b425e87250a4a4e441048af912ba28241ee808d09ea02645c7506d89762bf27fcc5130a2a2b92597c0b108592c8e2a3906c85570aac288851315f20aac28a851315ca0aac59184c709f62cbc5cd84cd0a3213f428983db1ff216fc2d58aef07f611cc65a4ff98a2610c421681f30e1a19c45778aff0c462bf2597c43b1736144c659847315dd2c8e7fc84cf099a131c155843b1736146c28c93f30842107c59792b5179a07d4a1b802316452cbe2ad8563165e1c329f9c3c527a6156c5974ff9984a0aae7fc82ab0a364fcca19c08307cd3fb637a81d303ba1bac7f654318e0e107c25553f39ff20aac1f093f3093e10c4a1881f30e1610b2a18d3f309460aac0fa807f24fd4fce7fc82ab173614449f9848f202a50d42398af0a7e72e6c7fc82ab27e52c3e28a8511095a2c3a9f9d015286a0ff42a38b67005241b27fcc2ab098e1334267943307ba146c28c84b1286210ec59783a91f8607d4210842309564fcc7fc54378a8e41b4596543187520fec1fe9431164a09bc5985431a8624d82a1ac3fd171550ce21d82ab099a0ea481183fb07fa2e5c5c98b25284e3fd427e85aaa86316fca1854278ab2509aa18d27b0e1a509e32a853a855716442c683fb0876331c29784310a3212c4155443b87f610eaa11c49f0902131c93f853508c13096288851315f11f962c6853a88770ff421d8b9b0a7e15ac21887e508e641b40148bc9184a17e41fc85d9197e123c57947e58fca4d561f58c9e8fcb0fe41e78cb5197e508c26385350912509c5e4443b97360ff41fc826f07d650c42c6853f0a2a2e3c9aa8b8b08e641b4a10802300521fa459a8b670f9a1f945b98bd30bb22dfc21d803d02d202fc0315355898e49fc00b807f01062c94240942508c611fc2518b6703ea059c9aa543184de0ff45c143d98a2a1444039858707b150be1e584b300cd50b630294210fce20c4599542b807a019aa14c0130259509e23f8481284b1444578448989124222836c473075e41b4a105423997e2e5c64f8bd11969508628885130c0a1142a0ac07b00394d560db935497370ff41fd94151735507e03a807b08552f4e28a851317a55076836941b8a22144c07c8452a8330c5c424541780660ed2a0ac26f1999504e1378b9aa8231e0c038825502f61cbaa07c60905611c86390839ea363007c02b4b3f8a9e00c43df8b3f1f8e46c2a06c6b30a861682a05c03b00c9502690b842aa80f13f48cc54058712194c3864cb78b4a14ea042c085196d4ff602393fca80715d429d54018e5216fc29281e508594ffe7d08234a7fb159c1e453fb92ca014c4df53f98a5e15f2888c4c5222247ba9fbc9d300a625d24d0ca3d00a626829fac011016608cc7f353ef9fba4fbc1f246138c2e184c38653f38caa1c3430b84aaa7e333047ee93ef81663f4a9f6cdab07de36f29f5c55d04654fa63419080a7cf1834305870c9733080438b8b9907314f5609290b2a3131c8c80150a581524292873d0e70e52110c8c493d4a7cb16a42fc464f8ca2193c29d53e38b5e10dc2f053df84024f7a192c325220d4f861008053053e4f7e8ef80d4a7bb0a9444453db887a16fc9ecc7290bf94f5e09986470e2e0e643da87630fea210492f91d708ee199a870c7272549313e870888888bf0f74217405d989e0ff45bb405b88be138a000c05d0002016a85cc5470f7a181c85c53d5815e49529e9c3c525524f462b1870ca6c349ec2bb535da6ba4d82511cea91d5a1ac4757493194460a9414d89309447288c14e8936a79f43d414785cb25514f3600e90b300760a3a9e5c201072d4f261ba812703914f1e8ef80d2a78b) (ReplayFast.packedGroup 6 0x281446b427586ea09d2558c0fb281d2a861fe84031f212a761fe84031f192a4e38390bf06012a262c683e6943707fc9eb4573852615ca50cc3fd07e6324250bca171b120fac6c34a1787fa4e12424c3fb1091284e2a285410a8e3e72502c5370b5527962978576938f0f1c1e590470a5e0f9a4e2c38b0e52170438649c38ca60bfa4e0c2b705f526ae8b181c0934f42742fb4995887a44e246bcda910ff145c82b422198fa0882424c85b07fa0fe46dd48038cf215f23fdc321220d15ce183821f1c8d0ac650d8d59033a35c2111c54f05ce08fc2b9880f1f8e03c4111800b05611fce10c806d0e5d1bd607c847708af181422b46f18de2380c2398dfa8de311fc23a8f168dd71e0c12946e78ef202ec9fe46bd830a082427f81c48b9313a442844a989d6463a20fc6e70dca112424c84c305bf1fec3f942ab871617243864275840a025c0e3424fa13a17f20e9c51503a6093c2888ae683bb4dcc83141d98ab60f120e9c1d3095a07720e9c1d303b20aac218827521f62c9a13ac1d30862093c15584a90e3e1a647f685250752078410784df0c1e0b7c20f86d304ea33042c684a100f614ec4e18afd10fe16f49dc84f5178206645c742dfa6520b7c66086de8953074c0ec84310556107c917863f0e52183430792d483bb093c7fc41d9849e12c47fc41d3849e145428981d309622b920e9c515049e13fc50284fb09fe13f44d584b30556145437a824f13f649640e989c1138e27144d3880316520c147fb899483a70aac27e84fb0dd607740e981d90a2a1bc437a861f049e13fc4fd863f0d7a2b8c2548849069a45ec46b46bd96262c6435e8ad29387093c28a8ae293570aac28986eb03a6076428a86f1049e146c28c8a13097a18fc4d592db15a126ae58b8b0d0c3e13dc2548355138612ec58a8c3313960c2c54e49998cf2420243fcc7508f62ec241fc2cf068d138634e87e509c10b2e391871d0c7d093e165824f08621ca438f8519232e0f6c2d5841e842308441ce42cb8a22144c57c824f0e3e20fc33082cb055612b431f483f849e1c942888b028597093c288883f0e4a2c0c155861f049e184441f87250e3e1cb416584b30a2221fc1828ff713560c5c1858998935726ac1888a8890ff093c38f87250556187c308883f0e5a0b2c25694250e5214445648511160a1bd4375861f0cce211c3dd81d326ae0d341cc851110060d4443f929d20a6286412b829b13c921fe2888ab285971bec37a851103a61bac2898b2115ba2c7c43f8c490a26144456e830505960c2c88e8aa090ff1444289834d06aa0d4450b887f1579272e35d913126ad20fe12784310df21bf4155860f139620fc394871f1406107a504d131072d272e2139367085520fe28c824e8cab0dd40e2424f855619542468513049e2bbc25882ab0caa123441f824f0a222bc427e843915e616fc4e5483f8caa0aac246824f0a222bc425884b30caa139412782ab0c3e1bd437881d303ba1bac21891bd09fa281c4ad89b515ea2bdc058883f0632293a41fc667258220fc02588350d760d548068ac4939718fc4e58b2d27cd272e155863f245e16fc9f383fd04de2c9232ac24f08624e444e584ad12b610c429281e51396232c25681e703c2093c2888af1234a10e457985bf0ca9272e61284312722272c289895c939710c429281e1049e08244e5851315de023415581d30dd6144c241841f1fca479c2ce8aff23aa2ac24e5c51314110b2e288851315ba0c5c4e5424f859610c4127866108d62a4c58ec525041e12f2549ca93049e144428984fd15f12a4e2898a93049e2bfa549c24f0a2610c458e91bd152628225cdd2e906162cc6429884125f52a4e27b82ab08d60b2c330863f049e187c37a86f103b2074c3758513097a30cc5498b29158e0c9c822834d0d7621543b583fd03492ca61858802963b093c155846b0596198431f860b0c1a14d458e85bf0e1a07cc5968b29209e0ff45924b1d8a22144c1558b1d245e167c1fe83eb172e405464f4b2b863e4112593c63f0c1a183c7de49b7831e1a941a342cb849e10c416591bd136d2bf634c84fd0e1a079c29249b78556187c37881d903a61bac2898afd141212ec33d89b7164e496c57f84fd20d92c9e424834d06aa411456344a986aa2122212c55b17990b2e612824f8a22109412784b11605093e12784b3084a02c4155861f0dea14440e981dd0dd626e44af82cb2582014c5294425884a10c41278b270952109c1ed83a90cb207cc15593e70a7512a638084a926cd2c9e0f981ef08621c3459383a7077a1a72593c4ab09a6109a212c707049e07bc21284ab0556183c9a1441f87f20fec65f424f849e11ac15584310962107c5948b2b164d2cb61fd8b3096570f7423582ab0c7e0ea4155860f1f8650c2594c43108560fec2df937126a9212627b91930bc9107e20f82ab049e12cc21891bd0c3e1bd40e981dd0dd613f4a038525272207847f2849f2802212421c8a0d13761af45654849925a24944a986bd822a506220fc24f096210c420f84fd0a4a4e440f08fe5093e5004583843912c5107e258841f09e62c2a20fc24f086246f442482ab08d612c425986bd083e10b42df922f141e26f41fd8115197e2f2428d92f8883f129420f90088d7b093c21891bd096212cc35e4b27885a127c31f93e7165a11d45934a95a7ce18fa35ec6f103b2)))) (q (q (q (ReplayFast.packedGroup 6 0x4ac28484930982222c0fe88768d1b1c44387891c8983503c26083a7075224140f5868d0b5a10bc476468da81e13043468877014222ec9f988ec8d1b503c346886b110e1fdc47c864711e12416104865491c70d7c8d048878a261444488468d8d1a23ca3fbd40f0982082440487b10caa05d40f58183202e1fdc9f98faf110e239c16b9058910f0e34439839706a2236a3fbc88d026623fa260c515111623e447b88f110ee23cc099870f0c8e16bc21b80a303fa1a34435880d202e1fdc3f091d709821042435c37d286d215e42b8877264a226a42bc88b017e510400a806311da11ac1d483ab1136515ca07812b11e6124c1e884ed1c3e34fc0a882d71e6106a60d488fa90970ea455941a9a8ce239c1aa81fb09f20ea442588e30352167446b8089034a05e4a1c41a986aa1c4c0fd84f910ae221c0bc91ad035247bc42a808910d61ebc9ac944c90af50e41aa871303f613e41d491ad0352215442b80890f5e1eec55988b52576510418b890491c7239c1aa871309f2064c1d483ab0ed21dac3d988552576224c47191ad110e0c5c48c488787520eac44348e3860a00641d4859d0b3e235c04c88e3062e222a471c8e3123a4caca34c729088617ea425d46711ce51a43b487b3109551a6a3388e70e2613e41d491450112235c2ce940710ae1eec425c84b2575519e0c9943d8e5a085400c83a906d2454481d943c919f0e9c1d588cf18ae23faa32c64911b150c61d383ab0c8e1924a18546386860d140f086f9074151864888c5711a9517e75183f11d593f163048fc4a8bb02c4217545b8e320a6c2f15459a88216aaa2bc8ef0a12226aa2ac3f31ea5514e1939044a8a30234440544f88723092a26c88d116b0f4445a491991c610ec48c4b378d1a1c4c35d4839874a239a3cbc5470c0e2ac43cb8839166d414632982fc9f8b03ec19982b31f8a4142a25c183068551261b48af888b3144c2888458a88f00948745445853e50da393c727073d2c6615a82fd05f61c0458c537f8aaa4dfa48ac7010db5236646c8c571229510e31e86e0a8830e9c1d485bf087a109aa1fc4fd205d445e0129116a87b0264559543b86d60c9c830489185ea08ca443c8910876221aa1cc3a90756236c21d88f2a86f27ec473543587e23dcaa18c89718ae2282a17c3a90756469426d81eb0e063f4aa12c6f9074540be1d483ab205d2cb60468b2ca83304ac249540f89fe4dcaa03c35323e14fce2e583a7075202ec21748a983d2078c0e2487191520a7c1498870915321bc14c88a8a7af09bc2fb53b98b7e109a9d6c8ef113626569b9820922a226549c2c3a707520eac47688f309ce0f447bd847308ea11247c18e1f11e212cc2588c5711260b647985373830a46929b3c4f309ce246a9aad07b0d360b4436e535187a223f27cfc0bb1f3d4d0e10481c692130ad44e148d191a2315c48452f98a6215d44d352eb82fe04940e24fbb9f76468a8dfc203237d4b763738fd2a5b7080c97552d586320c544d844d38e1a134c93152c98d9e1b1c3864fb986a63ee206bc03d01ae019294ec4131981498e3098466a4b7290c14c8a24a49f42042fe40d7807a035c0335169856a0c0a7c4c5630cba2f32592ce2d08ea3e224e3c44327b1035e105803d074e493c058843f26b2035c04491211f7e41bc59284b322d2271c8cd91230dfe29d42929423021d49669ac843f0e3e149459284fd209d493e2599178998b33142018b90993b100c1f98c9ca47b134c24945898b12162c3864adf92de0a7c56f49558542255291dc5c50a76163c7e94abf86ea07224ffc4011b2927d62c4858f21d1164e4ff859313ea0d5455f4593869e164a56bd1a3266a2b5a8dec1e50dfa3f4a797c3f11e5d2b5e7ee828a94bb183c233496b92d62b5c52e51b7a3463f7256bc29f15ad46ae15182a51489465e1c580b3010607d28c9c2d304e52a767d39350801309dc2c292630012094a53eca9d1b7e2a741fd8db094e729f4539829715ad463e391824e9293252414a829312a92526539829f1291404629a9010a3030dac830517b816202ac1f251618476396289dc095265103d60ca80f5023926a64fd89a8a1d71bec38385fc979f0ccc5e78254a17f1de47dd90c91fee0f327fec1331ffa126a836c0af051d418e21c91aa8447181c111499b93360462829c65d25b9411e263936aa023096c42e500d85ae0b3c7fb444f80661cc4397844f240d36262438d88a01332347e7923c99770f9c7de8cba9ff3165426683e69fcb104c9fe4fbd810a43241f14f1780fe105c1f14e07899a4ce2701c2330faa00fc7e94dbb8e6232326c4c60f1923131c2334c7d88fe3d8a192c6530649312687580d0984b07e4046901097630c2414d9394965b05dc1a981a4835313c40d44b2786124582592c2130162411c9a680ef0b8e00f4a17495792ae25041528a4a92af0a841518956964314d42334b1f8a6215f21b8c37122a1279e30a82c283a3181407c89e681af084c03d90470e16171c96440d181a2074406b4771870204c43b84b1983d20d1a58bc71302f213c460b4b1381464eb2581c65705720c0a57ec34f21de05dc8db4af98e560e7a572c3710e410bae388913a85d31cac952408b8a82022a141c21f05d20bac0ed86f305052b76264846095a73cfc7034aa19542370c1fd8db495a34dac62b415782ae2af60ff91809567) (ReplayFast.packedGroup 6 0xeac35f8907086a41ac2398dac84cf04bc0f081d506720e8c00c819301320ea482b914d28ce21dc0469365285e099c6cb83ef1b250e8e00c8193067202640f081d502ee04bc1d484e509a2145c6d4884b0b3a27141d184a9a87a239a1d1c8f90e2e07ec4388c17226e514219cc1eb025e14dc19c85ab04de495219cc1e903c207540bb88f90746139425490431f56239c38b81fb228a1d9c3b487a10f660ce41ca82a7060a0c5418582ff115512a609785330952110c2be85f8874707840ea83a323da04bc254c26b10950e8e1d483719e9e3d441f78f6083ab0d341a783a311cd068e2d485f6825f50fc0d1812f03aa0dc4254844527e600640c98099086223e41d488d70b3a130a349c4b300c5130e47b88bb10ee1c5461244a9887e23b21b8c1d50346001c20484450a2e40fc9c288ee83ab04bc47981a303aa08541b841d58886510400388e7069e12a447684ef07a213143ff876d2152044428b81d4895313bc0be88fd222221ea097c8f3000e04bc27388ee825f0db409788e706e6226a1b6c00711dd04be47c8717071a068c479817d0d260e9c1d5889b0a1612a43ff88470fbe2144261812f11e2315c25988850eaa1ed43b1836d08ee497c4454755871a4e1447c8717071a20ca254c8f90e2e0e3400383a707561eec3aa84a9097a315c442882510674fcc21f944110e60e640ff888a904b0e349c247df8a1623e438b838d11e61c7c1d383ab0ffe211c42888f118ae12cc25588850c821c04333861f241d143618b81ff27b912a61c6843107520eac259938511e24fcc21f8449117621dc7bd83f3227d07561d483ab1ef611d470f41a391e61c7c0038019074e0ea487d84a90a4a4e440f2820f013210a40d1889f113a21b427383d1086a3dca0d1d199000e13bc0d1887b11fa023421a8dae8347239c1a784ef11f214e429b853303460754447850d1119075638b831703a912a63ef84a909ca43ec47986930a220dfc47c8007074e0ea41d5882527e650dc1c687171066229448181a307a2131448989170f5e191c7b48f71081a2032419d16f104b12a427290fb11e60ea441988c5112a510445e84c50ffe1db441288e7228a02242d48da8906712a427290fb11e60dfc47c83a910662294a189441113a16dc9808717113120ce3ef84a909ca23cc47c882511ce07ec1a788f72882068c47887a98e2e05f4349851106fe191c42887ff0f5e1eec3d4880d072e09e419d41a391ce0d3c0fd88f90e2e05f41d383ab18ae12cc44983950f721dac3d781a3098a04544464825a1f60ea442b47df8952139487d88f30d2614441bf88f9000e0ea44868833288223f426287af22de22fc2db87df101a10d438b887b11ce21148b586d71b5112a627288f311f2001c1d383a90e2a12a441988250b5a16bc21388fc906723e400383a7075620ca412c6930a220dfc1d383a9101a202498087af104a23f488493f3269a22fc43d83f120c512a647c871509ca43ec47986930a220dfc1d383a9075612a4a1888d1101a4c043d7889d10a24ae445048d1874e0ea42d685af084e2272254d0fb075212a444cc8e710af21146d486d720851a363468dac908b006481f80988953139487d88f3000e14e400c83a903f60d3c42280991b521b5c91384a90f72247487644a9869e1a4c1d584a8908b0e9c1d4934d069e07ec27288f311f2211404491450ece1da43fc87b3098a21449ab830b119d2116109834f11f21c5427288f30d26001c29c83a9075636a436b9227108a43bc3dc84a98ed61ebc85484a9022211dc70b4845875236a41d3934d0b9e13941bf85370a660a6c98580ed225207cc05792c9117a190441bc5af260104d622481349067191c32488d090170e9c1d586470c9251823cccfcd190d1d962398e2c8d2311fc6d181bd1c391a362398db48a1b0ea41d591f28a031c7c9a9440f804a41b2003c00711f10db6333864911990bb62a092830a9a41a2003c007095a23c2003c4b9000d06a62df85f681370e9c1d4945c800f222c0d480070a0223ca003c1a90c7a04cc28686470a260e9c1d4800706da215ca1b837d0e2e0c5c7db81591ffa0d343b087630f321c7c28393750dba1a1c34d880b05da1cec04d840f085e23741a7889c85db05e4176436d800e06a444c89190266191c28986a908d61c5c0ff815925823ff47f787610ec614fc3f887b523ae0e642268989106215341be838d0d1a219c4028691101616cc47640078a1a191c28981a90d5211ac1b687610ec61d943f887b5108a475c24d844d00662acc05f889912320df438b81ff0732199c33582470a7e15343a4862b106220dc41987450e6a015c4c780070b5e2014348880c95671fc48eb844d0936191c354846b10ae50dc38b83170732199c33582470a7e18ac4198735131e2476152887686db06a431e81330a1a0eac5598857123a239c1b68507208a124c1829164923b18f41d5831712392ace0d4863d02660eac44c8919123b497c0888507092524660d4903f11cd22661828317275e239a176c17502fa226483d92d3054e0bb444b47498a7e1d2440845018a0240ba286c1a90a1a0eac31e9418920b081404b93b690af07dc0fe886c8fef0e9c1d5864728c906a625c81a88d1b0e9c9f99007115913063959058835306a447d88570982226c04b884a898306a444d84ad035223ec42b868d0756)) (q (ReplayFast.packedGroup 6 0x1c1d383ab089211d44788c570966233444581fd02620c4428b876f02f24eb221dc3a9075610ec28b84731ef510ee1d483ab087514de1d6836706da23e400385390c7e0e8c31188fa887711cc7b843a387523de428b8f8286cf026c1b3837f897e50e21b3c3ad04fe51041b688f9000e14e41b3863f0876188c1bf83a307e24dda1d1c01904e20e8c8f6899501310e8e1d5850f0a2e06f4592437f8746145c1f9837e8877246c1e8890686cf026c13f944108760d9c26dc50b04fe16a4133443b91c20f4446e4367875a006413f91ed06da0d9c04c827f075216a47c0436786ce26521d6c27f06da026c00384e509ce13d40ea93ad205e23841b388a287470fcc6de43958d360d94846430b8c920c2c333427f84fe23da1bfc3ab0d1907560ea84f30746229a175cfb31b1509fe1bf82eb04fe0e541d6843b0da2191221dc3ad072a0b941d5838706da422c21d88f9000e006c1d483650a16410c09688e70616145c0b58a168877001c29c801b003214cc0de8645025a026425980250cbe4b221d6c39507560ea421d836d000e14e431f850f211606f4425439587560ea421d836d000e14e41ca863f26ce1aea1cac3a9229a0db41d5839506c20eb4321938f04d20b4485043ad86c20eac1d4843b09ce13d4451871f0412060c9aa81c4872b1a6c38f83650db909fe175853704fe136c1ca83ad0b551aee1d584e99dd211cc76e43ad872a13a4466439586da0eb41ca846f0c8a190a26dc3ab075210ec1b680070a7218fc26d869b072a112446a93051146191427a86428c8b0ea4261c4c31d9e0fec28b902089870fc41f585171db10e561d483ab1d920fc4770427f87560ea421d82eb06da00641d383950d36130c1b084db119a315c9828a471222093427382571182190c46b851701324d3446783d1086609fa321c3a90b933b9c1f88eca89b714e4003836106da0ea41d59227229a09a483390a1148e225c16884f5271d130e1ca869b07560bac1b680072116130c1b284db09d30d941328a4689b7006c469871f09661b74285812c89871a6c1b0840b8e3e1b6a1d6c3a91da20fc4777439585d60db447c80070a720e9c1d5863f140a2364311859f1ddd0bae1b6809b11f2001c29c83a907560e543238649081610ec40582eb26ce18fc50287f70c46167c1d68f8688170e9c1d588df18ae23221ebc7010db90ece830821101310e561b6809b11f2001c29c83a707520eac175863f140a0e54473829b076610ec47288b70c4613cc2cf93f31ede3e1c9bb840b11b90ece29c80070c7e0db447c83a926ce23ec311859f1f0e0fac9bb439586da026c47c9043074a0d34182839506b623921cac59f16621afa175c2eb06ff026c46d42eb8e3e1a6c1b282eb20ce142c62682690dbd0bae1b2904311ce0a8415282eb06fe21bca1f821324b20e5407680af11590e561b6851727090dfe1b29043003202644568025228d0bae00c83a911ae026488b88ac84cf1c7400c83a911ae145c04c817d804a17ea04dc09b06d904be84b9292813723e4097809b04ce0dfc1ca940f0a72001c31f817d07660baa0bec4f30c461c3c34786470c861914324880b10ca05f21d9c4f30c461c3c1c692e910a6210497d830b110a235425984c311a50e56279870f2862225ca1e8b9b11cd0dfe1bf809b281e226a1bfc3a70756315c172826709e623e4311870f0d1e14e4003812f0c7e0dfc32386430c8a202c434817d82fa0e541d483ad0dd21fe428b884d1ef20fec35c43ad8a6e0f441f883eb119e51649bb4395874e0ea47c18f6d07a20f5c1d6877507650dfe13384f311f2188c29c8007025e18fc1d4837f1f060fcc1f893ed04de3e6a1bfc3a70756315c13388f90c4614e4003812f0c7e143c1bf884b037e06f470b851906a2239c18f925286ff221c279870f0d1e0dfca2084db1202244427488090b6e230ca1b90e706a221f41008395062a22c2274c6230e1e1a3c41e884d238e4ba435d830511ce0d3482244db89e6188c38784c311fe13143fc884d25d250da261c4f30d1e0ea41d584490b923df43fc83f1109a1ae2254c30507490e56311870f072a272c3da84e91082202c97d43a389ca4dcc9b3433986fe1c5441b42eba622239a04dc26706a61a3c0978193000e026c28781d50a7218fc47c80190672242c1d184c3013212a48f6876b121a215417544c38752212c6d2944126a10e8e044808d109647b443d43398e1e0ea41d586231f063e4c35d83f308ea4d8c42a409b81361a3c133c12f11f5075627c84f5121d026e09788f9000e0e9c1d483ab04ce026c380870709c6136c0f081eb09ca0ce40ea842f0a2e130c940426787520eac37c851909b5026e1d483ab04ce469427187030672139428b821303aa026c09788f9000e0e8c261c08909861d5438784a90ed6215435d82eb0c462432254c193025e12a23aac193025e0dfc47c87f7120e247c28a87150b5e20843b484a9a28a12a2261c08901360dfc87385fb0b3a09c482188e70e2e07ec8a2910f0ed61fdc48388c70a2a16dc40643a38a66212c2be85fc8673064c29c8007025e18fc47c8019074e0ea404c884b28820ce443d888110f2188c28b906b07e60ff47bc4339825e212ca208517011a13940bb8539000e04bc31f88f9075236a42ce851b03aa47bc3b588550672243c387940686730ea46d4859d074e) (ReplayFast.packedGroup 6 0x2a7a484c01100c9241e1bc81c49207119c30786950db92406266923c91ff13f49c848fd93e227e247dc99f12e20d444b9483f85ba20fa47cc6310a750ba618282e9107523de30385430d66161431588310f0603c45e74799a40e09243cc445581f211d422a48f38e26446a478c7110b3e418a477c59f272923b60fc84f916590116022926891d7023480d48e7831e1a941ae9302868f063c35291e708ca0d1a472d04f07ce165436f48e1840626bc0e048df8172007246ec1db02b1236e12f853a91b315742ad8049003923562fb88d38e0e1bf434248d186f607222afc55d0af50eee2af93d0806b155401a827707763f3c83842df85be0eb2003c007231d233e003923a919b001c97c48c9800e469a463c0072021138600384e0918b001ca0a469d800e1a72461c007284d230600389a6917f001c89148bd800e26aa127c007049d22ee00393cc916f001c8b1478d800e1e32327c0070c9d22d600393d49163001c89248af800e500a456c007196d22ae003933e914f001c98a48a5800e4972451c007264d2286003919a913f001c939489d800e478a44dc0072321226600391e4912f001c8e84895800e44ba2e2c0070b89224e0039184911f001c890488d800e42da445c00721392176003885c910f001c83a46e3800e1b8a442c00720912206003903690fb001c819487b800e409a43cc0071fb121de0038fc090e7001c7df4871800e3f0a00ec007003914ee003853a88d3185c264846890df03dc303877690db1c0c2fe486b83da1c32434c4ed1169219e2d8945a86cb0d948a3486586aa2c5a424c4311091215e11e8b3e8db31a6436c482b905624c2429c3231211214630b8adc909b08049ee484b827a27020c4c43d2801016e0c4805a908b0d8452341d383a62eea41cc1d3182920de0e98b509067074c654482583a6329a406c1d317b5202e0e98c369013074c628480783a62fd23ffc1d3170d1fde0e98caa8fbf074c64947d183a632923c9c1d319591e2e0e98c828eff001c859477d87024aca2f2c1f70bc91dee18b8fb68e8308643a0477582fe23aa3b7c717253d1db621e90fa8ec304cc8ce475580a6033a35fc20f0a491aee38f91488d23074c636468d88d6119a345c20722bd1a2610690788ccf16749ca46459d2a0ccc73c464381464f7a2dbc31327c10b7e16f88508673191c19c45738d321b722b7c34303c250941a24539800e082c29c805f23c244848be4539800e03ac86280ad22410f4e1bd8cf2855f001c96841dda36e4a620bdc00703b9054e2e59334829b181c2aa8547004600c410b82e726fe1dfc3be877b0fa21d143c98807246e487c02b9251055e16cc1e984350146054c0a6817b0fc514de24f90f48a6700a42a389ee888302c422044db8cde19dc386444f837a112603d809887ab17a42f893e68757170454943a98ca215a21d3c71324120e4a1d1c7230d0617f21bfc37f07f20fac765437f9d8e0fbc76a4267800e1a7c351940282ab4a9c69486091a99013e15890ac803735cc2018ece802b25ac8d589551275001ea1b801b000e0a844574007802a50dc00d8267000e12c425d84b7042623c444588ef026607fc44487b50ec605540ac8111022a012c44d809706ea0704679851721810056a1b801b123a006ca1b871904ce001c00a93f310ee23b425d8437014614dc9ef4015800e005425d80630a6e001c299804f0646499467d88af119a087c45d413583fe313c92f40a98a8e0eba028d11503d6216200dc01b074622bc02888f710ee001c39180150a6608cc85580a911ce0a4c45d40a9a57a001a028c8f7003622bc00a83a30a6608cc1338007074e233443b9007215623b445d80a90b6e087c140878b0f36471425888f080370e8c00d88cc809f099c685401b802a02fc03288af009e0e8c13394451a16001c33d8051002a02fc0328267000e006c1d58201096212ec25b837f11e223bc9a081590c9a33c43b0812d0fe2503c09a88f280a30ca4473404f800e12ec1d18537009e23dc0038723254a239c00a8533046642ac45788cd0ae622ea027c537002a0e8c2998233000e0e9c33d868311ee22bc44588cd2156014402788bb043e0ea473182471c950ea647b90ab11760e9c80388ed0746233410f886707520e8c466821f000e19841d5854707aa112473543d5843e099c00386610a9a15bc123880f214a1cc43c592ab07710ea6003866107520eac7328e6d1ce20f4c1ea854d0a8215bc407844f10090e8e003832311ee20e41d184db0a7222bc14f88768a73421c1338d0b0a6f21dc45780531115136e1d1800709b6026c87390b089b7005403384432619112630293a8875b193409a43a38976001a133c26706ff001c25d888a86db1c6c9c6426784ce50da1b3c7030db9099e18988ae83ab0a64852409b8ca60c0200cc68b0d12201a003c09b06fe0db41338539000e006431f81d506ce0ea41d5850f075a0ff42248f7d074636aa224c3a9075611cc34843ad87d6099a1b3c3eb06cd09fe1fe84731b55006626d83ad04ce10c413f801907520ff487d91ed013210ee1f58da4874711d40de8e2286cf0ea41d58f7b08e63e0a133c36704fe0db41d483ad0a6e10ec1d1844921f63dcc368826688930eb4321809b08920d8446d464387520eac28b8f7a889309fca20836d11da110c43b80a3013650e4288886b11f2))) (q (q (ReplayFast.packedGroup 6 0xf841f1852f225300441184ffd8e46179c7fe50338bce17b42ae9032a24b34e475b82471ebd297e79183008f871f0c2d049eb94be27ac5224cad86ee32b2891c37704e53cc61f88f309e4b3cac1fd8f24a24341b40fa4f59805608f411b8b429e9b3d641f88f4c969300ac6038239169136b66d68b3104ee39641fd8e5e946734bc75482391cb526065198980a23b308c2018b70932f0c4c1838996989b45ec62683e4a22f13348e551059a5e3aa41238f409e53274c52c8355148534ae391868493d3280418789e899fb3ca474f82471a55338667e8ce081d303a4724823f1d71395e72b8e9f04763ca279bcf3722c23a92765cea514970ff46b74a3784163b2c88f45db8bb628da51cca4b1361261e51c8986a0cb30942fe417d8b5205f2520c443220a09bca3485f90b7a41922edc5db06aa0d3c5204a3793b628dc4e8511185760d0a884c2bd0689441622180eb02e243be92a80ad00cd434627c90c583f643124aac3f512a943163899132a18323f41aa8a85869e2ae210fca4314e2087c5424d419a82336c1f88ce29a83100c1f98d40a14f4724447443b87fa10ea02dd0a700b542de15c888aa1670ae482846598cb21c32466c723119942c6190822ca15b170482e50ab81060f8a854cfa10461401e13780ea9f8706147e14441a00e50ac220509d8f1a19e480850978d364042849c7030dbd421e092801c9f8707b443581831f8536567ac84031b290e4e38b839289a30e1c2684c258b7616f4612434ba3ce11941a5507b843a08bc83cc02b210540fe938903ea0eb0eec7db503f8ef247641e242df947a28c45298a5105be293a627d03f134a0c544de40318a7e00c259fcc4f0af9062e01d910523f248e4298908315ba062c45f801d030e1a9a268c067167e30da1a0c4d12095021e0f4808710ed06361a081090585062e0c6818b0d4d41c61c48877003a07d4084830280b70074660805aa0db22fca194da787d6369a525ca4b061a2a32835d0c11f5528ce52283091465051e81e8146a0d30ad497750678e2e4e7250dc31714353cd69c18f3507fa362a3bdc1330ef533b669e8ced251a3472830d3bb0601416643b8873065d00c61208030a09b14c431f504980f6133c1f1503f86320c4c566503787ca36a2819c3890a763c8c30a930e989b31348e148f98e4623348f585f70d0a16ec47c44a7808a129c0fa50278cba0514813502f86262b12813c301058e414a810ceb91a1a0904724501b8416229a4bbc8fb12ed405e02488b6a0231c7436d417d8e3a05f26b9c3fd07d635ca4dcc9bf134a25d443289b89ffb18544574fef9e460bfa7eccf2322393f3e0f381f102e53b2e05680ab114d19ae38a866a913b01ec217459b8e02166a048c0d901be22740488eca8b37166c7914fcb94de124a1a5c6a506953f0e2c486a6954b2a946b04fc18c2641da46ac72311a93efe0f381f301cd21b637c886c9f6f01141e54faf9f4208b27d5c20503852ca63248b289f27038c06d81f49f073c8c3864f81864623e43424f7d807e08ca654c01119513dee2e0838b0e46193c3864a39861228e27bcc9410c4624fa4cac47b13293dc64ca847f212519668ac86590a753dbe33287989edb14bc7434f698c263d868e490769e9f0fcc71043c987760f22791c65b0cae14ea765c87303e93b262ca870c9d0f14d432f4e858cea1a043864e7183ce07cc0774e6d84060702735c6ff0e1617da63bcbef248a31da731c72311f2392e32786849c5f057c0b381f49c3f3c8c1f58f249b5b3a141f58e868447199429f82229b571b74380856910f5369694a9290996f32dc6ca4d97995a1c041b64d938106330269fc6530d0932de06480c51a6d22d60f581e5116a0702448c56511210be610e802b0c2a0be42c4853a995b18e438d86da995708cc45b887703e932a600988ba994f07ac0f281c4994b1c0437c8684992706ec0d881f4879b127c1e64c838bde157a0a3c14703e931b6066893898a315dc627c64f1101277636493e6894f129c1e340318062153c4ee4c4d841603b2030c061186f05840b681f4984b23e44694c17916e07d260ac10100391ade35886b71d792fd60f381f301d92f6e37d87070bf52eee0c881f4973b1cac96c44d9928e254c1498938864b441c19285590af90fa626c859507d11fee192857d0ab21fea5cdc69903212e1e25d857e96a303b4940810f11312cfe0c58895830e00720b2c5bf263505760ae81652662225404c81ab20792cc68108b2d87f60fac7674b25827a043a58bc1e522552b761c4813b03e92ace8ad936a953f048c3bf4a93841602bc0fa4a47965e4ec2502c32126d122569988895013127c627b896a93df07ac8158fb10b8610b24e5c4cb14b911563028454938b00cc1248151004201624e0d09913574a3c23249a78a8e43424cfc47f0f7a4134054498581521f0439a905f0a5226122b0c56125ba1de24cdc1ab03e926564ca846d08f238d24cace2f1c7518361f283e30b2a137a305c63f132a182c30685eb0be61c324cad3bd0c7d25ae38792e692ab34fc2008cda8c97184c9514499808a0f22226c44d0c961262498c03b2205247e298857a923b151c848491b8c0e0b9c9438fcb1665246618a89f6922f151c910491392a64df44b2431186220c3c90f4911a4320fa2487c029133524363418b9c91fb23f4508490b862a) (ReplayFast.packedGroup 6 0x28021add04b077503960428fd481bf10046d0406780d2016c06f8385071649b406f8389070a019c4c98c0680cf037c072826f1846098c5f485850056019c01e8c0b0aaa0b5416b82d3174a309c60482c70a86110c60240df81ca01a406f8067207a0d6c2e1806900b6039491c859b21c23cba2cdc06901ca016c91c82d32086098c2cd45c381ca09bc03480df01c21c942928067007a03642e190491661170e2148b2f0b86495a2cdd0d324d90d6e2cd80e500d2037c033903d007200f406c80e125ee470c8cc83a50e5a410c0d8836906b613ec2658c570979166e2cd806901ca016c91c8f2fa4da098c94c459b80d2039406f8067207a03844be859b1d4a0fe49c983eb1d523a8c581c58d24ad166e072806901be019c81e8039007a03640709239065e2c0c137826320c21bec3838b510a4a41242cd46c58d8a49ea4c6cba5184e267c60241b9837206bc0fa49798052433a45cc9791172263414989ac9d9326545394e639bc63af44cf8e92932b26547b848b9854222e26c3c8a5085d0bae7d982eb07de361a6d8c4031e9d35ee54383e09aef11b46f54a8f951e4a625ddca8707cd0e6e80793e286b70e141cd835b1775317e62f83ff080235ea62fcee7080635da00dce6300352d262c885950ce62792543c5911d9127ce2c885951d0922ee2638462855736c47ba428785563f7c14341dd96ee100c62f40e5943a27cc03481dd01ca470c97b9239113222ec870926c929f18e438d85a71c9522ee45d931b169107760ee8a1d00d227cc07291cd24d921de284894e83bb48e44f991c300d2072c43b81dd253220ec1328fac947728ec14d8a2093e7470c4f982d3058e48e48c98f2f11ad27ce1699043143a01a44f98a8701c9166695b926708f63e62072c0691eb2039481d859923a6401c6d98067247200e404d8992a0e31bbc89b506f8e36392a2ccd03b238601a403392390072401c7318db3003647342cc883aa077401c731801b23860b4c16392391e5e464a80fcaf3136a29dc548886f1589401e0348f592386401c21f8cc0a00f3f347ac4369865e0da481d4fcd8a2e45327c1c41324224a2a7acc069238611048978cc1143a50ac4f98b2e8b33290417d859917193ce61c48f82933b0c4c183899c9e5f2b5c4cb4db187e636c2731c3f107e635ea729c5a71e46365a722d095250d365e01292c88a6739147768def0a663a624c3c98714710cf6265846685530cf415482c297eb0ddc6cb48978ca6225a5a4c8bb17ea2d22722c23f1c8a37142998e529c9f14bc2bd4e1f9fba43a2053c2db059a029c1394a7394e64eaa543d1c325ee22ec93649a98a2e3972053c0a7242d265e04289b7242d260675e847f1bc5029e4db80a6861b26044cb8a87061a26a26d6ceaf08fe37826b9ca4514c20d544eb4c4d86aa2a8a5fac63111a52ec6337867714ff16242d54a1593fa285411f939e942b371423a8e4e93fb378423a8ea693e700949b8496f93e628541a889fc92973f34901429792de0a5c151894a92df25bc14a8a7e96a322942164b498b8a0a3a4fac9f521d200942d54877a5ee21dc91c93c3117525f6627897c95b346cc44d4a939d4a0fac7514a8fa3f600ec8fc80af0519290679188b0944f21dc17d4a1d80b601a2321c7130c85281630a84d893c722c44e3c6570cb622b48f5436986d20cba437c1ff10dd267e014899e86171c5c185453388fe14ca4a4c47f217124ee7ac8b488d3f1a7c884493187162a4a47fc13b1409186638f88fe831b18640c6490b843a41e2451c5650e19088610b822084ff0fac13f41d188ee0742437c5b1176115c610c94108aaf09042b844e389062cea26cc8ad111615a2221c33310dd11066b98ec707e635d21a0c34107f63cba1a0cf3307d63ce2174c90b150e0c3c56c42bf8e56407a0bec949148a24ec14c8a2682f7136414a829f14e1051e484809880b7110c0be91ed0886084c3948147138e17e4436870b0b7e05ec50e80ef261a025c056888f049e016c28782bf114505ee22181470bf209bc0a389c70b7616f40bd8a411cc505ee92a80370886084c0a389c70bf24c2c2df870b10da47b439482e90972093c0bd805b0a1d0ba60a39255006e29042218213138e42d42dd925522f64c2c875830105d2285a0a3d1ed08860d0425b85750ce2051c2208e7101d63fd404b869d0a1d11060a3826f0aad051e1a08683042612ec22086790aea12dc8f6844328d239842dd8147151e460c04b90230a1e138c979926104d60b8a0a3d4690e16110c10983410976110434183a521ce15d486a86790ce212dc25891ed25ee470c99a8557012e0364033812d0a1e217c0a38039031e132c03e826b13262b4c70f8dad13c5155e1a084bb21dd0d062218557200e155c1a0826f0afa15648f68443042649545fa930b006e3fd483790ef096612e44288b508683155c2be8559163e439c49891ed04263134044809301b229d47fa8341031a40f461b8066868315f42ac907110ee45a41a0903c989b155c2be855908861ca487c90e71262169492a930b189a00dc8a38a41074a260c50b5147a4960c022abd4690aae15f2899c3ff1da9416e5fb905b156142a643b82fea107420c85449ff87f227fa7b9c7bf075d36be21d8f7307e636ba21dc3f908752e3616482728b432e342d0512fa25e35ec1fd8d74a25f0ff42018ed8a257)) (q (ReplayFast.packedGroup 6 0x2e6a127c59711c108367ca847f08e638c202ec24f0976093c053805d041a0afc38e85a927ca155c21e8377061d155e02e82bf0a2e4f9221dc2e913d50d060f581f320e90c3e36f86990d2e3d2215fc24f00ba0d0415f8983061d0d064e39106861f093c02e82bf041a016c2e78ce114ae29644e98a431e5224e4387808d20aa363466b8d692236155a183c9e9062a0c1c4f6420d84de093c02e8341041a1c7402e88ab0bed08361278b17135e0afc02e820d0112016c131826b0bf23f9c99b91eb08620d2488386c5061e10ea362cce10bb63dc4793443b94863ca452c893911e62892106c24f00ba0834137834180b6026403a80771cd638ba106c26b0682093c106820f278a260a1a0c24f00ba3384137820d068201ec28b843b14861c746058f248683145c1a0460d83ea3f0403f860c88871b14401405d849e0174053cf3b088501765d982db00ba17bc5d982e1014e145c37040a780ba17bc1278bb312ee04a415f857d014e145c48c830f1345029e02e85ef049e048c69982cd02ce057c12e85bb114e236413180b9014e21fa5d9c24f064a093c15f898300ba17bc5d9826b21a52ece02e824f162e3f3c2f785f3176615f42ac927b196e0b8c82686c30d3210f46bd8f30996f17bc2f585f3196e083c21e8517020a279c6688f30996f29bc352936a976712e41274a8d841e4f124fbc87b0db5126602281f5093202d400e40c9996e03240668cd8915f35c475980c71a19017612782bf00ba2ecc4c1405d99fe3924132886104da16a46b5824f057e016c02e812905c23b2c4fb817d1ef222ba02ec05d0bda179c58b8d8f115a156c93d8b511519110e1ba84429c934e8c67fc26f21890c3e1878e49048608dc67f4f3b824e165a5d9d1070cae15644568bda96533c8c8834a8d9e6a445c50b49199486295c5188a5913a62ca452745bb84ba0d0c0f588d88887049c470430f8886246418789e917662a322cbc09505ef21cc83f424f8e520bdc2cb85bb0b4a093c725864f1e7610f42f483a513260e241d093e709b13cee17b824f140b1ca4832424f8b760bdc2d285970e52093c21e85e9074a20ec1c48f2305fa0e84502424f85ee165c39483a521d6093c97a883a9b230f2c7db8011032133461c391e71af5314e1e283c70a5e314a440c4b1078d16ee17b88f905ee47ac1d285970e5220ec17e82b91181165e2dd859711020e942f4843d00b6145c17593f102f626e66b784011d51220617b859700b622042dd8d6b127122be79d83fd1b2122061378cd107fa4b922ddc26f0b2f438417b87292196016c0448ce1127225fc51281fd0142165c218843d0a2e148c5268f3123fa0f3c0bd914122a9165e1a0807b08750bde1d2859721f216ec17b83a50b2e16947fe9051132516ee873859785ee17bc02d85971d9635ac84a459784de0bde394805b074a3d642ba8803096e19c42dd90b30bd6145c4c9838920a2501444086150d3a0bdc4578597171a0224425817b1d9e04b44dc900f1cba40ba859c5bb1eb20e9439485fb111642cc4c950f98712264a2ddc3a50b7610f428b8d8b00b609ac131886102f643e22ddd3a30e5217ec7f485bb21dd43e6756945f07fe01ec1f18ea9013241e435e50efa0460d02870d0d32745134e25084d29eb30e9486290ef21c210f49fc883b11ae3d647ee8272a1df438486990c4a1c34384873c3a512f94386862843d27f2145c8118f30a1a7145c6c54fff8c7a3ffa867d21704e5431658f8729111617ea7a4c3e120ad158e9638f490d6a3d0a19fc33f0ac5430675e8ebb0d623ada724ce49047a3432830ca872029050e0a19060a173127c95442f7a0a2026c30a81e903c607bc457859705ed227603a889ca16b35640638de8a12b24e44fbd09507fa27da84accd7047235a283cc1bd0131418605c935ea09301fc1f3408783de021a799c07f03e9363e30a93e705c5155e2a085569b17362c20084031e85362e6c783ff1b153cc679983ff1e613cce7a183ef1e6540ee28394429d9f02544584a33a66202620bdc17b1d9d268e51989a2a01f294c4e98a4314b23b3c43250078c2611827efc5c115b13ece12f936e9ee30ffc7954ecfa4b624e272fc1250dc5396602388b094670ffc51947c38a8a1f0c1d74d338b8223224fbcd2d047239624d1cd331cbe08e47564977a13e0c920ecd3a703b123ee47d897713620d3c4d1444393ee110a51cc719289d26760098f70930f28e44ce89868e570fbc76745638b2e1a9a1d0d3fd0ac50836106872b074135ae82a93811d4934be93d853a8ac74a3c1e292710ac60c022e5c5cb01760a42668cd2f19a2092411e8d6a9c0715747014fad8e1a0eec32f4f71802206447d04f5985923d3e79182fc9e8f4c3c3ea405580460152797c5410a8a3d1a6d7c199121d34be6c68cd7048235a2316c1050585189e31685270c4d2b8669786b11a65108e54383e509aa108c0fa4aab914a109a10fd0c1043d216e2ed859310b615b4221c44315560d4c5704da7a59622541a14aa7833a358a4b7cacd0ada2b2a4b3c96712de2b6c1a98aa69b432964521835114790d6e1ad83ca981729641aa89d295770d548624a01958a2bdc1aa8a0690b7176c2c9856d13ed2126424885a92cf25bc1aa834f157510ee2fa89452669037e21d80df1b5d22fe219843912cd170e45f90aa8b370ff46d3444393ee) (q (ReplayFast.packedGroup 6 0x4e9459f4cd18ca63e02472c07b11c903a60748e56954f0e7c8de839c841b2b4c106823f1b8d066e66f824703362a9c6cc4bb3890a39aa56fc8b7038d039607285ca8ae71c7c27e857295831b147998a8894ff3ea47da9017038d29de2988657261d19163228eb294cb3a9c74f8e751d463f1474846e3843a00ac37149cf9b761efa384c6fb0e1125c684d93bd10b9053611e814c9253273c494805312e128e621584290b8e0f2a028c2570d3e1714163805094571a7c6d3822b0a75267676d86b51da9255e4ab8adf14c925de76e8ded08ee3ba24bace9d1dc639fc7e28ed092830d9c9b840b3915e02ca03ec07d085d09fe46f842c836f06dc239827f1ea9238612c8288919f2bcc2b68af4918f18d445248af82e2019a43fc6c910fd218e38f9390853b26741184297852e28ac532829d12811dfe829903e8eeb4f3c05b80bb078d177613290c8890f121c59d45cd93f213bc564458b865a15fa064c0c9115d0da66a282391cd10a3636086c926c102ce4fd80b28337066c0cf8e1285131dfc1444287a24a337c027824719a108ce1198af109de281a119c4e709ea282a059c2d704da09bc05942298a2e2652059c0b30452083c79280e701d64d640558cc124da3f32059c26f016608a42ce830506560c849ae826505aa12e425985dd1cba422c28c85170b1611042d3927f002e22ea059c233118e468c13285ab05120a2c0598367266a145c146423384520c841439231245a08cc01f88ce850f08a42ca832b060a12e413282d521924ed422282871cb908a613682d704de08a41b482131e4a039c9ac929501563304936826505aa16ac6d2914b066217321b4c36926ba08a4916859d060a218c13282d5058e16ac5018fdb0b9a0cc40c9820922fe21dc3ba8d8d08ce422c4ad805313690da61148369118e16aa2e6cd7107e63ac2207ca7722262bca1b4c3690452103c137821301ce02b4560440f84de08a4207826505aa072428c85170b15103e1b4935d043a00ac114859d246208bc17a82f104ca16ac7ed858906621484724436985ae0874015822906d21c9433a8a7e86d309bc79282d5045209942ce832f05e208946d3836903920cc42ca8e4486d3145c28d9025117a16541988e4886cb44ec04c422986ee1c7c207822906ca0da49c8826f1b450da62e68e7106d1173627e86d10a0e49b487d859d14721734258826f05aa422c231801715121102431ca551f6e10e449c45cd865e409c25e4365a34640941468ad71fba218a157c2af06c90a362ca826f088108a6207871f0b4e397c114877924da0a3429286dd06ce079434c842d22560dfa146c779043a00ac87d871f0a361b1c15f90831e4607ac92b84290b9908a610e802b1cbe103c38f90250b2a0a1c2928cd703ca089c114826505190a1e10e802b1cbe43ec38f84fd0a361b1c4858887221a0a1c4ce8232850f242c2d38f2305e20a1c71b88e10216064403b84408b2b2ecc73189610542254a207c59d060a10c428b8595081e49b413782d50392013c4ba89e113f225dc5064fb7a4da25fc5218a5512ee2892207d1a3081e11122cac5230a2e10c438f859d1cbe335c36e85670d32165425b83231f6e49b480f82d51cb93ede7d5844513eb27d413493b69f5743240428f9e8b2b145c38f8e5f0dba1a6466b8523065e0bcc113822b24da165421f93391f55165610e802b088a16547d5c26f22993de623d938e917f22fc5794d979b2e1b3c3844f71835a50a23f2d22d24621f949b8842e9eb3025400e4e5f8d821b2431a885099ff08740158e5e976724e452182a514a929b65d989a286d333fc6cb86cf0cea0da2149d33b069e3d64459829314d93d661508a3a9e9311cc75a4f3b8a2e3eaa792c0af232939ae24f84649cc70a8c14f8aca9257164c2ed8957054624aa729d0c927fa217499782889c933f241fe8eb29c8b013c7314e37910e21ec30e4e319d7a378c75c8e930a7e39141d74891a32e054c9f8458ba45a48c42d58a0326e2162c220935d0716233c42e870d007e22426d1d35d1aeb35d48718ed49aeb10041fc8d749b1b33a4684899f1a3531360f581e503812b06918823082030a2c42e82890e0e1c0c3bf810115812a463bf8fd2950b226488f492780fe330247ed15b04ba0f9a198c8fd150a3134198835311f916ee5658b0906aa2832181c34303d216ea043c087060517362e6870c91bf02d446f43678dfa0d9a1ebc6fb07ad236646c892690a3242c443434190a20d0483a84cb273109fe1fe83eb04fd06dea2a8d9c835b06dc0d681f48b9b242c2e645dd94ee2bcc5278af5152216c42b686490e2a17743354a39940e2b145798a771472256a6b4d15b12cd33fe1c48e52874f0d441d3427f84fe368a66bc87b0db9334671b81991b7132de4b28439161131f6309907c98174c8424d4bb389ea13cc4ed4a85950a2b3a5cdc4f309ea2842559c1ef16a129ae47d85db13db014c48949eb936a293c029895a93d342bc48149c7a2b64dac1a283430c2e4b0a4d1cc7d1c2125de0ff85b12729177e2b685de91e736e41f98f7e826b04c409a48e1821629aa46cc94106a624d2453c08d01a121fe31986c10776221a384c7010e0e1c2432c46c58b1a50ca2cbcab314dd16562c684172241155e15a90690e020d12187c59520450afe117890b0d360874015822f045a3ebc48580110026) (ReplayFast.packedGroup 6 0x167421e84b70962068411486131f8213640098880834335cc52289d721a22982043c5a50bd217c413282c7010d02b67ef822721b622b40f580ac810f0a2c4fd843d065e187479185691af6021a06cca53149e13ac4e940af83f202340d040ad8c262c92055c0ab012e0dd46d240ab81560b4c05682c72326265c46b40ab93f6024c07180db05a602b4218805f00b60cbc82c8f93058e098c05790530ac2315c6d391c9111e0644115845b099614e406c80aa815f098c172843f0c3a369c02f805b097a11ac2b2926d066238c40148de2815b017c0e5832f1e4a02bc0718263253243a417a8703015902ae9368e5d015518763bc877e815b02b42e245c384264b3a2b2c5070dc1081627c84ed141506b610281c7024a06b229cc71f13ed134610980b1087e03ba251cacb141a2c044328b08881f12b49b54031804200c219fc4a31ec10ce635a86b71ddd0ade77386b31dd1087e30a833f0e19082e0198732824333542018d2681572b14637840f140d017e055812700be07b40558121012e39b2090c3750155024623c8e2680bf02ac0908091024205a4090805f041622f40554121824202ac04b80ea8243048404b80aa835b22640d641218242087a116c6fd0e061b6a10fc0ab252a3cea090c0ab024202ac04b8a84820b07ac9a3940881db2a7498340dd8d36102a06cc6e112cd02b61788225214e1872055c05b043e02ac25d838b070a02b49368c06815b0e241c28982815712ec06e821f041602ac057904101de14e40b0810504c602bc0778e63151d02ae25c80ab00b6037410f820b015a05840b480d9239a12cc0768e7d130649b44fe88a1273103b61058565020a14e2056c0ab0126037410f820b015a03ba055c0dd043e082c0558a3702c2473429c80ed0b860ce2076c05b056e08b2055c0dd043e12e48e680eb02c214e405585c3123102ae10580ed015603ac0b093590c320f8c50b84d10a72170e10582b689a347344c143a19e6e399c76b823f1c990ce602d926d1532292a116c57f23f2260c79b40dd89760372073c6770cde162443e8bb10b8e1b0426d40dd843e12e402d822d071204ec073805f01c2037461b84b3087e145c26888a10b860bac1d08a5714aa29345288a3d04660ce21d0c57f229a09149ad88f281cf08b402d857f043e082c9e291cd087e145c1d0889105c2199c93680e704de09ac13186e10aae0cc489283ff1d75039e0738c5f124e4532448c20b278a016c2bf84b90cce295c4e98a4f24da13d47728ea90cca0b84774466784164edc049901b044a0502116c431043e082c02d89f500be058407091cd087e145c4c18667045a2a3c7ee82ea845b260c2bf822d24da396c2008d6e8ccf199c1758d8b112249b272dcf411d5208ec72d49f580b615fc10f84b9041627d449d91cd0966145c4c18ce1220a08cc764826f04d61aec67e834706613b269db92951f5d27d602d857f043e12e410591cd0a2e274c52a8a4f130613d47a08ea90baa49b44fa8f42946f087c51b40ad815a406a73ec57f119e10ec5398eaa92630b9c51642a98da20aa2333ca4d1486274c52a8d8b0b5e07ec333421f86560b5c02d80b302c639f4498805b0afe05c425c820b1d9209ac1319043043e03bc29c80ad016249b479983212162444448c833120413cce049861907c62cc210fcec904d6410c04481631cfa24c40b5820b0292036c7c9851715ba29d4370821e9d9305c481a82d304e63f7446b4e9993a6283c2b68a0c9cfb016c2bf816b02e212e410581eb1f2e4a548c1826b04c612cc21f85210a2e410c3708e99058e39f47648fd30e06210c4b3c85b0b32259a73ec57f1cba233c73e4e9983d63a647648fd308ba0dc2764cf331d913a6675d83ff1d6d39f673e8eed1d323bac6f7847f11ed3e5e02d80b29e6707b40f58f32919f233c5274ad195a23fda7c0c05b0afd3db636086c91f59318e6318ff09e6747247994f55843a00ac9e289af27fd3cce7b093131f8112ae38484aa917b0dd445e4e698eea3eaa731c2ff1cc615926dfce691a311a7e7ed869e811f1bfc8c3405580aa008c04742b7856e15926dcc9df18b52ebe7e582e28acb0bec17f856521a9087e0158387043e2eba4e7c4cf2155172e4e7884e852343d414885cb25511cde2a38736922324446df83ff1b71244620184011f2d042e085808309aa2442162d1bf058a07140bf832105851a7e34f853a9dbb223c5544e7b94aa167c52c43398672294a6d3c34303d607a47ed8da714560122738c1811f623db45dd410f83de043c46f42879d6e3ba47738e9711ee39ea0cdc19b050d39ae1fd8e6a87d341ec1f48fae89af41ec26b8fae975f32046178917175d39ae1fe8d9a9cd3340c6868d1b11ee34226a8cd5707fe3542692cd2707fe34924b9c47908da3b8a490d0db1efa0a2a2cdc92112e50aae2cd82aa9cc71c1c7e94e579a8a36d40628eda90a31b2436085a71fb22ca430888509c93242c11a48a38402477c06748958686097444a42b1845e417482588a285330a6450f419b83360ac22b4c70d0ad21a72722c0c51abd38de17c8fd89c270484371497592ea3af26f6d13b20f1371e3278d2a93db27b447d464ba2b60d0c0f5864a9b7701fc5a84bb1976248ba154c5a70d9e392a004c23b0011020604082a8912f0c8c44b4da3a62e019a6b8c6a31f650fa604183e8967f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa1e0338dbf050e1adc5358eba86e3019c04c844926520dc423585db13da36fa468c2d511560b840ae826f04d606f409590130b2a23442b1830d09e60adc75b48d1930e231e75688c387fe3aa21cfc39f154e0b3437d930e917b11cc77048ab83da049c0b348159a1a3a7c75c8ebd049219945318a49127e3e9c38c911b162628a48648a5a8e8b225405b884282bb0b543a281ed02ba017470981668e8b1d1416a806719fe01723a2c06705aa098c137809917c201d402e90db22064d3c12ac7290bed07b612a81ed0e8a113c1c5838504de4d7461183f1181d1d160f681f303ce145c07741ed83ce1bfc29288ab01c2134438281ed102a017c98484df205a0b6c17086dd0e8a09bc1b88387070a176a455c08905b60b841318a7504aa0e2c1c2826f26ba30246138c0518362fa4611847911ed20560de825504de0e2c1c2809726ba306c1ff8c228e8b0b54073893a84ab1c2c37f93d7005608741c4838501ce243402e4003901e20543c1874504aa000c02c45a380f63e0a2b1c5631e5a3c9c3588f2a851b168c14648a982d24214031812d007200dc104899a91434bf4307888a835b369494a8aa90359224e39490d89123080c1b1908f10e5223e2a3862a910b0ae453b487f9cd63652421d16d108521f6302924c90f31c5c18a829f24251f8629c9024839b1c6c31c85a9115607343c685f68eff17b47fa927b0c9e15f20b3c05f02ce057c519473388fe269a384c0b304e518ce2bf909f00b90bd60b49308833f00cc8d8410180760192012c633004a09bc6c2402585ea0994384826d1d3a0b8c0128da300ce017c9ae940b0201009674e87091de209b477e838f05c609940448c451a520314121873300be084494a8aa9068606b44e885db033e169c0128f1d1fde4b243b6c64f10751cce49b918115ca518c46c42f584ca1c24778805b04da512474e8efd0e6634a4062824305e91cce0b7940b051205ea384c6331f2e18cc1378d8500a20ff478946d9898e0212350c277144918ce79083fb07fe3c4c28b8f1c8c5f020c03045cb9f424faa285c679091a0f0c31f45059b0625246b244e99776005c931448b9dd634642e58ec2890b3b9468a85cb1d810f5e1528c4910990c067678fb506010f4e37d891487871b2c36193e71a5d0efe10080ce86f7405413943798b52427216cc05b213e050e034805c81cf05a4033408f8e3e039c0a1808f05b219e431788c0811f039c285901321f6050c3b680e7011e148c38f850b20320dec8a981a51152457416b82cf05fe0db64c18f308287023c285814311a10a461488f9e828743ec0a180e7011e148c38f850b20320dec90681c50dbe23940f588b7085e0f0443d42d981ce0b620d5c3f11bed050e87d84450a16023c1e940e786f243ec285808f01ce33cc2d4844481cf06ac04790fb0a461c7c285876d06f222a40e281eb03da02f42d388b70286039c43f86331b0d039e073836d118e10ba1b6c04708320efc52f93e71ed9050e4a081428357023c87d85230a1616347d88906811f43ec04781ab0b1a3ec4291850b06f609bc0e342d98a16404a0e1c97309d1050e66b83c1085d023e1b6837b0a0a43ec291850b024e4bac09581c3011e3ed456f81ab0b4e0b640a18e5f008e0f5c9bc42d9807a12ac25e41438b4e16a41bd850b21f6148c0e381ed15be1c7c53f84bd02861c241e1844519ae241443c41ab8a160b84809408f86f643ec291850b25d604ac093836d05b2025c0d5809519fe0074137808f1126017425e814308890db616c837b21f6148c38f850b0976121431c92ff06da1b7466b88850ab6019c1378a7e85b3142c16c80bd2025121633783d681fb03f47c941c38e3e142c242848b13d1069681690ab038503060eb80c1034919fe46f88b10e0e3e2421746778052151c91a45a38e3a1b042d185e713ba34ba333c43d1fd1192e341909e85df0bbc10e91a28c3b0524033460b83fe191c18b8bbc8b2f16bc21988ee81a74e543dc87530fc24ab4069457780ce03aa077c05f00ce03ba2b4c385071220ea2b2c58504a914e602f806685370a6c9c5886689d732745ca8b8089af27942bb88c30d41116e31e86d887d30ffca1a432f8dfa424a191c05b12710bd602d834d060a0e3c57c893685e70044032c06700be0192178c67f0be615fa0e5c6790c1506864d5859680a309bc02882d505ae0b4c163819b174a2dc460481991319066e1c5838502f5014602885ef016505be0098064817b16a405940ad806e02f2028d10105ae0142043c2051421014613782d305aa02cc2f885e9015a021c190816f087a072c28b8abf096612e4193832b0b52453413282c705e2014448c914d0336281c2cc8247066233644aa8d38815b021c19382d5016617a425c8517157e0b4c132828b05ea05f40278a06810f0b5405985e9015a3a1434383230cc2021c2f889fb0b520c142ce85230a2e10f425b84b1157e072c1698265058e4534178805105e606842ed8a6c85e7066c5038599048e0cc467642f182fa0bc4325822885e30ac40be84d70451072e9f883e8815b021c16a80b30be217a44fd832f05e60bc42918517087a099405681cb124e364c0fa41cb82f64532043c2d5010e145c55f408785aa27ec05985e9060a145c04386751d0a1a1c16982650bd20a2c25b81cb0336281c17ac17b1351072e2f485f10b52) (ReplayFast.packedGroup 6 0x98c0d582970b0a23dc23583330c0e1acc2a180ef0f5620644188357281a18941c685cf0cc225c42bc85490e8249046f38e1d0542271c51d429787e23742118c09105ae0b54105888f058e03fc0d5826307e237442c280ef10323284a0640ef8f0603c43038bce81230b5c16a820b111e098c2d0881d01de1bc41fd809081df189c40e85d7098e02c42d082d304c60b5c16a820b111e1acc2a1859d00f6131c7de8bd10a6a119c009922310e240b429785811ff2082c3038231012e03bc21082971b9a37146f283330aaa14b214bc373084e0a5a1b9d01106e64d72077cc9303362e92058d02d00f60264058821301dd175e131881d0b420b5c16a820b111e1acc40f858511ee0ccc84585d707f638922ebc20b0a861d9491f85d710361e4240fc3fb1ba5207616a82d705a6223c31382630b42145c10586b30b3a1b843788995138e11e46eb833315711bc647b88ee8b430b5416385a107fe37f22d0c2d505ae0b1c313881d0de2377c22e82631b9e161410c8ba700f63fe42d0844b1bf5168616382d5174e0b5c105888f0d66150c30289890b4220c42e785d5100a37fc2a48b490ce64ef429d46f1974e082c3788479089637f240ec3fb1bf1189e235888f05ae0b5410582c704c6207c469862711ee23cc5d08dd90b9e175c5a488fb1ba5189e16a82c705ae082c447846b04c6207c46986b31b9e37fc2c288fd281a206440e87311046189c33082d5058e4fa44578df50afa33ac019921a91fb2e9c2e785d7169237e447dd01508ba2404339857e903f0b1c131846b111e0b5c16a820b103e234e4698dde903f0b1c131846b05ae0b54105888f0baa23cc6e78585281a207c3e388af109e33aa479c46b0d66150c30388f70c56168441885810fce405425f8bf71baa131c477c3ff1bad223e16a82d30eed16862a185a10c551dde1ff8e110a2e0fec707468d8c5642f4427452d843614b43bb882301e61a34447415780a60a7c0ab48d9847a3712469c8f71b99234603f88df07c903f607e812c81ff0fc41fd8f7507fe145c7bf40fd81fe03f45db46cd8a82263a148c0bb05210fa61fd83e88ccf0e34400445f8e52199a0c3c0b508bd04260c391108103042404041b5836a07b44cd418ba3f6062a211c7070845134e2698fc085270e3414944438d9a110a45ecfdb11f907662ad81d8884f10f42df8729084e10b40c481f3016a184c5dd84810942488a352c18f0d4a4dba425c439086a2ba2400c17b00b649b20d6c09703590d8e2fe80510bed0d1e27f8363068d1d9e1bb86ba8823028c0bc83d1015e1d9c3ee87f908221bbc40043e187ce36ec1f047158e2a1c44585440f881e40c235bc1f703f207ec49146b180be019c9a2457780be15da325c71921fd0e769ae80b30739112e5e884c70a6a3c5c23392752391082e35b820b1c820ffc28b8e3a86df21ec7f1420b86de02cc358820b06de2f2c1f984011c4638ec501858d0d8e1b3c93d8b3e8417212c67c8df31c1a090c0118e3f04de09946b38ddd018a086403692450c96372c1f984011c4638ec7f28e1b00664b5c105808b092a03cc225846b117638d244ac4b70afd192e025836f1c5a03ac2ec896086df192c720836f0806359a1b7c64b1c820dbc1f88e2286df192c1b785f908ba09521b7c07b00b6192c72083fb1c5a02642f9836f08ba098c6f98bcb07fe38ec7fc927b0afa05eca0289208c9737cc44a884b19f208e412382431b9638fc3258e0c912b1ac44258cf91be60314191485b99520192425c067262e37cc395c06700be1cac0bd481580ce017c40a8da302f520566d1872b80ce017ca05816f0e551ade35b8e2c8e5734cc2ca46b787f60ff472086b184de359a34fc57f073f14e425d806886e3104c91443658b1a131c93f8261002e498c36785f11405010e0318be5006e00e4649403f843a00ac5f0803f0086324a19cc1eb1f6228e215bc1ef05fe3df2143d0c106720ada0aec3ff0e5503b60768fa31e8903b67d184731e7901e60ae826304d60b541668365073e165403c826b04c60b5416683650d621a7c455839f00ce3a7c685828714d501e6135826305aa0b341b286b10d3e22ac1cf806705c2057413780790b2a03b414388fb0bb627b41898d091a060ccc556428784d609bc17088ab05aa0b341b2869f25420f4c854848f265103b6358869f05ca3a4c75d8ebd0c0e150c143846b01da18ac950883124c203c45588eb4850f019c044913b025a50a4425889721362052076cebd1d76150c749860708d618ac41880f115623ad4930837080f309ac13182d5059a0d94358869f11560e7c170815d04de03b432990a926520a1c9ae80792636234a143c6a9091e0a1a076c6a904d6098c16a82cd06ca1ac434f88ab073e019c0ae93490d6e03b449585db10b627b468b40ed82ba0b5416683650d6e09ac13188ab073e019c170826f011203b440a91af26b91ade84d89e51e9d1ac67ed8a2b16311a7e04a8cff144d0e7e1cf839d0a5e078c7f7436584d6410c0ae859506c9113e77d86b11df10d9613782e104d6098c0ae88ab05aa0b34468844f2542123c1b2444f80ce113c4c38e9f1a163abc73a8ead1d2223dc235812d01fe4444535444f80ce022422788950d3e0d140098303194a20ec8668814889f0a1c227926112ea1adc532848f06191ade45e86b31e910a1e143846b06c9)) (q (ReplayFast.packedGroup 6 0x24416382d7004a015400582d3060a003403993e9185a30c423f80210a860ebc3df87310ad63bcc01983b5240a16d42948553271230e414b407381220b1c16b802508fe008402a8543075e1efc3f3800d08aa1cc400586b321460a5c330852b0a5201cc9028f01080636043e183f107fe173c77f8f0313ca2f42039d3e90015003600593e9058e0b5c01280910042015400686b3058e0b5c012809108fe0a5c29590a30cc20154005857f0b9e1f0a006c00d0a26125416382d7004a024423f802100aa150c1d787c510461efc398800b0ad601441698305185a3bcc01980731dee262443e8497089e1abc3558c350a2e154477a840d076d01ce0c982c700aa0b4c089800b0d0600cc16982c7185e0b5c012809108fe008402a8543075e1efc39883fb1dea15fc178857d00b649ec90d83ff07e22edc2348f06801b02440108055001615ac16382d7004a0c1403982c705ae0094048847f00aa150c4bc800d00420ebc3df878300160b4c341811304c63a04749858504a609dc84f8e548227100c6bf40738a8611fc48783af0f921d7c7f986b321460a5c32391d70a561fc441e866b0f850156005856b058e0b5c01288af00a2024416983051df6349c61f8c4300424fa4782854708fe0ebc01987bf0e6201cc1dc849500a901ce23f85290aa615449c482970e1e1ab461a405580a20b1c182809105ae0094005856b05a63bec4578d2700424fa4782803306b23c6c23f8547075e1f243a387bf0e621e0c34182d50702064c2a482631d063a6c10c8073001e03cc07c81131e2a015490f8481052a22ec19d407380d601cc04c8f0900b6486c2bc438188fe00842a383af0f921d7c77d8ff312f2243c78a80f3029212042319077136e1aec9de851b0d7a016c8a889ed13ad0d6623f8547075e1f243d687bf0e621ad40ce924921460a5c48783590a52180c38b866d07710cee3c78f08854300a45a380250d66150c1f88d1f00f602640c9808b246a348a045c4810895002e00585170675002e163805105a6002c77d83ff1df1002e16382d7004a014400586b50d663c6a005c2c70122014445782d7004a0e0416a8d250a7e008422b847f1e36067420082a1075e1414295852912f21efc3e08263001a002c3c187351d363a0c1238253250a022a22bc3ff004214fc23f868d075e14a43e0873521e63a5a1c0cf1907fe3c7a19dc2c7067601441c083ff07f63c321c0cf1107f23c6a19dc091058e0b5c01288af0e661efc3f3847f00a2284c169833b01f225e41c081930a923c4422b84bf0a960fac784454ba05a01ec268809887030094302847f00520a5c35983fb1de90cee16380510676120478a83fb1e150cee16382d7004a024423f80510bf20cec1c083fb1e1d0e0657983fb0baa3a5219dc5f91e223e94579427d890222ec00b9422814b267c48b81f701e24a240bb92870c0e03dc10d847f0052029419d8585100a077c26a854b0ef9077e016806f0e5d02963248381026203dc10d80290f4a1e9c3d1879b1082077c4109247259a02942a585d10b0609f42dc458182ee47c48878fb910aa1fcc01681de818f395c06380cd1af9158619980730ac9152677d81991b0514b607c8c6289d3181c86b44d58ee2211c96643a3958a293c14f895a86e707ec5c440ef82fe13545908fb0817b34f44cf8d1c80a302f47cb8050817b0b5416b82c705a603bc1378265017a02cc1b9852d208602cc1d180bd0e5222bc2fe857d213e042414584e88a5b1c0c2e08345208622bc274c331100234321b9c0b30aee064c626915321b622bc0bd8d8c81df0b4c16382d705aa012c077826f04ca02cc6d2805106e614b42df84e88a5b13a485c889e89d30e8c394924e86e7313486d804b1b4a01441b989ef041207021b9c04b1b4a01448a9817b08810cae49c843514990c0e63b802a8213042418140ef8166016c02882d304ca09bc025859d058e0c1405e832b01de0324496896512a227fc3478abb2086254a195c56f117a1d14400844081df0cc419381ab01de0d4c9fd8a58852f1cdc05441aba7ee24b2077c9a112a1024616982970122099413781ab05aa0b1c19580670166016c02880ee81230b5c16a820b01220b1c7008607052e0cac0338cf7035638f45e382d31c2a198415093191c7211ac23986750d0238cc1b984e91c4227cc5e844e99c7a385470082630a910dce71e8cf71be2091c5e38d65018a0dcc6d884c704c213a2150c53f05410a5e29682d5115e024414b8cf7035638f41698e15058e380416b82631be2376c12383330a9238842aac8bd147915266ed8333041614fc30387410a9a153c70c85611b9114b616b82d5012206ac14b8e3d115e33dc5e382d31aca37c412380c506e602ac28b8d651c2a082c71c86e103921ad449743738bf203ac715893c85431ad423c868c852f3e5c13788af03560b5416982c700a202cc13280ef81de358c1fe8e2881df21b41a28297054203bc1fe8e0e85430ff46e94297999e357c6ac824718d903be07783fd1bf233bc1998231848e28f20d5c09105aa06ac4578cf70d0615fc84f8dc900b637c411c8939018a35941318ddb10c21a820d5c2d50d060b4c13780b30bde427c077826510c2410c40040ef9ab20ff46f4409188060b5404880ef07f6357a077c2d501220ffc28b8d608123024416b82d50416223c16982c70462) (ReplayFast.packedGroup 6 0x3102039c05b028501be2ae8f4680d7222c2e08a77215901563328249190d01460a8891c807f03e45b2400ba486067a001c0030016024407a800b0006181c035809100e60d4c4cf400d893e09f2001c05105ae000c0068dc308020ff49bb400d800601ac006800b00a20b4c16382d7011600fc02a82631d1e512c1998eef00de02c44a8406f84623e7201fc06f0006014416b803f0862024400580f70d06284c4bc847b26ed022e037803f05ae0144001806b001a0b4c16382630116016c06d80551dde0ca4341933b1f3a511c42182470bb5022e035800b05ae000c02882631d1e0ccc0378ccb001a0b4c163809900ee01d4658825d1251015601f82d700a2000c66588af05aa0152037c00300a20b5c048803f086201ac0ce9376807f0b5c02880031f2200fc1f58f86807f014416b80031f2200fc1fc8f9a807f014416b80031f22003477780cd00d6002c16382d304c63a3c199807b19960b547fc834500de4fa4341808b013224d40d881bb047239cc84d85cb007e440c7ef8cbb098e2c92045c05b13ca4bf459783e480df014416b80031f22003477780cd1f3a4dec12380a48007000c048800b01ee0b5c16a854507fe3ba4045806f12f211ac8458c2707e2100c768844b1af901be00182d700de01ac0488193033235f404c807b07e23b42045c00305ae030a037c0ab00de014416b808b000622bc16982d5184e0fc476880bd01870fec76d40ab85ae000c055406f85ae022c45780511426000c035800b05a63b146138eed07fe153477480ab04c639fc0d683330b0a0fc49208ed11dc6145c03740ab880635f2045c05b252d000e04586831f02000c49c82d7001a022c341857f047200ac05585f3213e15f42ac927b07fe100c1f88e6f1ada399426690608157022c34188af05ae427c1fd83688117030c0018091001a002c07b805105ae0b545098263019602ac04582470baa0c8c49e408b81fe0ffc1fd807b1f323e3c04c819301163e544bc40ab85ae003400180c304c6032c457805105aa016c049810901fe0ffc1fd8f991f1e3fe4055845d1d09042612385d514a9032e0158cc9248a3002061c003001a014404882d305ae09cc0618aa117aa04ba061c021080637045ad8d9e8007003416b80cd018a000c6da83ff0a2e36f2001c0030d0615ac131800d0186032c035800b05ae0c140848c030afe02c484f83351c86218411c880114ae0c7c1938669146225fc3b888468213000c131806b00160ccc058c683115e0b4c163857f213e15f4430810914d20a5451e4003817e00340668091001603dc02882d705aa284c0018cc91f1e0fc47c2807b0132064c4bc846b0b32112c7ca4003801a091c02882d71426098c066806b0016024416982c701620ccc001811d1002394c08983f11ed504762b78a3c8227098c2aa40b19d160ffc28b8e8c8007161419985d5048e030c06580cd004200cc4c7880f00061e0c3988571029615841288c8d070609e43f140a5926a016c51f406b814a0b4c16b88af00d601447b385451902024400580f705aa0fec20183ff07e23d6c6ce8f631ea601ec22e8ff91d0a02ac04c81930116385c4bc406b85a6014416b80a51ece02440068021001603dc10d82d527d23d2c01980b10f7e1cbc035811307f63d6a089c6831ece3204178857d07fe0fc493d8f631ff23d4a058c545075e0fec1ff89a30a2e3d6a052c0a50806029402882d30112100443f8431034d02961698051014a31ec63f800b0c0e0244006802101ee151c23f80b11eca1a34427899f122e4e2438787bf029e052c078928909f21602058c2d300a202946cd8c7f001a002c048856b04c63a2423f8607004203dc10d899f122e1ccc9c48297029e1efc38780f103be4a1c944817709a90296048847f0016024400682d301621a4405240b187fe02c4052c5430c0e008414b873327121abc35587bf014a1f0205ec0bd022627cc055411380f6104c04c86bd07c502f620990228163145c63a400d81620b4c00688af05ae02441ff8d3900a22d2c16382d507f6100c1f88d3719b234d422e807b1ff23a1405e8055013102f60c980bc80ab016c2bf80aa801b02c4048800b01ee22bc02882c705ae0b54182811302422d846a88d070052161400683f11a860fec2018d4519ca015408e87570f0603c45e7808b02a90156201805519c90036090800d07e2350a006c19919ca35440c9800d00ab11ac02a8cf0801b354400681f7898e152a006cd0706662d7c5b180f702aa353415987950fda00348ff41218c0e1acc03941138162024400588af00a20b4c16b82d502263544359894904c6337a089c0b1115e0b5c089826308063392089c0b1001622bc02882d705aa181c2a186b3022620c43158cf10db2098c6a04113816222bc04887e704c6100c1f88cdb010a1b6425f86f519b902c600588af00a2024416982d71aae34ec0898d05016225243de86b50eae353c3f382631a82021436c84bf0dea352a089c2d700a222bc6ab809100160b4c69d833301eb4a243ca87c70e6502c60cc826319c501ce014847f052d01be26380b080ab2d841fd83f11a8a112c6a1400d81ee0acc3c887850f2a1d742c289910aca046c08e80f500de07dc3b0400b915e0b1c0068b4705ae01441698d1d00aa002c048812107f634941f88d210542347c02d809308ba15fc7fc8672801b))) (q (q (ReplayFast.packedGroup 6 0x50c688815300b6256c21a8ae307fa0fac1fc93db19a6343c68a858d209e13343bf415382863444579826f01d610e44ad414f9a32050c1fd8d108287054c0a1840319a5050e0aa81530b3a050c637845f00b6256c57b84310112053c06884ff0ea2281c3db914313f62b120aac15307fe34520a9c1431a32145c68a840107de334c687807b253a48a420b81890fc9050e047814322cd053e5788ae3205a0f446874143940e050c669808d080a0fd44ad8d190226343a0a1c3ef07fe343c68c807b02260262097c02b08ba104c03e830f094e1294290886a80fb104c629401b80fa052c09780672346017c0b7828904ca098c7ee801a81d305bc161407d825e019c0b4814300fa0554164819e810300ac02f816d21bd01f6015812f02860554033805f029e01e40cf826300fa0e8404093a100ca00dc0b68c3702a603a40c18449085103a6015812f00ca00dc033805f274205bc03c819f074247a407490df02a610a413f89ef26da0cc20a9c14b025e019c02f84b90342422c45f414f8056050c03e812f00ce0554040805f02da4e8403290df006e12ec097806723d204bc033805f02de05a41d0814f097222140a98b51117d01f6015812f00ce050c8f481550102017c03e816d02d2067c0b790df056a0af40a984b9097639f20e4c02b00be05b40b090df030628ca03ec02b025e019c02f93a102aa020403e826f121205bc222887311be083c0fa81ad032215cc3f241ad8a2e4f2203ec02b025e019c02f93a102aa02040a5890902de111443988df041e06b4047807d04e601e464989a9050e12e457b407da42e01f20d6c099031f09cc90b801a82ab04bc0338155031e069e25d84b90c7d066e2c984391225063e097806702860b3c84c931705c2020431e8639025e019c02f816f1cfa063c2598738831f052c50a4155825e019c0a182cf21324c5c17080810296183c3188637142a39f2040c12f00ce017c04080790286066c0cf818f02aa186c106418f82860204137819b11aa04bc033805f00f2067c03280370bf24e848f59107266e098c5ce818f08760b240d38517175d069e9c38be0831f00ac097806700be05bc0a58eab1c8e3abc6f08ead1cea3a8410b858505da0ffc30086051d520b0c7538c37031e12049b5419b825e019c02f808104de050c8f5910700f2052c0a482cf11f2066c0d38de11d223cbc7ae41a7825e019c5ce84b9087502060978067173a050c0a580812132066c073819f05ba03a40d380d7035a23e461283a90c6222b20d6c43b091a07240278306834f3aac6b78de11d2215040cc80f712f1067e0a5812f00ce05242998eaf1bc2245c748419b825e019c0a181690296066c0aa860f1429066e0a585331b590556015846b025e019c02f93a102de019401b815502a630da0aac2cb118216a445684d90ca218fa0a9c46b0296083419e8e5c810300ac0978065006e019c0a18c3702a647ac42f80811719054e015812f00ce017c0b78909059e2e740a1814b04ca16946e389e3029e17a42f889e70d4a2a247e6414f82960e844c18a4a829720540974143915e04be0a1814b048a04ba0a5c14b0286340411b812e8297050c121812e8287050c0978249047a39420a1ccfb1a2e08fc097c00319c104861f48f7707de3e2a08ec00305c500263c18fc70011032e06587771c29044e2c684d122f648a48ca410989fa098207ac15321d1032e1378d5d07fa100470785171c21030e2df81d9277102f636b87208163095c3a240ab9dae153475f4091957a497a045c6b7257e166a015c0bd0096022c0588b7104c62fa40158003180e29d460282e7015608fc2b5870b0dfe0e241c583850a7209bc0488a2f143e24cc2fb833304f6192c51a40bd811602c45b881ed174a00ac0018c0714ea301417380ab047e07c40f38389168605cc4bd40b1817a022e001819b0162022453a8263015615ac05f805b04d6025c137853901160c0c5a5408b805608ec1c3838907160e1414988b3145e175404540b180062054015821d07160e1402e8fbf26b902ae1c3838b01ea02ac60f80b117220fcc64c921717f2000c6dc40b18156307c07a802b070e0e2c1c2808904c629d45fc8c3d04ee0ccc533838f0006316a055c0f5015600ac1c38389070a02c4061808903da098c53a8be9180a000c1998c0705ce2a041718a2d062a19e454140c381622dc405ec40107fa2efa058c0ab070e0e2c06580b1219e13aa058c003017a032c05880ab03ce0e2c061839c817b032c53a80bc819703d4055802b070e0e2c1c2808904c629d40018109019609dc4ef8c2b06662884533829f12850426001826f03da1c141c386ff07160e1402d805f0a72025c49d85db0db618f4656933b117229cc2b48115175503d6055802b07120e2c60480f50112098c53a8bef185e000c13b8c47046e0b9c50f40f581562dec20083fd18e6145c63540bd8162000c5ba80bd16ed032e0018beb017a2fb2061c089016200ac10e870b03e601742f780d7121228642168cc0815702ac13580b1018602f413682c916ea100c62040c3800609b40ee40bd80560e241c58385046e0b9c5178299126502ae05580bd04d62dc205ec08907fa447460985ef08020fcc60d8c0f0dae280a058c5391f7d02ae055808904da3312055c26b1721029623f891a812300ac1c38389047e24c2045c02b17fa) (ReplayFast.packedGroup 6 0x2541908a8d002a08a45c2837525d60f9c6538f9f031619fa00ac08f024e011402f8203097212cc29080e5020a007421e8049021e0c848c08a8d012a145c25d81930afe02040b78065002a233c0d7803b0cfe1b1480a8b851bde3bb414386771dbd043e0d680448093011428b93c92622011400e843d00be080c25c84b30a42039408285170082049c25d810f1f3e01240b8935d1d9a3de473e404986ea049c04a8041003a12ec25980450a4203940878f9f10e6145c10181c5194e22dc21780490b8e08ba087d0150a5e405474383ba803b017c0878045088a00742e08203097212ec25981270a2e14840728fd31fce04dc8d9813b03b904de22285c113f606940828137213e432a09bc445011e17bc1ac822908760d8c13482ea803b049c0228517157e04dc0c0817f00be007409c803b02e201142228163064a278a0b1c05f027205c4022844522a6145c07281270406069413780450a2e12ec1b64139826e06040bf801d008a060c0f4810f01ca049c2908041011e01240aa82b0826f043c022851701ca049c101805f088a1484047833b05962b740fa805d0272238c14c410f824e011428b8375194d041616383c9083a11142e0810481cb049c12940ad8e06117487b4045824e094c056817100be01141019181008205bc269829504c6502c14489ef09b1011607284b9015a01140208127096612ec101805f02de118c1ba810f0382233c4f782aa821f50ec05681710972011402081270976023c1018375038227bc46b8a170556108c0f881b7071e422a072c045170d02b600180a6808b080c07288930e5217f409385bd015a000c0224105a7364b8423140e5973a1ca493b8127096612ec25c808f0406017c2b5823f27f22c7c230810502f6400c072909f04d22172082d08b149e2bd44ad8aef158a191c1008878815b049c25d820300be02b493b9139011e242426993f9163e0f9c46b80e5889e470435340ad82e212e40b0913909ca1ca493b84b300be224c43685fd27b60eac484907b015a006c8df82de808b3d5402e4041840612cc0728041011e13fc28c8137020a02d425c804506b60d04093801d0576043a082c203096603940208519011e13fc022835b024e22448df40e5808212cc27f808f0a3212ec0c1835b007a039447f842881cb049c0f4820300821464259808f09fe060c1ad803d02e6145c87a813701ca04140d881b303d6442c3844137894e0f1414f8183209501062598203008204dc0f5841b094d04de259804100fa148409384b9011e080c0b181f506a6011409b841907121374471835a82c7010429084b3011e060c0c28163078a412c14f4163824e07a410180410a4212cc0478183030a0d6c01e8173097201f425d843d037214d45c280b30406049c82b82c502c506e602085210966023c0c1818506b60f0420c843d03d212e403e84bb0a7616ac1ac827d20ae058e09381b90239010602081270966080c19f803d179a45e429783390ca90106093820302c6010496d840c8083058c10185250dfa049c25d84b9011e0f1c0228041035e10842158fb10a6a2e141e5442189720f1c02084b3040601140d78163024e12ec04783c50a6241341e5c2c502390f1e25983c7079614bc19c84b3078e058c101919903ea02ec21084d8867f080c29286f9024e12cc25c8173162e26bc09c92b524de49c4297853114720cfc26f9014881b212420680de89b320041bf42998532412c72444d584024f1a269c1b1052913361ba908e894f01141e344a586ea047224cc8dd27bd125e1bb8c3311b6155a23ec71123a911c6291835288df25dc2388deb08de082a238c97708e211f4771402b805618b21b2c02b06c90186015806088d300ac454436f80560dba146c02b0519010e015804282cf00ac0b34457805618ba1e1c02b07851156015850a889f00ac3bf444b805631420e5c02b0395110e0158fd6867f00ac19f421f8056087a214c02b1ce1108e0158bb0881b00ac56042b180560ac2202c02b14650a76015829c868300ac1a043f5805631f21f4c02b1ee10f560158d9687a300ac26943c98056401a1ddc02b20c10ee60158442876f00ac6c843b5805618321d4c02b09310e760158d8e871700ac211435b80560d6a1c4c02b1f810e1e0158bba837300ac0dc438580562a1a1c1c02b1af50e060158ffc86d300ac32c435980562a521a9c02b094d0cf60158e2e867700ac61b433580560f22193c02b1f410c8e0158caa808b00ac022430f80560eea183c02b07a90c0e01584da85e300ac2c442ed8056498a169c02b25910b2e0158cb0858f00ac9cc42c180564d82159c02b0c250a8601593e6853f00ac9e9429980564ffa14ac02b21bd0a4e015927a84fb00ac30a427b8056472213cc02b20790986015870c83eb00ac0fa425d80563da2129c3750d790946015871d0d3249ea11fcb1f0c7d08ee01593130c2508e628b8ee6846307fc59340d384020a942d780a301a6213210bc2170126000c02d82310ca622c485482cf0abe1c9434242318006473402f8992842f000c8e6805f12f9083610688d919d10836121823719cd07ce68c81511be107c64b78a4283db00ac7f040fd805603f20f3cb9d0b15077e31a853a83bb00ac1018c1683b3005c47041a3800618ca0cfc5c110b505561078fd082a71c740d1414f858242a20a1c14f0056)) (q (ReplayFast.packedGroup 6 0x1b441f987df14060204941883281031b4424685ed0bce19e41ac406d85c2002a031cbd3020a2d6201cc60901f61162007c00b001e0b845b3400f80722e3c1ff8b97001e11ac00584831716506c3f7875f01f200e45c7802904da48cc5be4039801e1234005400f8ffe002c0078b8f00722e4c0e58679051a0ffc5cb4039801e2e3c01c8b7f08f6007a01cc00f171e11ec0078b8f0ffe145457183ef08262e0a01ac4a10d960e1a00fc0352505003e28b87fe8017002c06d81630106003c23c801f00f22e3a005c0db02c6062c03c81630072003c0318081035a1f9c0369421021a002c07183ff02fd038e086800b197e32bc1f880e5192d020601c8023001e151c7b9406d801632141ff8c8a80c7002c0d28bc08073036c0b1800f01c6018c23c8473003e2d54657922b05ea00e401b81b480c7038c06d816300c62d540368079178101b60058163197e036c086800f0a22044401483f1192e01ec2248f83032632140368cbd02022f7409c87d30f9e1d7c3f587bd0dea30ec657826304d6000c03381c903421fec5d7406381c6002c0d783ff16ba002c00783ff01b6018c663810117c604440b18511115e06c464581390f9e1fac37a8cb507de327c0338081039209ac22487fb175e03ba0d8c0db007a1a4c2124063801e00a41ff810d001601b4645803d00c605c4630942d02ff32d4072817e835f036c071800b00f206961ff8bc882ff0fbc64f412f80f22f12071c1630315036e0b1817f034a058c025805f021a020c00781af01c611e4239801f171e32bc06d81b081c7008c086800f03160fc407180db07fe325c0978c85020a3fec05441af80162f24005810d01062e5c06d804b00be06bc65a81b1a68a4c220d7c00f00462c8a0d2c163021a003c0d2818b01c6036c0d681af07e20ffc64b812f190906be086800b197e322c1f7812f193d06b60828ffb0e6506960b1817f821a002c0c580e102fd062e041800b172e0ffc5c7417f96aa0ffc5ae40fd837a123c0b380fc82f7008c0148b388087038402180150891058e28b810d8106003c3ff817b021a11cc3e8847f03a606f40b39260821b05ec04187ff00161fdc007810d02c61f440bf81d300f20b5410b880882c7058c1f881f70fbd058e0c981bd037e074c34886b31292202c24090470315043604187ff02f6003c00587f702c6074c0bf87d10302064c0dd81b1037e09e434886b31292202c08688c503170fc43ef418187e21f7c29c844882ff50843f3883116ae09ac34841638106058c3ff417b80161fdc1ff882482c714e403c40838106002c0a5c4030fed020e20180828273145428992c482130a4c2be40838016145c03ec401197d009e24782b307ea122425084c904c1009664d83d917f5002e041826f001e0094001807d0ffe151c1f987df004e20cc00587d1284218143f787e70ebe20c41368691207218a40e986610075002e13785770b1a20243ff80c524fe003407f878b001620da013c07d004a09bc3ff800f07e61f7c0138003101201b43c580c5285a00343e8407d8a2e01f4041800f004a0fcc200814b000632f462c8c97048a19942c68139190a104c084906f1b8e16aa084c5150a26042458a414b810601f4001826d0a2e0fcc20085ef18b2325c501804106ce0dbc5aa855b0016321203ec083004a01f42f78003074a15fc28a8513096e12c456a8b1b161a0a9421f896880fb09bc0018b79004a020c0078b93048a199409c8b7f00fa16342c78b8316de0f643e587bf109e035c59a407d829601f438f85aa80fb09bc5c9800316f2020c0078665004a392c5c98b79048a04e403e8b7e829709bc5c9800316f2020c122800f0cca04e45bf80250b4a17c4725807d8a2e2e3c1f7807d170504e64a58bd280fb1454209807d021312b458840c58ffe10044124025801e09bc0418479004a2e3c23c8473195e007c081882508d60fcc64b80c50bd217c41e840c5904a0fcc64b80e5190a02cc62c800b01ce2d52005c243018a002c08240e5893e01f2012c47308d600943ff8b8b06ca2e0c1328b6f07b21f643eb87870f9a1e3c13b8b6b0a6e2dfc5e98c8317250096239846b004a09b43488c7106ca0fcc634402588e611fc235834d01ca016c02f80b3042215dc1f98109192a31540128a028213017c1b28bb902064c2444c86b081cb145c0e987d1020614441f987df0b1a495c93f84c711a201844af80c5106d020e1378b731072100428b8c1c80db02a401acffb17a500962c686cf02121b1c1698f390ed9007e23c847f1781003e0728ccd28260fcc65180e5199a1e4c2008cc3001e323c94e84130022381c28e8334801f100466183f3194600d45b1801f01ca333401981050fa60994601821900da003c0418cb901f203ec10582cd0049020e0728ccd0f2612041b2407fa53a104c03f808308e100d601a803d0f26039466681391946163494e841320da01fc2384035991e000c63281011852039466685150a262f9c11b803504ca300a09cc0e5199a0fcca09413780ba34c2087c53d02964852082c5150a26505a07fc07f08ad03961ff8cc30a2e1e4a024d3f9163e18fc4ec83c2808b26fc1898ace808317bc29c858d1406111420b84150e3e115c2258a890d320a4a01dc0e70c65007607f8f8c802b011400e805f040612e4259852101ca041428b8041024e12ec0478049021e) (q (ReplayFast.packedGroup 6 0xfa467f825b0c9e3dec34e8265070e415a086c067060a017432981251fbe0b3403741058f1a07b207ec0bb2229038e04684d481c30cf422140b38ada198415185cf0afe038405986610b3a15b41518053189e2694100882f0de621e2059c5cf0e5a0854059901c81c3019c68b40db9dae092468840cd8d060172008c0111cb1007e0348909003d01ce02d800304de23e42f581cd119a512425b872303da19e42918517097612c4133869d00e60f240668be1176e226c14e40cd86ea33fc975822904c62a440be828715ed02fe13788f88107089444b407da16a033472240778cf201dc45784b905b101de457805b0cf2200c16c890902de08fc2de855904a205b4800801503220a52002c00523ed01d6002877280db001439d4063800a1bda030cdf108f63b9a02bcea51bd202ac6888ebf240a490c90e4049870a408a021c0411db20fe4773404187f644ca01ec00f1cf900e660a90a8806b0a14191402593d6050a007cf791aee4e3a005c5c114ee417402e400989061ce2002c009000a2664005400580160024002878b0cf200f464582dd07fe3214246804880130024002800f001600940368035091a145c3c581d300721f44307849f24461f7c1f8826f0fed00d6004806d004a010c00582dd000a144c0208035183a2f046428247007232bc24f8a5080832024348882503a615040204035801200942a0804300160b74002806d006a2ed46338c4b0083054423d819d121d00d6007803504c6394a01ac0090096015c0218515006a006c02e8a4d14aa27ec26884131056057201ac00b0ace43d4023900d046900960048043001e002c16e8005191220cc63c8c5d00da2f140a88517197a11ec0ce83ff0232331c3ab837104d21f2c0124009800a003c0048c89106600d45ac4009801e00140048041169a20dc59e8fe5169e0fc41378b5c8083002402b8101000a003c5eb880d17c6168c1f88bd88013003c137800f0082098c0044041800a003c41c8c0d006a2d12004c005001e00244038bf117fe2d042d183f117e50026002800f0012322c5ae87f7006b03840208034801308742a78009101e043a021c2d7001500e623a941d109d00d6070914f003f005404c4005800a007c60c8035001e002c01c8c9500f6117402b8cb507fe32bc7fc830300862d4c0828731101e4d2c65982d70c65015e137800e8073001400f800f07e209bc65a401f8016120c01a800f007203840208099003e023c0e5404180ea01dc030401f803e00e401a800f01c2020400785132816098c5ef8bfb255e308201cc01f0016010402b806316b21f4c3a3803900f9015e0058483003e015c59d8041006a00f4005851114a60ee435d40418016120c00f805716760ec428a85110082200c2bf8251084e2b9a020c01f0016010403ec2d718b901060208b5880af002c33d867918ba018c5ac87d30e8e00e4020c243184100e60198023001e015c90e80bf025d007e5e987310f7e1f4c3d687470a82002c241800f0a260b7416b82e1059e00e40bd801f075e01045d680cb17521e641248661243e2cec18b86a904c60d5c1998ba280832f4c3e98747006a271423d851718b1007e01a8b39003e11ec28b8b548073003c5e98731101e15342b5800b0906183c01a83b101c20204366905f0b9e19842228b3b011e229444e8098806b010441b80390e62203c007800b000a1f4424183b10a22144c03e88330a9a020482f8661167600d45778af1096618640478be48103040400d40358016120c307800f167600d43fb9227104a0fbc23d87df03a601ec6608103114a09fa01ac00b0906183c00783f1006901f60058483001e19e459d828d0fee023c0c04041801600143e884830762003c02088330cf22cec14687f707e21f7c1ff807b104a1b0c36584c70582109c1f14041820a1cc440787d30e8e008c00580050fa2120c2a68041243e417c0a48661097a0b7416b900d208a20ec40440418016092416b88088073002c09c8bd300f900d63ef83ff00f62094263803524450016002846d08ea010401c87e90f9a0202020c00f0016020c06d80fd0081036e00582d11875020e0e9851717810106168880a800b00143df87310fce506c04040058a22144c020845308a2001429383ae80831fa43e6804101032f4c09c800f00160204041927d0a722e7c24884688107003c5e2883317be038440b4081820a01b459c40418fd21f3409c81050016007c0208b5924fa2cf2020c01f0fd21f3409c800b008201f6406927d1065010600f87e90f9a04e400780e10082502c5ef40418272003c080803d17c60fc41ff8bd90086038a01ec0db0015003e0408517001e100403e808300da02040078bc1021a00f4642801f197a01042018cbe807b020429080830016104c01e926b22f2220419a82a1095a2c3c34c863e821b002c16b8b5500da2f0403e8083010231640868cbd109e007c42b8c851fca2f72086c00b018b19e4319407d8106031423d8475195e01f4005860f05ae0e9460e880104ca4e5c077d0c927e1038e005813924fa2f72062c06d001e10045e040838106031206dc6790bde15fa062c00f07e6100464b40838a2e020203ec00f080601f2040c08100160b840e94081801e052c04087d1018a002c007808307e61f7a041c58d24fe005c6c44081801e002c23a941b0fd61f1420187f7018a) (ReplayFast.packedGroup 6 0x2c7c48f81ed0d06002a006c55b093e48041e2801320ee185c58f816503d90006011846b005e000424f84651d2a00dc6f48ed70052344401682d71d4a14dc06d800c800300dc76b80291a2200b416b800104923a92016cde9004611fc76d4001804600dc0148d111dae3afc6f4802108d600bc60882d71d4a015c0a889c5092a1d0c00484650eb603cc74a811705ba3acc0ce800105ce00b4726403780063b5c1708edb0a7e008c235802f0052344475280511d7e00dc7b780a51d29014676d8ed708d600bc23c80771da900de1708edb0c0e086c76b86650052036c29f802f0206008c2358d111d7e02ac7b78055231a125440988230c4a0b6c759899d0d6622ec76c8ec704ca161c73c4023806e01446f480291a22008c03a86610cf23b6c2a380a9059a1f149128e9480eb01d4028803b1bd101d602882d51bd101460148d1100a205440018ea480a301443ad80291a22008403a82cf023603dc74a4075805e00a40858ed700ea00a468880211db602a43df873102163b5c0178ebf122e3a540628465136a125425a9005213e3932062c02902163b5c00184b70c65029624a846480a31f140148d11004201440548eda80eb14dc9f4813680a30b5c01480c5006d00be014802f08d6014476d810b1dae19e40d140518c3e00bc235802902163b5c0288de9091e3b541ff8ed904de35d2017c0751bd200bc2ce912f05aa3a9410b8078805f3b640178edb00ea37a40148ed308e6042c76b82d51d4a34440118605014a1aa40668ebf01524c643df87c901e21d1c1888ab1025903362ad857d0ce219f417885ab04ca03341c090be814b3b4c76d8605005234440118473052d01d60178051005e3b6c7698477006d00be769802f05c211d46f4402f800600bc76980291a223a9406d823d05c219e47268de902a20b3c84d82e11bd23a9474a860916da0b741728af905d100be01782e11bd100de014810b1dad00be76980f90052344401080031d4a054408d87590e7e00bc5e18ed6805f00a44cc802f1a2100a64578ea501ce37a401b8ed7028e3a540148edb014a0404726402981ce37a401b806700be05b4014846b08ea4efc769816f13960a52014ced7005201d4a0583a0828f051c1678eda828f039c6f480371dae00a423f807502020e82096c2cd1d29042e688856b0046000c75280db00e901de24f810308c6132c5d98e951db63a941118e4d079a237c19e84ff0259003600682e71c9901d603a8de90a82000c75280771db60b3c74a80f721222f0c0a480671a2101de332898480eb15041d787c510460b341708e951db6181c0018b331d49014601b8edb00063b4c23a80f91a2201447524037805200dc76980591db6151c03a86610c3a074203ac0371da6016476d84750a7200a49fc8067121205240b6852d097e0f9c1bf844109a6051a01bc03700b319e403b857e806f2da44578ea50a723b6c23f940b00ca019c6d1807d0ff600dc21d8b1f16a20cec24084af02160dfa017d21f1d7d00b676b8d1102a2008474a830501ee04442a08bc3122e11d423593bf1db63b4c307800d05ca00b402b8ebf092a41cc9118661244e2cc2016c3cd093e482c9118fd4801b3a5407b8bc308d604449df8151122e3b6c23a8ed30c1e0b74759847b0042304400081170eae1d64078873f0f3a0ab490e831d0c8a3afc3309227001a098c6d4400182a2008407b8197032a0664000873d0e8603c43cf82ad063a419c18d400180b20004016802f00e9052e2358e5d2112070a05ec507017a017c0a582a90b4e0f5425e40bd8a2e1b5c0a686d1017a15cc2ca8ea51d960fac8278ea282c7495c0fa414d8dae1b44363908c82971b3c36382930afa4e940f6414380ce017c132816f0511050681582090d7a40b40e0413d9d620fc475d413983da0422043c13909de021a09cc205160904d639481a8818f050409e8edc80fb0e7c03e800300b901f625d857b0ab64c6c727807d263a031c9ae91a303b20a2c1328263206d031e0018577165e085c13790ee80fb15ec2ad931b1c9e000c03e8577165e085c8118a9280fb15ec2ad8e4f0c9e000c063813500fa09bc98e939304de000c4c988b100f62cb203ec0670af6156c48f8ecb00fa050c33c8138828726ec49283a5086e264c4d98ab3013501f6674807d041a24e209cc1511a3611fc25b8142826b019c001811100f20b6c166872705fa264c6b5892512c2254c09a894c818f019c0018c111d4a344475f8e4d047a25fc49c81511bd201e416682e1018e053474a412f88ca047208cc06707460092087c0a101aa43748aa406f874a1652035c06f00d63812037c06f1ab61004704406f84de38241ff8e0a80d70ff46ad83fb04de382a023c567008e0c8a01ac305006a01ac47c8305006a01ac39185a51c96193c137808f140a30941ba86310a2e3f0c9a1406b860a13044be4035860a0b6409c8067060a01742ae808f021e01ac03782250232096401a41198e465014329855d1fa60adc17c81191cc101be329812f00dd01ae087830500ce017444582b900d504e6033830500ba023c0f1810f138642dc097c6530e461574a0282f90d3a398410f811980e60dd4139410f8e460434182806700ba157411790ad1c06096c1ba839d0a750436033830500ba427c033830500ba1574391812b024a2234086822f215a4fac2ff8e0327ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1641ca8a3c823324e418a8962820b1674a2740cd8006169408285e70bda04e4006870100ba18cc066855d07020adc13290da820b05fc082410783f208044fc4105820a10f408c4105801a041401c8001007209b4083826f04ca167408f8fc90802145c75b411f8072000c57c85a906621a948e58fcc820b09bc00685a5020a046601c8000820b000c02e85e90be200e44dc851f25e22c0c9f78e07064e3ce472440398072008c2bb8105023e2002082c03900461f8201cc003026e5124001813700721cac02e40ed92a624e41898924807304dc0a988010b821ca40d884b1096e04640c5857500b207b433881050d3a0f2473487fd007203b456985171bda285a01cc5c1006a264c28791b3132a4ca401c418b8e52432c0c585a51326089c66841b1900204dc0a9897d213e062e39480072196145c137806e82a704dc40085c10e52005425d84b902a60e8c5cd81b1000e432c28b800d0b4a062c4c19105123106c625d909e82a7170484f81528317089c71b413793f6165207ac6fb09420e22049d28f08ca414200ec0230316012c075818b009609bc08f826304d6008c00091830126025c02d8801253243a407a855f0e06007409b8349048e23a20c5c539004603ac0118003042e34b208fc26b0126000c1d9411380063ab2041c0030315008e4fd80831002047c011853902263f3208fc51713f6020c400802318bd020e01182130a724eda016c59f0155008e001826f13f614e402f81b3023e024c0da80231002264c041802c8047047c4fd88010362008a0dac11f036612c44fd87751001047e02f843f13f606cc08f8517118d047e39289930ca6145c08f838502ed06ce0d981b113f6017c0da880112fa3ab20dac1b113f6017c400897d07fe00f20d9c9fb00be25f401141b1887e117470f41af8b0a1baa0d6c003239906a621a917281df170412a406f8352362c1758f35137201bc2f4826504da2be4077880083530bac6c5858d22f646540068d8a832305bc14a89090321069e9ae800080b319e402c81a2831b07f40c641a5a80a380a0d0c361212d05f61cd817c833b07e41c887b90ea61dac04688a70182228a0cbc04b151906563b187f5108200660a790fd006600620c6c0a10ea9062e4a78bf483030c4c52a40638dca1bbc2f140198e260df4976849b0c16191c29f898f0a9a188440787350e62201400c88110b66018a0bfc431000d05f621b8882823f05dc8118c5e8017427c3ea8723110a222ca024007800617e4006800727b201744458c332159001e8758067000605f4003811f1a561844005417d8006019c2fc805b04de09b457c897d1ad6254c76588930ccd05ee061813482ef05742e441658a2e351a03bc17700ed053e0ff8c0b1711042e0859142829b2b341aa8a0e828f12dc39284230d09009e28c851b04c213240134143960e0c5c565413f8d1e0e9a05ec4f911d500c618b81310ede0c2c11891cf0062497a014c6db017a1b72013c0270051015e0fc808d00ad04de7a683fb07d63d42096c117011e04b42798a58825b04b452740f386d603ca096c11714b213b4529812b04a503ce10381850d1603cc0e2411b82220d3435e411793a6045c27c8a58822f274c27a8a4f13a613bc529863d021b0ddc2b9410b839e43c2083c305006a03e6093824e81ef13e495d835522ed03ce04b807881e34fe484f8983165225f206fc2c3023901d61ae8074814b029483440d38866034a062c435018900de3518036802f005c0a740db86ce36aa066d0330fa9031e16c857e818b13bc20840c183f20302058c2b505f50036033931700ce12ec00680c4807b145c754400d801a145c033805f02de0994080828912120034136826f007a05c49e480b10bde278c4c140b1820205a402f857f26ba006c25c89a901610036080800d00ce017c0b68295121209b40b48171007a0b8c080826504de031406385a5148206342278dc71305031e033816902e200f46ba80c7211612ec00a84b90afe233c5038def1af2066475c40c789020682062c06702d205c401e806b04de09b40808149001a3abc6b78e9f0a8e11fc6d7403d80ce00f40628059115e04040b084b9097600540d392b1074a006c48c40c58da21b2443186bf00d100f6062830700ce040425c803d034d03160338101097200f421140b1809e275a01ec6390a72023c4848099220201a40b0816d02d205bc31a86d310a2169c2d486890d821b2436888870162111425991a320ee4d7401e40b1861e2c74255836914ba0e2c06f40aba0e24eca054d32d108a196c32b88da814b196c24b409b816244f415d80b71eb222d203bd14306aa45d42f2407583060ad442c40578b3e11f202ac7251a7d014629782271e9d00de12f8344805f17042de85bf22524cd2016c0c7013500a611d8466804f4b8413d40238a2e3cc2009c71314122cda006c14310010006011802f08d6000400680291db611e476a847f1bd2004c016867d0d0612d40138ea52612043498d402d804600bc2358001001a00a476d84791daa11fc6f48b1f0afe4fe48448c910992113c59840298cf2200c11f8a5d04a215fa006c02f0026008c2358001001a040c09f8de9005a4fe49df847f1db6228422a4013805200bc011846b0026041c081802d097a083c0018172805b000433c802c8027008c235802f08ca000401490770c2e) (ReplayFast.packedGroup 6 0x4549918acb0c7212c457d813306ee15cc580823302f2107c0c0809080bf12ec009404d83022b2a009c013160e27ec5658717009a2834001801915e600e44dd8101022a286c048806b15f604c454b929b1fed004e0268a0d13f6004c565404d802a000c026918102010136583801915e6000c4dd808f1612188c01c84bd00be411456581ff177a01343248351152e4b7c55a405f8006023c5848b07069a01341d28aca809b00645798623137600e41c981ff177a1ecc376883509e625aa018c375141a0064579803906ee0d7458480771569006602f8b090a0e017c584871f00624e4400c4031804600664b084b7160e00e400c8a0d13f62b2c02f84b902020dcc3da88410fea1d8c3d889bb03f600c45808179267a0df423584ad15f604cc305814f21fa1134976806d009a028c3a4405f93f62b2c00c8a0d00622c0401c84f100bd0066284801912c2008c29c80cb0222025c8354019896e2c1c4fd8acb002a26ec01c8101011e2c2447a8019095a2bea065c9fb1596023c5848509041204ac4718375156a0d44065401983fe2e243da88410fea1d8c3dd90fd00a6006202fc1fb10ca042c1aa83f7226900c625b89fb00622c2438f8699097213ec080850108b6000c138806e806312e42568afb09f600c407184b700be03cc565405f93762c1c387813300720e3418b805f02360242071c4b9137627ec05e8aca80bf2c1c38789bb03fa23d401c8acb02024f2c3bd87b50f76014c0ca403192c2008c0d68acb0062170c584403192c2017c4dd801d006206142818274817b00e4506803103fe1c4c354838d0b760e5c3dc801d017a2582018c1ff0e2600e4354838d0b760e5c3dc876b141a038c073803115e5039e27b92e28063283401c80e310ca0e3435484a303fe1c4c2dd83970f621e843da88410f361fd43b187bb11ea11ac25684fb15f612dc58381430ef600648eb8053088e00c48f3905b23ba2ad2071c08908622834046857712c1035e4be80551325029606b8517014a3d7c2008d9881af3d5c07180d71ec9038e1fd8f5681af09bc1fe8d98814b02941ff85171ebd02967b280cd004609a422290431d7243249ae405b80ca287421e81610e5212ec00a852300b6033420288d701fe0f9499a93f90bed019600380590006035c0668e61014a001c03280e304c646ea071c0d7000e02940718065012a03345ed8e6100b6039c08e800b00fa22c402e8b1f01d1039e00380cd0b82462442d863280cb016c5f08bb700ca017488185c11135038e06b805b00f10296003826b0149035e00380a5819a029406b800300ba398400540d9819a09ca06bc0a5019a46240d140a5833e035c0668da901ce02941648273242e0af44458a471fb9029603380cd1b52212402d8059023a12941ae816d052a133c0c84029819a17ea009d33d00be2584046838d032600e400980d9069e16ec55a80a513061354050802881b3004c99e805f12c2023401c911b223200a653c80a300522ba2009c05f12c2212c0098a548053017c4b0808d267a00e425c8af309ea4e748c58ab48027017c4b0820f267a2c1c1c68315002602ec06c81d702ea00a456e8fba81b3017c4b0808d03f600e407b8b0909722bcc27a939d055e2ad2054c08d035100a601c91b90862038a009cb07159615fc99e800314f22b2c0fd8039062a2e243d8902900be2584050801b043a0a042d681d515d21de40c98013011a017c00d896114f202841078acb0072128c4518d6f0e3e0afc02580791519004e4b081930072061c04680991add001600a8717071a00e44e980050e021a1c00986990d36294c51e88e9023e1ec43d0900b25dd004e4e9838d007229647949143226227c2002c01513a6080438b8661071a00e41908029003e030405b8a55144a16c409b80a914b23ca48a184f700260a6c3d88a530cc6001447380f081530e343308321005202dc512801f14aa00544e9820108d61c5c25983770152041452886bb147a23a452980d90f5104de1c68661016e289400f8a5501821994311829b14b202a44744029807212cc5288b990c3e188c52c871f06ee00a208fc1fb069e0e5a080c01f269102c605883b6816f25f405b898302aa048c61985c515b102de080897d13060c148838707051e02dc032411786be2c6200fc01f096625f2078ca3d062a2ada00fc11f01e2260c4be80cd0072005425c8117003e05540b381198a2e317a08bc9d3062a283a00fc05b023210c40258039114e1d343b4808d060a10f400f813b075605bc4848729002a03341c4851702d2235c7ee83e3069604dc08b84f5062a2bd209bcdb71ac2451423a8aae823f03c44c1897d0276016c1828953002a1ca44fc808d096602bc0b783ab003e05a400a89f909722b141c4851709ea2a92057c03900b6254c00a89f9011a10f4561810703521d343b484b30e52083c09d80cd02aa12e4088812302ce2b1402e851711ae13d401780af02ea0ed2078c007060a03c2060c97d002a017c08f8983060a00e408c8137062a29644e98f2922861ee43b5875309f20234060815b077e04440cb4137961600545078431225a10d45838aeb019a1ca47f4411f8862260c38f808f12fa017c09d84b3041e1afc27284fd0232047c21c8435160e2bac066894502f64fe48248162823f10c401c8717062a274c1958439011a29549ce80cd128a)) (q (ReplayFast.packedGroup 6 0x317c03d8413010e122c135808f002a016414389be801744bc59880430146142400a89b4800f001c00580cd20ae145c032400b81e6000c7ee800b00620174017803505b6157470187fd0e522a340d280c680173f7406c800780b6000c00380730e4600a400c87030b82002c02e4019817e001e02e909f000e10c402e8035003242b207bc0a302ed02c610780b081eb019c1798015010d033e01c8d0a816304ec002817280d329644e9912d148500160b58004806f260c03740058966083c00a81230976057c00285170a3200dc07a80690b2214bc29a838501ee197c0588023139e0cf454f83a5019d02c6297859104fe0f6c87a80b081eb001428b88ab00721102002c005006f12ec01d4005820e22ac0af84bb00720b6ca298983016e00141668fef006e063a002c4bb020e0b6ca2989830252001407f80fc800b12ec08382db28a6260c01c80f502be04a40b48015059a3fbc00281c30b4e280401e40f5896612ec0948465024603d49778107074a260a083c8ab00dd04061bb8083810618e401c837902021b844ec871b0ce2098434c8e4f123e34c428b800107c22aac011410193b21c6c33882610d320de448f80390c720b4c25b84bb029600960338024807b00f467e40c1871a030207fc00310a103f6066922e802f080400b40cf80ca033a07ac70701e903de06685f481e7033422f40f1819a280a012c039004903be06684d681db049c17b40eb88fe243a074c59f1359008e011801280fb157c03e4093a51e270404984bc81cf26fc071ca5900a601d2034d25711a20cf2011c84b086601a2002c0230009033e01181a68197008c07640278046009a012c0230049031601189ea8187008c0cd40bd804606aa057c02312ad01e601180788153008c07f40a38046112204cc0230809025e0118cb68123008c545408b80462eda043c02301310206011895a80ef008c4a9407580462592038c023127101b6011892480d3008c4ac405f8046251a024c02312d900fe22280238006008a01ec0a504920072011c539004603ac13782170072008c9c94035819a0952018c06700b6368c01c8031097212ec29c8035000b295c5278a43127200144c14035897600c452b816902e212e42598539003e01ac75581f1119e24e4528847f173100c6040801f80b61a7a00ec0391a19006698f801d00ca006400f8069087a00e40668a4312a62694561801700a6028c06a874f0e961e048148031006a346420183f119a6043c6878a71205a408c1ef8ad6806b0c145218039019a0874852824b14e215ac0774031803a00644a98065087a2b0c0518039002e290c00f89a500a603543a687690e961fe43ee8031011e2b3c0198ac909da455c2628a7100ea2a8a019c3750412061427f8033038a04ac8d4403386ea071c0e292eb0dc60c02018c95313f200c4567886911da2b244738aa2806327e439480cd00622b1431e845b03422b242e684c5154500c6046811509ea4b8c062834d0d762b2200fcb9d0642016c057401980060e3403280190062198400f8729087a00e40668db30092517a018c38d00ca0074018896300e612ec0768032806300fc018805b00ca10f4047805f096e00d401c807100da04b401e4071807226fc4da84f3007901b601c804c80bf0e3400f806c807f00e4032801d007e01a402f8a57009a26f202fc06500e600e40668118809b0c4c863403f871a12ec01f401980320134018c13b00610136329801900ca0e3401fc01f00b62a340b380338a2e01ba00cc01d00ca0134329838d003e197421e806d0e2e006403487010c8200e417280cd0a2e12f4235805f032601dc43a892512ba07fc099860b029e2e24048861f15c200cc3da87b1260a00842b187f50f422544274834d23ae1a3c8ed833700e200fa03bc03904022ef430f83750ac501b601c801d14ae258c5858a8b0c862baa02fc38d003e019428b8039003a017c52b89631616283c545814d0e2613e40ce405f871a00740458039019a1c5c5de80190c3e288a026c6530cba1c0406685171ffe12f2018c05b26d100664b2806514b208041c68039086200644df804500a616dc1cc81db224d006625d820100720e3400f83990f721ebc3a987b50ec6296400c8031160a005410489bf00a643f457f84ad15ee139c0ab81590222076c2db80cf01120fb48e091b5157100c600c8a5924ee0054218843d137e16dc0518aec8033080401c838d003e0e643dc8753019a28440548aed003213940c490810269006601c8a11011a4e7455c835d0032080401c838d003e0e643d890290f6a1e6c52c89b724f2456c1538a7b049a0a0c4738a9a803300e4100838d003e0e643dc8753142202a457685bf011a021c9ce8ab9003200c407e8a7a8063296401c818d096626fa00cc0cd026a10f49fc8b1f018641248408b50802f07f408380151349004e02f89bb00060e94565803100da2c2400183a51596017c4dd801300322bcc01c84f3017a082403b861f0c62013409f8ab5030635c429d864f012e2a5c08b8017259608ac7ac90872185025e02f89bb03fe01b4584871300720e643da87f50026006457984b115f60d1c1d68b00809b017c4dd8003074a013203bc05f1376000c1d28acb00da2c24389801300322bcc01c84b115f604cc0c08091022204742328f3e80db017c4dd801300322bcc01c808f141a) (ReplayFast.packedGroup 6 0x2b14279800f13f20234453917100ae1d345388aa30fb6095c20383cf09620a42007c013000e008456284f30b3e01dc38880050072005c0be8ac3006e1c9400a820900ce0004007882d10aa23c42f08a710dde16b405d86b908e612c412e8164801f01dc00b801300421d4c3d780d101aa0fcc0eb80a10dd229c40258ac8800b2b34002805d0082003407a802a800b003c02e8041000e004c521800505c2355400180cf25aa007c16d80291aa5003e0078a430632000c067400f80ba010467a8013001e12e4562801908ea2cec6a4400f80ba01040038013148601b4059800f1aa500de21c8076805729f428b8910803f0c64059806c803b002443b401b8c8e4bea00cccf508fe3552009c0130a2e002400c83770d76448c042905680331c7c00c805106ee169c00d83e70d8a004c01f841711ca000c041808f0a4602a4070806f003a12f45468036803b004c028801b06ee01fc4fd8003010600642598ad11075006e0098377007e016c45280510032000c041871f00361b04015842f003a07bc00f8063097a03bc481810326d60472031c005162d00ae34d86c10e02004c1bb803f00b6221c00c808308360ef40318523097a00ac002811c80c7004c1bb803f00b6221c1de85670006020c00c91070979007600d86c10e02004c1bb803f00b6229402880030106006438f80db085e07940f780b9016a007456882ff001a12f460a8b16803b1c7c00e808f057d006e1bb805b110e0074041871f011e0424485801a80b70ddc2d3871f0a62077c66b40518e3e0ddc04185730d32042400e808f1cbe006a01bc9fb000600da00dc9fb0036001c4e98071148601f40828a24803b004c00e85dd007d007600483770dc21c7c36f869703be000c8228083059e362c0288982803318f40048507097227ec001806f003a035a009c07b0026018c1bb871f0db61a5c02d808506f5004e00c801300c700246d4401980b61c7c29281e506ee040481d86df10f6457458e88cb07060064090405b8ece1c7c27e852503ca07847f6810d0da6016c1ee80390032000202dc6990dba1b7c31a84e11982171c187842c809713fc025807b1f15012e0c284ff04120dd40e392eb0d7a33fc05688c8804f1764013404582a203aa01acce9049237ba010c045137e12ec01a8acf00422c2c18a8a588043016c0108035159e01d4003884d0f6a210438c8045137e12cc57f84bb25da2c2a010c035159e01d4003884d0f721d4c3da879b0fea018c38c8045137e00545088039000a12cc03580d3011a229c57f8021227e135402581db013a027c05880651535018e003808b1616018c2b68a5880c700e402d8035159e01d40038305109a1edc4148045137e005450890e510ce018c5768a7b2192093412b8afd1571022e02284bb137d01968e2864d233e153c1209009044203ec24e4035800e296402289bf074a0cb4585856d03ce1cb400a8a1100ea00e404680352175011603281490116011452c408b89520196071808b00ca001c194871500ea07f40038329063e29645858a9b0ada3faa032c0e300ea001c01c80648117038c03a800700720e94032cacf0e32016c0ff83990f6a1d8c24c4043802a019c9888065011e2b3c52c8075008626fa032d311011e019203dc03900060e94000826f00f6292c03b80cb0976030203dc0070872000201ac26b1af1004e00984fd010a1b543688272802713f4042808f0daa1b4403d8034800f001c0094089800e2952043c007028d02060038e7a80fb001c99e4073800e157a032c007015d01860038e9880bb001c0f8405b800e025a024c007123d0106003857e807f001c01f4035810e09ca014c6b30149009e2e9800a801f001c07489b0801300e4137800f04d60024013802900f6130c013402f8a2e0002014c509010d009e03c84930062002c2358079003a05dc02083ff014603942428409028100760038894801f003c004826f014600e42468176801f002416b826f012a123401880390016460431d80ed12fa230a004c039004e0164004826b208609bc1318089006200745628029155e003c167944b140100a61a8834f15ee023c503401d800e2bcc0058e77003a3e9c0528081158a47d442780a1013a06bc3df400f859e4282004c02904d6009c03c800f005e12c49e080090d7a022a017c02704d609bc271808f065e1c7c35d808b05d900a628b826f00020fec005402784d601e401c80270052422c259812e805309ac014803904c609bc01a802f01ed00d6013820f04d600a4137807901ba102c04580990d2a04ec06f4029802a009e013803904d601e435e80292116103c2524029800e00e4137800b004e023c637402784d6410c013826f04d600e40148035050e01244e48adb00ce2984021c003009900d6137826b04c600e40138029005f028c28790431ad204f2014c6e10146130a013c03904c609ac137807900521b8411683d30116021c5488007211626a4a0f80268053001c03c826b04c600e401489812116047453789a91656030c0004029938e456c287846e8047008c001803a8047001c03e4019800e008a005c0311a32002c00c811900f2145c030401988d644bc598804300f237c499980a308ea023c770860f090e12c4911400b8096002c0148019225d00a628b8c5f003301e40f981128017012c0058007007e08e428b840902ba))) (q (q (ReplayFast.packedGroup 4 0x4e5444485970de61ed44ea879b05dd007e1a680190026176c00e8257002e01c4002808913b6261c046843901ce0f5a00ec0131e5201c400a803912fe00140ff8013011243b43dc87b710520224478801b93b60224096843911d50066038801914ae02244bf80050026296428687b710520a940ff87190102418c0968439002a02ac1a6809b1b410066044801300d1005e15a885303d20d0a00ac9fb0026017c0028007002a29ec89689e0802b001402f8a25007200540338003009a262a006c09114ad000601c801300f2003400b80070022000400d80f11f99003600680171dca01e42008d78802f145c03d800b8016004c003859f0041003600c80590036000c00683a50076198425d84b1096e005a00dc07918bd006628b8022802f012483e81c3018a346c6858d13061a0b943cb82cd1a110046218807b004d003e00783750039003e182800f00220dd4182883b097a082435e928f099a2b44373804680230c14093812b024a20ec25e820900661974947814515a200442b388b70751003e01880a6800b001425d80130042003c5628005002a27e401c8077000e290c56680370b3e45c425985df14e22b1c41380b71082006a007c4b9000b0014521807700a62692002c005096e001c00980210b3e01dc38880050072005c0be8ac3006e) (ReplayFast.packedGroup 3 0x3aac6bc8d170a8e066402240118032001c01c8011005d0066004800b0072005455f804f00c1002e136800a802b005402c80150cf619bc31c80870015005e01a806a802b000400184bb263a00e425b80251b5a422c4c9809300e60152005c0390015004e4fd897f000a07fc01c807100360064002801b06a20d3400b807101121c64009897f147a026c0408015087221bc3c48a31043a000c58c401b8086005e038803912fe00140ff80130112005c87687b9003600144bf81ff0072005c0388019811204b421c802c802f00740388019007225fc00281ff002602241a685db04ae005c00f8355139a10e42cf83090262)) (q (ReplayFast.packedGroup 2 0x4600a8249001e004466940138032000c00082e10062002c0099317135e03e44748f290d3620fa00cc00300020b840048031001600540208e9f007a003c009807113a64c5c4d78b170192013c4c1851f15b900460cc8060801f00548c0800e800300040058039002a01040188009000600446f780a51dda) (q (ReplayFast.packedGroup 1 0x35e46f78eab0332003c05e8a0f13a64c5c18a8004800f001c0058001002a0104018800905c2000c00c80130ada005c00880cf1ade00340cc80f900c1) (ReplayFast.packedGroup 0 0xe400080150082002c00380a50062002417080031a2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29388 : (runProg 6 (evenMask 217) (s29388,get4 s29388 0) p29388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h36 h38 h82 h86 h88 h90 h100 h102 h108 h112
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u98 := (R u34 Z1712 34)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s29388 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z766 15),Z5146,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 (R u34 Z1942 34) 38),Z6346,(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨Z2912,Z7105,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z237 65),Z4048,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1154,Z5587,Z1154,Z1154⟩,⟨(R u108 Z2163 108),Z6530,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u108 Z3116 108),Z7412,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z440 65),Z4632,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1392,(R (R Z5780 u36 36) u100 100),Z1392,Z1392⟩,⟨Z2380,Z6776,Z2380,Z2380⟩,⟨(R u127 Z3253 127),Z7599,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4930 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6070,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2700,Z6962,Z2700,Z2700⟩,⟨Z3510,Z7813,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3820,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,(R Z5210 u84 84),Z940,Z940⟩,⟨Z2016,(R Z6391 u88 88),Z2016,Z2016⟩,⟨Z2966,Z7150,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z308 15),Z4168,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1200,Z5638,Z1200,Z1200⟩,⟨(R u108 Z2218 108),Z6626,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3164 127),(R Z7503 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z486,Z4733,Z486,Z486⟩,⟨(R u90 Z1423 90),Z5856,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u112 (R u108 Z2497 108) 112),Z6811,(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨(R u127 Z3294 127),Z7632,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z693,(R (R Z4992 u36 36) u100 100),Z693,Z693⟩,⟨Z1655,Z6110,Z1655,Z1655⟩,⟨(R Z2775 u22 22),Z7009,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z980,(R Z5257 u84 84),Z980,Z980⟩,⟨Z2066,Z6442,Z2066,Z2066⟩,⟨Z3018,Z7172,Z3018,Z3018⟩⟩,⟨⟨Z357,Z4348,Z357,Z357⟩,⟨Z1273,Z5707,Z1273,Z1273⟩,⟨Z2313,Z6698,Z2313,Z2313⟩,⟨Z3208,(R Z7535 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z555 79),(R Z4783 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1492,Z5971,Z1492,Z1492⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6861,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3353,Z7682,Z3353,Z3353⟩⟩,⟨⟨Z718,Z5029,Z718,Z718⟩,⟨Z1810,Z6155,Z1810,Z1810⟩,⟨(R u127 Z2841 127),Z7035,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3633⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z3885,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨(R Z1075 u81 81),(R Z5297 u84 84),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2130,Z6487,Z2130,Z2130⟩,⟨Z3071,Z7350,Z3071,Z3071⟩⟩,⟨⟨Z392,Z4496,Z392,Z392⟩,⟨(R u90 (R u82 Z1334 82) 90),Z5752,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R Z2345 u111 111),Z6728,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3228,(R Z7555 u88 88),Z3228,Z3228⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4865 u36 36) u100 100),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u90 Z1533 90),Z6026,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2633 113),Z6897,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3432,Z7728,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5092 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1918 u102 102),Z6286,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2883,(R Z7083 u88 88),Z2883,Z2883⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3771,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u112 (R u79 Z788 79) 112),(R (R Z5151 u36 36) u100 100),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1977,(R Z6358 u88 88),Z1977,Z1977⟩,⟨(R u49 Z2932 49),Z7114,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z247,Z4080,Z247,Z247⟩,⟨(R Z1176 u88 88),Z5603,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2169,Z6591,Z2169,Z2169⟩,⟨(R u63 Z3125 63),Z7442,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4652,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1400,(R (R Z5787 u36 36) u100 100),Z1400,Z1400⟩,⟨(R u112 Z2387 112),(R Z6793 u88 88),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u127 Z3259 127),Z7610,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4955,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6078,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2727 113),Z6975,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3536,Z7822,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3829,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z962,(R Z5220 u84 84),Z962,Z962⟩,⟨(R Z2025 u111 111),(R Z6399 u88 88),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z2989 u26 26),Z7155,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4196 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1247,Z5660,Z1247,Z1247⟩,⟨Z2229,Z6643,Z2229,Z2229⟩,⟨Z3177,(R Z7508 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u90 Z501 90),Z4756,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1433 90),Z5903,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2515 49),Z6817,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7640,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z697,Z5005,Z697,Z697⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6119,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u86 Z2794 86),Z7014,(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3596⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,⟨Z990,(R Z5266 u84 84),Z990,Z990⟩,⟨Z2084,Z6458,Z2084,Z2084⟩,⟨(R u63 Z3025 63),(R Z7309 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z369,Z4424,Z369,Z369⟩,⟨(R u90 (R u82 Z1319 82) 90),(R (R Z5712 u36 36) u100 100),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2327,Z6706,Z2327,Z2327⟩,⟨Z3214,(R Z7540 u88 88),Z3214,Z3214⟩⟩,⟨⟨Z565,Z4806,Z565,Z565⟩,⟨Z1497,Z5982,Z1497,Z1497⟩,⟨Z2594,Z6871,Z2594,Z2594⟩,⟨Z3375,Z7687,Z3375,Z3375⟩⟩,⟨⟨Z722,Z5041,Z722,Z722⟩,⟨(R Z1814 u100 100),Z6163,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2850 127),Z7066,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3641⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),Z3950,(R (R (R Z193 u66 66) u84 84) u100 100),(R (R (R Z193 u66 66) u84 84) u100 100)⟩,⟨(R u86 Z1112 86),(R (R Z5444 u36 36) u100 100),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2135,Z6503,Z2135,Z2135⟩,⟨(R Z3095 u44 44),Z7382,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z401,Z4544,Z401,Z401⟩,⟨Z1362,(R (R Z5765 u36 36) u100 100),Z1362,Z1362⟩,⟨Z2354,(R Z6734 u88 88),Z2354,Z2354⟩,⟨(R u63 Z3234 63),(R Z7563 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u108 Z606 108),Z4883,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z6038,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2645,Z6920,Z2645,Z2645⟩,⟨Z3452,Z7770,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z747 79),Z5116,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1923,(R Z6294 u88 88),Z1923,Z1923⟩,⟨Z2888,(R Z7088 u88 88),Z2888,Z2888⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z792 79),(R (R Z5156 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2001,(R Z6373 u88 88),Z2001,Z2001⟩,⟨(R u113 Z2947 113),Z7124,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z275,Z4104,Z275,Z275⟩,⟨Z1181,(R (R Z5610 u36 36) u100 100),Z1181,Z1181⟩,⟨(R u108 Z2178 108),Z6602,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3138 63),(R Z7489 u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z459,Z4676,Z459,Z459⟩,⟨Z1404,Z5821,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6799 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3266 63),Z7616,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z669,Z4980,Z669,Z669⟩,⟨Z1627,Z6090,Z1627,Z1627⟩,⟨(R u113 Z2738 113),Z6981,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3557,Z7832,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R (R Z5237 u36 36) u84 84) u100 100),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2030,Z6407,Z2030,Z2030⟩,⟨(R u90 Z2995 90),Z7160,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4236 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1259 u26 26),(R (R Z5666 u36 36) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z6662,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3194,(R Z7514 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z518 15),(R Z4769 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1447,Z5947,Z1447,Z1447⟩,⟨(R u113 Z2531 113),Z6826,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,Z7663,Z3318,Z3318⟩⟩,⟨⟨Z706,Z5011,Z706,Z706⟩,⟨Z1765,Z6127,Z1765,Z1765⟩,⟨(R u63 Z2815 63),Z7019,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3614⟩⟩,⟨⟨⟨Z155,Z3875,Z155,Z155⟩,⟨(R Z1045 u22 22),(R (R (R Z5271 u36 36) u84 84) u100 100),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2104 u33 33),Z6467,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u127 Z3049 127),(R Z7317 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z376,Z4444,Z376,Z376⟩,⟨(R u90 Z1324 90),Z5726,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2331,Z6715,Z2331,Z2331⟩,⟨Z3220,(R Z7545 u88 88),Z3220,Z3220⟩⟩,⟨⟨Z579,(R (R Z4839 u36 36) u100 100),Z579,Z579⟩,⟨Z1504,Z6003,Z1504,Z1504⟩,⟨(R u49 Z2606 49),Z6880,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3395,Z7710,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z728 15),(R Z5062 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1873 38),Z6242,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2860,Z7074,Z2860,Z2860⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3992,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u86 Z1122 86),(R (R Z5454 u36 36) u100 100),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2143,Z6511,Z2143,Z2143⟩,⟨(R u108 Z3105 108),Z7396,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4568 u36 36) u100 100),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1369,(R (R Z5769 u36 36) u100 100),Z1369,Z1369⟩,⟨Z2358,Z6742,Z2358,Z2358⟩,⟨(R u63 Z3239 63),Z7577,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4909,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u86 Z1541 86),(R Z6046 u88 88),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2670 u36 36),(R Z6948 u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3463,Z7797,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5128 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 (R u34 Z1930 34) 38),Z6315,(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨Z2899,(R Z7093 u88 88),Z2899,Z2899⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3810,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5184,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2009,(R Z6379 u88 88),Z2009,Z2009⟩,⟨(R u113 Z2956 113),Z7143,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z4144,(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨Z1190,(R (R Z5615 u36 36) u100 100),Z1190,Z1190⟩,⟨(R Z2212 u44 44),Z6618,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3153 127),(R Z7498 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4704,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1414,Z5837,Z1414,Z1414⟩,⟨(R u112 (R u108 Z2492 108) 112),(R Z6804 u88 88),(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,⟨(R u63 Z3273 63),Z7627,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z688,Z4986,Z688,Z688⟩,⟨Z1631,Z6098,Z1631,Z1631⟩,⟨(R u113 Z2745 113),Z6989,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3572,Z7850,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3849,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z976,(R Z5246 u84 84),Z976,Z976⟩,⟨(R u38 Z2046 38),Z6426,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u90 Z3004 90),Z7168,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z344 79),Z4328,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1265 90),(R (R Z5671 u36 36) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u112 (R u108 Z2281 108) 112),Z6671,(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨Z3198,(R Z7519 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z543 79),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1470,Z5959,Z1470,Z1470⟩,⟨(R u113 Z2537 113),Z6835,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3325,Z7671,Z3325,Z3325⟩⟩,⟨⟨Z711,(R (R Z5016 u36 36) u100 100),Z711,Z711⟩,⟨(R (R Z1789 u33 33) u36 36),Z6139,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2829,Z7031,Z2829,Z2829⟩,Z3618⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3880,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u86 Z1052 86),(R (R (R Z5276 u36 36) u84 84) u100 100),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2109 u33 33),Z6479,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u127 Z3061 127),Z7336,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z380,Z4468,Z380,Z380⟩,⟨(R u90 Z1330 90),Z5736,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2341,Z6720,Z2341,Z2341⟩,⟨Z3224,(R Z7550 u88 88),Z3224,Z3224⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4860 u36 36) u100 100),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1526 u22 22) u26 26),Z6019,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2622 113),(R Z6887 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3413,Z7716,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z734 15),(R Z5070 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1897 u33 33),Z6263,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2878,Z7079,Z2878,Z2878⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4020,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1133,(R (R Z5470 u36 36) u100 100),Z1133,Z1133⟩,⟨(R u34 Z2153 34),Z6523,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u108 Z3111 108),(R Z7404 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4584 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1382,(R (R Z5774 u36 36) u100 100),Z1382,Z1382⟩,⟨(R u38 Z2368 38),Z6747,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3248 127),Z7584,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4922 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1545 90),Z6055,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R (R Z2695 u84 84) u114 114),(R Z6956 u88 88),(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,⟨Z3498,Z7802,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5138 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 (R u34 Z1935 34) 38),Z6338,(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,⟨(R Z2908 u88 88),Z7100,(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z785 79),Z5147,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 (R u34 Z1943 34) 38),Z6347,(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨(R u49 Z2914 49),Z7106,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4056 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1155,Z5596,Z1155,Z1155⟩,⟨(R u108 Z2165 108),Z6575,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3117 108),Z7421,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u65 Z441 65),Z4640,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1393,(R (R Z5781 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2381,(R Z6779 u88 88),Z2381,Z2381⟩,⟨(R u127 Z3254 127),Z7601,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4934 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6071,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2701 49),Z6969,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3517,Z7814,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3823,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z941,(R Z5211 u84 84),Z941,Z941⟩,⟨Z2019,(R Z6394 u88 88),Z2019,Z2019⟩,⟨Z2977,Z7151,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z309 15),Z4172,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1201,(R (R Z5653 u36 36) u100 100),Z1201,Z1201⟩,⟨(R u108 Z2219 108),Z6627,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3165 127),(R Z7504 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u90 Z488 90),Z4740,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1424 90),Z5875,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u112 (R u108 Z2498 108) 112),Z6812,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨(R u127 Z3295 127),Z7635,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z694,Z5001,Z694,Z694⟩,⟨(R Z1656 u88 88),Z6111,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2781,Z7010,Z2781,Z2781⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z987,(R (R (R Z5258 u36 36) u84 84) u100 100),Z987,Z987⟩,⟨(R u112 Z2076 112),Z6443,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u63 Z3019 63),Z7306,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z359,Z4352,Z359,Z359⟩,⟨(R Z1287 u81 81),(R (R Z5709 u36 36) u100 100),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2318,Z6699,Z2318,Z2318⟩,⟨Z3209,(R Z7537 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z556 79),Z4801,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1494,(R Z5974 u88 88),Z1494,Z1494⟩,⟨(R u49 Z2546 49),Z6862,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3355,Z7683,Z3355,Z3355⟩⟩,⟨⟨Z719,Z5030,Z719,Z719⟩,⟨Z1811,Z6158,Z1811,Z1811⟩,⟨(R u127 Z2846 127),Z7036,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3635⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3886,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5310 u84 84),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2131,Z6490,Z2131,Z2131⟩,⟨Z3080,Z7367,Z3080,Z3080⟩⟩,⟨⟨Z394,Z4508,Z394,Z394⟩,⟨(R u90 Z1337 90),(R (R Z5761 u36 36) u100 100),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2347 u111 111),Z6729,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3229,(R Z7556 u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4866 u36 36) u100 100),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u86 Z1534 86),Z6027,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2634 113),Z6898,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3434,Z7729,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z743 79),Z5095,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1919 u102 102),Z6287,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2884,(R Z7084 u88 88),Z2884,Z2884⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3773,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z789 79),(R (R Z5152 u36 36) u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1978,(R Z6366 u88 88),Z1978,Z1978⟩,⟨(R u113 Z2940 113),Z7116,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4084 u36 36) u100 100),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R Z1177 u88 88),Z5606,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2172,Z6595,Z2172,Z2172⟩,⟨(R u63 Z3126 63),Z7473,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4656,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1401,(R (R Z5788 u36 36) u100 100),Z1401,Z1401⟩,⟨(R u112 Z2390 112),(R Z6794 u88 88),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 Z3261 127),Z7612,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4956 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6079,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2731 113),Z6978,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3539,Z7828,Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨Z963,(R Z5221 u84 84),Z963,Z963⟩,⟨(R Z2027 u111 111),Z6402,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2990 u26 26),Z7156,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4204 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1248,Z5661,Z1248,Z1248⟩,⟨(R Z2241 u111 111),Z6647,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3182,(R Z7509 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u90 Z504 90),Z4757,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1436 90),Z5907,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2518 49),Z6818,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3299 127),Z7641,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z702,Z5007,Z702,Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6122,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2800 u102 102) u114 114),Z7015,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,Z3598⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨Z995,(R Z5267 u84 84),Z995,Z995⟩,⟨Z2087,Z6459,Z2087,Z2087⟩,⟨(R u63 Z3030 63),(R Z7311 u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z370,Z4428,Z370,Z370⟩,⟨(R u90 Z1321 90),(R (R Z5714 u36 36) u100 100),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2328,Z6710,Z2328,Z2328⟩,⟨Z3215,(R Z7542 u88 88),Z3215,Z3215⟩⟩,⟨⟨Z567,Z4812,Z567,Z567⟩,⟨Z1499,Z5986,Z1499,Z1499⟩,⟨(R u49 Z2595 49),Z6872,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3392,Z7704,Z3392,Z3392⟩⟩,⟨⟨Z723,Z5042,Z723,Z723⟩,⟨(R Z1815 u100 100),Z6166,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2852 127),Z7067,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3642⟩⟩,⟨⟨⟨Z194,Z3976,Z194,Z194⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5447,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2136,Z6506,Z2136,Z2136⟩,⟨(R Z3096 u44 44),Z7385,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z402 u88 88),Z4548,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1363,(R (R Z5766 u36 36) u100 100),Z1363,Z1363⟩,⟨Z2355,Z6735,Z2355,Z2355⟩,⟨(R u63 Z3235 63),(R Z7564 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u108 Z607 108),Z4886,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u90 Z1538 90),Z6039,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2647,Z6929,Z2647,Z2647⟩,⟨Z3456,Z7775,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5117 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 (R u34 Z1925 34) 38),Z6298,(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,⟨Z2891,(R Z7089 u88 88),Z2891,Z2891⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3797,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u112 (R u79 Z793 79) 112),Z5166,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z2004,(R Z6374 u88 88),Z2004,Z2004⟩,⟨(R u113 Z2952 113),Z7125,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z276 86),Z4116,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1187,(R (R Z5611 u36 36) u100 100),Z1187,Z1187⟩,⟨(R Z2187 u98 98),Z6603,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u63 Z3140 63),(R Z7490 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z460,Z4684,Z460,Z460⟩,⟨Z1411,Z5822,Z1411,Z1411⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6800 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3268 63),Z7617,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z671,(R (R Z4981 u36 36) u100 100),Z671,Z671⟩,⟨Z1628,Z6091,Z1628,Z1628⟩,⟨(R u113 Z2739 113),Z6984,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3559,Z7839,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3843,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5240 u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u38 Z2033 38),Z6414,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2997,Z7161,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z340 79),(R Z4244 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1260 u26 26),(R (R Z5667 u36 36) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u112 (R u108 Z2275 108) 112),Z6663,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨Z3195,(R Z7515 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z519 15),(R Z4771 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1452,Z5954,Z1452,Z1452⟩,⟨(R u113 Z2532 113),Z6827,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3319,Z7665,Z3319,Z3319⟩⟩,⟨⟨Z707,(R (R Z5013 u36 36) u100 100),Z707,Z707⟩,⟨(R (R Z1786 u33 33) u36 36),Z6134,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u63 Z2820 63),Z7020,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3615⟩⟩,⟨⟨⟨Z158,Z3876,Z158,Z158⟩,⟨(R Z1046 u22 22),(R (R (R Z5272 u36 36) u84 84) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2105 u33 33),Z6470,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u127 Z3051 127),(R Z7319 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z377,Z4448,Z377,Z377⟩,⟨(R u90 (R u82 Z1325 82) 90),Z5731,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2338,(R Z6717 u88 88),Z2338,Z2338⟩,⟨Z3221,(R Z7546 u88 88),Z3221,Z3221⟩⟩,⟨⟨Z582,(R (R Z4849 u36 36) u100 100),Z582,Z582⟩,⟨Z1510,Z6007,Z1510,Z1510⟩,⟨(R u49 Z2608 49),Z6881,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3397,Z7711,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1874 38),Z6246,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2871,Z7075,Z2871,Z2871⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4008,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5457,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u34 Z2144 34),Z6518,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3106,Z7397,Z3106,Z3106⟩⟩,⟨⟨Z406,(R (R Z4572 u36 36) u100 100),Z406,Z406⟩,⟨Z1375,(R (R Z5771 u36 36) u100 100),Z1375,Z1375⟩,⟨(R u38 Z2365 38),Z6744,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3241 63),Z7579,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z612,Z4910,Z612,Z612⟩,⟨Z1542,(R Z6047 u88 88),Z1542,Z1542⟩,⟨(R Z2671 u36 36),(R Z6951 u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3464,Z7799,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z754 79),Z5131,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 (R u34 Z1931 34) 38),Z6319,(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨Z2902,(R Z7094 u88 88),Z2902,Z2902⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3813,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5191,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2010,(R Z6386 u88 88),Z2010,Z2010⟩,⟨(R u113 Z2958 113),Z7144,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z300,(R (R Z4152 u36 36) u100 100),Z300,Z300⟩,⟨Z1191,(R (R Z5616 u36 36) u100 100),Z1191,Z1191⟩,⟨(R Z2214 u44 44),Z6619,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3154 127),(R Z7499 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4708,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1415 u26 26),Z5840,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u112 (R u108 Z2493 108) 112),(R Z6805 u88 88),(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨(R u127 Z3291 127),Z7628,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z689,Z4989,Z689,Z689⟩,⟨Z1644,Z6099,Z1644,Z1644⟩,⟨Z2750,Z6990,Z2750,Z2750⟩,⟨Z3575,Z7851,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z977,(R Z5247 u84 84),Z977,Z977⟩,⟨(R (R Z2055 u36 36) u48 48),Z6435,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u90 Z3007 90),Z7169,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4332 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1267 90),Z5692,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u112 (R u108 Z2287 108) 112),Z6690,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨Z3200,(R Z7520 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z544 79),(R Z4777 u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1471,Z5966,Z1471,Z1471⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6837,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3327,Z7672,Z3327,Z3327⟩⟩,⟨⟨Z712,(R (R Z5018 u36 36) u100 100),Z712,Z712⟩,⟨(R Z1791 u33 33),Z6143,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u127 Z2834 127),Z7032,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3619⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3881,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u86 Z1053 86),(R Z5290 u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2110,Z6482,Z2110,Z2110⟩,⟨(R u127 Z3062 127),Z7339,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z383,(R (R Z4476 u36 36) u100 100),Z383,Z383⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5737,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R Z2342 u111 111),Z6723,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3225,(R Z7551 u88 88),Z3225,Z3225⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4861 u36 36) u100 100),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u86 Z1528 86),Z6022,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2623 113),Z6889,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3417,Z7717,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z735 15),(R Z5072 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1911,Z6267,Z1911,Z1911⟩,⟨Z2880,Z7080,Z2880,Z2880⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4024,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1141,(R (R Z5472 u36 36) u100 100),Z1141,Z1141⟩,⟨(R u34 Z2154 34),Z6525,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u108 Z3113 108),(R Z7407 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4588 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1388,(R (R Z5776 u36 36) u100 100),Z1388,Z1388⟩,⟨(R u112 Z2375 112),(R Z6765 u88 88),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u127 Z3249 127),Z7586,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4924 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u86 Z1546 86),Z6058,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u114 114),(R Z6957 u88 88),(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,⟨Z3500,Z7804,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z761 15),Z5140,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 (R u34 Z1936 34) 38),Z6339,(R u38 (R u34 Z1936 34) 38),(R u38 (R u34 Z1936 34) 38)⟩,⟨(R Z2909 u88 88),Z7101,(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z786 79),(R (R Z5149 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1944 38),(R Z6350 u88 88),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u49 Z2920 49),Z7111,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4072,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,(R (R Z5598 u36 36) u100 100),Z1167,Z1167⟩,⟨(R u108 Z2166 108),Z6587,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3119,Z7426,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z446 65),Z4644,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,(R (R Z5782 u36 36) u100 100),Z1394,Z1394⟩,⟨Z2384,Z6791,Z2384,Z2384⟩,⟨(R u127 Z3256 127),Z7603,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4935 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6074,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2707 49),Z6970,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3521,Z7816,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z960,(R (R (R Z5212 u36 36) u84 84) u100 100),Z960,Z960⟩,⟨Z2022,(R Z6395 u88 88),Z2022,Z2022⟩,⟨(R Z2987 u26 26),Z7152,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z315 15),Z4180,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1202,Z5655,Z1202,Z1202⟩,⟨(R u108 Z2223 108),Z6631,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3166 127),(R Z7505 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4741 u36 36) u100 100),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1430,Z5879,Z1430,Z1430⟩,⟨(R u112 (R Z2504 u111 111) 112),Z6814,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7636,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z695,(R (R Z5002 u36 36) u100 100),Z695,Z695⟩,⟨(R Z1657 u88 88),(R Z6114 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u86 Z2783 86),Z7012,(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3863,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z988,(R Z5261 u84 84),Z988,Z988⟩,⟨(R (R Z2079 u100 100) u102 102),Z6446,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u63 Z3023 63),(R Z7307 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z365,Z4360,Z365,Z365⟩,⟨(R u90 Z1315 90),(R (R Z5710 u36 36) u100 100),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2319,Z6702,Z2319,Z2319⟩,⟨Z3210,(R Z7538 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z557 79),Z4802,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1495,(R Z5975 u88 88),Z1495,Z1495⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6868,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3357,Z7684,Z3357,Z3357⟩⟩,⟨⟨Z720,Z5034,Z720,Z720⟩,⟨(R Z1812 u100 100),Z6159,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2847 127),(R Z7054 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3637⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z3922,(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z5311 u84 84),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2133,Z6491,Z2133,Z2133⟩,⟨Z3086,Z7376,Z3086,Z3086⟩⟩,⟨⟨Z397,Z4512,Z397,Z397⟩,⟨Z1341,(R (R Z5762 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2348,Z6730,Z2348,Z2348⟩,⟨(R u63 Z3232 63),(R Z7561 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z602,(R (R Z4867 u36 36) u100 100),Z602,Z602⟩,⟨(R u86 Z1535 86),Z6030,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2635 113),Z6899,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3437,Z7730,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z744 79),Z5097,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1920 u102 102),Z6290,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2885,(R Z7086 u88 88),Z2885,Z2885⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3774,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z790 79),(R (R Z5154 u36 36) u100 100),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1983,(R Z6367 u88 88),Z1983,Z1983⟩,⟨(R u113 Z2943 113),Z7117,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u38 Z262 38),Z4092,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1179 u88 88),Z5607,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2174 108),Z6598,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3127 63),Z7485,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4664,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1402,Z5817,Z1402,Z1402⟩,⟨Z2393,(R Z6795 u88 88),Z2393,Z2393⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7614,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4963,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1606,Z6086,Z1606,Z1606⟩,⟨(R u113 Z2732 113),Z6979,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3542,Z7830,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3831,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z5235 u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z2028 u111 111),Z6405,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2991 u26 26),Z7157,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4212 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1256 u26 26),Z5662,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6651,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3184,(R Z7510 u88 88),Z3184,Z3184⟩⟩,⟨⟨(R Z507 u66 66),(R (R Z4758 u36 36) u100 100),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1439,Z5931,Z1439,Z1439⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6822,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7642,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z704,Z5009,Z704,Z704⟩,⟨(R u38 (R u34 Z1729 34) 38),Z6123,(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨Z2806,Z7016,Z2806,Z2806⟩,Z3604⟩⟩,⟨⟨⟨Z146,Z3873,Z146,Z146⟩,⟨Z1023,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1023,Z1023⟩,⟨Z2095,Z6462,Z2095,Z2095⟩,⟨(R u63 Z3037 63),(R Z7313 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z372,(R (R Z4432 u36 36) u100 100),Z372,Z372⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z5715 u36 36) u100 100),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2329,Z6711,Z2329,Z2329⟩,⟨Z3216,(R Z7543 u88 88),Z3216,Z3216⟩⟩,⟨⟨Z573,(R (R Z4828 u36 36) u100 100),Z573,Z573⟩,⟨Z1500,Z5995,Z1500,Z1500⟩,⟨(R u49 Z2597 49),Z6873,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3393,Z7705,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z726 15),(R Z5060 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1817,Z6234,Z1817,Z1817⟩,⟨Z2855,(R Z7068 u88 88),Z2855,Z2855⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3980,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z5451,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R u34 Z2141 34),Z6507,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R Z3097 u44 44),Z7387,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4560 u36 36) u100 100),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1364,(R (R Z5767 u36 36) u100 100),Z1364,Z1364⟩,⟨(R u38 Z2356 38),Z6737,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3237 63),(R Z7565 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u108 Z609 108),Z4888,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u90 Z1539 90),Z6042,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2665,Z6931,Z2665,Z2665⟩,⟨Z3458,Z7793,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z749 79),Z5125,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1928 38),Z6302,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2896,(R Z7091 u88 88),Z2896,Z2896⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u112 (R u79 Z794 79) 112),Z5177,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z2006,(R Z6375 u88 88),Z2006,Z2006⟩,⟨(R u113 Z2953 113),Z7126,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z281 86),Z4132,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1188,(R (R Z5612 u36 36) u100 100),Z1188,Z1188⟩,⟨Z2189,Z6607,Z2189,Z2189⟩,⟨(R u127 Z3151 127),(R Z7494 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z472,Z4692,Z472,Z472⟩,⟨Z1412,Z5826,Z1412,Z1412⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6802 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),Z7621,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z677,Z4983,Z677,Z677⟩,⟨Z1629,Z6094,Z1629,Z1629⟩,⟨(R u113 Z2743 113),Z6985,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3560,Z7841,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z969 u81 81),(R Z5244 u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u38 Z2034 38),Z6418,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u90 Z2998 90),Z7162,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4248 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1262 90),(R (R Z5669 u36 36) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2278 108),Z6667,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3196,(R Z7516 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z531 15),(R Z4772 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1453,Z5955,Z1453,Z1453⟩,⟨(R u113 Z2534 113),Z6831,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,Z7669,Z3320,Z3320⟩⟩,⟨⟨Z708,(R (R Z5014 u36 36) u100 100),Z708,Z708⟩,⟨(R (R Z1787 u33 33) u36 36),Z6135,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u63 Z2823 63),Z7021,(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3616⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3878,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1048 u22 22),(R (R (R Z5274 u36 36) u84 84) u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2107 u33 33),Z6471,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u127 Z3056 127),Z7321,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z378,Z4452,Z378,Z378⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5732,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2339,Z6718,Z2339,Z2339⟩,⟨Z3222,(R Z7548 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R Z588 u44 44),Z4852,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1516,Z6015,Z1516,Z1516⟩,⟨(R u49 Z2610 49),Z6882,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3399,Z7712,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z731 15),(R Z5065 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1875 38),Z6250,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2872,Z7076,Z2872,Z2872⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4009 u36 36) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1129,Z5463,Z1129,Z1129⟩,⟨(R u34 Z2145 34),Z6519,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u108 Z3107 108),(R Z7399 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4577 u36 36) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1376,(R (R Z5772 u36 36) u100 100),Z1376,Z1376⟩,⟨(R u38 Z2366 38),Z6745,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3242 63),Z7581,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z618,(R (R Z4911 u36 36) u100 100),Z618,Z618⟩,⟨(R u90 (R u86 Z1543 86) 90),Z6050,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2678,(R Z6952 u88 88),Z2678,Z2678⟩,⟨Z3465,Z7800,Z3465,Z3465⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z5135,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u38 Z1933 38),Z6323,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2906,Z7098,Z2906,Z2906⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3814,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z917,Z5192,Z917,Z917⟩,⟨Z2013,(R Z6387 u88 88),Z2013,Z2013⟩,⟨Z2961,Z7146,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z302 15),Z4160,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1192,Z5626,Z1192,Z1192⟩,⟨Z2215,Z6622,Z2215,Z2215⟩,⟨(R u127 Z3162 127),(R Z7500 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4724,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1418 u26 26),Z5854,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u112 Z2494 112),Z6807,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨(R u127 Z3292 127),Z7629,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z690,Z4990,Z690,Z690⟩,⟨(R Z1653 u88 88),Z6106,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2753,Z6991,Z2753,Z2753⟩,⟨Z3582,Z7852,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z978,(R (R (R Z5248 u36 36) u84 84) u100 100),Z978,Z978⟩,⟨(R u112 Z2064 112),Z6438,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u90 Z3010 90),Z7170,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z349,Z4340,Z349,Z349⟩,⟨(R u90 Z1268 90),Z5693,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6691,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3201,(R Z7521 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z550 79),(R Z4781 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1490,Z5967,Z1490,Z1490⟩,⟨(R u49 Z2542 49),Z6838,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3351,Z7674,Z3351,Z3351⟩⟩,⟨⟨Z715,(R (R Z5019 u36 36) u100 100),Z715,Z715⟩,⟨Z1808,Z6146,Z1808,Z1808⟩,⟨(R u127 Z2837 127),Z7033,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3620⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3882,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u86 Z1057 86),(R Z5295 u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2125,Z6483,Z2125,Z2125⟩,⟨(R u127 Z3063 127),Z7340,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z386,Z4484,Z386,Z386⟩,⟨(R u90 (R u82 Z1332 82) 90),Z5738,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R Z2343 u111 111),Z6725,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3226,(R Z7553 u88 88),Z3226,Z3226⟩⟩,⟨⟨Z593,(R (R Z4862 u36 36) u100 100),Z593,Z593⟩,⟨(R u90 (R u86 Z1531 86) 90),Z6023,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2624 113),Z6890,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3418,Z7722,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z737 15),Z5090,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1912,Z6279,Z1912,Z1912⟩,⟨Z2881,Z7081,Z2881,Z2881⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4032,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1148,Z5491,Z1148,Z1148⟩,⟨Z2155,Z6526,Z2155,Z2155⟩,⟨(R u108 Z3114 108),(R Z7408 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z434 65),Z4624,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,(R (R Z5777 u36 36) u100 100),Z1389,Z1389⟩,⟨(R u112 Z2377 112),Z6767,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 Z3250 127),Z7587,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4926 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6059,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u114 114),(R Z6958 u88 88),(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,⟨Z3503,Z7807,Z3503,Z3503⟩⟩,⟨⟨(R u15 Z763 15),Z5141,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 (R u34 Z1937 34) 38),Z6342,(R u38 (R u34 Z1937 34) 38),(R u38 (R u34 Z1937 34) 38)⟩,⟨(R Z2910 u88 88),Z7103,(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3767,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z787 79),(R (R Z5150 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1948 38),(R Z6354 u88 88),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u49 Z2921 49),Z7112,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z244,Z4076,Z244,Z244⟩,⟨Z1174,Z5601,Z1174,Z1174⟩,⟨Z2168,Z6590,Z2168,Z2168⟩,⟨Z3124,Z7427,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z447 65),Z4648,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1399,(R (R Z5786 u36 36) u100 100),Z1399,Z1399⟩,⟨(R u112 Z2386 112),Z6792,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u127 Z3257 127),Z7608,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4936 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6075,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2719 49),Z6974,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3525,Z7817,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3828,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z961,(R Z5215 u84 84),Z961,Z961⟩,⟨(R Z2024 u111 111),(R Z6398 u88 88),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z2988 u26 26),Z7154,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z318 15),Z4188,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1235,Z5656,Z1235,Z1235⟩,⟨(R u108 Z2224 108),Z6639,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3175,(R Z7506 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u90 Z497 90),(R Z4751 u84 84),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1432 90),Z5883,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2511 49),Z6816,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3297 127),Z7639,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z696,Z5004,Z696,Z696⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6118,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u86 Z2788 86),Z7013,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z989,(R Z5265 u84 84),Z989,Z989⟩,⟨Z2083,Z6450,Z2083,Z2083⟩,⟨(R u63 Z3024 63),(R Z7308 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z366,Z4368,Z366,Z366⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z5711 u36 36) u100 100),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2326,Z6703,Z2326,Z2326⟩,⟨Z3211,(R Z7539 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z562,(R (R Z4803 u36 36) u100 100),Z562,Z562⟩,⟨Z1496,Z5978,Z1496,Z1496⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6870,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3359,Z7685,Z3359,Z3359⟩⟩,⟨⟨Z721,Z5035,Z721,Z721⟩,⟨(R Z1813 u100 100),Z6162,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2849 127),Z7062,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3639⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),(R (R Z3934 u36 36) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨(R u86 Z1111 86),Z5443,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2134,Z6499,Z2134,Z2134⟩,⟨(R Z3094 u44 44),Z7380,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4516 u36 36) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1343,(R (R Z5763 u36 36) u100 100),Z1343,Z1343⟩,⟨(R u38 Z2353 38),Z6732,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3233 63),(R Z7562 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u108 Z604 108),Z4876,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1536,Z6031,Z1536,Z1536⟩,⟨(R u113 Z2636 113),Z6900,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,Z7732,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z745 79),Z5101,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1922 u102 102),Z6291,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2886,(R Z7087 u88 88),Z2886,Z2886⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3793,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u112 (R u79 Z791 79) 112),(R (R Z5155 u36 36) u100 100),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨Z1996,(R Z6370 u88 88),Z1996,Z1996⟩,⟨(R u113 Z2946 113),Z7121,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z268 u22 22),Z4100,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1180 u88 88),(R (R Z5609 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2175 108),Z6599,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3128 63),Z7488,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z455,Z4672,Z455,Z455⟩,⟨Z1403,Z5818,Z1403,Z1403⟩,⟨(R Z2399 u102 102),(R Z6798 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3265 63),Z7615,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4979,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1617,Z6087,Z1617,Z1617⟩,⟨(R u113 Z2733 113),Z6980,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3553,Z7831,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3832,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5236 u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R Z2029 u111 111),Z6406,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2992,Z7159,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4216 u36 36) u84 84) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1257 u26 26),(R (R Z5665 u36 36) u100 100),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u108 Z2272 108),Z6659,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3188,(R Z7511 u88 88),Z3188,Z3188⟩⟩,⟨⟨Z512,Z4767,Z512,Z512⟩,⟨(R Z1445 u84 84),Z5943,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2530 113),Z6825,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,Z7660,Z3317,Z3317⟩⟩,⟨⟨Z705,Z5010,Z705,Z705⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),Z6126,(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,⟨(R u63 Z2814 63),Z7018,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3613⟩⟩,⟨⟨⟨Z149,Z3874,Z149,Z149⟩,⟨Z1037,(R (R (R Z5270 u36 36) u84 84) u100 100),Z1037,Z1037⟩,⟨Z2099,Z6466,Z2099,Z2099⟩,⟨(R u127 Z3045 127),(R Z7314 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z374,Z4440,Z374,Z374⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R Z5716 u36 36) u100 100),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2330,Z6713,Z2330,Z2330⟩,⟨Z3217,(R Z7544 u88 88),Z3217,Z3217⟩⟩,⟨⟨Z576,Z4838,Z576,Z576⟩,⟨Z1503,Z5999,Z1503,Z1503⟩,⟨(R u49 Z2598 49),Z6879,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3394,Z7708,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z727 15),(R Z5061 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1871,(R Z6238 u88 88),Z1871,Z1871⟩,⟨Z2859,Z7069,Z2859,Z2859⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3984 u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z5453,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2142,Z6510,Z2142,Z2142⟩,⟨(R u108 Z3100 108),Z7394,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4564 u36 36) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1366,(R (R Z5768 u36 36) u100 100),Z1366,Z1366⟩,⟨(R u38 Z2357 38),Z6741,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3238 63),(R Z7566 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u108 Z610 108),Z4902,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u86 Z1540 86),Z6043,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R Z2668 u36 36),(R Z6947 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3460,Z7796,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z751 79),Z5127,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 (R u34 Z1929 34) 38),Z6306,(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨Z2897,(R Z7092 u88 88),Z2897,Z2897⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5178,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2007,(R Z6378 u88 88),Z2007,Z2007⟩,⟨(R u113 Z2955 113),Z7127,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u86 Z287 86),Z4140,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1189,(R (R Z5614 u36 36) u100 100),Z1189,Z1189⟩,⟨Z2203,Z6615,Z2203,Z2203⟩,⟨(R u127 Z3152 127),(R Z7497 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4700,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1413,Z5827,Z1413,Z1413⟩,⟨(R u112 (R u108 Z2491 108) 112),(R Z6803 u88 88),(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,⟨(R u63 Z3271 63),Z7622,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z683,Z4984,Z683,Z683⟩,⟨Z1630,Z6095,Z1630,Z1630⟩,⟨(R u113 Z2744 113),Z6988,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3561,Z7849,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3848,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z975,(R Z5245 u84 84),Z975,Z975⟩,⟨Z2040,Z6423,Z2040,Z2040⟩,⟨(R u90 Z3001 90),Z7167,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z343 79),Z4324,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1264 90),(R (R Z5670 u36 36) u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u112 (R u108 Z2280 108) 112),Z6670,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3197,(R Z7518 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z539 79),(R Z4773 u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1469,Z5958,Z1469,Z1469⟩,⟨(R u113 Z2535 113),Z6832,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,Z7670,Z3324,Z3324⟩⟩,⟨⟨Z710,(R (R Z5015 u36 36) u100 100),Z710,Z710⟩,⟨(R (R Z1788 u33 33) u36 36),Z6138,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u63 Z2826 63),Z7023,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3617⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3879,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u86 Z1051 86),(R (R (R Z5275 u36 36) u84 84) u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2108 u33 33),Z6478,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u127 Z3057 127),Z7332,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z379,Z4464,Z379,Z379⟩,⟨(R u90 (R u82 Z1329 82) 90),Z5735,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2340,Z6719,Z2340,Z2340⟩,⟨Z3223,(R Z7549 u88 88),Z3223,Z3223⟩⟩,⟨⟨(R Z589 u44 44),Z4858,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1522 u22 22) u26 26),Z6018,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2621 113),Z6883,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3412,Z7715,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z732 15),(R Z5066 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1879 38),Z6259,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2875,Z7078,Z2875,Z2875⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4012 u36 36) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1130,(R (R Z5466 u36 36) u100 100),Z1130,Z1130⟩,⟨Z2146,Z6522,Z2146,Z2146⟩,⟨(R u108 Z3109 108),(R Z7400 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4580 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1381,(R (R Z5773 u36 36) u100 100),Z1381,Z1381⟩,⟨Z2367,Z6746,Z2367,Z2367⟩,⟨(R u63 Z3247 63),Z7582,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4920,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z6054,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R (R Z2694 u100 100) u114 114),(R Z6955 u88 88),(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,⟨Z3467,Z7801,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z759 15),Z5136,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1934 38),Z6326,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2907 u88 88),Z7099,(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3816,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z922,(R Z5209 u84 84),Z922,Z922⟩,⟨Z2015,(R Z6390 u88 88),Z2015,Z2015⟩,⟨Z2965,Z7148,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z305 15),Z4164,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1199,Z5636,Z1199,Z1199⟩,⟨(R u108 Z2217 108),Z6623,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3163 127),(R Z7501 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4728,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1421 90),Z5855,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u112 Z2495 112),Z6810,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7630,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z691,Z4991,Z691,Z691⟩,⟨(R Z1654 u88 88),Z6107,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u38 Z2767 38),Z7008,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3859,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z979,(R Z5255 u84 84),Z979,Z979⟩,⟨(R u112 Z2065 112),Z6441,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3012 u114 114),Z7171,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨Z353,Z4344,Z353,Z353⟩,⟨(R u90 Z1271 90),Z5706,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2295,Z6695,Z2295,Z2295⟩,⟨Z3203,(R Z7532 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z551 79),(R Z4782 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1491,Z5970,Z1491,Z1491⟩,⟨(R u49 Z2543 49),Z6859,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,Z7677,Z3352,Z3352⟩⟩,⟨⟨Z717,(R (R Z5020 u36 36) u100 100),Z717,Z717⟩,⟨Z1809,Z6154,Z1809,Z1809⟩,⟨(R u127 Z2840 127),Z7034,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3632⟩⟩,⟨⟨⟨Z172,Z3883,Z172,Z172⟩,⟨(R u86 Z1058 86),(R Z5296 u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2128,Z6486,Z2128,Z2128⟩,⟨Z3068,Z7341,Z3068,Z3068⟩⟩,⟨⟨Z390,Z4492,Z390,Z390⟩,⟨(R u90 Z1333 90),Z5751,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2344 u111 111),Z6727,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3227,(R Z7554 u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4863 u36 36) u100 100),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u90 Z1532 90),Z6025,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2632 113),Z6894,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3420,Z7727,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z741 15),Z5091,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1917,Z6283,Z1917,Z1917⟩,⟨Z2882,(R Z7082 u88 88),Z2882,Z2882⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4040,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1153,Z5507,Z1153,Z1153⟩,⟨(R u34 Z2156 34),Z6527,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3115,(R Z7410 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z437 65),Z4628,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1390,(R (R Z5778 u36 36) u100 100),Z1390,Z1390⟩,⟨(R u112 Z2378 112),Z6768,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 Z3252 127),Z7597,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4927 u36 36) u84 84) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6067,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u114 114),Z6960,(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩,⟨Z3505,Z7812,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z764 15),Z5145,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 (R u34 Z1941 34) 38),Z6343,(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨(R Z2911 u88 88),Z7104,(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29388 ok29388)
