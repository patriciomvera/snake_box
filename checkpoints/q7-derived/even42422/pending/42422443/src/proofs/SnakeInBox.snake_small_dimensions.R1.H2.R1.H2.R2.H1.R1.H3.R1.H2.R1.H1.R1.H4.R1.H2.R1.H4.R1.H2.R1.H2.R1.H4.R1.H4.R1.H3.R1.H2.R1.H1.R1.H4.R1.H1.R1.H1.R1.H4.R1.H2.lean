import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s27992 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774708755769425936) (lf 57349) (lf 57349)) (node (lf 1319057) (lf 92367030583336) (lf 1319057) (lf 1319057)) (node (lf 14027382981) (lf 1826852) (lf 14027382981) (lf 14027382981)) (node (lf 16175194287) (lf 891794094777729044) (lf 16175194287) (lf 16175194287))) (node (node (lf 92918464454789) (lf 927843788759089210) (lf 92918464454789) (lf 92918464454789)) (node (lf 6862972516324592599178) (lf 1080959575597514798) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092016033906830) (lf 14966931530) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306077753) (lf 891810587452260388) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 114908697059469) (lf 79171280175120) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325255864371) (lf 8053751872) (lf 64325255864371) (lf 64325255864371)) (node (lf 794653) (lf 1062957277017636932) (lf 794653) (lf 794653)) (node (lf 3162371) (lf 12348522552) (lf 3162371) (lf 3162371))) (node (node (lf 1319049) (lf 981870486714220572) (lf 1319049) (lf 1319049)) (node (lf 67623924949035) (lf 909832137216704520) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040911047) (lf 8560036922513145774088) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 9002947957855609290808) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 837759151358033948) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952419553314) (lf 9297969755648862617644) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1712265) (lf 122609640030244) (lf 1712265) (lf 1712265)) (node (lf 141303419347177) (lf 111060607123476) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11476787339) (lf 119859854393428) (lf 11476787339) (lf 11476787339)) (node (lf 11068532865973856059404) (lf 98962489475124) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 131955422773392) (lf 105015306321970) (lf 131955422773392) (lf 131955422773392)) (node (lf 16846119099) (lf 1098986069003108388) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570453523) (lf 1134986279256850448) (lf 5570453523) (lf 5570453523)) (node (lf 64324987297813) (lf 1080977167783559246) (lf 64324987297813) (lf 64324987297813)) (node (lf 876647) (lf 1099000917913403462) (lf 876647) (lf 876647)) (node (lf 3195157) (lf 16375513148) (lf 3195157) (lf 3195157))) (node (node (lf 14698373275) (lf 6862963506918730334248) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860085) (lf 1004393985764278284) (lf 68723570860085) (lf 68723570860085)) (node (lf 16175145189) (lf 1044909887320457224) (lf 16175145189) (lf 16175145189)) (node (lf 3424599) (lf 9003074065242245660740) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221666949) (lf 783720904101576748) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 1135001672419377196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436432453) (lf 1004418176765280294) (lf 5436432453) (lf 5436432453)) (node (lf 16443662547) (lf 882786895388966932) (lf 16443662547) (lf 16443662547))) (node (node (lf 95118293049477) (lf 702640711002193936) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384971431) (lf 98964100350004) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852433491) (lf 122607895019576) (lf 7852433491) (lf 7852433491)) (node (lf 1056879) (lf 101166210285606) (lf 1056879) (lf 1056879))) (node (node (lf 10182981059645553156114) (lf 774704903452196892) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 93696104730989123407855638) (lf 138546787385430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990819) (lf 1062977062656868447) (lf 1990819) (lf 1990819)) (node (lf 3162407) (lf 127557308317776) (lf 3162407) (lf 3162407))) (node (node (lf 87971467526284) (lf 810740297540993064) (lf 87971467526284) (lf 87971467526284)) (node (lf 532543) (lf 909832137485139980) (lf 532543) (lf 532543)) (node (lf 16846250187) (lf 891789696731217932) (lf 16846250187) (lf 16846250187)) (lf 3309929))) (node (node (node (lf 13356032135) (lf 95663954444323) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 810743594733699118) (lf 128104447402121) (lf 128104447402121)) (node (lf 892997) (lf 12819251250) (lf 892997) (lf 892997)) (node (lf 139104664576181) (lf 11408850980) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13892722831) (lf 774698306382430224) (lf 13892722831) (lf 13892722831)) (node (lf 102816485367955) (lf 1135009369000771642) (lf 102816485367955) (lf 102816485367955)) (node (lf 1126021967331868826) (lf 122609103093820) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2023647) (lf 107763548586026) (lf 2023647) (lf 2023647))) (node (node (lf 1499287) (lf 9297969746852769595420) (lf 1499287) (lf 1499287)) (node (lf 66524816023607) (lf 122604673597448) (lf 66524816023607) (lf 66524816023607)) (node (lf 15638241477) (lf 7231790284410349322248) (lf 15638241477) (lf 15638241477)) (node (lf 3227955) (lf 9002947954557074407474) (lf 3227955) (lf 3227955))) (node (node (lf 1564827) (lf 981877083783823400) (lf 1564827) (lf 1564827)) (node (lf 1630403) (lf 860285395295158292) (lf 1630403) (lf 1630403)) (node (lf 139104396091565) (lf 7231952416195958210572) (lf 139104396091565) (lf 139104396091565)) (lf 3424633)))) (node (node (node (node (lf 155659) (lf 837759150552727568) (lf 155659) (lf 155659)) (node (lf 417827) (lf 783720897457799212) (lf 417827) (lf 417827)) (node (lf 1712327) (lf 122607894986788) (lf 1712327) (lf 1712327)) (node (lf 16040911023) (lf 1098959680723779604) (lf 16040911023) (lf 16040911023))) (node (node (lf 11342520453) (lf 1080966176089964602) (lf 11342520453) (lf 11342520453)) (node (lf 8633913991695749628042) (lf 9298239972726016966702) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465169) (lf 14094426194) (lf 5436465169) (lf 5436465169)) (node (lf 13872496543863466164280) (lf 101159096746020) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 720655664502898824) (lf 927820694518611984) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 29140480991253) (lf 131948912312384) (lf 29140480991253) (lf 29140480991253)) (node (lf 8389304349) (lf 1099000917779185732) (lf 8389304349) (lf 8389304349)) (node (lf 3285391) (lf 114361557975096) (lf 3285391) (lf 3285391))) (node (node (lf 1946378259) (lf 85768350122012) (lf 1946378259) (lf 1946378259)) (node (lf 138001260109979) (lf 1004418174752014344) (lf 138001260109979) (lf 138001260109979)) (node (lf 15503777959) (lf 101164197019656) (lf 15503777959) (lf 15503777959)) (node (lf 3293509) (lf 1062957271447273532) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630585349) (lf 1080953531236483100) (lf 4630585349) (lf 4630585349)) (node (lf 96218610196615) (lf 819749698234925100) (lf 96218610196615) (lf 96218610196615)) (node (lf 6107553867) (lf 129757338239012) (lf 6107553867) (lf 6107553867)) (node (lf 1153054011731837160) (lf 129752305074196) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13624500363) (lf 119857706909782) (lf 13624500363) (lf 13624500363)) (node (lf 15839109290) (lf 8043708256622689763380) (lf 15839109290) (lf 15839109290)) (node (lf 102158438020456222141603906) (lf 1004410480989077554) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727329366077) (lf 1062960569982205988) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161191059) (lf 6641584557038233780252) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 9298239990318203011150) (lf 134702591025301) (lf 134702591025301)) (node (lf 1892581) (lf 1062960575552520266) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 115461874925636) (lf 3490077) (lf 3490077))) (node (node (lf 33537050976269) (lf 774711500656181288) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221977645) (lf 14966423564) (lf 35738221977645) (lf 35738221977645)) (node (lf 1080992019110461608) (lf 7674755336560062316552) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3375457) (lf 9003056057440805912656) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1543577607) (lf 94568939257900) (lf 1543577607) (lf 1543577607)) (node (lf 57727112241189) (lf 94564443127852) (lf 57727112241189) (lf 57727112241189)) (node (lf 614469) (lf 11409285162) (lf 614469) (lf 614469)) (node (lf 16846315731) (lf 8560172037099036901396) (lf 16846315731) (lf 16846315731))) (node (node (lf 774704907479523466) (lf 9297861653864642740240) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1071961176664260750) (lf 100061195796534) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158293) (lf 891817741928415288) (lf 64327135158293) (lf 64327135158293)) (node (lf 909407) (lf 114360350015526) (lf 909407) (lf 909407))) (node (node (lf 10537312403) (lf 783712101364776988) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669479) (lf 1135039055815114848) (lf 135802102669479) (lf 135802102669479)) (node (lf 7315726437) (lf 5460866824533992112136) (lf 7315726437) (lf 7315726437)) (node (lf 3457321) (lf 134154512400466) (lf 3457321) (lf 3457321))) (node (node (lf 221207) (lf 6863008542915004121128) (lf 221207) (lf 221207)) (node (lf 1564859) (lf 1044912086343999500) (lf 1564859) (lf 1564859)) (node (lf 7584194667) (lf 6789149493632830849036) (lf 7584194667) (lf 7584194667)) (lf 3375473))) (node (node (node (lf 9740061023700435124228) (lf 95668451344430) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1044936279962468488) (lf 819750795330633774) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1695823) (lf 1564732) (lf 1695823) (lf 1695823)) (node (lf 138554908754100) (lf 491556) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 13892706439) (lf 783705505637187600) (lf 13892706439) (lf 13892706439)) (node (lf 133603213631667) (lf 1135009369000935482) (lf 133603213631667) (lf 133603213631667)) (node (lf 794715) (lf 129757338239036) (lf 794715) (lf 794715)) (node (lf 2105473) (lf 127554758180906) (lf 2105473) (lf 2105473))) (node (node (lf 12416376981) (lf 837755298235498524) (lf 12416376981) (lf 12416376981)) (node (lf 66524279119913) (lf 9127583752) (lf 66524279119913) (lf 66524279119913)) (node (lf 1099008067021611204) (lf 9127100424) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3473719) (lf 936849882932019256) (lf 3473719) (lf 3473719))) (node (node (lf 1826967) (lf 927833887852838952) (lf 1826967) (lf 1826967)) (node (lf 11953940565910645915652) (lf 891817739512496148) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1135039063399415980) (lf 8707691942095406694412) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 89619862126608) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 6715425585324827770924) (lf 29140078370853) (lf 29140078370853)) (node (lf 15637995657) (lf 122608700391460) (lf 15637995657) (lf 15637995657)) (node (lf 62129722695761) (lf 9002758786880050085908) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1384585) (lf 119857706909760) (lf 1384585) (lf 1384585)) (node (lf 59926403964965) (lf 819754093865517108) (lf 59926403964965) (lf 59926403964965)) (node (lf 7584096337) (lf 15570108511) (lf 7584096337) (lf 7584096337)) (node (lf 16980599027) (lf 114354578489380) (lf 16980599027) (lf 16980599027))) (node (node (lf 936836693155233928) (lf 79171280338960) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 33538930286613) (lf 138546787582016) (lf 33538930286613) (lf 33538930286613)) (node (lf 778331) (lf 936857580520210502) (lf 778331) (lf 778331)) (node (lf 3178761) (lf 134152767569976) (lf 3178761) (lf 3178761))) (node (node (lf 10537361555) (lf 85769960816668) (lf 10537361555) (lf 10537361555)) (node (lf 1126004372998013082) (lf 1062972116733624328) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66528037642281) (lf 114358336749576) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293511) (lf 1098992666072973372) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483200005) (lf 774711505823563816) (lf 2483200005) (lf 2483200005)) (node (lf 100617059360903) (lf 837764095133827116) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291233317385788735498) (lf 14966636582) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1153054011597586640) (lf 7231925398996240449556) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 3020038157) (lf 119859854442586) (lf 3020038157) (lf 3020038157)) (node (lf 15839109260) (lf 98962489638964) (lf 15839109260) (lf 15839109260)) (node (lf 102158438020456222074355730) (lf 1004413779524010034) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139105067245805) (lf 1098992666072973348) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14161240211) (lf 756690504942682140) (lf 14161240211) (lf 14161240211)) (node (lf 134152566751380) (lf 119854821228628) (lf 134152566751380) (lf 134152566751380)) (node (lf 1925351) (lf 1044949475577888848) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 114362497499206) (lf 3490079) (lf 3490079))) (node (node (lf 85835946946058649289785356) (lf 774711502937882664) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723839311917) (lf 105012756185100) (lf 68723839311917) (lf 68723839311917)) (node (lf 8255266859) (lf 9002956938666584981512) (lf 8255266859) (lf 8255266859)) (lf 3514795))) (node (node (node (lf 9597689991) (lf 94568939520044) (lf 9597689991) (lf 9597689991)) (node (lf 31338833158153) (lf 94564443144236) (lf 31338833158153) (lf 31338833158153)) (node (lf 614413) (lf 882810541734133802) (lf 614413) (lf 614413)) (node (lf 2007157) (lf 7748569341049868779540) (lf 2007157) (lf 2007157))) (node (node (lf 1140973579) (lf 7600815242275805528080) (lf 1140973579) (lf 1140973579)) (node (lf 32439284441139) (lf 100063611879478) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135043605) (lf 1004418177973239864) (lf 64327135043605) (lf 64327135043605)) (node (lf 2105583) (lf 891803990382575654) (lf 2105583) (lf 2105583))) (node (node (lf 12147990677) (lf 783712105122873372) (lf 12147990677) (lf 12147990677)) (node (lf 9076653869361651925142) (lf 108864469721158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852630117) (lf 6789032397843495747592) (lf 7852630117) (lf 7852630117)) (node (lf 3391789) (lf 828760191998033970) (lf 3391789) (lf 3391789))) (node (node (lf 86441664369572614215221262) (lf 819747499211669544) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241696) (lf 1098983321835044876) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584194605) (lf 9395732492) (lf 7584194605) (lf 7584194605)) (lf 3506545))) (node (node (node (lf 1188972292932182022) (lf 98966985769012) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 32438747504683) (lf 9297996778346138517550) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405666967755) (lf 13154902084) (lf 131405666967755) (lf 131405666967755)) (node (lf 8121147479) (lf 13959299108) (lf 8121147479) (lf 8121147479))) (node (node (lf 44531361898505) (lf 810727102059282448) (lf 44531361898505) (lf 44531361898505)) (node (lf 8929061901273753084066) (lf 1135009369001230394) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6107602973) (lf 1004411581708681284) (lf 6107602973) (lf 6107602973)) (node (lf 8658034801) (lf 101167015591986) (lf 8658034801) (lf 8658034801))) (node (node (lf 1515671) (lf 9297996768450533867548) (lf 1515671) (lf 1515671)) (node (lf 12416639145) (lf 828737104602660872) (lf 12416639145) (lf 12416639145)) (node (lf 7047274567) (lf 882780298319003656) (lf 7047274567) (lf 7047274567)) (node (lf 3178813) (lf 7453367412465659838520) (lf 3178813) (lf 3178813))) (node (node (lf 2214830097) (lf 981877083783987240) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504854511682) (lf 936830092729516052) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584211051) (lf 7453367388276404027404) (lf 7584211051) (lf 7584211051)) (lf 3539325)))) (node (node (node (node (lf 1597575) (lf 774708756574732316) (lf 1597575) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 810742496564248620) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1908933) (lf 122609103093796) (lf 1908933) (lf 1908933)) (node (lf 13577380161132323209296) (lf 101165002326036) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9597722763) (lf 10939727936) (lf 9597722763) (lf 9597722763)) (node (lf 33538124849165) (lf 837768493180338228) (lf 33538124849165) (lf 33538124849165)) (node (lf 16174948559) (lf 15839518828) (lf 16174948559) (lf 16174948559)) (node (lf 16846315739) (lf 936856480001851428) (lf 16846315739) (lf 16846315739))) (node (node (lf 1812111379) (lf 79171280355344) (lf 1812111379) (lf 1812111379)) (node (lf 64325255864341) (lf 1080977167783460942) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827023) (lf 1044943978019749958) (lf 1827023) (lf 1827023)) (node (lf 3375377) (lf 13959299132) (lf 3375377) (lf 3375377))) (node (node (lf 12550627475) (lf 1134992876326813724) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026781) (lf 666609717040283660) (lf 35738222026781) (lf 35738222026781)) (node (lf 13282196226605860028456) (lf 9002812823478508863496) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3457359) (lf 9002947964452679057476) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10000343173) (lf 92369916002344) (lf 10000343173) (lf 10000343173)) (node (lf 6715398561535624495238) (lf 981879282807078956) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 981897982089117834) (lf 1004410480183771174) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986896947) (lf 9002812830075578630164) (lf 7986896947) (lf 7986896947))) (node (node (lf 95118293049483) (lf 138549404860512) (lf 95118293049483) (lf 95118293049483)) (node (lf 11142112669538808283150) (lf 98962489655348) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 133055068520594) (lf 1062972119552196658) (lf 133055068520594) (lf 133055068520594)) (node (lf 140754468946156) (lf 1099008059235991588) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 29139004465171) (lf 9297915703657241051164) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424767508519) (lf 138546787385428) (lf 65424767508519) (lf 65424767508519)) (node (lf 1990891) (lf 1062972121699680338) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 115462277578826) (lf 3227941) (lf 3227941))) (node (node (lf 720662262378037388) (lf 783718700582027304) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 68723570810909) (lf 1004410478438940684) (lf 68723570810909) (lf 68723570810909)) (node (lf 15906726091) (lf 7674512144379207122956) (lf 15906726091) (lf 15906726091)) (lf 3309923))) (node (node (node (lf 11208351879) (lf 819750800632234030) (lf 11208351879) (lf 11208351879)) (node (lf 10920940896786378440712) (lf 1135001672419639340) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5436383245) (lf 1004413778987139114) (lf 5436383245) (lf 5436383245)) (node (lf 66528305913909) (lf 9003056024455457079316) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5301985295) (lf 9297915697060171284496) (lf 5301985295) (lf 5301985295)) (node (lf 92487031319405306755432466) (lf 981886979388473402) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 120410684874907) (lf 107758515421244) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056431) (lf 9002893904764476096550) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 810733700471226396) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 860268901815189512) (lf 35737953558581) (lf 35737953558581)) (node (lf 7852564517) (lf 9002641686692668473352) (lf 7852564517) (lf 7852564517)) (node (lf 3457327) (lf 1098976173398392882) (lf 3457327) (lf 3457327))) (node (node (lf 1564833) (lf 837761897721184296) (lf 1564833) (lf 1564833)) (node (lf 581699) (lf 860280997248581652) (lf 581699) (lf 581699)) (node (lf 132507057873069) (lf 114358605185036) (lf 132507057873069) (lf 132507057873069)) (lf 3309941))) (node (node (node (lf 11342520455) (lf 100066497396790) (lf 11342520455) (lf 11342520455)) (node (lf 129204361732267) (lf 95663954755630) (lf 129204361732267) (lf 129204361732267)) (node (lf 8781650092566125297862) (lf 13288333382) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577781943) (lf 16375513124) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035389081661512728588) (lf 9297969740255699828752) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1482805) (lf 1135020364117164096) (lf 1482805) (lf 1482805)) (node (lf 794709) (lf 945863680263340100) (lf 794709) (lf 794709)) (node (lf 8657969217) (lf 115460666966066) (lf 8657969217) (lf 8657969217))) (node (node (lf 12416360585) (lf 85769960554524) (lf 12416360585) (lf 12416360585)) (node (lf 33539064487979) (lf 882780300131205128) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040927463) (lf 6272640657369000624136) (lf 16040927463) (lf 16040927463)) (node (lf 3440961) (lf 8707773031077955321912) (lf 3440961) (lf 3440961))) (node (node (lf 6509830161) (lf 1134999473396285480) (lf 6509830161) (lf 6509830161)) (node (lf 15503843527) (lf 1099000914557960212) (lf 15503843527) (lf 15503843527)) (node (lf 7449731119) (lf 9932406804) (lf 7449731119) (lf 7449731119)) (lf 3539327))))) (node (node (node (node (node (lf 90117) (lf 783715955024183312) (lf 90117) (lf 90117)) (node (lf 303139) (lf 1134999473396383784) (lf 303139) (lf 303139)) (node (lf 1630405) (lf 105015306240036) (lf 1630405) (lf 1630405)) (node (lf 16040943823) (lf 936830091722522644) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731907717) (lf 102265520816186) (lf 9731907717) (lf 9731907717)) (node (lf 8633913991695816810658) (lf 95665565466670) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1712209) (lf 13960208464) (lf 1712209) (lf 1712209)) (node (lf 13872528070710259515496) (lf 936846584397053988) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 88520417976457) (lf 1080943082922835984) (lf 88520417976457) (lf 88520417976457)) (node (lf 33538661834789) (lf 138546787287104) (lf 33538661834789) (lf 33538661834789)) (node (lf 8389402653) (lf 1062957271447494724) (lf 8389402653) (lf 8389402653)) (node (lf 3187075) (lf 107764488110136) (lf 3187075) (lf 3187075))) (node (node (lf 1515681) (lf 85768350105628) (lf 1515681) (lf 1515681)) (node (lf 94905178124558541550665754) (lf 1004413776705437704) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040911015) (lf 93467615510536) (lf 16040911015) (lf 16040911015)) (node (lf 3178821) (lf 909834881834975292) (lf 3178821) (lf 3178821)))) (node (node (node (lf 872488965) (lf 89620667170844) (lf 872488965) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 819749694476828716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1908873) (lf 127556167467044) (lf 1908873) (lf 1908873)) (node (lf 132507057856721) (lf 114359142055956) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13624270987) (lf 10939531348) (lf 13624270987) (lf 13624270987)) (node (lf 11068532865973856010252) (lf 1080962874132135988) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1728595) (lf 122607492366386) (lf 1728595) (lf 1728595)) (node (lf 2072701) (lf 936857579513495588) (lf 2072701) (lf 2072701))) (node (node (lf 10134659219) (lf 1080943083460100112) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 113257751511118) (lf 101716973740181) (lf 101716973740181)) (node (lf 942183) (lf 936859785985917002) (lf 942183) (lf 942183)) (node (lf 3277077) (lf 108864805060676) (lf 3277077) (lf 3277077))) (node (node (lf 8043618171440365453450) (lf 774711499179786280) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064438813) (lf 860280996711710732) (lf 33539064438813) (lf 33539064438813)) (node (lf 132506789388457) (lf 7674728314962298044424) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490135) (lf 8707800060372300988486) (lf 3490135) (lf 3490135)))) (node (node (node (lf 882786900221427845) (lf 810742501865848876) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1384489) (lf 927836086876094508) (lf 1384489) (lf 1384489)) (node (lf 663627) (lf 1062972118746890278) (lf 663627) (lf 663627)) (node (lf 16443662515) (lf 936830091722719252) (lf 16443662515) (lf 16443662515))) (node (node (lf 6346382602072256233604) (lf 702640712344371216) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384971407) (lf 1135006070466150452) (lf 131403384971407) (lf 131403384971407)) (node (lf 5704933397) (lf 882810542673657912) (lf 5704933397) (lf 5704933397)) (node (lf 1056863) (lf 11140562982) (lf 1056863) (lf 1056863))) (node (node (lf 10182981059645083369476) (lf 774704904257503260) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93696104730989123407757334) (lf 1080983764853325914) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1597603) (lf 1099005865245966440) (lf 1597603) (lf 1597603)) (node (lf 3211559) (lf 129756331606096) (lf 3211559) (lf 3211559))) (node (node (lf 270359) (lf 810740298346299432) (lf 270359) (lf 270359)) (node (lf 516155) (lf 1004417075508805644) (lf 516155) (lf 516155)) (node (lf 16846250155) (lf 909804095509135372) (lf 16846250155) (lf 16846250155)) (lf 3342697))) (node (node (node (lf 7305658333200028598407) (lf 95668451147822) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101166412513416) (lf 810743596075876398) (lf 101166412513416) (lf 101166412513416)) (node (lf 565261) (lf 14966734898) (lf 565261) (lf 565261)) (node (lf 139104664461493) (lf 936842186350477348) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11745222795) (lf 774698307187736592) (lf 11745222795) (lf 11745222795)) (node (lf 133603213615283) (lf 9298086856935755857978) (lf 133603213615283) (lf 133603213615283)) (node (lf 1126021967331803290) (lf 122609505796156) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1958111) (lf 111062083518506) (lf 1958111) (lf 1958111))) (node (node (lf 12282159251) (lf 819740898383806492) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136297) (lf 1004393985495842824) (lf 66524279136297) (lf 66524279136297)) (node (lf 16443613413) (lf 7748299118475156291592) (lf 16443613413) (lf 16443613413)) (node (lf 3277107) (lf 9003056040948131495986) (lf 3277107) (lf 3277107))) (node (node (lf 1826971) (lf 92365419708456) (lf 1826971) (lf 1826971)) (node (lf 1663171) (lf 105013293056020) (lf 1663171) (lf 1663171)) (node (lf 139104127590573) (lf 7453313345080875483148) (lf 139104127590573) (lf 139104127590573)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 89619861864464) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 783720898799976492) (lf 1368227) (lf 1368227)) (node (lf 15638077639) (lf 12818284580) (lf 15638077639) (lf 15638077639)) (node (lf 16040714415) (lf 91269397528596) (lf 16040714415) (lf 16040714415))) (node (node (lf 11342585993) (lf 102265521111098) (lf 11342585993) (lf 11342585993)) (node (lf 1417261) (lf 1135002771931463726) (lf 1417261) (lf 1417261)) (node (lf 62128917192783) (lf 14093639762) (lf 62128917192783) (lf 62128917192783)) (node (lf 13872528070710259417144) (lf 936849882931986468) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 7674566190327676371080) (lf 8855364976076177129488) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64324987412517) (lf 8053850176) (lf 64324987412517) (lf 64324987412517)) (node (lf 1024029) (lf 909835989198389318) (lf 1024029) (lf 1024029)) (node (lf 3293443) (lf 115461069619256) (lf 3293443) (lf 3293443))) (node (node (lf 3959660571) (lf 981870487116922908) (lf 3959660571) (lf 3959660571)) (node (lf 855786745484361882) (lf 1044940126038065160) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076870068535266164902) (lf 9127297032) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342661) (lf 1098986069003108412) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409392645) (lf 89620667629596) (lf 1409392645) (lf 1409392645)) (node (lf 127005338443943) (lf 837764092986343468) (lf 127005338443943) (lf 127005338443943)) (node (lf 7181295691) (lf 134153237332004) (lf 7181295691) (lf 7181295691)) (node (lf 1085498367919587536) (lf 134150351650836) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1155085) (lf 10939531350) (lf 1155085) (lf 1155085)) (node (lf 129753983303820) (lf 927840485727911988) (lf 129753983303820) (lf 129753983303820)) (node (lf 102157552558725185994768402) (lf 891817741525762098) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389566525) (lf 945870276460675108) (lf 8389566525) (lf 8389566525))) (node (node (lf 12013723795) (lf 6715371533333206204444) (lf 12013723795) (lf 12013723795)) (node (lf 101167217918100) (lf 6443155540) (lf 101167217918100) (lf 101167217918100)) (node (lf 1925349) (lf 1062960569982378058) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 127556503011396) (lf 3359007) (lf 3359007))) (node (node (lf 1946329101) (lf 8043555127638289121320) (lf 1946329101) (lf 1946329101)) (node (lf 35738221977629) (lf 860285394758287372) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925227) (lf 8707773004689676255240) (lf 1925227) (lf 1925227)) (node (lf 3440993) (lf 9003056058540317540434) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2617319431) (lf 927836092177694764) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174537) (lf 1080958476085788716) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315480645) (lf 14966669354) (lf 7315480645) (lf 7315480645)) (node (lf 16846315699) (lf 9002893894868871446548) (lf 16846315699) (lf 16846315699))) (node (node (lf 774704907278172292) (lf 6346436645261274316816) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1071961176664227982) (lf 100062001102902) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852433477) (lf 1004411580903374904) (lf 7852433477) (lf 7852433477)) (node (lf 115457138689183988937637950) (lf 127554489745446) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12147925139) (lf 783712102706954268) (lf 12147925139) (lf 12147925139)) (node (lf 135801968418983) (lf 1135039055815180400) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852597349) (lf 630578717038575624) (lf 7852597349) (lf 7852597349)) (node (lf 3506473) (lf 129757942218856) (lf 3506473) (lf 3506473))) (node (node (lf 221199) (lf 819747495453573160) (lf 221199) (lf 221199)) (node (lf 1564855) (lf 1062954524816015372) (lf 1564855) (lf 1564855)) (node (lf 7584194661) (lf 8560036924712169029644) (lf 7584194661) (lf 7584194661)) (lf 3441009))) (node (node (node (lf 1188959098322862084) (lf 1135002774548742190) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1044936279962468488) (lf 9297978763947629002798) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535523139655) (lf 778300) (lf 44535523139655) (lf 44535523139655)) (node (lf 134706416615604) (lf 13153894436) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 13892968591) (lf 783705506442493968) (lf 13892968591) (lf 13892968591)) (node (lf 133602945163411) (lf 102261024538682) (lf 133602945163411) (lf 133602945163411)) (node (lf 8389402715) (lf 134153237332028) (lf 8389402715) (lf 8389402715)) (node (lf 8658067577) (lf 129753781469226) (lf 8658067577) (lf 8658067577))) (node (node (lf 1237141) (lf 837755299040804892) (lf 1237141) (lf 1237141)) (node (lf 66524816023593) (lf 14966390792) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892455) (lf 801715503818375176) (lf 1892455) (lf 1892455)) (node (lf 3506487) (lf 1044936275599523896) (lf 3506487) (lf 3506487))) (node (node (lf 1564815) (lf 927833888658145320) (lf 1564815) (lf 1564815)) (node (lf 15369543813) (lf 1004411578487455764) (lf 15369543813) (lf 15369543813)) (node (lf 1135037413930598572) (lf 882782497342455820) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 1080953530431176720) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 6862999537914772619308) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1712325) (lf 122608834625572) (lf 1712325) (lf 1712325)) (node (lf 111225898279995991999184976) (lf 93468420816916) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 2885787659) (lf 6442975267) (lf 2885787659) (lf 2885787659)) (node (lf 33538124898317) (lf 819754094670823476) (lf 33538124898317) (lf 33538124898317)) (node (lf 6510223377) (lf 15571083368) (lf 6510223377) (lf 6510223377)) (node (lf 16980599019) (lf 127550328635428) (lf 16980599019) (lf 16980599019))) (node (node (lf 936836693155217544) (lf 1080943082922999824) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 64325524332597) (lf 113255469711438) (lf 64325524332597) (lf 64325524332597)) (node (lf 778327) (lf 1004417079401119814) (lf 778327) (lf 778327)) (node (lf 3211529) (lf 13153894460) (lf 3211529) (lf 3211529))) (node (node (lf 10537361547) (lf 1134992876326617116) (lf 10537361547) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 1098983321566609416) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282160193960349040680) (lf 127552476479496) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3342663) (lf 1098993765584617532) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630683653) (lf 783718705078321192) (lf 4630683653) (lf 4630683653)) (node (lf 127005875364007) (lf 9297996777246626889772) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314800843) (lf 1004400584578973734) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990771) (lf 7305712375291212873748) (lf 1990771) (lf 1990771))) (node (node (lf 3020136461) (lf 1135026963804553306) (lf 3020136461) (lf 3020136461)) (node (lf 1433647) (lf 1080962874132299828) (lf 1433647) (lf 1433647)) (node (lf 133605361344659) (lf 945860937054306354) (lf 133605361344659) (lf 133605361344659)) (node (lf 141304224719085) (lf 1098993765584617508) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14161436819) (lf 756690505747988508) (lf 14161436819) (lf 14161436819)) (node (lf 134152768102548) (lf 1135026961187029076) (lf 134152768102548) (lf 134152768102548)) (node (lf 1990887) (lf 1044949469739343952) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 115462009143366) (lf 3522847) (lf 3522847))) (node (node (lf 86322065875085) (lf 9297933724652820332584) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311901) (lf 122604942229516) (lf 68723839311901) (lf 68723839311901)) (node (lf 7181262891) (lf 666609713080860684) (lf 7181262891) (lf 7181262891)) (lf 3539297))) (node (node (node (lf 10134560903) (lf 1080958479508570156) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999397) (lf 981879283209945132) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315480589) (lf 882798991828877354) (lf 7315480589) (lf 7315480589)) (node (lf 66528306159701) (lf 8560226080294565445652) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1140973575) (lf 756683907872915472) (lf 1140973575) (lf 1140973575)) (node (lf 92484965266054652776169490) (lf 100063611977782) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12618104422856248672278) (lf 1044940129259290680) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105567) (lf 936839987327369254) (lf 2105567) (lf 2105567))) (node (node (lf 12147925125) (lf 9297942725255005323292) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651826838) (lf 860264503768612872) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7315693637) (lf 7231754255613330292744) (lf 7315693637) (lf 7315693637)) (node (lf 3457325) (lf 7674674294856513683506) (lf 3457325) (lf 3457325))) (node (node (lf 1319067) (lf 837761893963087912) (lf 1319067) (lf 1319067)) (node (lf 11806492703664705601568) (lf 105013292859412) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8389500973) (lf 107761535320076) (lf 8389500973) (lf 8389500973)) (lf 3539313))) (node (node (node (lf 1188972292932182020) (lf 98966986031156) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 90068884532266470469812234) (lf 95663149285422) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912858300559) (lf 13154115652) (lf 114912858300559) (lf 114912858300559)) (node (lf 8121147447) (lf 14093533220) (lf 8121147447) (lf 8121147447))) (node (node (lf 44531361882121) (lf 810727103401459728) (lf 44531361882121) (lf 44531361882121)) (node (lf 8929043885775664726162) (lf 113255335444544) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1024091) (lf 1004413780731969604) (lf 1024091) (lf 1024091)) (node (lf 8658034785) (lf 11945869362) (lf 8658034785) (lf 8658034785))) (node (node (lf 10805747849) (lf 85767544635420) (lf 10805747849) (lf 10805747849)) (node (lf 12416622761) (lf 105012487749640) (lf 12416622761) (lf 12416622761)) (node (lf 7047274535) (lf 936823494652755976) (lf 7047274535) (lf 7047274535)) (node (lf 3277117) (lf 7674728341350577111096) (lf 3277117) (lf 3277117))) (node (node (lf 4362346525) (lf 92365419872296) (lf 4362346525) (lf 4362346525)) (node (lf 12027664488512300269574) (lf 1062954525352886292) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584211047) (lf 8707745985290935238668) (lf 7584211047) (lf 7584211047)) (lf 3359103)))) (node (node (node (node (lf 1204363) (lf 783715955829489692) (lf 1204363) (lf 1204363)) (node (lf 88255274414894044026257412) (lf 8043591158634331406380) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1613961) (lf 114362027737124) (lf 1613961) (lf 1613961)) (node (lf 13577380161132188991568) (lf 9932603412) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10403029131) (lf 138549404860480) (lf 10403029131) (lf 10403029131)) (node (lf 59927477723173) (lf 8855274923874838855732) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027448465) (lf 16376127604) (lf 14027448465) (lf 14027448465)) (node (lf 16846315707) (lf 945863679390810148) (lf 16846315707) (lf 16846315707))) (node (node (lf 3422724115) (lf 981863890047156240) (lf 3422724115) (lf 3422724115)) (node (lf 33538661720085) (lf 113257751412814) (lf 33538661720085) (lf 33538661720085)) (node (lf 12987084341976450596896) (lf 1062958376529264710) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3457297) (lf 14093533244) (lf 3457297) (lf 3457297))) (node (node (lf 14698111123) (lf 6420241649148895789096) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311931) (lf 105012755988492) (lf 68723839311931) (lf 68723839311931)) (node (lf 16175145191) (lf 828737102253850632) (lf 16175145191) (lf 16175145191)) (node (lf 3490127) (lf 8560235113882099269700) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13221568645) (lf 92369916264488) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707362447522) (lf 94564442964012) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1053955576127045770) (lf 1004411579695415334) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7718199347) (lf 828743699323617300) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321394720901) (lf 6198808649475800924176) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142328850567594852366) (lf 981883681256456244) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089990970752647314) (lf 1098983324385181746) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139105000128748) (lf 93469628776486) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 46732801187861) (lf 6641602571436743295004) (lf 46732801187861) (lf 46732801187861)) (node (lf 30239992635415) (lf 1135039055815114836) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925315) (lf 1098993770618060882) (lf 1925315) (lf 1925315)) (node (lf 3260709) (lf 127556905664586) (lf 3260709) (lf 3260709))) (node (node (lf 87971467575444) (lf 6715425583125804515368) (lf 87971467575444) (lf 87971467575444)) (node (lf 68723570745373) (lf 891817738975625228) (lf 68723570745373) (lf 68723570745373)) (node (lf 15906726059) (lf 9395535884) (lf 15906726059) (lf 15906726059)) (lf 3342691))) (node (node (node (lf 13355835527) (lf 837765199141748782) (lf 13355835527) (lf 13355835527)) (node (lf 10920940896786378424328) (lf 1080958476622889004) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 893009) (lf 1062954526829281322) (lf 893009) (lf 893009)) (node (lf 68727329169461) (lf 11140382756) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731956875) (lf 6420241635954756255760) (lf 9731956875) (lf 9731956875)) (node (lf 102816619602099) (lf 102261024358458) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003407790235) (lf 122608700391484) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056415) (lf 9002956955159259398182) (lf 2056415) (lf 2056415))) (node (node (lf 5838921751) (lf 8043591149838238384156) (lf 5838921751) (lf 5838921751)) (node (lf 31339772813353) (lf 666607518017028104) (lf 31339772813353) (lf 31339772813353)) (node (lf 6778560549) (lf 666607514057605128) (lf 6778560549) (lf 6778560549)) (node (lf 3506479) (lf 9002893911361545863218) (lf 3506479) (lf 3506479))) (node (node (lf 1826977) (lf 9297996775047603634216) (lf 1826977) (lf 1826977)) (node (lf 614467) (lf 12819005460) (lf 614467) (lf 614467)) (node (lf 139104127639725) (lf 127552744914956) (lf 139104127639725) (lf 139104127639725)) (lf 3252619))) (node (node (node (lf 1122439) (lf 100066497658934) (lf 1122439) (lf 1122439)) (node (lf 102815948431499) (lf 1080959575597416494) (lf 102815948431499) (lf 102815948431499)) (node (lf 8191291231262545068174) (lf 14966898758) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 135805928259766) (lf 828760191729549348) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10035389081661512728584) (lf 837748701165731856) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 33538930286643) (lf 119852807913536) (lf 33538930286643) (lf 33538930286643)) (node (lf 8389402709) (lf 1004418178778546244) (lf 8389402709) (lf 8389402709)) (node (lf 8657838145) (lf 127555295051826) (lf 8657838145) (lf 8657838145))) (node (node (lf 1220745) (lf 1134992876326354972) (lf 1220745) (lf 1220745)) (node (lf 67624059232307) (lf 1004410478170505224) (lf 67624059232307) (lf 67624059232307)) (node (lf 16577798375) (lf 91268592222216) (lf 16577798375) (lf 16577798375)) (node (lf 3473729) (lf 7748569360841078079544) (lf 3473729) (lf 3473729))) (node (node (lf 6510092321) (lf 92365419888680) (lf 6510092321) (lf 6510092321)) (node (lf 13893165191) (lf 122606686879780) (lf 13893165191) (lf 13893165191)) (node (lf 16175194347) (lf 801722100888141844) (lf 16175194347) (lf 16175194347)) (lf 94568939282476))))) (node (node (node (node (node (lf 155653) (lf 810737552788455440) (lf 155653) (lf 155653)) (node (lf 319523) (lf 9298239969427482083368) (lf 319523) (lf 319523)) (node (lf 15637995717) (lf 122607492284452) (lf 15637995717) (lf 15637995717)) (node (lf 16040943791) (lf 945837291111481364) (lf 16040943791) (lf 16040943791))) (node (node (lf 11342520453) (lf 981886984287633466) (lf 11342520453) (lf 11342520453)) (node (lf 8633859947400709554314) (lf 1135002771931267118) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6510223439) (lf 13959422032) (lf 6510223439) (lf 6510223439)) (node (lf 113643749955258445950943288) (lf 1044932977064558628) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 114908697043081) (lf 1134986279256588304) (lf 114908697043081) (lf 114908697043081)) (node (lf 33538661834773) (lf 6443155520) (lf 33538661834773) (lf 33538661834773)) (node (lf 1024085) (lf 1062972120760156228) (lf 1024085) (lf 1024085)) (node (lf 3195139) (lf 108863999754296) (lf 3195139) (lf 3195139))) (node (node (lf 1515657) (lf 1080949679992766492) (lf 1515657) (lf 1515657)) (node (lf 94905178124558541550600218) (lf 936853734980976648) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577781959) (lf 8560054936911655288840) (lf 16577781959) (lf 16577781959)) (node (lf 3195205) (lf 936856480001851452) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409359877) (lf 981874339434151964) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 819749695819005996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1044949476048404616) (lf 129755190755364) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 141303419347153) (lf 115458653700116) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11476885643) (lf 13087014996) (lf 11476885643) (lf 11476885643)) (node (lf 130303739125901) (lf 1135006070465888308) (lf 130303739125901) (lf 130303739125901)) (node (lf 50033618231379) (lf 882810542271004722) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727732019261) (lf 1098987168514752548) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10403094675) (lf 9298239956233342550032) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025331) (lf 1135020364117311566) (lf 134702591025331) (lf 134702591025331)) (node (lf 942187) (lf 1004418179181199434) (lf 942187) (lf 942187)) (node (lf 3293461) (lf 111063828348996) (lf 3293461) (lf 3293461))) (node (node (lf 1286173) (lf 7600833269868454576168) (lf 1286173) (lf 1286173)) (node (lf 68723570860077) (lf 12818939916) (lf 68723570860077) (lf 68723570860077)) (node (lf 15638241449) (lf 7748515291257270468616) (lf 15638241449) (lf 15638241449)) (node (lf 3539287) (lf 8560235120479169036368) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1105927) (lf 819749701120606252) (lf 1105927) (lf 1105927)) (node (lf 31338833174565) (lf 927836087681400876) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315529803) (lf 1099000915765919782) (lf 7315529803) (lf 7315529803)) (node (lf 16577880275) (lf 1098959680723976212) (lf 16577880275) (lf 16577880275))) (node (node (lf 702640716170477700) (lf 702640713149677584) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 855780147877691534) (lf 9298239976024551850036) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158341) (lf 882806688410271800) (lf 64327135158341) (lf 64327135158341)) (node (lf 1007735) (lf 107763280150566) (lf 1007735) (lf 1007735))) (node (node (lf 83418980840616371454885892) (lf 9297933718055750565916) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101717107957927) (lf 1135026961187078234) (lf 101717107957927) (lf 101717107957927)) (node (lf 8929278100447367282850) (lf 1099008064269221996) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309863) (lf 134154378182736) (lf 3309863) (lf 3309863))) (node (node (lf 270351) (lf 8855247895680004816936) (lf 270351) (lf 270351)) (node (lf 516151) (lf 945860934504169484) (lf 516151) (lf 516151)) (node (lf 15772246187) (lf 1044912086343516172) (lf 15772246187) (lf 15772246187)) (lf 3244397))) (node (node (node (lf 1122313) (lf 95663954616366) (lf 1122313) (lf 1122313)) (node (lf 127555698237606) (lf 810743596881182766) (lf 127555698237606) (lf 127555698237606)) (node (lf 7315431437) (lf 12819300408) (lf 7315431437) (lf 7315431437)) (node (lf 138554908754148) (lf 11945787428) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 13892706443) (lf 8855211853688846254096) (lf 13892706443) (lf 13892706443)) (node (lf 133602810945683) (lf 102261024522298) (lf 133602810945683) (lf 133602810945683)) (node (lf 9224371956382669815962) (lf 115461539381308) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958079) (lf 114360618450986) (lf 1958079) (lf 1958079))) (node (node (lf 12282159239) (lf 819740902141902876) (lf 12282159239) (lf 12282159239)) (node (lf 35737953542185) (lf 860280996443275272) (lf 35737953542185) (lf 35737953542185)) (node (lf 15906676933) (lf 9002677715489687502856) (lf 15906676933) (lf 15906676933)) (node (lf 3359031) (lf 882806686598266936) (lf 3359031) (lf 3359031))) (node (node (lf 1237135) (lf 92367030321192) (lf 1237135) (lf 1237135)) (node (lf 1728707) (lf 882810540257738772) (lf 1728707) (lf 1728707)) (node (lf 1135039063399416036) (lf 7674674273965792755724) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3473785)))) (node (node (node (node (lf 1106053) (lf 927831143100301328) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 783720899605282860) (lf 1400995) (lf 1400995)) (node (lf 1908935) (lf 14965768228) (lf 1908935) (lf 1908935)) (node (lf 8855513644349823500462) (lf 7231871355800711905300) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187977) (lf 1135009371618508858) (lf 1187977) (lf 1187977)) (node (lf 33538124898341) (lf 6863008549512073887796) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750412305) (lf 14966997074) (lf 53331750412305) (lf 53331750412305)) (node (lf 13872528070710125199416) (lf 1044936275599491108) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 936828446616682632) (lf 927820696129224720) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64324987412501) (lf 138546787385408) (lf 64324987412501) (lf 64324987412501)) (node (lf 1826911) (lf 1004413780866187334) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 127555697705016) (lf 3318163) (lf 3318163))) (node (node (lf 6107144219) (lf 9298140883638609985564) (lf 6107144219) (lf 6107144219)) (node (lf 1126004372998078634) (lf 1044909887320743944) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1908841) (lf 107761266884616) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 1062960569982206012) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 1134996726765027356) (lf 2483134469) (lf 2483134469)) (node (lf 100616656707719) (lf 837764094328520748) (lf 100616656707719) (lf 100616656707719)) (node (lf 7181393995) (lf 134155384815652) (lf 7181393995) (lf 7181393995)) (node (lf 1153054011731837136) (lf 6789203541226405904404) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 24740152582155) (lf 13087014998) (lf 24740152582155) (lf 24740152582155)) (node (lf 129753983303820) (lf 8855364995867386429492) (lf 129753983303820) (lf 129753983303820)) (node (lf 102158438002440724053245970) (lf 1004411580500721714) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389500989) (lf 1044949469739221028) (lf 8389500989) (lf 8389500989))) (node (node (lf 14161207443) (lf 6862945485923151052828) (lf 14161207443) (lf 14161207443)) (node (lf 134152768102578) (lf 119853210615892) (lf 134152768102578) (lf 134152768102578)) (node (lf 1990885) (lf 1099000918181838922) (lf 1990885) (lf 1990885)) (node (lf 3440927) (lf 129755526299716) (lf 3440927) (lf 3440927))) (node (node (lf 4093878293) (lf 774711501327269928) (lf 4093878293) (lf 4093878293)) (node (lf 68723839311925) (lf 1004400582834143244) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315742795) (lf 8560226073697495678984) (lf 7315742795) (lf 7315742795)) (node (lf 3473761) (lf 9003074085033454960744) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4764803079) (lf 94568939421740) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999399) (lf 94566053740588) (lf 57728185999399) (lf 57728185999399)) (node (lf 5033730061) (lf 860285396771553322) (lf 5033730061) (lf 5033730061)) (node (lf 16309182643) (lf 9002902902068126203924) (lf 16309182643) (lf 16309182643))) (node (node (lf 774704907479523460) (lf 6641584550441164013584) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8781505959233624260750) (lf 100063611715638) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704818709) (lf 1004413779926663224) (lf 5704818709) (lf 5704818709)) (node (lf 2105595) (lf 134151559610406) (lf 2105595) (lf 2105595))) (node (node (lf 99516339626131) (lf 783712103512260636) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 122606687084582) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7047258181) (lf 6124949611188743929864) (lf 7047258181) (lf 7047258181)) (node (lf 3162411) (lf 134155988795496) (lf 3162411) (lf 3162411))) (node (node (lf 188431) (lf 819747496795750440) (lf 188431) (lf 188431)) (node (lf 1564847) (lf 1062926485121916940) (lf 1564847) (lf 1564847)) (node (lf 8389533805) (lf 93467883945996) (lf 8389533805) (lf 8389533805)) (lf 3457393))) (node (node (node (lf 9740061023700435124228) (lf 819754099167117364) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127555698237576) (lf 837765192497971246) (lf 127555698237576) (lf 127555698237576)) (node (lf 100949364644900102929465358) (lf 1826876) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 138554908639412) (lf 13288128548) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 7600842263877932630150) (lf 8855220860888101011472) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133603213598867) (lf 1135009369001033786) (lf 133603213598867) (lf 133603213598867)) (node (lf 745557) (lf 891820491177246788) (lf 745557) (lf 745557)) (node (lf 8658067553) (lf 936842186350624810) (lf 8658067553) (lf 8658067553))) (node (node (lf 12416376969) (lf 8855274910680699322396) (lf 12416376969) (lf 12416376969)) (node (lf 101717107974313) (lf 860285394489851912) (lf 101717107974313) (lf 101717107974313)) (node (lf 7449944167) (lf 828737101985251336) (lf 7449944167) (lf 7449944167)) (node (lf 3522871) (lf 1062950674377441336) (lf 3522871) (lf 3522871))) (node (node (lf 1826959) (lf 8855364989270316662824) (lf 1826959) (lf 1826959)) (node (lf 125357547602052) (lf 909832138022010900) (lf 125357547602052) (lf 125357547602052)) (node (lf 1135039063399366828) (lf 936825693676208140) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 1134996725959720976) (lf 1138823) (lf 1138823)) (node (lf 88255274414894044227608610) (lf 810742495222071340) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15638077637) (lf 111063492804644) (lf 15638077637) (lf 15638077637)) (node (lf 13577312605488510992464) (lf 7674611227969055965204) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5033271307) (lf 10939531328) (lf 5033271307) (lf 5033271307)) (node (lf 59927477723179) (lf 837768491032854580) (lf 59927477723179) (lf 59927477723179)) (node (lf 7583965201) (lf 15839256684) (lf 7583965201) (lf 7583965201)) (node (lf 16980599003) (lf 134148203708452) (lf 16980599003) (lf 16980599003))) (node (node (lf 1204243) (lf 79172890951696) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 981897974504915022) (lf 31339638464533) (lf 31339638464533)) (node (lf 778319) (lf 945864786217418822) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 13288128572) (lf 3293449) (lf 3293449))) (node (node (lf 12550643867) (lf 1080949680529866780) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026805) (lf 1099000913752653832) (lf 35738222026805) (lf 35738222026805)) (node (lf 13282196222757368004648) (lf 129751499767816) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3162443) (lf 7674737355146901635140) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630814725) (lf 810740302842593320) (lf 4630814725) (lf 4630814725)) (node (lf 127005338427527) (lf 94563637657644) (lf 127005338427527) (lf 127005338427527)) (node (lf 120410416439435) (lf 1004403883113906214) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679251) (lf 7674647256766074994708) (lf 7852679251) (lf 7852679251))) (node (node (lf 86321394720907) (lf 1135026965952036954) (lf 86321394720907) (lf 86321394720907)) (node (lf 25841409253391) (lf 98964100251700) (lf 25841409253391) (lf 25841409253391)) (node (lf 133055538421954) (lf 1044940128856637490) (lf 133055538421954) (lf 133055538421954)) (node (lf 1153060609606975724) (lf 1062977062656868388) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 7748434236364146507923) (lf 8855193845887406506012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 131948912312404) (lf 1499191) (lf 1499191)) (node (lf 1892547) (lf 1062972121565462608) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 129755660517446) (lf 3178789) (lf 3178789))) (node (node (lf 88521223348365) (lf 6641611585233067819048) (lf 88521223348365) (lf 88521223348365)) (node (lf 33538661785629) (lf 882810539720867852) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040960235) (lf 81373255860236) (lf 16040960235) (lf 16040960235)) (lf 3162467))) (node (node (node (lf 11208302727) (lf 1135001675037114412) (lf 11208302727) (lf 11208302727)) (node (lf 57727112224777) (lf 1080958476085887020) (lf 57727112224777) (lf 57727112224777)) (node (lf 663621) (lf 891817740988891178) (lf 663621) (lf 663621)) (node (lf 68727597867093) (lf 9002947938064399990804) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3154255887) (lf 756683908678221840) (lf 3154255887) (lf 3154255887)) (node (lf 92487031319406406334308386) (lf 927843783054721082) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12618104422856248573974) (lf 1062972119954849848) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2105535) (lf 1044926379994873894) (lf 2105535) (lf 2105535))) (node (node (lf 99516339626117) (lf 6862999529118679597084) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 630578720997998600) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315693605) (lf 7305541231908302716936) (lf 7315693605) (lf 7315693605)) (node (lf 3359023) (lf 9002839868166017318962) (lf 3359023) (lf 3359023))) (node (node (lf 1319063) (lf 837761895305265192) (lf 1319063) (lf 1319063)) (node (lf 11806492703664705568800) (lf 81370236092436) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 110016824881924623630630956) (lf 108861046964236) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3195253))) (node (node (node (lf 9731907719) (lf 1080962877555081268) (lf 9731907719) (lf 9731907719)) (node (lf 102816082665643) (lf 95663954591790) (lf 102816082665643) (lf 102816082665643)) (node (lf 131405532717255) (lf 14966882372) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986667575) (lf 15570108452) (lf 7986667575) (lf 7986667575))) (node (node (lf 10035172900632860393480) (lf 810727104206766096) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 8929061900174174208146) (lf 113256140750912) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 745501) (lf 936856481008582724) (lf 745501) (lf 745501)) (node (lf 8658034753) (lf 107764085456946) (lf 8658034753) (lf 8658034753))) (node (node (lf 12416458901) (lf 85768349941788) (lf 12416458901) (lf 12416458901)) (node (lf 101717040857256) (lf 122604673794056) (lf 101717040857256) (lf 101717040857256)) (node (lf 7986798631) (lf 1044909887320260616) (lf 7986798631) (lf 7986798631)) (node (lf 3350935) (lf 8707746009480191049784) (lf 3350935) (lf 3350935))) (node (node (lf 6509830173) (lf 1080956277062533160) (lf 6509830173) (lf 6509830173)) (node (lf 12027736546106338197510) (lf 1062930883168428052) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211023) (lf 8707773006888699510796) (lf 7584211023) (lf 7584211023)) (lf 3383707)))) (node (node (node (node (lf 1335435) (lf 810737553593761820) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 810742497369554988) (lf 1368103) (lf 1368103)) (node (lf 15637979273) (lf 114355585286180) (lf 15637979273) (lf 15637979273)) (node (lf 132507192107241) (lf 107762072190996) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11476770955) (lf 113260637192270) (lf 11476770955) (lf 11476770955)) (node (lf 59926403915789) (lf 9297996781644673400884) (lf 59926403915789) (lf 59926403915789)) (node (lf 132505178595473) (lf 16375513183) (lf 132505178595473) (lf 132505178595473)) (node (lf 16846250203) (lf 1044942872669356068) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570207763) (lf 1080943082923098128) (lf 5570207763) (lf 5570207763)) (node (lf 64325524299813) (lf 113256140816462) (lf 64325524299813) (lf 64325524299813)) (node (lf 843877) (lf 1062972120894373958) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 15570108476) (lf 3490065) (lf 3490065))) (node (node (lf 12550627467) (lf 6641602578033813061672) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504365) (lf 76972189581324) (lf 33539064504365) (lf 33539064504365)) (node (lf 132506789404841) (lf 7674674271766769500168) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162451) (lf 8707908145663846449220) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10000375941) (lf 1080956280485314600) (lf 10000375941) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 1080958476085624876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173196812426) (lf 1004413778718703654) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577896691) (lf 7674674278363839266836) (lf 16577896691) (lf 16577896691))) (node (node (lf 95117487743109) (lf 6420169578360718196752) (lf 95117487743109) (lf 95117487743109)) (node (lf 11142328850567594819598) (lf 9298140896832749518900) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089990970752647314) (lf 1099000916571226162) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 140754468897004) (lf 8560054953404329705510) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 10182836931262867980292) (lf 6862963500321660567580) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 65424633258023) (lf 119853210615894) (lf 65424633258023) (lf 65424633258023)) (node (lf 1925283) (lf 1099000918718709842) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 129755928952906) (lf 3309861) (lf 3309861))) (node (node (lf 87971467575436) (lf 6862999535715749363752) (lf 87971467575436) (lf 87971467575436)) (node (lf 95509714816837451367415836) (lf 891789698409218060) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16040943819) (lf 828739301008506892) (lf 16040943819) (lf 16040943819)) (lf 3178857))) (node (node (node (lf 11208417415) (lf 95668450885678) (lf 11208417415) (lf 11208417415)) (node (lf 101716168335497) (lf 9298239971626505338924) (lf 101716168335497) (lf 101716168335497)) (node (lf 663565) (lf 1062972119015325738) (lf 663565) (lf 663565)) (node (lf 112434528969722038816768052) (lf 828753594659684388) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9731956871) (lf 6641602564839673528336) (lf 9731956871) (lf 9731956871)) (node (lf 100617462112403) (lf 1080966172667019322) (lf 100617462112403) (lf 100617462112403)) (node (lf 1126021967331868874) (lf 108864469516348) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2056383) (lf 101166478721066) (lf 2056383) (lf 2056383))) (node (node (lf 1237139) (lf 810733701276532764) (lf 1237139) (lf 1237139)) (node (lf 66524279136309) (lf 105012487553032) (lf 66524279136309) (lf 66524279136309)) (node (lf 15906709733) (lf 81372987424776) (lf 15906709733) (lf 15906709733)) (node (lf 3162419) (lf 9002902918560800620594) (lf 3162419) (lf 3162419))) (node (node (lf 1269911) (lf 92364614402088) (lf 1269911) (lf 1269911)) (node (lf 680003) (lf 9932890132) (lf 680003) (lf 680003)) (node (lf 139104396091621) (lf 129751768203276) (lf 139104396091621) (lf 139104396091621)) (lf 3375481))) (node (node (node (lf 11342520455) (lf 1080963977066709046) (lf 11342520455) (lf 11342520455)) (node (lf 129205167038635) (lf 95665565368366) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092566125297806) (lf 13557555274) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528440393833) (lf 97860561813540) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10035389081661512712200) (lf 927820693310537744) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 31339638579237) (lf 6443139136) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510256157) (lf 1044942878508122180) (lf 6510256157) (lf 6510256157)) (node (lf 17249050865) (lf 129754318340146) (lf 17249050865) (lf 17249050865))) (node (node (lf 1515669) (lf 927827290783072284) (lf 1515669) (lf 1515669)) (node (lf 67624059232299) (lf 891817738707189768) (lf 67624059232299) (lf 67624059232299)) (node (lf 15638257863) (lf 6789149491433807593480) (lf 15638257863) (lf 15638257863)) (node (lf 3506497) (lf 8560226100085774745656) (lf 3506497) (lf 3506497))) (node (node (lf 1319069) (lf 981877084186689576) (lf 1319069) (lf 1319069)) (node (lf 15503777927) (lf 1564708) (lf 15503777927) (lf 15503777927)) (node (lf 16175194343) (lf 81367887282196) (lf 16175194343) (lf 16175194343)) (lf 734172510832263184))))) (node (node (node (node (node (lf 155655) (lf 819744752043212816) (lf 155655) (lf 155655)) (node (lf 352291) (lf 1134999473396580392) (lf 352291) (lf 352291)) (node (lf 13356277897) (lf 105015708942372) (lf 13356277897) (lf 13356277897)) (node (lf 16040911055) (lf 1044916484390027284) (lf 16040911055) (lf 16040911055))) (node (node (lf 1122437) (lf 102265520914490) (lf 1122437) (lf 1122437)) (node (lf 8633913990596238000266) (lf 1080959576134516782) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7583965263) (lf 14966980688) (lf 7583965263) (lf 7583965263)) (node (lf 13872528070710259515448) (lf 1098976173398310948) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 114909770817677) (lf 927820693713305616) (lf 114909770817677) (lf 114909770817677)) (node (lf 64325524299827) (lf 119853210615872) (lf 64325524299827) (lf 64325524299827)) (node (lf 696349) (lf 1098986074036666436) (lf 696349) (lf 696349)) (node (lf 3219847) (lf 111063023042616) (lf 3219847) (lf 3219847))) (node (node (lf 828750302433935496) (lf 1134992876326518812) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 102816351084699) (lf 936823495659749384) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577781927) (lf 97865662087176) (lf 16577781927) (lf 16577781927)) (node (lf 3260741) (lf 945863679390810172) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483101701) (lf 89620667432988) (lf 2483101701) (lf 2483101701)) (node (lf 100617059377319) (lf 819749696624312364) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 129749620613156) (lf 1663051) (lf 1663051)) (node (lf 9445818464107210014928) (lf 127553281785876) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 13624369291) (lf 138551552344148) (lf 13624369291) (lf 13624369291)) (node (lf 11611226252) (lf 927840484922605620) (lf 11611226252) (lf 11611226252)) (node (lf 63227757764691) (lf 882803389875388466) (lf 63227757764691) (lf 63227757764691)) (node (lf 8389566573) (lf 936859778536783908) (lf 8389566573) (lf 8389566573))) (node (node (lf 12013707411) (lf 6346436651858344083484) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573461) (lf 1080977168320561230) (lf 134702322573461) (lf 134702322573461)) (node (lf 106994141370981130044981282) (lf 1044946177043005514) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326229) (lf 114362363281476) (lf 3326229) (lf 3326229))) (node (node (lf 33537319477269) (lf 774711500521963560) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860061) (lf 9396019212) (lf 68723570860061) (lf 68723570860061)) (node (lf 16175145129) (lf 9002893888271801679880) (lf 16175145129) (lf 16175145129)) (node (lf 3318163) (lf 8707908152260916215888) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006706695) (lf 837764099630121004) (lf 1006706695) (lf 1006706695)) (node (lf 22542605918217) (lf 8855364991469339918380) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436432397) (lf 12819185706) (lf 5436432397) (lf 5436432397)) (node (lf 16577880243) (lf 7674728321559367811092) (lf 16577880243) (lf 16577880243))) (node (node (lf 774698310208405636) (lf 702640714760290320) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071961176664260774) (lf 837769591886659638) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 46734814781461) (lf 1004410481391730744) (lf 46734814781461) (lf 46734814781461)) (node (lf 974959) (lf 108862791794726) (lf 974959) (lf 974959))) (node (node (lf 10182981059645553156100) (lf 6641611578635998052380) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 101717107957911) (lf 131949449314400) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876069) (lf 1099008066416705644) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 129756465823826) (lf 3326247) (lf 3326247))) (node (node (lf 778273) (lf 9297969753449839362088) (lf 778273) (lf 778273)) (node (lf 516143) (lf 1044940126306500620) (lf 516143) (lf 516143)) (node (lf 1941613) (lf 1098955282677268492) (lf 1941613) (lf 1941613)) (lf 3285391))) (node (node (node (lf 22541129293831) (lf 1080959579020197934) (lf 22541129293831) (lf 22541129293831)) (node (lf 127554691580040) (lf 9297969756748374245422) (lf 127554691580040) (lf 127554691580040)) (node (lf 892941) (lf 14966784056) (lf 892941) (lf 892941)) (node (lf 1135041812513980596) (lf 12348489764) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11745222791) (lf 9297933711458680799248) (lf 11745222791) (lf 11745222791)) (node (lf 102816619585683) (lf 102262635135034) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510305365) (lf 122609640030268) (lf 6510305365) (lf 6510305365)) (node (lf 9445859000902036996286) (lf 115460130095146) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10134659209) (lf 837755296893321244) (lf 10134659209) (lf 10134659209)) (node (lf 66524816023605) (lf 12818907144) (lf 66524816023605) (lf 66524816023605)) (node (lf 16443547845) (lf 747672307484622856) (lf 16443547845) (lf 16443547845)) (node (lf 3424567) (lf 909828284765143096) (lf 3424567) (lf 3424567))) (node (node (lf 1564823) (lf 1134999473396121640) (lf 1564823) (lf 1564823)) (node (lf 1613893) (lf 882786897200971796) (lf 1613893) (lf 1613893)) (node (lf 1080994218402152620) (lf 8560117989505461846028) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3506553)))) (node (node (node (node (lf 1138821) (lf 981874338628845584) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 9297942734051098345516) (lf 1466531) (lf 1466531)) (node (lf 1630345) (lf 107764957872164) (lf 1630345) (lf 1630345)) (node (lf 1974385) (lf 7748380189865518874644) (lf 1974385) (lf 1974385))) (node (node (lf 11342585993) (lf 113260637044800) (lf 11342585993) (lf 11342585993)) (node (lf 24741897609229) (lf 819754092523339828) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434513) (lf 15570821224) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389615675) (lf 1098979471933243428) (lf 8389615675) (lf 8389615675))) (node (node (lf 936836693155233932) (lf 9298086833846011674640) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 33538930286629) (lf 1135039055815114816) (lf 33538930286629) (lf 33538930286629)) (node (lf 794719) (lf 936857586962661446) (lf 794719) (lf 794719)) (node (lf 3350935) (lf 129754720993336) (lf 3350935) (lf 3350935))) (node (node (lf 6107389979) (lf 1080949679992864796) (lf 6107389979) (lf 6107389979)) (node (lf 1126004372998078618) (lf 1062954524547579912) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66527500754985) (lf 111059801817096) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211591) (lf 1098989367538040892) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 1135014318951071772) (lf 4630618117) (lf 4630618117)) (node (lf 127005875314855) (lf 8043618180232095678508) (lf 127005875314855) (lf 127005875314855)) (node (lf 58829174300683) (lf 12819152934) (lf 58829174300683) (lf 58829174300683)) (node (lf 1153054011731804368) (lf 801722101559345172) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1946296333) (lf 119857706958938) (lf 1946296333) (lf 1946296333)) (node (lf 129753983303820) (lf 981883680853753908) (lf 129753983303820) (lf 129753983303820)) (node (lf 102158438020455122562727954) (lf 909832140035276850) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 114852675792889672658419772) (lf 1062963868517138468) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12013756563) (lf 756690503600504860) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296319124) (lf 1080983764853276756) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1876131) (lf 1004418179583852624) (lf 1876131) (lf 1876131)) (node (lf 3473695) (lf 134153572876356) (lf 3473695) (lf 3473695))) (node (node (lf 4093878285) (lf 8855211866882985787432) (lf 4093878285) (lf 4093878285)) (node (lf 35738221912093) (lf 860288693293219852) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315742763) (lf 8707800026287440527368) (lf 7315742763) (lf 7315742763)) (lf 3490145))) (node (node (node (lf 4765048839) (lf 981879287706239020) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241161) (lf 1135001672419541036) (lf 57727112241161) (lf 57727112241161)) (node (lf 893003) (lf 860288695306485802) (lf 893003) (lf 893003)) (node (lf 9224480056519836713138) (lf 7674755343157132083220) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171471) (lf 756683906530738192) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 927841584434233398) (lf 1466419) (lf 1466419)) (node (lf 7852433429) (lf 936849883938816056) (lf 7852433429) (lf 7852433429)) (node (lf 2105591) (lf 8560118003799113007142) (lf 2105591) (lf 2105591))) (node (node (lf 10537312389) (lf 8855220867485170778140) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 122608834625599) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7047258149) (lf 76974940848136) (lf 7047258149) (lf 7047258149)) (node (lf 3244331) (lf 134156257230956) (lf 3244331) (lf 3244331))) (node (node (lf 778255) (lf 819747497601056808) (lf 778255) (lf 778255)) (node (lf 11806492703664705601592) (lf 1062972117002059788) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 68727060930605) (lf 101164465455116) (lf 68727060930605) (lf 68727060930605)) (lf 3482023))) (node (node (node (lf 1188972292462395396) (lf 837768497676632116) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1400875) (lf 837765193840148526) (lf 1400875) (lf 1400875)) (node (lf 114912858300615) (lf 13153894463) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023543) (lf 13556596772) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 9297942718657935556624) (lf 1187857) (lf 1187857)) (node (lf 6863008549520194945170) (lf 9298239979323086733370) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8389353557) (lf 891820484734795844) (lf 8389353557) (lf 8389353557)) (node (lf 8658067521) (lf 8707800044979138199594) (lf 8658067521) (lf 8658067521))) (node (node (lf 1237129) (lf 837755300651417628) (lf 1237129) (lf 1237129)) (node (lf 12416639157) (lf 860288693024784392) (lf 12416639157) (lf 12416639157)) (node (lf 7986815079) (lf 74770817515528) (lf 7986815079) (lf 7986815079)) (node (lf 3359035) (lf 1098979471933276216) (lf 3359035) (lf 3359035))) (node (node (lf 8191210140627507527822) (lf 92364748783656) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630279) (lf 936853735786283028) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 1098955282677465100) (lf 1957999) (lf 1957999)) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 756694358065217564) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 7600869300864496861228) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027366537) (lf 111057050353700) (lf 14027366537) (lf 14027366537)) (node (lf 13577380161132323242064) (lf 97866467393556) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5033517067) (lf 131952334995520) (lf 5033517067) (lf 5033517067)) (node (lf 59926403964941) (lf 837768492375031860) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192721) (lf 15838576735) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980598971) (lf 909834881834975268) (lf 16980598971) (lf 16980598971))) (node (node (lf 1543675923) (lf 1134986279256752144) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864357) (lf 113256140800078) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827035) (lf 1004418178912763974) (lf 1827035) (lf 1827035)) (node (lf 3326217) (lf 13556596796) (lf 3326217) (lf 3326217))) (node (node (lf 14698127515) (lf 9298239962830412316700) (lf 14698127515) (lf 14698127515)) (node (lf 35738222026797) (lf 860268902083624972) (lf 35738222026797) (lf 35738222026797)) (node (lf 13282196226605860044840) (lf 134149546344456) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3359055) (lf 8707773037675025088580) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9463472261) (lf 837761900606865448) (lf 9463472261) (lf 9463472261)) (node (lf 127005875298439) (lf 94563771875372) (lf 127005875298439) (lf 127005875298439)) (node (lf 1053962173398212802) (lf 122606687060006) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7852679219) (lf 8560090972305744085012) (lf 7852679219) (lf 7852679219))) (node (node (lf 95117487743115) (lf 131952334995552) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049810471) (lf 1135006070466052148) (lf 61026049810471) (lf 61026049810471)) (node (lf 119860928987282) (lf 1062954527366152242) (lf 119860928987282) (lf 119860928987282)) (node (lf 140754468946164) (lf 1099005860212703268) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1220629) (lf 756690507358601244) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 8053850196) (lf 31339772796967) (lf 31339772796967)) (node (lf 1892515) (lf 1099000918584492112) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 114362765934666) (lf 3195173) (lf 3195173))) (node (node (lf 720662262378037388) (lf 783718699776720936) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 68723570810925) (lf 882782499154460684) (lf 68723570810925) (lf 68723570810925)) (node (lf 16846266603) (lf 7231790286609372577804) (lf 16846266603) (lf 16846266603)) (lf 3260771))) (node (node (node (lf 13355786375) (lf 810743601377476654) (lf 13355786375) (lf 13355786375)) (node (lf 57728185999369) (lf 94566053838892) (lf 57728185999369) (lf 57728185999369)) (node (lf 7315529797) (lf 909832139498405930) (lf 7315529797) (lf 7315529797)) (node (lf 68727597867061) (lf 8560235087493820203028) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5301739535) (lf 8855193839290336739344) (lf 5301739535) (lf 5301739535)) (node (lf 92487031301390908245950482) (lf 102260219052090) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6107586635) (lf 107764957872188) (lf 6107586635) (lf 6107586635)) (node (lf 2056439) (lf 7748515307749944885286) (lf 2056439) (lf 2056439))) (node (node (lf 810733704834072708) (lf 810733699129049116) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515577) (lf 1004379691844468744) (lf 1515577) (lf 1515577)) (node (lf 7852564549) (lf 8559919828922833928200) (lf 7852564549) (lf 7852564549)) (node (lf 3440943) (lf 936846584397135922) (lf 3440943) (lf 3440943))) (node (node (lf 1319055) (lf 837761896110571560) (lf 1319055) (lf 1319055)) (node (lf 565315) (lf 1004393986301149204) (lf 565315) (lf 565315)) (node (lf 139104396091627) (lf 111060070252556) (lf 139104396091627) (lf 139104396091627)) (lf 3277173))) (node (node (node (lf 9731907719) (lf 1135006073083625524) (lf 9731907719) (lf 9731907719)) (node (lf 96218878664843) (lf 1135002771931004974) (lf 96218878664843) (lf 96218878664843)) (node (lf 113813078204559) (lf 13289119814) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880247) (lf 15838576676) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035389073414974177288) (lf 8855247882485865283600) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8929061901273685835922) (lf 1080977167783411776) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8389353501) (lf 945863686705791044) (lf 8389353501) (lf 8389353501)) (node (lf 8657969249) (lf 114361155321906) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319061) (lf 1080949679992602652) (lf 1319061) (lf 1319061)) (node (lf 1531963) (lf 882810539452432392) (lf 1531963) (lf 1531963)) (node (lf 6912794663) (lf 1098953083654012936) (lf 6912794663) (lf 6912794663)) (node (lf 3375425) (lf 7674755362948341383224) (lf 3375425) (lf 3375425))) (node (node (lf 4362346513) (lf 92367030485032) (lf 4362346513) (lf 4362346513)) (node (lf 12027736550504384708614) (lf 1062972117538930708) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584210991) (lf 8560226075896518934540) (lf 7584210991) (lf 7584210991)) (lf 3506559)))) (node (node (node (node (lf 7158066364012550996100) (lf 819744752848519196) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 8855247897879028072492) (lf 30239724216359) (lf 30239724216359)) (node (lf 1908945) (lf 122609505796132) (lf 1908945) (lf 1908945)) (node (lf 132507192107217) (lf 108861583835156) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 13624254603) (lf 1080977171206242382) (lf 13624254603) (lf 13624254603)) (node (lf 59927477723149) (lf 98961684168756) (lf 59927477723149) (lf 59927477723149)) (node (lf 16174948497) (lf 1004403883919212594) (lf 16174948497) (lf 16174948497)) (node (lf 16846250171) (lf 1062957271447273508) (lf 16846250171) (lf 16846250171))) (node (node (lf 3422740499) (lf 79172891050000) (lf 3422740499) (lf 3422740499)) (node (lf 64325524299797) (lf 981897974907617358) (lf 64325524299797) (lf 64325524299797)) (node (lf 942181) (lf 1098987173548294214) (lf 942181) (lf 942181)) (node (lf 3522833) (lf 15838576700) (lf 3522833) (lf 3522833))) (node (node (lf 14698111115) (lf 6715389554328785485864) (lf 14698111115) (lf 14698111115)) (node (lf 33539064504349) (lf 122604942032908) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638257833) (lf 8560117987306438590472) (lf 15638257833) (lf 15638257833)) (node (lf 3195219) (lf 9003056050843736145988) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13221601413) (lf 92369916461096) (lf 13221601413) (lf 13221601413)) (node (lf 8486322021408760414342) (lf 94566053576748) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8634058124478159274122) (lf 1004417077253636134) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846332147) (lf 9002839851673342902292) (lf 16846332147) (lf 16846332147))) (node (node (lf 95118293082253) (lf 6641530507245635469328) (lf 95118293082253) (lf 95118293082253)) (node (lf 96218744414351) (lf 1080962874132398132) (lf 96218744414351) (lf 96218744414351)) (node (lf 5704933445) (lf 105015708975160) (lf 5704933445) (lf 5704933445)) (node (lf 1056887) (lf 97867675353126) (lf 1056887) (lf 1056887))) (node (node (lf 10182981046450943836164) (lf 774704902110019612) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93696104730989123407855654) (lf 131948912312406) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990851) (lf 1062977068226936936) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 115462680232016) (lf 3326245) (lf 3326245))) (node (node (lf 86321998758028) (lf 810740296198815784) (lf 86321998758028) (lf 86321998758028)) (node (lf 1564735) (lf 1004411577950584844) (lf 1564735) (lf 1564735)) (node (lf 16040943787) (lf 882782497342259212) (lf 16040943787) (lf 16040943787)) (lf 3211625))) (node (node (node (lf 13355901063) (lf 981880387217866798) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160359) (lf 1135001672419835948) (lf 128105521160359) (lf 128105521160359)) (node (lf 7315529741) (lf 1098983323848310826) (lf 7315529741) (lf 7315529741)) (node (lf 112434676543674628493180980) (lf 1044926379994693668) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 11745239183) (lf 7600833256674315042832) (lf 11745239183) (lf 11745239183)) (node (lf 133602945179827) (lf 102262634971194) (lf 133602945179827) (lf 133602945179827)) (node (lf 999919527894007962) (lf 122608834625596) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2023663) (lf 11408998442) (lf 2023663) (lf 2023663))) (node (node (lf 1237127) (lf 8855247889082935050268) (lf 1237127) (lf 1237127)) (node (lf 35737953558569) (lf 74773166325768) (lf 35737953558569) (lf 35737953558569)) (node (lf 16443580645) (lf 6567707497755597504520) (lf 16443580645) (lf 16443580645)) (node (lf 3195187) (lf 7748569357542543196210) (lf 3195187) (lf 3195187))) (node (node (lf 1269903) (lf 92364748619816) (lf 1269903) (lf 1269903)) (node (lf 1614019) (lf 14966489108) (lf 1614019) (lf 1614019)) (node (lf 132507057823917) (lf 134149814779916) (lf 132507057823917) (lf 132507057823917)) (lf 3408249))) (node (node (node (lf 9731907717) (lf 102265520652346) (lf 9731907717) (lf 9731907717)) (node (lf 102816082649227) (lf 95663954772014) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092566125265038) (lf 13556768842) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 70926621122665) (lf 882803388063301668) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 79724190736521) (lf 79170474868752) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638579221) (lf 131948912214080) (lf 31339638579221) (lf 31339638579221)) (node (lf 1024097) (lf 1044942872669577284) (lf 1024097) (lf 1024097)) (node (lf 17249042672) (lf 134152364916786) (lf 17249042672) (lf 17249042672))) (node (node (lf 12416458889) (lf 8855364982673246896156) (lf 12416458889) (lf 12416458889)) (node (lf 32439015923739) (lf 1004411577682149384) (lf 32439015923739) (lf 32439015923739)) (node (lf 15638257831) (lf 747672308961034248) (lf 15638257831) (lf 15638257831)) (node (lf 3522881) (lf 8707800052675719594040) (lf 3522881) (lf 3522881))) (node (node (lf 10805813393) (lf 1080956277062631464) (lf 10805813393) (lf 10805813393)) (node (lf 1035941177349128326) (lf 778276) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194319) (lf 882786895388770324) (lf 16175194319) (lf 16175194319)) (lf 756694357259911184))))))
set_option maxRecDepth 524288 in
private def p27992 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x138226fc51709bd138e28b84e29ef30f8c7bc505587c241fa821c3e520a9150e10690428033150c00c5005841e401284ec0411f95426e209810ca133180431750978222016411e42c9847208fc2c182c8a12b00cc1f45093828a424681883e88ed71dac3d1c7b10f451d9e3f18766a11f1804314508d81be422e24f908984020442843c195036d421632e87d987d21e243ec4e0d82363b6a684ce0d1a110fb62b283eca107175c2ee8544a103067c7e6507f80c216241ff507d841e1a5c34882f69daf039c071801e87d30f5c1f44e0f8d2a1ada25cc3e5097138367068e0f09a23b5a706c4c9098a38327eac3cd01be3f5283dc4d109923e6a83cc19f20ef036c0f75075811a41ce1008186a0e31a5c1c6504ba0963a6c2618dfe8a37143c28d506f8bfa17ec2a2506d879605841a649e18f561f863f187e093bf27744ef84a513c141ae2bf85a89db70f5c019814320620fa225cc64d09713b660c980b9036d384637e85e10d6934267088edb098e3b625fccbf91a7a131c6844f939c8a3e4c2638f8aa0d33cbc71584c71e9112e609984b8a0cf141c27c8990803314d400c823e871f0f241c7506583a607740c3506383b607a40c35061a0a2417e0fe81dd0375417609484baa0b70bdc00f827f20b306741c8505780aa08fa82ac5170969414e2c385830dcd0b5e10482d6a0a307f40c3429f853e36ea827c3e5025212e2826c697071d412e26684bf1c0941261f284b88f7715c4026859500de1e563e087158f4e1c523aac20b0afe08ea387c7950ea918e606a82bc8aeb15d431c833d0a4e089438787ba87230f241c8504787921a5c1c85045832a06f2821c5c501520a1a165c3cd059541062a68594a07f0b1c6fac6090c0a15126f9c207012609ca6f8cdf11bea11246f9503d8a9a0fa26fac44f1be337d42308df0a07736240798dcea0730f2431f8643072540de1e4863f0c860e3281ac207012e09ca3c4c7a70f113f9608e8031064213247f290339fc2050a392c7a70e4940c63c587278eea1c9a336c5890cd90aee2fb83c701aa0aea1e8c6ef07a11af605f80b90d7a016400f475d87c214641ff41138fd61d72086c11303ae0432817d02f0ab215547d0502f9d3e1544750502d9cd6091c76244bd826612f21a0c3c5068140ae3898784a0170f04805502987c2016c07583fea04f0d143365025803e058c1758350a047027c21c5021832e064c21c501f8eee40763fa87548f2f1e543cb46938d261a442a2501b81be0442066ce711d92091c6c840c98192003c066423d841608f280cc09f087519b6105866ca02f3d0c2258f369b53368c6d7844b1b51405634a86b8a02717dc30c447d8a3203ac23e5011813e10f2807c55d0b72179a806c77d0f5f1ec43d7500b83f60f52804c03d0246007a803c3c90d3e17ec37350058c9a04cc17941c18c7a19aa0dfc1bf03a60702801c30d09a2046c0a250018a9e08627ffc2471ffb085c7fdc06d0fdb1cdc389c7ed0e253fe6300862c9fef0c7414d821a9feb01340374ff38d2e1b9a7f8c255042d3fbe38187829fdb080c18e828d04351f6e06181b3036a07ba3e2c7db0f893fae0b9816703dd3fa6310861d0dcd3f9e32586a105e93f962ac832104353f8e0a28fe18e761c8e3e387229fbf17fc3164fd58c020b2a7e9c68b0eca1fd43ee4fcd8d2a1382386c09d018518c61f1870c8c5718ac36886308e1b1714054843a8e0f152c38987150e0e1c343ea87c10cba148c2ca45218a8a183431f86e6824b14842c94123824a048c0f747419faa1d02078c0f11fa63f3223ec60b08f93f761e682c89f6f146430584808d7b06cc0da80b903de048c7db46bb8d761b3435e4fb78416031400f81b3036a3eda7e1c20f064e3f0a7edc16106de061a3a3c51908f91c3e38787468e8b1d143c8c7a70f213f6636586190fe61e563fa87c88f1b1fac3ca47038e061e327ebc78d1fab1fac3de4fcb87be3f2a7e9c027082639c23a6c7eb0e993f462b883f49f9f16543dfc7070f7d1d8e1ef83ec8e131c243b1478f8e0e1e3a7e6c029004e39aa3a1c7ed0e853f2e2b383ec858b0f341624fc98de21a1a3b0c7eb0e811d3e3b087db0e9d3f1e09481568e371eb42f6c7cf0e3517a62f6852b0bd1058e0b28163003d05760af815d003d2b6634a819709c12b3606a80fa93cb18b42ae862e8cdb018411f43d387820f4a334c66d0a5a19a24e8c9e506ce0d641b289d093cb2b64566835b13c92b661ae8369139528e66e6829d1dd50a5e6dd8e77052e3982517ca3907520e545178a3109ce28b251ccfc715b20e7451c84e714752b6656d84e715b13f1e51a8fc5873a2b5a7e1c1270c860bca7e0c1d503ba06f27bcc193032e10f27b8cfc11ef211947b84fc188a611347ba4fbb83ae077c0de42178406085a74ac20b0a660ba41204e8f9d1e3a547dd4f539ea63f0417d830f1d053f067ab82fd1d213a567e08e9505fa3d62747ce8f06260bec1878e869f7b3ef4189830f1cf13f0618083171cf93efe734830b1de53eee7dd8e8f9d1e0c1c18e8e7a9d1f3a3c1818f549f7b399c18e8f109f773a247a8830b1edd3d4e7a98e8b06063da27dcc0591f6f01740f74fb58da61b340d084e09f6700fc1f64db3807a055a6a4cfb31a92008c0138db29a933ecc6ad802d1a913ece012802b0062352a7d8c295053639827d7c1fb07a1) (q (ReplayFast.packedGroup 6 0x125c2478b22921b247c245890ca2ef182c075847ea2eb0a3c5fe51739cd237441478edea2e3101c2028266a2df0be48ac8e8ea2db02748b5c5bb050942ee0fd90baa2cf459c48f8491124545a60ca904ca2cf124c24a8b46a2cb190c335516383ee0aec37c901d0eee0f5288dc7b52235449e37b81f9224d4586073823105953ed63668fb48e5f1cbc07c515f8ac6199a8a9c60b22a5457616281e506a9456e20484808f330c2c6cb446d88da1e643d65159824e0bba8abced7059545561f283e309bd454e07582caa2a306540dd514f88fa150c83c514d833607ba8a5c6cd0da2138c8a4c1df0e8d450636786d122811c3601e870ca28f00f4061514584ee3f728a1c3c30ede1c2c1c18159059e0d4287ac227058e0b1436f90f4a283089c16590f583ca0d4a7dac1a121ea3ed289fc27520f303ac83c47858f7e1e1289ec21d0b1a09aa89dc03f07d944261e49108807300e4028801ea273077c08851378bc2032289ac5e10c5944ce1fd847aa263036c0875017a02e3c9a897c52b0a7219aa890c27b224144b61fd847e9ddf398c14d8eee8e371c6c87c512b83fa06f2894c0d701f143b687683e8a24f17d406b8ffea24b3d0c14d8e70a24707f40db4ff98dfa17847fc512185ce007a88fc1910326007a88ec19903dd1cbe2f6872ea2371f2430b5119832a411a88bc6cf0dae1ae288ac6ef07364352889cdd30892375a888c6fd0bc24052887c2711dbd4436214910b8bf211b2884c69b071e191e32386e6a20f065c882c1fd0375440e2ca91018f7e1cda87fc46308a23c92560c5c305112ad656084f9156943f606a85f71ffd43ee13a90d103be411a87cc0d501f143de36c8390a1eb40141c750f38b760a0a878c14f0292007a302c2c50596181414350ef843243b639f878a8e33407438c50df8116080486f90eb83ca061a040c081017a0432874c16306a5439e35084e4a1cb169c31750e38bbe1512870c0bd016e007a86fc08b21bb080408450db82c20d4286cc0d521a9435e01e80c4a1ab0f4c85e80f8a1a7037408850d184ea3f72867c5a70c5543360b08352a197023484450c980aa08f2863c0e108fe18bc208c411022143162bf823ca153065c27146c1a152185a30dc1a10d42138a30ac61b0d821852861d0bb21831df43d7851aa17f1be41e950bd8e3a1df23a9c0df1fb90a8e1e982a30ea61dea85dc6fb07a542e63d7875aa16f037c85050b58f8e1862859c0372163027c06550af88ae374a856c69509c51f4e3bf87d2a1571c043c150a9a14a146a853c5f50c3142963d787d0a147037c13a90a18c023f7283cc60b1fb9416e2fc82bca07f02ac2e382aaa07b03ec38f8618a04b093c73a50039e1e3c0c2328dce80a70ffc212405180a2014c0f750018aba16a23dbc1d10f6d3ffe07c86170e3f1c7c3e94fed8bfe11fa7f2c55d20d53f462628e1c9f5f127c3154acd8c020b1a3fcc1330c9a0bd23fbc00d002e055a3fac20f20b51af601e86bc8fb700f43ed457587964092164c20b0591081610285748fe70f3481f47ef804e3ffa3f5c51720f11f8e014903c853f0a6c14f4639878e18e21e8c3c107a11f5e1018fe48f9f0f647e847cd8ab23fb23d8c20320011e9e019900285a7082416942138406084a1eac3c107a909ce103827288630f6c218479b83ee2b321f8c3d907e10fde1ec83f686870f141a14225840a0892110c2050441088e1028222857b0f1c15e42b9878e0ae219fc3c5067d08661018218842b080c10a421b8406086a16cc20905b10b5610482d48f030f047d743cf87820f3a256c3dd09590fce1ec83f287eb0f641fa44a987ba12a2258c3dd096112ae1ee84aa88db1454236472d8f021cb23bfc7810efd1db63c0876c8e3f1e0438f41d18f620742394c7b10e511dd63d8879a8e3b1ec438e473f8eea1cfa38bc7750e2d002e3d3800a8f8f1f3c3e647998f9e1e623acc7cf0eb11d4e3e787528e931f3c3a447a18fc61e823a8c7ef0ea11ed63fa87b48e171fd4385476f8fea1dba3b2c7f50ec91ee63e387d68ee71f1c3b947338fd61cca380c7eb0e011e763f5879c8d971fe436547b78fee1b2a3dac7f30d95149e3db85268e671ed429347318f72149a0e8c73103a11cbe39781d08e5b1ccc0e8472b8e5a0742385c72b03a1002e385800a8e0b1c1400547018e02002a7fbc2030aa23fda84fc0410ec50e0e1e18382870b0f0c1c244d38a26134a26ac51309a912be1ee84ae87db0f7c1f650818a2e4202838c3c920e13f3628b8fcca0af082c82b4fb387be3eca826c3c9209941761f2905ca04f1624813500b8df6402a81ac5b3206940861f19020a0470f8c81144bd8c9a12f2808c3e320213f9e1078fe6a0330f8c80c42c7879a0b1a166c3cd0599120628c8480850308341404285841a0a12141c20d050541fe1f18fb289bb145c26e443f87c610fa21cc3e3087110de1f1843688f7146423d44798a3211e223fc51908fd0d3e1e5834e86a70f2c1a9435587960d5225ac3e509690e4e1e48392871b0f241c6438b87920e2a11fc20b047d08ee105823a8483082c1204287841a0a1a177c20f05dd0bce10782f2896f0f9425b4239841608e21a6c3cb06990d461e5835085ef083c17b42f1841e0bc217ac20f05e90a26106828887ff0f841ff443b87c610ea21ec3e3087912ee1f284ba89cb145c27244e18a2e) (ReplayFast.packedGroup 6 0xd45be8bd304321cf43c483e90ae2164c2668c2f00162df45e98bfd006a086439e87150e6a1c0c5c08ff517b6329465983291725329630783cb079a329402a82410a5214c42f3845507960f3402a82410a62477c6764d2387920f2c68cc12705ed33b637281eb0892118c676842108fe40646914ced97822e141534ca5889209b43e74c4d86be2b4260ac5b920312e065fe8b7d17a6477c5c08c151a3233b468f91df195e32ac55a8681199205f46528be8982b30546268c8e994b13447064c4d989a32cc6524d1b806a346c10c4ca5806a0f2c1ba824304321cf438a878907d23fd45c984d11949313601a8ab5189a34fc685c04d1a1534fe5c9868116dd313604891a8982b33f46838c1516ee32cc661868115692e066388b8116fa2f4c3288c4d1a63046c2668eda997700c4128919897032df45e98c71170232ec647804d006a342e12a9198997719446268bd323be2fa45dd8c5502fa477c6648cdd07920f2c1bc8a95151a32d61b08ab4977747141528b85177611346854b81a3be323c63b8c711702090c12991a916de32960be8b589703309401a83d70ac6080c36e81e107960f3410c87350e0619ac29986330a721904120873309c2011400a805507ea10f42158b80982b0954013804d2331300e29c866697a70be46578bd3181e30546524bd3996a0be46578c031976301c0be8bd3060a302a693c641209d32ee17d8c0a996b0be46938c4d06060c2417e8cbf02fa2f8a659c25d235131366578cbb196a3134121825523522db2626cc4d006a32cc10b4c4d85164714626828d194132ce2b1873d0f120fa43358641097e32ca694c3cb06e9349e17c8caf0616318268dc7370f7e46d2687d0ed04312d4e1e483cb079a08e411d801716a532de60d8218995f0f241e583cd18bf0bc4177853318b7005c1204c5787920f2c68391c3194930ae04e828896fb31c42308c948f9f477c1e583cd047208ec8d48045002a14c45be8b81087611a43e74c25a3be0f2c1e6856b0ae2090402a8b7c983700a45c54c158606335a5f7c04d171f1e2c38b806e971701340494b8587920f342b0c5c501520a22104c093042d002e61791df07920f2c1e6800b0a52151c295852d0ac2159c2b2823b0482090c0228015002e015414482f7170a2e2c68f8d43197630ac6a28c5f07b215c410480270b5e0a4410b87350e6618ec8248d3a97170f241e582f7079a0a245c58cab180632d46268cb707b215c410180270b5e0a4410b87350e6618d46574b8b8dca07ac5c78b8b1a7e104c23f8d31087611146934b8b87b218dc10483c9079a0a242b88bef0e061ccc5c587cf18b611a42d6843b18ad2fbe39a87bd0b262fbc61284130c22306a5f7c02706161ec25c5c57107b22e2a5c7c6e503d6343c68d841308fe10ec2228d0a97171c0c39987cf0b6616bc234843b1a512e165c98b8f16fa2e2c5ae8b6516da16bc1ec857104060a4431b830b0e661cd410a4b538a660bda005c00b185d0f6e2a791030f6102562ac830b0431024e3f6806e8017024c8ef83c90dca07ac1e583cd0ec6003400780110042010401d803f0472090412185310a66167c144800b0876104c23f400b87920f2c17b8b5300160f6c04a8bef170a3054687c4131a1d2e162098b8497df104c5f74c15982a104c60d4c15809a0f241e582f704063054380811d023632be8248cb2982b1c4439a806d0162467c10b83090a9e32d2049d1df07921b940f583cb079a120c23f8763001a003c0088021008200ec01f82390482090c29885330b3e0a2421d82f716a6111c005cbed1a16315c5c08c15195e0f64103828f01260134184811b0016467a5a9cbc7172e2eec5d58bc116a62e6c5d183d904120c2408d804d012e1ec4005c00b0e79477e1e583cd23bb16240308240a3b714c48ecc015048140462dc9010a3af005406251d58552032a237c46f0c61474e876821a87e315c41f851d18ace3eca8e7c6410cc947361e483cb239704cc32682f6a39316e42f247c58ac23eca2eac7c50ba9471e24e8110a3730f241e691b8a38b0f241e690f2a387190c17851c187322a728dfc55f0cd51dae3b5918ca37b15948d851bb92ae25541cd8960a373027414043f78ae201341fb51b7812209a27f0c03102863f8410c51b58ae241028d9c567236300ec3b151af8c6e19728d6c9c106be2a7a8d5c64120b946a61e583cd234f015411c51a58bee185a7f6c49d1fd9468e1d683d087870f0c34787b4a1ab1be40fb90d4a343083410582c68c8f192c3234e3d9c7a3e041908e8aa28b007c76b9144a33f00c4109519d8b761792885c0d92215466e36786df0c5111b60fc80d708da146a8ccc06f232f1fb410c519583421a84270519381b6037400f519180fe01d400f50bda17a0f528c7c67906a9463633a815b0685462e1288e74a313156c1f451879cee094c7a547ab9b123c3412a8e668c271eac3d687e10f8e1a2c3638612a30b058c00f82dd06a1402604e820d2011460e20f826ca303373c14e8e66a14f1644853517f8ce21a1a098c191036d04b6098812d03dd45f62e885cd14bd45ee27f850109d226328bcc1bd208a064c143512d89fe140427c8986964f003400a80ca96470f240ca81ee963703a42ff912c93cb06541c8469f8d9a1a6c34f89e50a89248e58d848d122924364868b4712461234593490d921a))) (q (q (ReplayFast.packedGroup 6 0x31728f2cfe308a7114c64c8bdf23a631d42268c8088a7114c64042238ae6012c12782229fe3153c7f84d1d9a3a41546214c138b760a1a5f5c5730ae22fec82a8c1297af14642b9857117ae41545f54d0d8a3215cc2b88c3d20aa34328f1c5190ae615c461c905519e1348628c8c4520aa34828f0c12705e92b9e26b8ae6a3bf190c093832705e933366708303187a333465883451f852e8e2ad8ba28aef06a44ac404f809e15dc1fa47a193c21a2a395c7a10e55015e02b875c8ca714a432951db8156076c0f18517026e06ac0dc84d7098626028e9c565213d470e28b8519087210dc00d8539097546d628b85190152171421f51a98c860bd28ccc0f31185445628b8519087210dc007852b0ec5444e28b9032a2071be42fa81f7091e42d685a83d4a14b429430c50b5a16a1dea820c517208143fe3209042a08304a425b503387ca12f27f9c32104312efe5df905517413f8e28b85191d2b16e421b4d6b930e13ac4c04d5f8d4206841c84d53a1fe444a6a2c20b04c9350e24c847e9a7f1bf47f94d3b86e20d4a698c12d2091348e1a28e9505e5345668a830b061a356a68acd5f064235aa67ec29919f9341e34a84dc9a0316ec2f34cfd863606a47f1821a99ef16e421d4ced850a14c411e4cdd8b8a10f266bc54917a6440410b4cc9830605c40f74cc3832e1392612c571009a0fd25e5c345047d2f1e2b88594978b0d141794bb18dae1b3c5d7c6630d692e8e01a821a972700b40138d52951b09ec0ce838a8a4b0c9c8b242d5807a055c169c01b019500265d5800905fa0b4a004cbb102fa2a3401a855b04361cd43a6811300122e8c5c9876100162ebc19b824505aa0b5c319863b209e2f1216ac20d0016001c0908225178a15ac2b983e50c822f1c2af8545089616ec5e5400980160de4004833705a705f45d7400985aa0b4c292800904e52fce210826297c3006c0634bd98ab218dc10c8b9785ae044c39a4ae7824218ec25741a798d22ff45bb81a7176a2eac5cb80350ab60c0c546821b0e7a1c9408d81ad099a0512546c28b051a0a6c5d191c51795069e5fe8b7718e22a34195833118c219440d384cd17b52b1e2dc85ea834f0be42ad803517b6069c563821b051646e46234ac782360be439e8725035a05120d3c11b06ae0be42ad803500160f241e5828d06f2086c5638ad70e7a0cf43928145034e315c5734a8d87922a345f98be106062a5c1bc8bd897e7156c01a83c906362a5c54f839723a52a3654684cd17c12a3654684cd17b104f639e872502792fb61cd8a1497b32f645c28c2517da112c5f94a8d8606156c01a828d04361cf43928bdb06f20f241e58a8d00160cf419b811b09a20f2454a813d156a069c62b4cb38efe1fa262bc6f50d0e1fa43bf83d498ab0ecc51947d98fb2197a628c52b0a7219925f2c1f722292dde5fe91cd059e002c62a855b0ab215545da8cf718ae341c68082f9064a0c9c6128cc319ae2f94628824500622ddc146919f0e7a1c942618142995f00540634cab8022006c0624c778096091c8cc4c5598aa2f6c63b8c71239a32ac2638c889957002c01a8245062a343a5bbc11516ed31de6388c5517b631dc5d24ca587920f2c6524c7799560c8463b4cab87920f2c64d8c65194b190c19282f098ef00d48e68ca5043631dc6444ca5851646e4623828d18d131de264811d20653156638817b07960f248ac832305f23f0c8e68c55193613146444c55806a343c0058245048e2dba617c6810cb930961e483cd0b7630aa607c29d042d2fa62b8804d0b2601b424783f497a715c45e0c6110b252eee03687950b252e4e5d18b8517811db62b885928d971904824411f87920f34398400b985e0f2c1e6800b023e1d5413086cb18e21db401a802916b91db63b68bfc971f188c807476d8eda0be418782fd195e32823b6c55b07960f342bf8241008a1d5412182610ed92e0629c828896ef04741e483cb239a0bdc3218d3a96e7079c0ec818696db40ac1f44b65806a43b410b4b5180520fa4815806c8f9f155c18b87c3806a343a3b6c2190e7a1c540378b668e630ac415385bb05111b2e1e583cd0eaa097c632467f8f221cc233ec25700522e3a329c5310bd516c61e483cb079a0a0c8ed8280823f002c08f85b10a9e153460745b199fa156c611411f823e323a1dfc5310bc9047e617800b17fa080c5c08b7d17a61f0c67683d7006a1f3c10c87350e7a1cdc08987150f121efc5b287e309a213145b68b732082164c33e867f0ca61ccc2f88ff506ae30bc8ef83bf16a22eec5f48c55064616c46558cdd0d960de43b682d905aa047c1a14b73a3be15c463b4b6d806a19448ef8b6d0ae234548e6832c96db41043408ff519912d965c0865107960f345b38055196609042998b588f9f00d41eb820307920f2c1e6824304aa08e411d91a916a6309400a853116da0a2431b8b6516e61cd438187330b661f3a5b9c3c9079a0a245b287cd16e52d661998d2306591f0e617800b17fa2e045be8bd316b232943e1873f0432085401a828b238a31441468cd696b3090c129825523522d4c5b78b9316ee2db41948d3116b132966528cec9a3f158c33285390bc933b60058c70994b30bc0058bfd17022df45e991df006a086439e873b0f121dcc1f48ca51a3e2eec62a84cd17d20c9c6558cdd06f20a34283850507793296617800b17fa) (ReplayFast.packedGroup 6 0x163c2a784ad188a05f461a82530d02346c61c841b04d227da2c7c58f17d631122c7c1e90dc205f461a835305fa32c221fc4ad07be163c21f8c390a9a10bc1f4878b0e2e3b6c5fd8315186a06145b18bf71fe912f68d68a90887f10fc62083df095a145c28c8413187e445461e846b09ae2c5221fc3df026e12b40f486e10a2e14641f284a3097a0d542d58c390826106c61f9043096e418c29c801b06ae10fc61e846b16262b3c33a815b0ed6134a2d5c51707ca12f4619858f07be153487f8c45061a3b6a2c7c517023a046c6209033186510be01a8bfa8857097402443df87be163c215842f0636336c87f84c719cd10be215858f0062153c1ef84ad085e16ac6858b7a8b5743fc018854f098e342c5c4442f885643fc2c780310a9e011c28c842f098e0614668825304321cdc3df85930842024469785278922121c4f5442f885643fc1ef84c319f510ae1ef8c750b1e00c42a7820307be04dc25683d9008e145c28c84d117f231141f284bd096e410c65e81150036005c29986330a720c2421f8d2d08560b5c19a823f085e02445ca442f8a9e080c1ec804d0db61cd438187010e6610bc612442b8e12149c198842a8b1f0f7c2c78c1109a230b22c7c58f21fe30822c7c3df098e30421efc3df0a5a410c2b3858e87bf46c425683df0826130c6108b891a5e0954013804d00de1c443818c2508d64454692458f899e130c69e43df87be145c28c84bd21fe12dc821801b0a7210fc20984cf185a2e5465e8d2d1a6e153c12a8027061211ac10c856b984a1e4439e4523804a3fd2256c51918f64154618418d8b5616b468e8c3c80af049c0ab4049868a0dd2023c56b0ae615c40238b7f00ae12b45ef8523009206340be8c588a4715ac2b98571008e2dfc02b8ca900ae3172256c5730ae2011c5bf858f0ad630ec3af8309062a01246178c58831b163c17e875e808f163c2b88573008e34843af831d186e337a024c519177d011e2b88573180205f45eb8b4f23c600a45a6856f0a3a148c28690ff0eba131c08e83e90f061e2c3ce87270e2e12b4257813f031a011c12a875e808f01cc03781f10092011c39584d4980315c42b9858f03d21b8428c8c59180234846568bdf0ebe0bf464f905506a632c67e18c32995b01946654b4f8ae215cc2018b4f1953316464fc58f0ae21d7c1878cde9803163c18b875e969f3004201858f05f215c42b98b4f1a42159c3358643195a0c1466f4b4f8b1e15c418f8cde8b1f15c42c791e3080631ea36dc2550431163e2b885731952163c26884c71a4243fc3ae458f995215c42b9851d0a32163c82a8e0d1866444c3ae811d1db5163e65480330a3a1b6c2b88573169e34841f4878b0e7e38346568325156a163c10c875e969f32a40198c9f0ebd2d3628c8b4f20aa2d3264fc51d0a46327a654cc010db5327e84283e90b1e43ba62ecc3b185f097402a8bca977f32b482a8c328db732c466586da8ebb146462090551a2d1b6e3ae8ca90db61b4c2c68bdf064e19a411086b88ebb15cc2b88c5919622dfc12b8ca9222614742b5858d1a421a046668437177e1d7c0138219193e1cf439d8c5d0e2a1ee489d875d185e478c2628d16999b32c4665c13720c532c6654817b17ae106c8f191130ae2103c68b8cb1023a147476d4cc784a60862617c51d0a4630ba658c5710ae6131c26491e323663482654cca903d21b841a885710ae615ac831840f1876024482b4ca983d21b841a885730ae2316428e856b0b1a1d7c129817b16fe009c10c873d0e2a1d7461d806f008a09b411f475d8eba01140374b7f8a322dfc82a8b62993f15c428e82190e6e1efc2cc8611193e478c20184131a25327e28b85190896408c6864c378a32415461b4c598a32332c82a8c34977f14645df4093804e024a600c17d17bd2fde124825516c52fae18e8c3693e314e429685ea8ebf14645f5422184423002216c09d050908862168c930a9e2f7c21b851715522ea480889f10ebe34346798035097e0fa43c1878b0ec21cfc5fb8ccd19c20924181821719620a2c1468fc318b20cd42dd809d04420a125fbc30f19c10886159822093e341040be8cd1061e339a3afcbdf1926145c26b875f08422dac0be826d13e213e44fe4b6b84aa2daa3afcaa9085a2f7c2b181e90dc21464292817d06a205ec212905504d227446608303193d1d0e38b8792885b34e45fb842d17be324c84e854f208207a437091e319f630e40be8353198e3f0c654863b02420cdc16b875f0e121d0c39d8225000208625fbc51920aa34e42168bdf086e2fdc84e8cf1192605ec5bd8425004e478c2a7851904321cf439b87150f7e164c30784a1020a3fd45bd4d39885a324c2a78bdf208210dc28b803517520864808873d0f120fa425f84491a492aa684e8bde885b2f7c649825304aa319c0bc8b6a8857145c28c842d08562aa268ec5170a32027c21f4c4b9902113c64c4bf7a13a2ee2229c413178510de2298fe317be427c61484531926479462591e917ee317421b91c31a71317628c85730ae2347221bcdf3236a31742a782030a2e14646a385ab086d37ce8da8c5d005a153c39a82171fe2094c5c8817919a9351e1ee874d0e6637cc31d863506ee32e48ef8d46a3d3427c5ef51e7868a08e23f7c04b0fdd427e22985170a3210dc2958465213e31d2625c453236a312a62ec29d051e)) (q (ReplayFast.packedGroup 6 0x2bdc2468b08981b08046064c299c92132c72c4c218dd6195c3434c19983228a41ac8a3e983f00946b84c1986ba0d9c511478183f61e02608c12705e530066008c0f83ca04223c0c6fb21821e023cac79500d9303630680e11813126c0884a4d9432293c32b8a4c980b0244136447188e218c2600c52b0a521b945ec810908d6037c3064bfb88c2113c74b4bf98b9a26ca5fbc0df05892fb632b83671edd2f4e5e98a3397da0eb41ca8a3297db28ac1d08a4097d7037c0ff811097bf02740634a5f8cb6196452f4bd983a6077c0844bd7872227940ce80ca97a728845f68a12978300dc0634bbf83fe06da5dac9af0ba628125d9c47120312eb64f383bb125d2ea60ff8108974326cc49383b313452e7e3ee8686972f02941424b958a5a14a41a28bcb002e0bda5c9c19102691af610586bc9723153476d4b89a1fe34c234fd1a1228915d636c869e8a7f14fc2ba400996ee00225c1c54917812dfe1858bd888db12342364b7b862a32ea5bac48f224d2dae0fb90d88e6715e439941e3825e078a36dc54f0db52d8e0168c0e8b5700c42d54b618a9a42525abc3c91a7d2d4606c910c969f07dc87c472b82ca1caa5a6c0271fe12c6e0b08d3a963317fc6a147e3806a2e4a1ebc3d70fc51e0637d8780962b0a948b64b1381c23fb2573c49916352b6628b8ad8959f074c0ef810e95532aa4567888d073220b2567c39b07662082554c87f11360e9c41149df807e42c2302c6050501244e09181568fd7153401a8cc68f8315e42bd86e68f23190c192866a868319cc1a0476b84ea357a3afc09d01323f723aec19709c11cce2da855d0a89016e02d81ee8e5708b41a947278f561c2612b918a8e0307fc06e81ee8dc31b8418483211ec11b8672a830b1c691b4e369830b06123932369ce3306423d72319c6331ec60c8471b463386160c2472c45ad801609241228cd2801300245da458f8016091c5b341e383c60784256c64705e911ae28c80e103dd10fe10583e10b121a4a21bc461089e3e0a215c395073225721efc6030a89088632186648407027414341ed84021fac8c881e98a2e45320edc69705b60e3c0ee834c831b07f486f808b017602d40ae818682170a940634049864a0bca023c6430ccd00ae0158c75009212b437186d30a3216340c6804d15520f7c0128413008e171c2a4862702162f4c30887c116322cd438a848d00d9042e2098c86808f2aa4209818d004a0f7c2b391b3009243fc0238d2f183e34d408e854f22762f0c67e8ce2808f0f7c25681ed03b63ecc085804708d644546404047808e14646128b17120e1c0c07984970f7a2e7c2a78592831b2aa487f91b31712159c3b1803f16ae44548ed8b82827f27a44f9848b13e902b66b58982809300ac02480ad17be05f463340ad80560f7c056813f23a2304209fc02b04aa04fc8e88b7a827f46cc63a40ad815a153c12a803121fe04fc8d98cfb19b62ee408e8cfc827f2e2408e81e8815b076c0f18137036e07b46088c0d173e46cc0d48b610826042c8cc8c1e8093094c12b8c1123662d82015c58d0a9a10fc2c78049015a094c6068b9f086e00ac0d483df023a0c4484940ad8092163c21f84ad0a9a16340c68437027e2e7c5d980ad006a0c3c65b418d8a9a0f7c019811d07d21e2c393873f0b5630345cf83110b5904fe2c6843704422e7c5d98bcf006a0a6c2108cd7178502b62a6858d16ae2d8421b802b0b560f7c87640498b1e319c0be8bdf023a0f7c0568243087e063409f8325009104fe019854d07d21e2c3938edb027e31b40d48305175907a65ba8cfd16ad02b663381e9006a15340c6817d17be0f7c1f4878b0e7e086418d8309015a2dd417c842a815b07a401a854d095a05f45ef83df07d21e2c39f82170f06163c08e8203087e0f640268b510e0202b45d441e9887e2e7c0f48c088b5b06a40a241e9895a15342c6843700560f7c1f4878b0e2e06140f445ab862a086221fc43f0b1f43fc646443f895a1634230843f17be08840be8c2919aa094c2d5830f19d110fe2308c99087e145c8088632887f145c80884610b5a10fc019854d07be0fa43c1879d031a094c5b58c8118ce2b9c215c42b18c510fe01984ad0a9a0f7c1f4878b0e7e1c9c0c685170dc240442c7843f0c660c5418d8bef198210ac5ba46e1895a153401983df07d21e2c39f818d1852086418a830917de335465c842b172118ce2248c188b1f04742c745ad88c212b42a682f90b5a090c2d583df006604741f4878b0e4e1cfc2c7c1450432163a2d5c54d0b1a2f7c1108c29006a086439e871502f616aa2d6c2f908c212b42a685170b1a16b45ef822102fa0c9c6148cd5197200d412989df0c76048410c8d1b06c22e5a2d6c2f90a9a0f7c019811d07d21e2c3938145035a31b22d5cff51721163e0d68c0c887f10fc602831b194510fe1848305181910be58c8b35091a244a0f4cff516c1063625683d9008e07a4370858d087e10dc5ef8ba117f64104101854f1882163c2d585ad02fa30d41a982531f8630cc31d8633187210bc110821918861cd40c687328c67163421f8bdf086e2e848208c410b5647442d6c4c1188916ae2d5843f17be2fec2c7854f02fa30d412985ad187210bc68745ad8b1a10fc5fd8bdf02fa30d4129843717421b8c3698413227646cc61f8627188609a430889f48b57163421f8bdf17f6) (ReplayFast.packedGroup 6 0x3b046c482471ccd46d67a182911dc946667748f1d051a39d26c7c54f0fdd1c5e1b7816121b60c9c83946e3a3321b8c6c684491b1d1b8e3718717205a33cc73547178052153403587170e261e2c39b83e9169a412a8cccf3b08923caa763c4411cdd34c63318d309c0f1b6436886b5175e34c6330906e93af278c499839913ad2a6e1608e0680d3009c03446e3809a012c76345798062358229ac553205d14868da8974831b06343718d6a831b022c0c680df23310636621808b06e615e410086e30a6a2a6c7b7818d23ca107c0868ac50a4234c28f2c08b19a1475e7d891d68ad3198c2b451e3888a115c79251db9dc20a447354fb19f623bac1468e76a3af3b7c78f82911cd13e0e7c18f18a38714d424d83e0a36b2b6c1d18a3aa36304b425b51ad8aaa1fba8d1c013003a032a371c6e301be022c8ccd089232f107c668518b8df20f528bfcddb0d02377a8aec673067d303679b84491e4d185e37c86168dc7303430f861d0bfe17f437286e322ba023c0e98ac5021a1c048b6d13b00a5457660685e10c3e1874047915c9fa33f447124c0d8b6a022c1b9857918194306860900aa2bb099c136810d06da2c9c6f9514d8dee1b028a2c1fb21871bec8615127a24e25ac1cb8942a2731f4c85f5127875e0e6451843858d8a0e12689d0711a264132698c1871c6634c27c1c45508863e0a88ad11507360ecc4b5511595da0e644c950c984ea0b8c8384af185ee0cc24ccc2750551182630489990cc2427a327c1290c9d266636c86d10d6a2ebc3308df492df26641cd83b312dd26664cc839915e13fc654d90c89f2f02141364383a22a468a1a0c6e50dc616fc1448ff1014207ba0e4c34103920e0a6f8cdf108a2119c2318f96a22b32cc6105113841a0a9a886c905077223c287fc52d219143e633083309ffb0e7c1d0897a8ed31bd47fe47598eb21da2877c09d05512c862448b20a1bf32cc8bf50d986363952867c7dd184143262da85e4995307e465450b18122099a71dce3b1ea20c24744509f8b6a425e2f18544a12b124448150938122334271bc6d91c6e17845d7906e8f431bcc3d0508582a2414283bc151066523e647c83ad076622fa47cc8c9075623e2290c6e50db21b8c36886df05521ad4106866107be16fc290506380260074062504387f6018a820c00d23ad3ff63758b0c951b0b6c5464ffb8ac61792754c6e50dc63aa483b8ff1814a3aa27b7c5370a7a18321f0c3e11edd3fb64ba8adb074e2c327e9c58107fd3dc632182f29edf0f8c29a8add81c211ea29dc53b15462b741cf89769ec71bcc37a8b089ec303740314f5d804e3ff27aac55516f53aa62df82889d4b07fc05f8108981f07546074a9b8a522a6a742c3051ea93a065878977074e2b72726cf6f1c760c347a84e378cc23842687c20f0a8a0bac8704bed872a0eac1d68970958b07546874a9b8a5618324afcac50766257a533c3ad17d9251e4a383b314cd14ee29d895f07322a6a29dc3ab072a25b229ac5350a7537ce37286d90dc61b446f945bd8b7a10ea719c6e50dc6383604d809903dd2346249848511a1381e2df82849c0302940f74df3a0a60902697c15d1a5e007a2bcc5790b0609aa6f1c15302a2032a6ccc1fd02a20dcc83081bb010a01e40c88193003e083c1954d778366032a6b5c49f219d074e0e991389a8f0b6c82681dd06a1350e0ef83928e8716343a14d3f82b20d52604c0e1011e302269ec357069d34ee1ab82629a73198435b47a1995219c43d04d37841a082c107915c9a63054c0654d2f8296061a696c20b04c5336e1b78cda9a4b169c1364d2183f2123428d418d86e605440c643d183e60ecc1e88cb30d0d347629985390c19346e36c8d178da21ada49ec93d12760e64509493d87560e5449e4d1586a20d3c0b2823c972f0e345cb838e9a2706741424d0f83ca044250bc485142d14ee29d860c9a1b16042124d0b8416083c1a74cfd8af216a267dc08f04d933ce0138ffb169933c62da85e687bf181c1ef46878dd61954343493f877224fa674c22900c5339e1ac857099c71b6436886b499c3083c1f2864d0a89337e20f826699b70b7c86d4cd785820d52346c20d04162fda344c68d0d7e1a2266ac6710d15334e1b8824099a30dcc1364ccda112109406e83fe9997127c663c08d0219330632c865713f132f605082849977196c55a4cb98cae19544e04cb7801a00540ff80ca9963127c2d0862a995b432484b4ca98de6146a651c01701d9319e210826c988702346334c3382b6134a3a1c06504cd18ce3198c3319463ada370c6e11d62380c1868e8280db1d0c036491d98862472651c30d06423a12382c7130e09327e27184dd0336412264cc6f70a3532362768b06986718cc70346d38da630ca643d055084931ee3b383428ae30eac3c04069a32e01a21edc57107b51e5602687950ed931b627f8a4e98cf038424d908898c73dc46f48de10896378a62ec1a1033212ea39cc6d90da21ae22eac5d50e7131667e9918c988b122c4d64c439a2a35941848d98988300c410b4baf8db21b445d74c3fa0aa40a41624c3d955a23dc2468abe9877235c4688c398916235261bc9ed090a27fa61ac05d047d30ce7528e01061a3a02618c09f018d2fee5fd8ea908923a7a617c061047930b601f80ca8e8315cc11187410b25247668a8d769217242c242891c95ef)))) (q (q (q (ReplayFast.packedGroup 6 0x199259fc3e30ac62d52575c19b003d2b7690f85448b672c7457584830b6611e45758b1d0b6617fc289850f15ba2cfa2d9cbcd0b6632742068403099633fa56ec5130a1e120c56e84951231336626e84df0db24522629c1a121cd2f260ef847a8d331a6434e8544976f17fc3a34aeb8b6632742418b1d248645dc5e484190a1e144c595845508b6117428385050982340c5db8989168233e458a91190972314c66c8aeb06f2329a5e4c5b3247e115422e8cff20fe2f22921c40d0806115467f523d81c211fa5e6c5130a1e2caa5dec0a708792e7601f809f01892e6628885130a1e2cf22d9c5b324792d562dc85448b6748fc3b18c9d007e010401d85b308ba2e745aa8bbd247516ce22e8b98886311745e640978a2a144404b85b30861490629885e6a47f48f422d8565192d2ef639a870307e2100c5de523d88aa31ca91dc3210db52c7628a85130a1e2c7291cc099013e1d1a1f8c5150a260fc22d5c2530b5548de2888513023a12aa1f9c04d07e548d639f8b4c8cfb012c33e5233892e123c55550e38bb2438a7dcc5bb0bd533760548cdc97c300445f04013802600740634e7f9f720902718ce7f06420c2c7184e7f9bfe0c3473f52318c8e0bc265dc655197548b6318922d0875191632486450dcd3a6e2608e9aa45f33dc318922d81c63f72915c57f047d48a631f863d0dcd437e0fb86f521be0f5282dc1f707620f4a09ac38f026a1a8434d84b481b3036482d407f840201fc05e909ea12f176c84b43ef87de1352913c22704c942f60fb90bca44b07dc06b86f90bea123c81e50bda17a03ea910c6f72441488e3638618a44307e424b851aa43f007421e50c78bfe127437e81ff218d3b2e0dc80738156069a038c4b309c90006039800100e137a66f48ecb04a6093472d45858b0a1b9a32dccc10cb53eae25f84cb1f5548760a78149079a3b5c0f7819321e1486e8d0801f1dae0154165465b956a27dc32d8a06859b082c166521983ee367a674c07919d1485e1d083ad15ad48560fb83d2a42742f407c521182c2061a907c031027a0862906cf27099a388a7e2cfc5241a28641ca8a2ca41b0ea41cb8a969f8b28d47e28a9e9cb339647cf520b899a3ca2904c64305ed37a67868de91ccd43062cd85a10d25324e0fd90c08b471b64366862c8b3b16742d18692805700ac64941478ab6131c08e8fe08283051c0028140a40f157429885a8a40b0e6c4965203835606bc70d5115925e279c1d389d2932f0e6c4cb4feda22a3fb2900c4d1199941666ed828f1dd13dfe13d90589d6b156c75a45358b8e14d23b4c6f30ed13d8e3788f628db7009c36d4b638aaa2d8a66dc67719b53dd634a90a8985f16246174ecb9d96091473a4de984923b026f0cde91eea115c22f8de09eeb37942328f729bd33dfc7ba84591bd147fe7848f0308b2373a8fecf0923f711547814e8d820a18aa51cc45508863c9214bc2971d1a28e41478ddc944b289410f8a0a8033023400c50c9a19237d28fcce71199a3c9a8fbc55d0bcd47be2c88b36a3db01546be506989ea14045964c45988a26ba537ca6f14e60e644a54e599f56131c72c4e059c0a47b47044e05898a13447024fd1a3de3f448344c3788ba118c79345278a4e30da8e1d1c31c56132c70e51c3899e133479751279ce23d041248ec8980339a41248ec28033300400c90ed893e0432855c361139936066c0835f06d62b4a84fc0df02113b6e2c1823a9d5327241cc892a9803300475480190402303c889810920e6036c06e80df02a6470c69747d38fa6462a754cc0100320a9c0868edb0646444c6078f6f238608040848ea905c2464c20980429edf037c86e4edb8032303c5ec904d0402042406f8ea89b5736ac6c44d858a9e01340344d799b0a09346bc4d4d9aae09346a64ecf93463ade4d88361133d3a3614b82911471300660087389cbf3d2c6d8cd9504aa39da622cc451349148689385209b3f1f4c85f4d8196160d8c56549cf93c6273c1b08a008fa71f4c30b4d7ba10233da678c4cb097e36c2600ccf1003208046004d758aca33c26b1c20d0551345e0ae9072999b2e8c2ad803521d92ece2ab8eb68e2f0dac1b18a228dc709446bd401980321ce21f0c0972155006600c913b093e18742ff85fd1999063608e84c71db5006636886d90d72063468b8d1b19fa358c05e87630cc202dc14580ef0dca16d4152801917ee470c1f0849b0202041c2048bb31ede2e24371815d0652018c69743e184020f8200cc18d0cc21b7c1058583213e1c5c00c4d6d86660d141984d67804e01ac3f6821a9a1b39746868d751ace09346b64d0d9a1a094c1228d809a1b34346cf4e5d9b56095c12582511cbd36ae6d58e5d049e3a326d5c255048e3b3a6d4cda90882115c6d54eb58aa6153475a51f58a9e15542ad8f9ca3e7037c6564d639ac61ce26bec583047935967a784d11c51358e68b8cf09a1b09246be43e18dca074c562811108d6037c1f085b51a3a18347b787331a192ebe2f18bae9ac347cc6b08d63098a35928f9d1f309a2131c6d851f39b4e13246d251ed898e3aca32fc6370cbd40968128d9323da35a2812d1f3204a396a8f9c255048e3b2a8f8cd9304a635a28f7d1ef20d1388671084491c3947be26484d11e510b4e00882d2a3db09541248d7a9a2f1b643318d16a3d718d432f51e99d3637fc2648ea0a3cb) (ReplayFast.packedGroup 6 0x1a1442e86f9251e200c90a877d0ef61c743e388330416083415482a70b8e02ac24a86150e8603da419c85d10ce200c37c92150ef61f1c105820d10660aa460085c7092a1852342c65110ba1be4107820d20e2216c1ca839910ae206c434815106560d5c1b7837310b220cc33985910d0a1fa43bf900b10c54a3e05f9112a51b0834921528b82a20caa944c32d10ad16562ca82a8a16b068485a5131841e0834838508b811a422a03ac3e304024a2403a919121c244c2944c3e3021a422406e90e0a50f1bec85e4baf87c62eba942c3e30116345a941c60b0b7909862bf826120ad4a061c7838b0b8610b279bc1fb091617d479b51c781c2471a93fc09f21ad49f630f8625245149ee2ad854d1ce93036558849711e51f5e79f8f451c461f5c7384a3983ae077c0dd450994723032278c4f10a1213f45a25279874e2a926f6cded0356390a8aac1f503e607c448050b5841e08343508392a13f418c8894f8d9f1a0eb41d589869f1b2adc1d989589f1327cc498850313f13cde37c90b4995315742f24c938aae0fa245ac49721f91e6e37d8c92894b19d425247978bee1e5c30b46e39e6e1b8a38cc79b0e3218e2458c65906ce437a453c52503752296339835d0d0d228636b86b6905f006431643e3905e0f8c27f88a4905f14141f1c3e3114e22844179155116910de21b8f8d08923e22450c5010a0e22921f1c3e311411c16382806e8e37124c0fc8ca901621c6a252c4a51865228684f88a109f222c284fc4e909da22927ebcfd7178d416e0ff80bf213d40363bf83ce9a431bb482d900d1a4145f616d832a85b318ec16c50358df218627c7c44d1f1d3eb614c8ccc8e9f12548be42d982420de416c874f20693e060ca838a8963144c28884b097db3e045f6434f85b60d3c1a686d71f5949de2ad8216a4eb1b5c35a5273815603e281ec0d7091e17d42c8903ca4e30d2411f43e583f245321f1c3e307ca341a937c2db065949b60fc80fb0bda1eb4910526b8bfe11e28aac19722a922d628284ed11693ede0758fb6a4d307f40a881baa4cf06440a681baa4cb19b48a94a67934626cc4d88a67133947060fe8b229f030ecc8674beda19e2fb48e04e879f023ac41878f909c13382418e8e389c133a1c70483071bf53a1e182831f1d0d498e2b18e80a4c3191425d525f836e0654398525d8dfa194a92dc4e90a0213e44c0410f81c212740874e3189fe13e44fc4db59c6236d292cc5b50b6e1b9a1dfc529077d2d962ad8b64a4931804924511d857e447460948c9875e2322740cdf50a8a16ec7ee4aefa23e07fc0f7810f016a058a4cbc5b50b761d4a4b6ce81132e25b41d98aee932f0e644cb51f5a2a616f48fa49ed93da12344ff51f58c620b1a75ac64109753a7e8fa8eb51d3e152474e5257957e124c47b5255a2a618c2929c3b915c10a0e2dd8282a4a3122457a52238a72488a927c2210655493624489eaa497038406d843aa4931bf431752478ac60882877d0ef0561491636786df0c5d490e2f082a88507304c14180a105951f0e2ad87c29fa717fc7e9523f81c217fc24e8746a34b16ec1528202951f0d8c547508f8dfa423a61ac495234918de0b08c34822718dc1808112a12342440a0429f853e39dc14c8ddc9b6b36d4750522384f21fca3a2cc250e8a088a90fc23f0eaa01647ee5203969a09545c551bb8e06309271cce3906120c6c7ac4e399c8a0c0c71c465b85f2196a8bec1f1015e43f2601c52b1805452e8e881b6a19f46ec5f68ffd12cd3d461688f50805700ac91450c98c8e0bda852c52d0bc92ebe5d790c89dbb158c2f341c59dba3bc41bc8f0081fb07fc0dd40f781ee071407e507f8de21de43bd87e10f8e488c3454fad83ba0e3a3c2c78507ad3d6e1868e7896a33b6c3aa862e83930e840e447978f2e2d42700c2810142380279bc245048e3622371c6e31d813c962fb8dd78dee488424b90a4997332e44e344479bae111c793844d1e6d111e22384591e49375e6ec8dd71ba508562a782149baf11046eb4b9b8dbe47b41a9443d8b7210f2004c0091735392e29e852f0bd536d67188f5b0612392a2a9c5530a9a155c7d64bb38a9a2eca67cc55d19b2179259dc5d10ba62cea52dd17d14b6174c5a54cd98a6214ac2d44bcd8a6e14bc2d445958a7a14bc2f242cd841a0b320f1c16107961b9c866835506de0e240f142d7a40636d40d68dd0822715cc19b824d0b2a1ef43b08113044a001c16b4b99892229120e4c35d05a219cc34790cf0eca1dbc0e44b2ba44240348c54aeb83fe02fc0de48ada0de18ba2d9c19f15d510c62188b1c88671bf433244318b6610cc456848308621bf433285630abe18aa218cb99086616cc241914b086233e42b186b3239110c62198b990906452c45685b30ace41fc22d86650d6610c2456c50f115a14442898b3c915b10cc36685b30c821d74289850f247e2caa219c43317990f461b083d0886716cc28885130a1e2cf421988ad13122d0433285670ac633e25a0c63f0c821d72456c5130a1e14245a044338b66120c219450da3a22f9a219c5110a1e144c59e8695115622b42868cd90866487c91fc5071311487e34a86b90ac6065c56c86411a4e15141ef81bb03ae07642c2847e99b3327c3208cd8a2930684350838e83ab07540db50e78a5e15043324d0391aa12544ff4cf988aa116c6814b558abe)) (q (ReplayFast.packedGroup 6 0x1bec424468f841e083407a907110ae21221e7c50f04920f1c107820b0df642ec3be877703a20f3c3da46858c2e083c10680f520e2092413888210d0a0ebc43f4685a346206a30bc685041e083407a90710c2e1a3c357c8230a022252347c0f5041a0aa42f085c70d5e1a3c124820b0e861dec0fd83991052205c2fb84911cc23aec12287d28e871a3c10687428d5f1a3c10686af112a1d0e41383991dbd1abe342868f0d5e03d4106874322260aa42f087f11007140441147f18b8e092410581fb0ef60e6441485f709221edc3e981051a751dee1068ede8e871a14107820d01ea41c430b46af841e083407a9071213e185e30b88488d1f083c10680f520e2208428088868d0b083c10680f520e21a3c342887e8d1f083434783a31dbd1a3e145820f041a03d4838861710451a16145820f041a03d4838861790ae3b7a07ac0f50516083472591d68b2b1dec3e3877d0e3a09241068617207e2d3a168c39505a10f16289851111510b461ac8f5081eb083c106868505a2215407a83c507660e2c0ca881881eb165407a837305a2150429786af1085165643380f485a31a1407a82d11a8a169c2ca42d18a8214bc1b9868f10ee0b4441683ab0d5f20543338f2085a321dc88980ab106622341ca82d111711a3e1b9874310661a3c1d688028d1f444c3a180bf10661bbc1b98357041a0aa42e380ab101e205440e868f0d5e40343f8481da22602fc41981a50156092440483c316d520561078fbe901f0924437880501aa2f9424988728e87142c1b98743103a15042978667101e20aa3a1c3ad07662072342c0f50e86226c342887f216a13cc44847fd86e60caa342c7fd0d0a21c444d85410a5e2264333880f8cae3c82342c20f10f20db43424807841e3bca3fec89b041e22640e488710d0a226c0e4837310e11d0e42480f52226226c3a1880b017e142c411474391361ff443f83a10e851ff607791131066418a3a1c87106e61d0a3bac5a704cd1d0e1078685a1ce0cb22f7c20f0416083475d83791d7d0f1642c884887871a1444340f5878a03d442488551062211c42886ef0736143c0fd90bb0efa1ddc12483c7041e082c1068ec31dbe3bcc10f82b7056a0dfc42283c303a20f3e3378d3e81eb0f1407a83cf0bde22e41cd88868bdf0f3c55484e909fe22344598395032e49a443b40f581ea0f3e44d84ff112903d62f780f5105a22e488980ab05a31bec12480bf102a124c5b540f58bde092410586ef05a21df438e83cf222602ac3a180bf09fe204406a81f701ea3b0c1238e688e8713fc413468d86ca054414a43cf89fe20ea168c20f04160f3c85d835705a220ea342c821017e124c40445ef8a1617ba2cac20d0b2917d63be8775221517be28088b8878b083c10690b5071606541e288b309ea20b21e2d0b5041e08341c581950a16209427588268727171c45a433d848e362a168c35f20da21ea124c685041608345fb8248859b164430c4295906a0d7c43642918416108466f424984921a143a1885f0941092634285f504921a3442d82cd091a217c40942498bea1a141248743041e082c106868d23422b3416286df0bde1b6440980cf03be34dc1c988090dee083440581fb052a20041cb8ee51ce20a446cf4295901607ec40488070a1e0a541e2820f041608347ab8eed067a3b4a14ac80b101208343fe839b22260aa440a8c151eea13a44074249852a092441c8685052a468436f8d3710f21a1414a820f23421b64106820b058a077c1c9887f10ce0dcc43882d11ded219e10588638122098a14ac5f503f2430c14a87b7841e083477b83791dc90a5634285f5052a083c105820d23422b3416286d91a862222166c74304160834566889e852b07e48618743041a0b344408295108e444c15480ab0b8e2dd214ac20d0f6e2dd414a829b1cc51ede10682930532398a2fac6850e86227442f88b70bea1454107820b041a1a348d082c51022216c36f86d9019e077c69b839310f6221c44a83c5041e082c10686f903ee3bdc7728ec9067b0dfc19dc38106760cf43db485f8416083456642498d0a082c1068acd04912036337835484931a143a1868d0492203442d8813091a227a406c2490d0a468436f8d37041a082c16280cf0d1a2034409889710fa1bec1af80cd00ca42f2406c2490dee082c893858d0d0a083416280cf0d1a03347388ec900ca091440690bd10bd0926342868d0e86082c44e88b71022216c0668e711d92019412492251129217e34287431016223c44a86f703f240f444c480d8d0a1d0c408880d1e6e202a42dc6850e86217c42d881090bf1a143a18497091e227242ec8270732221a3fec80b10120e643fe485b8916203242cc39b108d215e42b88190732211a42bc397075e2082420c853112e0e5c44442cd841e08341c5838d03be1b64166480390e221dc1cd886e8e8703ac30582cc8d0b200c3428841041a206c3a191d6903708348b947438d0a14bc29e87430bcd200e342884110ba0e5c1d8885b226221aa3a1c685003a14f43a1881b1c96004c863886308763dd4274885e8e871a140d291a28d0b218c34284ff09d221ac888885e8d0b1a143a1820f10ad1d0e43187431036219c42e81fb09d2217c0cb8aeb1656200a42bc357251221741b388688d0b1a1443184ff10d520ce107820d1f011a16342881b0e871404431468590ce) (ReplayFast.packedGroup 6 0x3a48214159a0f230fa07ac6e31cb6399c1258d68803b46d47384013849208340c78013221e05640c7833901ea0074863820510a220040fc849321862122102c0f5251a056200ec15901ea083492180f5067214f400e843b1eea063c425884f08523c5a0acc20502b20ce4947885109f22132102c20d02b20ce4947852f0a7a0aba0acc20d02b20aa42e382a7031e09241058edf1d860adc1028813101609c46cf8491102109c60fd8810840b08140fc81f711290816105818f1d86083476f880718d602ac10282710dee1be444a4271912e1bec45b420584920ad40098381056e0dfc0c783c70676081444b887d079e22da102c4951ffd05660c78807040a004c12483c7041e082c106880110a6212406a85f703ee1be485f8edf1d8631ac3bb837f07021c2c19d87b502b2203442242058026063c124820d221d004e107820d01ea41c41028271108e063c009881a84e30834154820f041a03d483882051012063c12485c70bc222242fb8495243221fa102c20f041a03d483882050572083c10680f520e2221c124820f041a03d48388205111221fc2fb833903fe063c29e81fb1b3e171c2e8837d017e211a102c20f041a03d48388339003a14f4863888708763dd42748884831f0ce4107820d01ea41c40c7820504e20a541cb82b9218e0cfa14ac18f067203d41028295112a431c242888e867f221c242888084e30ce407a8205067e21440c78491090a214c863884a840b0cfc1c987fb041e083407a9071108e092413885f70c1e063c1e3852f0a7a082c2f383c3078a0dec1bc83ef020a212437c85ef1b0639846248eeb0096091c2aa85c910620814133858d1fb10fbe19f80f50a7a14bc138860f0bce0ce40c781ff06f90f1619f853d0a5e09c430785e701ea0ce40c781ff06fa0f0c29e852f067e09c430785e7041e083407a90710726211c0c780ef020a3bf473285ef235a361a1e1c33f041e083407a907107261edc423439384e2183c19f852f0a7a0834157c5e723ad09c619f820f041a03d483883c3055e0e4c124852f0a7a083444485e704e23bba1c9c2af067203d40c7820f041a41c400e853d218e10ec7ba8393110a13b444143c3831e0cfc107820d01ea41c424f884087270e5c44a84e911210abe19f818f067203d400e853d10a6431c428843b1eea13a4157437d837e06f47bc8df1213a1aea19fc18f251e0ce215cc8890922221a14ac897092222520c7c3930786063c14a8397072a1a3c418837d10850abe347884e852b17b41c98249112a1a3c424871b1131063e1e18249031e0a541578878852b0a540c783c3072603d42a0820f0a5e082c1b7816110e20d541ce86d7109219ac7084295831e0a541e1820f041a071214ac339041e082c1ab906d10f20d6c9458870831f0f0c107820b072a063c1ab906d06ae090c19c820f052a1a34195418f87860e5c2f6824901aa0e4c105818f20161de43be87770ece1c7480e82b9067e2d3c94380ab00ca0f1481283391f8203d4107820b0c46444c88b835510890f163db83c2867f124c2f642b981aa087c15c863906f21b1c19f418f878609240c7887b055f087c2f7418f87260f0c1cb83950bda03d437e88510bc24054157818f115d0abe1f183c50a8214bc29e853715ba21440fb824901aa03d41e3820d0bc20abc055887311561a14397870b0e5a120c24487770f4a22741ea85ff08f21afc1f74685841e082c0ac836f069917b61e180f5072608344058397248620021e1c20f041a03d4838888b041e083407a907110120e4c2f6887f03ee1a141be886f06ce0ea41ea88470efa1c741e14685841e083407a9071101221fc0fb83930bda20dc1b583d50efa1c741e18847002602c430bcdcd051a36ea1e1c339034a083c10680f520e209242f082af01560f0c5a745ed81ea083c10690710dea21fa2cac495016217447ff43938bda185c1c985ed0c2e083c10680f520e20924404888910de221c0fb85f70752125c423859523160d9c4454393849208341cb839510e6201442188750fe20e4a2f6c617112e083c10680f520e221fc438839d1092202c44a81f9049217dc06a820d092e48848a687ad0b8e17b493982ae8c2f185c342837d0d8220e2342c37d0d0a185c360883e8d0b185c107820d01ea41c41be86c10ffe20f434288368d83082c357cde9030a4092342c1f70dea092410683970d0a16444189113055202ac2e3849521f90e4e0fd9113055202ac1c94685841e083477d83791dd1185e5e6837d8672083c0a887fc86731abc107820d01ea41c43bd885d0a02083c10680f520e21dec42e86fb0d0a203c28788150d82185c12483c704162084414849106f20df42fb82a91d7e171c88d83390fa51b063a186c111291d0e40186c18ef6185c107820d01ea41c412483c704162174287880f0df620543608821103e20a41be85f7092232643d487b30f6a1dfc3378d3d20151b06107820d01ea41c43bd885d102a1bec4078249073222242fb87430b8e124436048158d1e1a12407c1fb03ea208a3f8c6fb0dee225a3bdc77b104e141c451477b8d0a092434787430b8e200c0fd8501105217dc2488d9e8e87358c342468fa51a03d2342c617041e083407a90710492082c3428847103221440c581f50d1e201c7618381056e0ad43a18845079e21223a1c249056a0adc28783c70676))) (q (q (ReplayFast.packedGroup 6 0x4c37e87b30c512326464890497870874005864706962eee4398544962f08fc3ff816303dd21460eb81ba8ebf00fc300875f162e2eea1f1c01301be21441f14bbb818e2fac06548518c0242dc0e98851234923261d888c880bb027402e9146920b23041dd890490eb303455942618c021d7c01b8801079a004c8d288750332058c0958261071e1b343174bad9166380a387cbad075e0ec449c405d813a1f6c0da805d0e1d2c5e24f8b8890f3177437e88790d622c5a5dcc2ed0a8922364468f9097671acc42e4b99890212825c4c03f018d15d60098574970f00fc5ef4b758a5209025b5c6b10d661b9a5abc04b0ae62eea577c03700aa10b404e853115de0a022bac57507212cae42782409647217c0634b17909e1512579cdc50d02371a577c013003e09040cc82e725012bae3ff81ee95bb049c00f48af8d4e1ab47904685915e1a12566c315063239e2554c3151ce128461e482e110be007a4efc35d1595244e60c8a11196a2852236c5f908d922e67388dd905323c6245bc69909b922d636786df0c5922ce18a83191d6122be1908e38915b15640188ff29157460478743dd87b20f74799489b8ce6226a147cdd91ce20a3c772488d8642390a271c64705e505ce34c84e282cf0c6c18e8e2a80a300f40b3817310be223406281b300a122a63808b269147405c8f18f3d08823cb244fc49d1fbd22761d78aa49137087c1b18c589133075c87544e5879605840f7419f8036067c7f384e4912f357c81948958296054c19c48918402037c0f7488f86de42120cec27f033a43dc7ee488d8026217c01e871b0189222e02e805903dd180e0ef90211ef2180c23f464d826619345e2488984aa1f0a443c48717311e9e26887a72062324a442c859110706cc0f7488199d60c2c650487f81d62c6243ec0a503dd21ee19092008b8339e47a682551b2d10e621d84390b821382221c9d113762ad41b089be80b7110c02d45858886161243cc44324f921de221923090eb110c88e487388864962438c44324c121be22191c0901b110c406486d88863322435c4431c0121a622190c883c7110c0f14867888646c2256c44309591ff622187fc90bf110c70646458886191242ec4432451216e2218e7e90b3110c489485788863faa380c4430e011f0622187c090ab110c5ab46478886191a429c44316451c3e221870e825b110c0964039888600e2428c4432211014622180508fb7110c3ed484f8886414a347c4430d1d21362218fe89097110c80341238886048a373c4430dcd07be22181ee8e131c248f847d5832e44aa2ccc09f0b3233da32ec54b0faa1972424c49713d51f6631a87d8908f14b42d44845804e31da3eacfcf0fa9210e299866a907f009c8c4902b107d21063f6883f804e012c123806e907b003411e483b8066424232fc5590616197a41cc36b189920ce4198b16906f1234579438383f619c41c144538a7214b42f3444388a632042248c75106e114c64084510886104c89d8bc2906f312c229cfe308a514662b285e68a2f003465744538a2e146481188371072116c2338452907320dc5e7845d082634d241bc8371a0a119c5dc483788c2118c5e7441181c2126c208847e906b0d4c1aa836f05e9172637e91348b5b16b42e446758cea30ca419c48d091e2cd2416ccad196e08f23d6c6fd0bc21eb431643f787ee095c7eb47d98ab600d426287d89057357c17b40478abe011a414c16106a9209e2ff849921c92096107820b20da2112049c09316991e666b487991b0d208e3d79220904338ac70b830b1bf1017e0f081d91d95016e02f805a8d430684350919509720e3a40fc0a90b8a0a1240ec1fd20ca06da40dc2f51d1d2066074801e902f065c9344815901209f45d88544902707f40ee81b7102302d405d815c901f123c61c410b813a042a33fc55f0c820ca43354599813e00fc06389df0aca16e42f590c70bcd0fd633f83f4895f047425745378a6e15fc2be8063003d165e04d8d768a3b166428e85968b0b16042c2438386ce0e0a1f1c3e31d0120361f18aee90170f8c931480987c6425a403c3e322ad18261f18608900b0f8c911469987c61a622d9c3e30b65200e1f188ac90030f8c90d47ff87c6447a2cec3e30b391ff61f1921c8ff70f8c87447f587c643023f9c3e321c51fc61f18d168f6f0f8c69847b387c6381a3d6c3e31c6d1ea61f191208f4b0f8c697477b87c6343a3a1c3e31b310f7e1f183de83db0f8c0f6473387c61cca397c3e323211a7e1f1869e8e5b0f8c8c9472787c6461238dc3e321e11c3e1f190088e170f8c6fa457587c615d201cc3e300711bde1f190e08d830f8c84146bf87c641ba35ec3e30fe91a4e1f187f28d1f0f8c35e468d87c61a4a0b1c3e302c505761f1815c803f0f8c00f454587c61512342cf5b1cc917be38790128bdb164483f45c98016308c1268c068b571b64317458f83ee0f522a0c5f7206900ae005802a8a7f07ec595452f81ce33a2214c0650e4d0abe2a082ae87df00d493b43cf8b1e2ff21e3c55b17650f162a785aa833707dc8c54071833601c21e1c43117e10e4e2188c84870310c467a437f88622e1a1bec4311a650dee2188cce867f10c460e433b8862344219cc3e30566092476b42b987ce36a215bc25519e50ad63208b88855f19dc29f42958a0e41a2138c2551b0908161ca8ffc831f) (ReplayFast.packedGroup 6 0x332c42f808d093e2f5c8e380470b7a1064284404781b20584100808d093e2f5c1b791c704c20cf445a862d06aa1bf4023841902fa12e40668fd10e010cf6046849f03a62f5c1008ccb01b23f548e38261162a18842cd836f0796033450b80130aea34fc5198e69067a3b0a06cc68d1faa023424f820106ae2f5c2c691c7048609841ba882f01b228fc3b48a23141228fc44d8a368d1b090c1ba8bd70b3608040468623021a0f3c562885f0c4218742ae8de318aa21344398d3100261a3262ac3cf1ac637325ebc08d211a2f5c1218c2f011a127c6658faf180f44ec2124bd7811a40925b7c369141a28fa5aec64106612d5e05a80bb003d2bbe1468a48942f285c50e4acd9f7a3c045668e1a8e031c045244a43884647920f9c1f307a928ae1d38a2a944b30bc2124a0d86ca0dac55a4a0b87323152360c3b31275087e3cd8a5681b303645068a51144e291410f86c1231903668058777203a13e406c4155829a055400f4945875a0eac4a240d99416290c51280d8945328a45778e9304a23682577c25304ae35ba514cf6b1d1209546cd497192e236841258ed492e3095c1268d7e915313442648f86909f054c0a5801e905b2884281893a901b1ac42f5475980161d64125824516b91c5e38b8a3f06be28a23acc00b16de091c6034701890a290a360c75901b111068d3840f0b15104610e823b07db002c42743e3943a1e6c50a428d89f231b2130c08d12e209842eb8ccb093e0fb420883e3162a3514865913b24960a32208c28b011a127c5628ccb12e2098460081d311521bf431785fd0bfe45b21f6c08d093e30044b882610dfa332c0098bad051603bc7348d8b07da18742cd83e308221b04416885d0c8e3b0c7038f21048e15647df806887db127c04682610dfa2eb430780ef21322d5c78e43e38c4215743118fd50afe0f8a130c97107da188c13086210aba332c145859b07c62c542208d450bd616e420c828d9b320a347638e6a888325c466583ed0c463c642088b13182a3c5c22084191e2510462028aee84c30fb41308ccb12e2107407f8103006e1874310855d0c4601dc2cd8411182a3e0c6bb8013051627c42f585b710e62f5c1dd880d0cf50fb60468ccb12e2127c0e98ac518020fb44488b1487db023424f8c01158a074c2d58ccb12e22eb4145860f01de42dc8cc839116ae0eec0ff80bb0e02194c8e38edf07da109276fc40300a52d5e7348d8b1b06153c0138c2f16ae3b0a130cccb020a040c4b8828b162a09847ea49619a86255c1d889609cb70e8c4ab4cbf89fe396a627ccbf189e0a346034389871204bc17b4955872e0ebc4aa40098012069a76bc3cb02c6007c0f7812f06a93b4e2d98bbc9da3006c67b4c7785b631da765ceb90f553afe4f98ebb8a0e24ca75cc50109f224c24fec4250b0a014a3d5c9fd09ea24ca384c7090f553a0642e86649cff00548b54e5b8a1624ca259c4b31f99395630091ec9c973c0c2248f069c7339c476482451e110c2e7358f2f06163bd271bc3c903dd27468168d8c888727442214971893e25c4315492b926e24ac1b0892e931b139c4c6497b8a9e009c4bd4e1182ba3d825abc24f16ad383629485330cc925ee12a879492e310345898419093e228c31891d692cf224465643bb877625c44b383a512f5381e026804b1da134561e58545187e191c68a45c38b861b9a67ac3c9070e33d2547ca03228a279a14ecba5192a0a745fe444388862ad41b58a8e9c0342140654df5a3b63cb26c1ce691e3a362c12a8d829bcb39a478e82551b1537362bd867a9b5308043d2907292e30e5c1d8897087770ebc1dd83a315c1367e1178d3e975b2eb46b5913b1886127c04785a7084a41541334d999dc611047704d859c360c847904d839cd23c746c58f150a9e009c3ca4aef9e321154789426184c22bba44ec3bb113935de623828d17f9358e42e864706613516738828d1dc9350e1d483b5076e25ea30bd1730c2e0a641498e609a770a2c8e28d3a9a7f175c2ee868d19010a7e14f8e691ba20a7478f482f8dfa20ba69ec6fd0bba200a69dcc4722ea2e9269bc54d0a923cb25d6c08f21d922ce5d688b3062e395269acc3f06a134ce61f90da9a6315742f54d2f88462262425c84b04c5345e05282869a2301dc869472f8e5e1cb48444d0f8de21a2a29ac5570ab614d475c484b8afe216a3d2c1530f49179e43985e68b2f00f42cb469b87921b9c425869a9a0b37942288f7699eb07bc679c12b09c533ae37e86288197217c0654ce98c8a412262dcbc5068a316a0dcc18302fa06e2366c1d903d604222d5c6cd0b55333e294885a9993222c11c4cb7995e217c0d14cb598b60bca1e8c67307a132862d881d7194132be083810103dd328665e853110b532162a7920e990330fc3734c7786de436a63ac84f047d2bee373884f187e08fa4efcafb09d22bf234dc69b0a89245e4ef8b0a9223230c4888503122d316655b84ff156131368a7905487ef1a041fb4907920e122c4884c4b825a412261fc6790cee151261cc2870a720bda619c4910926242a611c0370215307624888f4983302946094c0d83ae079444a8186980307640f5811081db02840764bf18daa1b9431446918bd61a442a24bef82d605dc0f74beb9eca3d9c2208f6882271a042a58112977f2f645df4be5883e04325e7cbef07ad24162c392708f67)) (q (ReplayFast.packedGroup 6 0x2bf20f6c7690dda2c420f1c3511a16058a091c0130e36448a081cd3504160d3203bc49f00ee18ac023820f00ea01c400d812f02c2080420c83cb08d604cc21c88a281ff03fc6ee90af1bb103fe07f8f2708ca3d0a07fc45f08b23cb203bc20f00e20f2c0238ccb017a02dc0b18077093a48fc070901103da422203bc071008e332c05b820f017a058c2ef85d9187e0f2c07f90cd00ee41cc09386f700ea08dc312861f024503fe02380711996305405b820f017a058c2ef85d9187e0d14081807501fe005c2cd877a82070f2c312861f03c632ba07fc071068a08040238ccb016e083c05e8bad017e177c2ec8c3f0bc201d400b82eb05ce1dec76b86bf0b1603fc812896b08063e0a03bc20f020603fc02a807703dd0ee655083b912e917264c98b0d07562b0a29ecb03077225ca1c7c73101b63a92047cd0b0ff501de09786f680e301c42d38071011e33ea038c077008e1784038882f0885020e4fb90ab13b901c6023838f010601dc29e84190eaa02f405b80bf0bc21bf444f808f093e166c6588423081a17242d18ac50bf616f47b091e513a6151400f80711d9514f6023849f1ff10e3e87684230107011c3d0807780ee037c845407780ee1d541c786990a7a011c04180bf135514f624f808f0886011c04180b700ee106410084231886344456286e31b5214f480c8bfa8d33127c34c838f00ee1d540238083017a02dc05f808f083227644b585a30026011c2cd8cb1084610340e98ac51ec2251400f49d99eda3da422b8f64928b004c4a2839093a714f44e4d0191145107676981ee871f011c04180bd016e02ac03b808f0c46004c1c78443040201d40ae8017029636a419580ff083a2ddc3d5c12f03dd0e3e4e480770c46011c04182a50eaa02fc04789d3182a10643d58d5f071d274e2068b129393020c023801300ee188c05e80b7011e1a64221807502ba052c83a4699811e01dc3aa8a4282471b9c0808107008e02f405b80bf0d361a640ae87f1024632da3d5cbeb12d647ec71c4083810643b2122c00b048a2ff2130cc9508ca2e92041c42300ef3ebc4e4808300ee011c152849f04c111060cc8cae871f45ec3d542618b56098203bc0471d1a041415285ab00260e341c8812f00ee1bda041c08321d90bb6009872c8107011c158849f1392011c153827b002616ac567838f248a011c2ef90a300ee020c00f82ed0fe61afc220496392f20d8c4b149c9811a011c66580bf011e1c244b58f01135744b44e7496b93b626aa418c9d313920d844ec408f808e023c2f08d6b106110ae4b5842b15420e7c56d442b88560eac54c496b92ea10ac4b54831811e20c4023482f893e20ba4edd11507660e644ed49ab92724814497408f9356023c0c284190402471c02382a90c62127c45149ab811e3eba4d4c5070a162ce2047c08f0b4e26a2047c49f011d09860e98390811f16ac4d4804719960a9485b80bf04c2183c077808f04ce074c8ee83911fda360a4d4c0471996004c05589a908321874310817d06ea21c42cd87f29353127c0238ccb054a42dc05f8261040206140e98c011992409465f8a0290e3069c6b1426184c221c46b5494584fa2ee41c74871928a0984438849f0402471c02385df017a169c1338763190d259e93c8a94840b08149294945a1da21c60478261808e0984418c01306ea127c3d647a18bc23eba1c1c0a5051109860238ccb017e44b2096c12d10e101ce03986cc83ff31c423181a6821f13fc27c8b02808f043c24f81ff0402011c045921102c20f2c6969089021a036c06e803d0705043e24f81ff008e022c696810f0402098484480db01ba22643d28912808f127c13080471346043c3d089b106ce26740b083cb106208040ff8ccb011a3444416d07510be1e923d0c261008e268c75b810f821e169c02382611362268c3d0810f83fe33ec08743838e36032a087c49f021e011c13089ad008e09844d989b103fe268c4188201011a432c6888ac51352036c44c83831b521c6c416493f875a26ca346c6bf0dcd07fe24f81fe867b1bf410e800b0416367a0ffc1ff043a002c100893f067a097412f83712112074c31585ab01be2cac92e885a867b07fc34681ff0c560cf40878652927f0874005805503a6222a0ffc49f03fe043c2d381ff021e0d5c0238261127d043e0468c0104023444665810f0dfa18ac2d5913b13f9043e91f810f238e431c859493f934626c43d0c04704c2163462189ad134a07ec24287a1135107fe24f81ff0b4e24fc02382611366268c4d88261008e26744d68383135107fe0ff808b04cd07fe49f8375008e09844d9808d03fe1cba49fc04704c20dcc4d9804704c226b427d89a68d8328843608a148d0b04dc342489b8f36268a0ffc04704c207fc8e38831021a2b1431585ab248a044405d8c1506aa1cb40998cc309e626aa412c945127e2902397c9b3135a140c4934593934a26b4242879a866b3a0c7558ea71cc60b6474840d98b2644041f74047848608040468bd7008e1d6419a857f01b24844380859717b11c0631b82011116224411e4335811a011c5eb875904c2479438b8335104a080424f8ccb219634bc5628d1110be00f456e834c808f2f5c12180470d1b15fc19e4575843a002c10081d312cd0cf6100849f23e6432a06cc20b17ae090c915800d002a005c24f872e808f03641e581610402) (ReplayFast.packedGroup 6 0x1c9c76b49e793ee234c4ee90df13dd24fe4d2899d127e268a44dc89b13591a9e79086a71e3d1a6e6c88e711e8222247934283802616ec34d82828dc736ac06cc60f01b1153624c840908db36ac13580470c1e3c0c6c48ec11e1a373c782854d00461e5437182b3089a02c423640d99e063b047868e6724f615cc06c450391aa22ec28188d891f302a45dc48cf91f2443446043b3919e22ec1d988d88b8746e42e18202852716e461f424b9a9a25c4149824a8beb279c27f88d5140226e44f589e30ed217d42c7424b9af2095c1258ebc98c7028c0f749e791b2280c4f384930f35269677489e70752271a4cdcde118c61264318446d9362266c4d688cb08da2692690c307063e38b256ac3a507622b524fcc9a713f227744f988d31a4227a2774c3b7076226fa379c9a3228a26b22c9c593134511b6379846c9dc73ae44e74ee1926214044f94edf90be0312322c64509693b5e42e8b549a330cb468c83329dab05343474ecf8c021e82763ca0113c60d9c4e148d191a2493446a448d891a2ac22eac5d5042d1c5e38b8ece97f32fe44d74eb7816602c44614eab82560bca753cb651ec93a5e61f823321990b464d1899f133a0b444d04e93939a27741ac89c09bcf004c40847db841a00f404e91b902ba1f6a6f1cde71aa12dbe5068b6f1429367e7de8d9f1bc63c826f3cde704aa36f2746cd69199a3632731c47f01d24312720ce711b2209447844e3da0763c2271cc7c10a8938de05980b111751a6e61f869a9b97011c064424f8162093c6a6cd4d04ae092c6e54e338afe487a6e4c6e70b0a19ea035c02900d5093e6f38d51049e3722712c12b05ed068e1c381a2989b313461745fb8bf641526cecf7d1b3a09547454e07863a3da2702c5f72299378e18b8e689b4304ac17a4d9f9f7a3c025dac5d11769307624a8c1c9a870c6c1828e8292df0f7c23c41ab9b42350c0d58dea92db21a487f82f6874f25ac4b6896f0b220e9a588c98315fa0e645724adfa3160f544c6cf63168d13c627884fb13192b5e54c839b15850e9e6cf8adf074e2c4229ecf8d0a7a2a7a4b4cde312d22c0c1d38ad69b0710f46c191c887432b6c1d08b0c84ff004c13f801f02c604d24b7c96b12da16444b74dfd863a4362446c88d1d212c8624a8b209bc725a41d9839915d132a66548493090a23f2654d25112012ca670291e8964b21cc654483791fe20dc57e490f9652243c490848f1649243e2458497121d0a5614a89828317250c0c58a309b8712442438aaa809f1c0c0274db793f213fc4f94da1835e06b46db4d9f92de25e26cdc2df21f1366635986b117ad36167fd86ff10e507560ee81d49ad735ac7864d838a5a20aa6bfc9dd196e1e6c4f94b29924a2d242468b289adf3c6418d8e70990f321c6fc4a47890a291a3d5c01f025704ac3d54d6b8c223c3a3d3ce1b1e263c843d38ef29a8b26fc3c089c2996332c44e14d439bfa2d947204d35937e1e6c4e14d2f9c3a12fc7124d1d9ee2190c685c12f025638dc1784cfb863633ea681c6311be133ee1848ef2985339a45f5cb651e2526a66148beb135133ce7338e1906123bc2665cd1d10b9330e4c288c3092e260a65fc8cd138a125c4e14cb793e627d424b88d29963271c28189289943340c249849111ad325671183091ded321e18f8e78987b30f49198c1c955b2afc2428aac95532aa47114c8198063fea636cf271ce23d1443d8e2298ab46741534c3b9b0a39a2603c47b08f245dc0eb81e50681208671183211e891a16342882097d713346144bd7879632025dcd1f5146d2ebe2e28289229233725d6d26522ed1d3e378874e9703108407f4b13870e2e0417b494584f2251256ed0790a863eda567c0a90559290e0ca8382946f33748a48560908f14cc42349d593aa27743c089f294473c4470c84d11e0527564ea89dd073627e250bcf031c32131c7854987854e16ec654496992d2261c1cd89729413481c8fb49ed86662126923832a901f30ec4f68c3b101e21224edc3df08fd276638582ca932f376c73a82991e3917964cb8753003217924e9d1610d3d26a62678f9e8bcf158c35985e692ab14a492049458466151249ecc3f011d22ce29c90a4913f30bc2c481589123340430b488f9c4e39d41848efa90730d1432385bc88a320e422484511b7d20e66e184631d2d20d633b86790fe6466a2d8cf071b9e1134781405d8b620172417c16110691e5e24387969017004c40547fd83fa1ff2409c813127920966a1882490270ea44aa480783ce33ca402c2bf19411e9e01987a68ff7004c40947a9a2622eba3d0d1a1100d182600986088d2714ac402424580261a4a0cec24518c90126321804881c7038c0ce477b879a22423a0c161111d14be01a918882bf057c29743898c960e22393c5dd0bae004c2a243ed843a0fb2309c6f10c2504d60cc81348ddb1bc485346e3849e1d0234cc20f0f5118b668587268bf711f461745c999ee111a2dec5df00261fcc35f858a893f16f4223449d935214144c943b9a25a26a44c1436383322512175ce3310be1b5431642e790722b241b18b0080ef0dbc8664075916638f2038c5c907720eb41d9895c808f127c0388161008e332c03b8bad002601d400b82e70bb2177c1528c3f216e0d5461790c5011a301a173c07102c201dc5d6862b116a436c1aa857f030a15d211bcb0d0a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x146c49789770c2625e260ec36d23b9302e113826692ff1284636897f12112fc68ad84a08a7714ec2154bed986e374c22a8dd897bf077c0eb81b68c9f0b1c12282c50dbe1b6419c81270c9d2ef67388f4104aa36425a4c72d21b92c860518cf6924340dc8af48fd860a380a102c921219e2fb4102448b8916125c47e4967985e08e476d8059090124865f68967219d243e2478af49217391c5b28e0292132c8448484871215195e4878657121920664908495169103960728818977341c48238199009114ee248853a96df0ba4838497f89221214280897e96bb41ac5124a6d825621a24dcc9b91265252629d842b0f3645342fb8a6114da0e7c4a449b991aa27fc4dc874f1401228636788a0963319cc62b482990520dd2576cd7b1d2912d625a90491da2327a574c3ed10112b5e049892b0d0922064408c0a95a73e3c6f749e993ba27a4469910313e923fe4798ab3092a1f4a049cd0901b23584594804b012523ee68480d91ac2363c59448c391fe230c1cc88fa8b1720241ef858a95a31f0480047d391e62a7c5318ab303ee1f4a55ecf8516ca3a42548c4f919192a3e34a90811f9a13740b185b3031e33da4c0c3c70ab2153c7cf4917922e2a3a4bec01717951e5e4a58973130a25f43cb898094cf3eac53349398a0e141449c4a8f9d363a82533cf9b09823e7a4fbccf11b4a13046d344eb956e13ac557464989d22aba1cad21716060e5457443ad89ce13ec55e43a18c920e841d6839515d90a5692d829492c707f44b1464995ae2a821c5cd5f20660e2a1c6c4f90a0e25721c5c38d0716192462e47d38bee1f4a4f6c5910c29262e27685071315264e4c984ef131527ae4f989dd13d627d2309c5910c2527ae248879a935727cc3cd89dc93370c8c4b8c88d1fa1259627c84ed157524ae495903292c706fc82291e09257357c3fc43e5997e27144e188cd136a17dc1f24917899612fc75948c9815e03da3b5d0330ed61fe22c2c585101123062dc8bbc912f342c179488d912e472a20ec5b908e61072403c9590a022ac225dd03316ba12ea18fc31f11191ece60e9256863f37f4758831f1c051cbe6a582571b8911b6118846c8dc72dbc403454d85b631dc36b838c88db05843fe905086bf1c6c828435d836a2c8a168c9bd12520e644df40d99cb241ec72b84c51c91026e009809b01b20b4413582830e5e1b8c16843598cb632e455a42e793ee2072168c09b00260d7c1ac835d0bba175c2cb88c1008e03640fe835f06ba0b9c0a7809b06b209a40b58c651646343400985dd0bae165c0de8fbb208a064c8ac86050c2e0b421acc0d902a24182127c24f10820d9c1ac8ad086bf026c06c82e702a209a4686835f1c623b1a1afc2e7013603640a8826902d634340a781fd06be15348ff435f8cd2011c5ef8b23189e299a1aec0d905ce053c00989eb06ba07f47e081bd1f761ffc204806286bb0b9c04d80d9029e011c0d98917018d0b9e83080d8849f2104564835d1601092e1af892a81070b9c04140d98026093c3d985dd0bae165c236809b1182004c12787b30bba175c2cb85e108da036404d826b0e2e354c46484990c62092c77148c98dfa004c2d58d391a79230613584428f67026c13587b2906b07e4460472f8e5e110a3d9c09b049e11b43d9844323364332236c09b04d6093c06c883523fe11b42f080471b9e126471b859288db03648ff840908da266c156446d8136093c37e86290bfe03642364835813636aa397c013106a4332127c24f013609ac00989630e5e23242ec85df152123263978963013609ac8cd90cd13551cbe371824f8136036402388c90906258c135872f049e36dc2828a8e92c7026c68648c9813609ac06c8047248a47fc8668717049e25c404184f9139d0d7e4b1836b06be2592127c70f049e232206cc04713da44dc04d89ed1a1a004c1358dcb0bb2177c06c8a918b2e26aa371c28b01361b8a4f6c09b04d6343406c919b219a3b8a06cc09b1a1a372c14580d8922f026448b49eb813618aa48bcbf117dd026e20f809a8cef19dc55a8aa106c22a4a45accab1b65210655a8a9f06c22a42406c80d06320c04717480d9c8a0bfc7ac428385062ee2403c9a313620d9c4ce47ad9476295c1b08a268cef245c1ac836715a50a4e6e88f1901e6362a02dcc8300b50a0e0a889f68137098c04d82830cee110c14946778026433433b857b0fe622d2149c28305160a4a2cbcc3f21990a4e07a8e671e063624760884107dd0a0e141809b04c6004c07f855d23fe110c223829321990a0e131809b008e03240fe828302d6165c01e80c70132217c27282eb88863192141c047019207f404d826320a248442218e671e0636247608b190ab6211430e8621100e33ca04dc26301ea1eb40a8814b02a63b3c141809b05621764310855d0c3a004c2cd8d151dc647fa04dc0470f5a054413180f524fe435c04d82eb0aba004c2cd81731d950bae0bb816b05d50a0e3d6826301ea054402380c901fe18842ae861d0026166c8ff8ee3079634fc14186170e5d1eb6009880d0f5a27b458c480d96e6203407f86210b3627ac199480d96e6011c0648741163218742ae8621066621746e68873101a213258cc26301ea2264023840d163223447848f311e8639c47118d91009a3d525dcc151103927de06080b913df0574828487d814221f24f5c61d10ba) (q (ReplayFast.packedGroup 6 0x11dc6e44347803207e45c284a119ba11cc1ef80a9803207e4237805b0b763fec05491c9051609d48fa8347172a1284234848306ae0a542b583a10f36043a1a3c01903f2128423985bb054a0d1a23bc4db10d911c67358f2b04aa363215bc9c5137e23348b189b480b7016c21280190b760a941068471170a18c423b83fb056d0ff61fe829488e3016c00c8435854a111a1fec32318d9016e00c85bb054a0834250805b03f22e1466e843508e60d1c1ba817102fa060c436804309b2068420e8a8f04621cc21a3ccdd170a0834133834707bf15840d0886c868f08a415bc86d02fa010c76941f980320a946a9405b8942178c00c82a5041a016c4bf866122a60f7c0498bf1056e10d466e405b8942006415285c700b6337421a847303f20ade5c28561175e0e1c43641f9881211c42508cdd08e60dcc5c2846909060a2c1ab90d106de05f40c18817066212e45368fd10dd215ac16b88c3162207e4497405b881212842f185bb054a0d5c7db837300b640946bf809317e2181c14a832319c23f4214ac17d0661024e10681df01421cc482682e10646010c072405b881212847db836f12cd008610e800b041a0afc11482770f5500661538019052a02fc62e8019054e0a5405f802102fa024c1df8101056e016c1b9823a856f22cc1df880b066235b44cd83b8852b0064145829502fa0adc81282671942347c63642b782fa0a9c14a902504ce0064010828b08121284234856b1a3e004c19882b705cb0b946db42b785b60d1c16e896b031e02e4060801e852b006401082a702fa0a54049c4250b1205640494295843a002c1df84a120f21bfc02d8d1f04820cc400a801700b241046c1896d17e21b644f2405b843a002c1a48d851ad9006601082a7002602ac2f185db052a099c812805b003205f40d382b7084a0ff435886b30cc236646e443fd854e008414a8267204a016c0be82b7084a03bc145835706620ff444688fb13d50ff60098d9b05ba20241fe86f6856f02ac0d380bf0026102424d8101020e305415b833121f21ac464f8eca856f02f405b812b1c221bda02dc2a7052a40941338021002602ac1458ca1056e02e4060858b084a016c0d38c6d0d621acc330858480b706d40a681b300b6007a2c5c0c10172004c250815d031e1ffc93442b7854e0a5413390251942008400980ab0516410415b842502fa069c2c58c6d0d621acc4fe458b85160fe4404866118d90ade14a8267204a0084145835708121284234856b02fa0adc6bf82e5177213e44eb42e592e20cc215bc5db0bc6004c6cd8c3f0b150a562f18021054e004c145821d001625fc17280ef017e179404984250202041c0be83311ada04ac37b8045111a0adc1b9823b0a6620ac14a42e5854e004c010897f0ea602e406087d3066224ac212858900c22024172801e92574464009897f094241e4495497f8d621acc3308ae892571f4c1988d6d23962b64808837312cd1f4e10e800b1da91d4e01082a700260a2c820817d0ea610942c48093101241e4330897e8ea7128483c838b99a20dbc11c4093983a30ba010c2a7004202fc14585c7071605f404983bf1902409413387531b6e2b5c1f24753a0f20b145fb80e700a5024e1c5828b0bc6176c009826702fa40941ab8375187e20a44f587911256024a1c5c2a7004202fc1c5817d0b8e0efc4598c810fa61d4c21247d3894241e462d84a120f2120c1ab86850fa50e2e1538021017e0a2c2f185db071523fe1a28c5e8fa7470c3e9438b871610942c4875380c21d4a1c5c17d03fa44642e383570812128483c838b0cd61e440dd8b411ef221ec7108c8d12ca23fa646c30519f639921c5c5c706ae32341b88c5f071532362e3835706ea0d141c5c685238623fa010c021071631761338b6fa04a252649c8f8887170a9c010818302fa32041c5821d001622cc1df8949188641542128101189625e67e883b89293410462e824106e208f23a9c89f02b2334a010c0210bb6178c3a98267204a05f40b8801306ea30fc1aa892b0f223f444ee8931075627023a9c2a7015605f40d3818302e200842ed85e300260a2c1ab875312f20dc48ee842509062dbc0778c430202255c4a4888d02560bbc37b8d5f008a0adc14a4949a0e2171c342894896df410465582410a662f1433590490d0a3f4440349798156069c00985c706ae2d741ba8483068a41c44bc8c43129238244abc6b3199619aa4a4c42b0f3625240fa895692f3171c8208d7d12f236648e147538bc6004c83c9055084a128405e87530ef61b642c18b6f02be1bdc2d9836319192dbe2f180130ea61c2c05e837504622dbc2d98c8da4b610aa5fbd07917ee1282010c17d054e004c01080b7017a05742ed85e305163234133902506ea30fc1aa87911256024c7704c8d8042310c145905510f50ade06c8d61056e2ca24c5d25b13160a5243dce691b16009c646402180420a9a2b5ce691e3a362c78a856b1699008665590410bc6004c055828b116a069c0b8818310be007c0108cb910f533c6133837123b921ee7348f191e26386c43d8f210f661e4467d4cb9881232367348f1d1b16480c78a4c5da0f212844848f18989f2bb46a94c37987e20a2619c37110b52bfe54f8781156129be8ee842492f3230c5888a6f03f21e6c7028afe921330cc484438b8a7a08141c58fd0906b455441a492f8f36) (ReplayFast.packedGroup 6 0x1a7c45a91d30fee0adc1368263054e167c206841f048209dc8bb85c88ea712844848f088d3f1a7c15b88b316b20ccc0bd815302d605dc76f874e8427245c3f182130e7a1c5403789f68d3f0adc19981530122176c196812700263344131859f10120b7c171869f054e11dc8ec828888ef09dc23b469fa082346c34f474f930e09b2237c80d1c99038e071827521ae0a9a1a9c01300f6014442b846f003d058e87a822704ee098c1a9808902c51c062cf822f845e09a22bbcf011e22373c70c8f0309a215da374c42123051b6621291dd04d1105e09582ee8717105c1c5448b8a16122a349c01100822bc232bc4e90a02256a18fc909063d0ade00c8419056d11d63368fb712cd105629e829312210e2e20a826684bb097c12e837108fa33c423c847b00b237ca160c9091905063e0c78dec856f195c00c85650ec600ec36c82c106de0e2c23a90251942006489d8357054e09bc15b8413012511d600c85650ec60dbc007800d227608f41a283bf0d0a1ba426d438b8cae00642b2876300760b041b786d900260a2c1c590250d26454c650861309421dac3eb438b8cae00641b7913b068a1a140df82d712b213e44ae42c18032159489d8c550db20dd400c85650ec600ec008800f001a44ec32b828b06620b041c58475204a41242098ca10fad0b062b2828b05821d8c006801106620bdc299823f22a600ec81291cb082623443eb46d9803215943b1803b0cae099c10e86d906e60dc42b28763002244ec0fe908705de002c14587d517be1a1443387b308261f5a374d1690e611b6600c865706e60dc42b287630076099c008800d0dd2090429982f30db11ba62b28763002244ec153827505de1b6634284da880310045cc469f8d3e090232bd1d3003119166e884591e25184e61b83748c1b2f142998bca878f26041e38ea10a963a72303c657187900660c28018858f0b1c16582a517bd180e40c8491092624922c5c0e508fd16163d98c6c8b0323e4153457b9c463cfc29dc4c71e4d146e6fc8c8d1cd113d61e482ee871f0e3c481444199ba0a9a18ec3c9088107761e483cf12d5006e7a28f270fb23cfa00cc31d0032006c05586ff19f20dc40be81dc89671ecc8fc41dd834e0772245c4f5168912062b08c06871f122c48041dd9166373459241999e2e135c78d418f835a06bc6dc401b8036063c05f8fbb1d49063e0cc801b003215740c7900119fa15f420f81d3247a3054856898a8333006c00c825f071e063c89882a5208e07740e981990dee102c7b0438f8036120482d80bf071d120600c825f0036167c0c780131012107c20681d3158a3d8437b84b31315063e00c8be50037063c00d869713ca0a940ca81b8831f00640c788470aba33f4206841f0036004c240817d0a363054284451b92de11fc3018850890300640c7841f0a760a9a0c7c01b00321574145825f083e120405580c10a360dcc0be818302e2069c0c7890912ae31b20c7c013031e1ffc0dd451b80361204152801904be0b140ef81d702fa06ea240c019083e097c24082a68127024c78c401b80360c741528d5f13150c762c28bec81273d1418e8e708037146c00c8093003504ce63883cf16ca2ff200dc0130bb615742c683571fca400467e884706ea15ec6cc882f1052006c655813323c21cc47e8915313d2128448480cc8127146c00985db0032157414580931fca33f46cc841f0b02328422a89d08127146c00c8093015632ac2ae900119fa211c2bd82f702fa0cc40d38b6a8b0b107c00c40938a36006415380930a773f94240c53b088d024e250840b054e15747f28cfd0a76454c04984808a7749542b0451b86e200642c282f90026167c40482430516162c6558db305de1a14320841f0a3614ec2f2ce1b035630a22c5c01904be0a9c2c584831212454c2b0840d180d162e00c85850026167c40482430aba0a2c0be841f063e1e44320851b8a363254825458586e6136a2c0c17d18d915ae81283450d0907d646688f70c2607d2260c4c11385146e4858d43157907d645f81f511e9136e1c6880685b3390c70a8e351c9e0b6472844c1938213ec4e344778452007a0fac1f50a3511d6171873088df02941534451854e1cc42b080a117e110d655a8a6512ba2afc3a788f487fb40a416543fb84aa35741848d8687bf2b4c7c543a7999a39a21d0c1bd208a0e0a1a3c3a714cd0086152804300410b8679484c11e5d0b063d490fa83f341e466e8fb68357130c905405b805200cc6ad40198516006415285bb00b603bc3668bd9181e06ac86e877b014203740708731024607e47fd83bf1fe21c04812817d1f121bfc350864511f507e600c82a500b62f64607877b21ba028439880dd03560834826817d00862d2434c82e106e906ae0d5801904ce0a9402d8c0f17b21b341df82010ef630ca0d5c01900b6099c152810d093607e431885e304862f64366828b0b8e0dcc4ab90dd02fa06e40508731209a19343508fd10f2e06ac5b2845083f30a947b740a988fa242202dc347084a07e402d80190b76160430684750869016e054801903f20b0481282670c16203c13a86df00b616ec14588b31ff64094133835713aa0ff441487f923c23f420fcc019074207e42b086a119b90e861a3805b003209dc0fc83cd084a22cc66e863123ea0fec07583a1120a1bfc23b86e6874347d41e682270dfe))) (q (q (ReplayFast.packedGroup 6 0x122e280848a8f2f082c4bf474f814a2c4a380c01313b1031e0638a3281d303a4899429d9a760a722dfc1df10090b0e2df82c287eb082c58b43d987b20fd22bac6370ae91bfe37e8d3e8d7b082c43c420f841e284234fc20f17851a3e01e88848c9344c440a45779b02273a278cd3d0c5513ae54889de815b02b42788992885f256454f83af15fd10762758ab0856f10bc15b8906875315742cf854487470e5c572439f8b3e10942c48266863f29bc13342f3884a19b481242b7892e20ca109c39f1341054e3ff81bc818f0ea41ce83b715c1014602883b5075628ea028c943075225d200dc0c700a217a417c86a308a60bcc50481530426474c0be817b209e1c24650801a8427054c02880c705e628241998331030a12e410985652276340430b83350fad084e1ab84251fa2409c8128d7e82a7014406385e905e6282417c84530026104c21084a1063e05440a9814b02d605f40bb904f019203943848b5917de084c68d8bf084270adc20e80a70342011460986170426269a18fc4a1081210842098051018e0bcc504895506660cc41ab836f030612e47e889eb079e409411d823f20f22b741c3888a85e70144063809107460c7c0a880c923a60dcc17943a38122465a18fc3730665006e00d8e708547185c44d4299815e2382147c493212904be580879b166d031e028828f141204bc063817d0192367c55a82a31cce3c046e782990cad0a3e097817d0c9107d6494899d074626f2097c051025e282406385c7051e07d216fc0d9165209546b041f58f662ad40648f63054634d40fa865705be02c44cb81851b7609546a742df85be15da151c6e3132e1a0473c8f210532377a147c685159a0c7c0c28a090b8e0dd41a29153204a0efa097c051018e04bc3d9865701920a8c2b284131a020a3a32bca19143a13f449d42a380a2031c09782430b8e470c15146498122014406380c90ed61ba4179c26d201e111a097cacd03060dc422985e90d0a0c7c22082f1025e4714179835381d621b2179c5bb21e632f47558d1285e30bcc178812f208d0c7e250831e85eb204c54a8e5b14290a8e0648959143223cc5598a9f1d6e07c437c83af05461f0c6f542c3858632f215bc8c118c610f2063c05108a617a415b82f5007a30c40858f75223206cc0da803d018e026427283530f6612ca2c2c9650c922ac21a9d1e1007a031c04c81b506a605a4517888111090bd602882b70bd244ec17a85848c9f05b40438b228b0b45a40d287a723863f1217ac1fd17c2114c17a457d83fa1a1417ad15105e912ce4b28fc510822bfa23bc371242111063428acd06e20bca19ac3350922124c472433591c6125452a42b7837e474c0fe81bd032e23046a94063943213b450d4051856e014483b806285b3458411886df011d014615b805081c70cd416c8031233e1cf43928145023a046c7af405180c6014445983530f66038c2208cf902f6114638484c08883052404882630e9e10d610e800b0d1d038e00982e70836038a1a9c1fd00263a3c56691e1024e30440a7819509ca0394250890905a10d1e10e886285bf104c78441319db2497a028c2b700a20f342f180630262053c0a491d305be0a94347864e85bf05240a7833900260a9c3ea8cdd1a360b2c4e98bf108ee110c8ff413180260b9c09882a5083641e448480e2826307f41738ed90262021c03d801e80a301446cf87b280a30b7c3b5805085bf0144374828b05a212cc7a284cb1e4d0b462c28e8706260c5c748405180c6178c6cf82d10cae106c02842d18b8e0f92028c013033a195c043807b01c6052402883530e36028415340e38516038a081ca251a19018e15b80630666367c26d40e3884231b2031c10305a233e403182b70b8e05ec16f80e31b3e0f9216fca29225a01c2071c2b70206018c16888b319f205ec071870923c23a3c65842d18bc60b4400985db00c6040c15b85970bc641ac0bd82b70e12328416f8d9f1a690b7e75c8ec685a3018c08182b70b8e110c16f85e305a2367c3d983e51e12108432b42df80c60adc4598c111d1e136a168c5e300c6040c15b817b0886038c32b916f19420b446a24063a3a6040c15b832d086a0b7c16d8347056e0cb421a82db05be040c03191d30026176c2f188090796004c0a9816102f605dc2cb8edf16ba160c22844358206018c15b91d30b8e10d42968b591a32054c0b581770d423b7c2208d52886b05ec32b83bf9d7226e2031c2b7065a474c081806305be0b6c1df834799f205ec82783b9068e28a449c43bf865a0b7c009843480c7040c15b832d0d3e0f3409391d302a622540b5817717de3b7c1c48063077e22cc37f896d0cf61b9c7bf92830b61018e15b832d079a22545f7838902d6054c0bb8edf097205ec081869f024e474c2f18063056e0be41458013054e1c2413b801f008a084c4f540638b5241ac423857d00c61af234fc24b0a0e020a32bc70920d603d22c2ce871c0e3a2a21ac5db0bc63a5c404419f9d4e3a220b1c313061e3a842318dc68207040c15b8d9e8207171c34f8013056e16140b18435012205843cb82a50b761d3c38085e31012040c1748ce10e6215840cf86568f2f1a7c15b87b305160a9c45a86e90ed631b20b1c16321ea489c8a086d70dbe16ec2d28bd68ed7106420d826c8b0b024415b876b0d3e0a2c136841f08322b342c2476b8122) (ReplayFast.packedGroup 6 0xcc425c8c4e81c717742eb86fd00262f5c34a829280fb00842f48421083e120c01084990c3e01f49178d5280fb0d5c03e85f5084e354a03ec653204a08f400a803b99ee354a015cf411ce2094c7844021802600842b1802b0bc201f41e6803b01c606e433585330c82190c5d9860b15da22dc25089091ea61612071c013004200ac01d856300fa07741e685e101c619ac2218bb30c161d4a071c013004200ac01d85630bb601f40ee85e10f2e198430491530e02091491684a11212077c44a82a524d2063a01dc07d079a008401585e10ac6004c00c909d00760dcc056913b0cd609dc0df85330c822ecc94188b7131500ee0098021005601f4071803b06e9038e2ed85e10032158c6cc8c3f02c21e4466b80ac8077008401586b10d66178403e83cd15a2006484e8563064a1e5c330860922761d8c2c082c70076327c8128eca80fb004c010802b023e077435986b10bb617842b180e3012201f413181b90752167c10e82410016255c110841f01d1088600a8643146e10f41538b412081077635986b10bb6158c69985970c862ba2071c02b0bc2047c01086b30d62158c2e3841103ba038c84e913b083206fc6f483be83bb110c3358e671e02190c4238ef11bd20c0c1f240e38056047c01086b30d620a2c00986611012038c3e081e1079231c40ce8bfd18d249a44eb84f916c9038e01580210d661ac420885e1023e0a2c2e38de91942077417c817b08420cac25c80e283bb37a40098283077d047e01585e1003200842b181dd06e60dc43c8866b22761d8c0568533001a003c51b8241023e1cc41c5917112ae2f2482641dd8056178400c80210bb6158c00981dd06de1e4433587630c2614cc41e41dd8bc2006484e86b30d6210441ba83250cc244ec0df8581193e262a03ec26d04ca01f41f682408373176c3cb8661075209920b1ce711e320c6c71141319ee612fc7bd402b8056347c01040ada2760a9a015c0210ac602b401585a70c42187433482211dae04c41e683cb0eaa052e211809a805700ac0568c048057008401586688263474c195402b815a00842b181310cca052c0bd81630136189430f821d0055052e01080ad109104c62b191d3249d02b601080ad06e619a2071c57b23f102b601080ad065219a2056c0ad0cd20082056c0210026038c2cd86210c3a1fcc42e86410c7e0f340f081d9015a04c48a580ab10e102b60f084e10159038e0c281b9029616ac0d28021064a0be42b1828b239e06fc3ae82a5017244ec21e8425113e409493481df176e234427680e28373052c01085630c4a187c20986651d0221c40f080ab037102b624580ac829700842b1814b06de38345b7866d047e10940068762829700842b186250c3e3a048e783cf03ba2f8c67284c31f11008601085e1003500860a5802102f6061419942939d2a354a0a5c02102960cc4199801b00260a542d3859b0c46188420c861d0fe6358c1718871079e02ac3ec8292852b00840a583330662006c2ef829506de12e4174838d0d42262a1c6c331066625e489d87630826003434982930a662f2c81242e98042052c198829509720ccc1b781fd0fb244ec1c6915105d10e3617983de85d3052c00d802106661f6489d80ab034e07f4198836f0c4a187c9338868852b33440104159877244b424e414b8026006c0ac859b0fe600840a582e3052a0cb20a5c01b02b21874310859b0b4e474c01085df02fa052c196809b16a61a7c434415982b2008466883b902fa1c2449c415982a20086010801b02b244ec8e9841b0806104c20c81bf071a0dd43fb9245068a40942de82e905250e36566845082b305640bd8185159a1f5a0acc0130036177c2ec8021071a0dd461f83cb02fa05642cd884d0fe6192c3fb41598026006c2ef85d900420e341ba8c3f02fa056421284c1054a1052260c89f1052409425c83df9fa236da1c6c01b013608740058159004217642ef801302c6166c310840d0c3a1fcc3238d3308862d44719887f245e0a942d841638136004c21284ef0e1219b444f85890c0240a4868846d054a0a4a0acc021003617642ef80130c4a187c311840902b20dd41e58c3f107205f43fb41598036188c010801302b20b9c5668709071a27020acc01b0136126431180210e12056445a8149086905661538631098216c40b1865b07bd008601080910036169c2ef81592276474c3b1840304da099c153800d001e00441b8811f0ff217fc3d388268ff303b443687d70d0a0e1c17747a7854e21fc23c87311f6a33720acc0210122006c2d3842504da0dc43d382a5073e056418f47a78036169c048802103fe09b420ac7d9238610520ffc0910b4e05f413640218036126430f86250122169c20987a706e205f40c187f9004202ac65581a709c61ffa010c267054e07fc3ff802111fe138c13d8ca319e91ffe342838d18b11fe60c1817d06e21f6405581a70376065443b87f78d0a1f5a3ecc17d037d1e9e00d80911a490a4e281896b052513ce3d38b2d09e62ce23ebc7d71562141456147d789f2092e27f8ab681db0afc076418f9a0a063c12547d5a49e0cca3d5cd9d0f5636b41298d728f57095c1288eac8f530fe44ed44ef884a30bc04d441d937a271c1cd89be80df1c54003806e875b10741d68ac309de2aea3d3c4e909fe2cca276c4f909da14145a246ff87961bfa35ec5d70d79)) (q (ReplayFast.packedGroup 6 0x10e4629898a83bb0424342838e8373107c02841098d0a470c217405180a209b2052cf1308923c5a028c171040200ec133821d0016217c1b9837102fa0d5c60490550212037c80d877b0906104c028800b014a06e4342829483730ad41c6898a80a3080480d848301be06e41f1887b00a21e6c27c8a348373080402391d7073e114c44b8c4b0d0a3f44217410984ce0804604905502e200ec10e800b10be0dcc1b8817d06ae090c0238109063e120c0808b27048214c4299838712aa10b480c8897189606e46fa8fd10d0a07e2084cc2d0077043420982a303ba107c10081090e12037c01d82e5103e37c201dc2010212038406d803a85cb0a5c75c89ac854704340ee841f0402042407080df01ba036c2418357054645ac67690251136104c17242a382fa04340ee841f0402042406f80dd05e23f6c11c83570906409415142f1821a107c0be81dd0c2e0d5c100810901be0374086848306ba0bc4812838704790bc61ab810d09060dd41ae856b07c50776086841f04da080408481dd021a107c1b885bf04cd084e65d8a5f1441077608686e9021a107c209817d06e60dc41ab82010212037c06e810d0906011c13382410a6214cc1c3895524960a5c0dc82f103ba10da0dcc2130d0a06e2034c0691ac10bd629a902e827f04fc4d5421383ba1a1417a41f58b9e2c2208fc1f5023e084c49342f5a0e20bd21dccfa31b5e3abc1388fa6876b0874005921120ca216a13fc27f15dd0e1e2948842814b02940958387187101ae1dc8e8d00d60ed21dcc30b00d61e621dace8d1ace39aa1a8c55306a23e7c2a88f9c86a315242a58fa083bb20940ee406b80d600a45b641dd83ba1b021a6c34d06a2161c65643a9a30e3c3a1cfcc8108a6063a17bc86f037607840c88da106de0bda1cec5591eb90e3e6e18aac834702940d1438da32a150c143869d09b90d761ae899c8717221c5238a5486bb268c493857113590d560f7812b0e9d0d4e64a8e8311fa3a4219ec9ff0b9a280a179c8d70b9a2362174c4551e590b96681829685c7340c15642c7a4f639ac2a78f2a854f416473a42939cea1f0c795405f9e5e1f0c73c40438086024402f42638606385a122c56304890976113915283bb22744b0418f92aa19ec2f3405f8526158c02f81dd0042091202fc01300860a4c0c7866100be0e7c131405f831e0a4c19481dd00860db433086b10d66158c0108013054e16ec2dc84a120f2097402f81bf0a2e2cac66f42a7875215141f682668527077400d418f83ba063a146c38f15ee125c4874237821e08da115ce1b19f639a20eec0430b4e077430f842504ce01847e941dd8086169c13380430b4e077437e862f09060a4c1ab821d067a002c35e817d052a1a14146864710ee005c393869704562caa14ad1c3153e1e6c558428d89ea138a12ec0c91aa5077601086530086169c0ee86d50c4a1094133806107fe0a34678825d229e230426c9194851b099c03083ff06a633c20eec0430b4e0774212862f0c0233c20eec17d03b909fe146850514b10776204861f0042010c41389f10ca6169c30782430526457c133837104fe470c6a98be1178a07743eb429386e6010a13fd22f0b72476421d4207819200f41ae41f987ba1f0c6b48e751bf239b47378e731cc200a41eb804d023a081c1f041dd878e18cc3698db5123a1e143b64133899612fc7a440e3954e1234479407d8d0a1612021c1f9008604cc071404382660084504807d084a07e42b181330f2205c40be81dd0042004c13f866b06ea010c31e835484ff19844aa8263967e1422122c4530cd507e6099801a83bb063c099c07d002604cc2b181dd0dbe180430e86bf0c86061421281f9185e20a20fcc13303ba00842da856300261edc2f541dd826601f4010801303f207742b189f10ccd07e6099807d03f21bf4330862f0b361c9a0fcc1330042158c0bfc9f10cc904ce0c2802100fa04cc2ff861d084a07e47e94133826605fc03e801303bb1bf4317859b0dfe0dd2099c18503ba166c30e817d02fe004c37f85dd0dfa008409941dd82fe1bf403e81dc83f3005428b849e82ff06140fc807d02fd07e60fc807d004210940be924506ea010c8128829127e12e47618e691b163c4c7e8883e80870d1461780610bf6227c626827f2292404402141f9804207e42ae859b0c4218741b7817d0267004c19884b9048a47147e88c691aee04ca122cd630cf62eea110c9a3133e249c4d983d1136107e603e836f084a19b4010865303ba1b441fe81f902fa0dbc3ec8b1505e60b920fcc0c917d9077621280210c5e17fc7e980150a2e17220bfc0211a6216e428440e38042114c0bc8021002625540bf80e2837328543c08a1c82ff05fc05581a70c9d063e01085e8823f0ed41ce892c80fb1024210841f06ae008403e80ab01922f8428b811f0bd22554229817d094241240d38ad903f208f481289eb1fa2158c2f3866b06de19ea08fc07d0932305430f862500422f8406480ab0842107c24183570026060c0be81a719d2063c08f86510d7a409471081ab13cd047e2ee85d70156069c6748357023e0dd437f8c3f0a6621542be8fd11f8a2bfa0c7d151031e158c740418f823e12b43fb411f86de0cc48a8886880fb01f4010845312aa004c00d80e3967e354a03ec07d0932187c08f80e306e9047e0be811f0d62198425a8c4e823f) (ReplayFast.packedGroup 6 0x1ac0228081211200ec05f80bb06ae011c06f80e100a644ec3b185290a5615d400e405381c2037c06e8357008e109402990550a62255400ed025197a149c00e81b8810301ac086407d82021a3a035c17d00d501ce01d8ba917b2036c06e812280d7104c0398101007602fc05a849b09060d5c02281a50402011c204817110da21bc0c881972042004c5ab8f6100d60be43a0807d0bd2114c0c782f7066101f64338e9f1c42029403e84eb03561e6c1d1407d8b2611c40d5883a80d7120c1ab837504620d141a4828100fa388405286690bce3ec464683e2808b09b41b8806b00760804086901b03a602ec18f80450ec501ae24d841300d605c40be848306e20dcc01d804701020e7c5df8101195e21bc0cb9021096628bc21b40818076120c1b88373040201cc0808caf10de065c20b8685096501ce5df803a80d705f401d80bf177d01a614f8c190c2d01166678266807702340228c01008a02340f3800b043a10247b0841f079600ec034826b00d602dc0098da905d501ae04686cd008901a60228413011a05f40394045988601ac01d808100d202f40468013016e1fc484e913b0806106420980450d7602b4514898b225a1a847f640ad8d76011c077852705a20ee475c833c80d7310c034803b010202f40468013016e1fc40358201015a01a401d8081017a023400980b70fe20574022806b0402011c42c8fc700ae040c06f834d0a4e110c098824082070234100885900ae037c1a681030eaa03d2056cd110f490206663806b80d20114046841f0e1201fa034c069082605c40be8045011a00ec04080bd22761d8c295806a8103023484d806880d7074c05e80b7002608043bd81ef01ba1cb41548289026a1a64107837480d3020404681d3007605c41008081008e006402281ef00d63364034406b82e208040f780dd08d600ec040804700320234035408193160204023803b003205c41588caf0202080415a849b055218c405681a1086e25a427c8fec815b126c01d82a90c6202b2040c08106de05c401d804700320ac4657849b055218c4080817d04020cc425c812b03460e2426e40818936011c01d8019055218c40b882b1195e040410080810cd20ad4056cd0713150206023803b00320ac4204841f02e205f4046828b0d7621ec29e82051fa20c740d084b680ff3ae475f4045811a00ec1008c09008a02048658d1103a62b1406d807f1a5a22646d48fc70ed602b459084df131502b601d8045011a08046048243051603bc05682a90c6205ca056c08d0076080460480451a22406c03f81e9081a432c06d8ac51a5a36a4040889900ae074c121828b015a032c15791be83d31b641178052815b011c07780ad1b463e647ca8e99009a0e72056c30b071d01fe046803b008a0434023807f00320a94056417387ce0ae45fd80010fda0fba088c9e11a1d01fe01d808d008a074c1008c0900fe16942cf8013055218c40b9898a80ff0dc401d808d0402406c688808100fe04443b1407f811a080468890cb181201ae029853100d3492c45140458dd200ec148840902e2011403f815f0ef616cc4c540458076011c209841f003202340b88291052a07a437b8e9f008a32bc08080bd016e0dc40be8cd104020a2c8ea835500d207e41444069840203bc2958539189619ac220806900d507a60b88295020208040f4898a852b00ec02384130032080460482e284e3330432a89c6848327cc4ee8931139a339c4e041dd897a0d941ad8ac880d30f1c16f8069165104465ba82668077023401d41099fa212e419740cb909609b2028cfd1134d00ee084803b040201440888c01158a226401e80ca80a300ec2098109008e014420f87090202120c10080ef1886102459382d32346077417c82411dc60f2c0b0882c84833c346c48e6704e23c120eecdb32422110c69a82411a3a33ca084c1dd0402042408880e101ba406c600817106ae014401d8047019600fc15190c5052a0e2c06642a386ae28948128295988a226a0eec201021230040b8803b019600fc0ee82010222038406d8051008e3364504843b1145077601d8201021230040b880cb007e044407080dd03a6406c028804703ba0dbc664902500a6149c2988955197a00720eec03b040204246008171019600fc0ee4241a38604fa0eec05106ea0804084811101c203740b8817d06ae011c212805320aa463c1c3902509723f4409f410980a2107c01d8101090605c40be8357015608042098b27034e217c6578109037207741b7824083bb2c9c169841f09060d5c1ae860d0cae223c1fd851a821300ec0b8817d0156104c0d38caf0402217c5938051020204241b781dd04830b2411f8531050e07e60d0898a821300ec0b8817d0156104c0d3820110be310c0238051083e0404241837503ba0d241ba81090cd20ad42f3898b071a475a0eec41f09060d5c81289ab09f23aea0dcd025113504261ab810923860d14812813e80a300ec10080511a5a06e40888ac501b6037444c8da905a9014601d80510f8a02ac100804702fa0dc41b981a70372044480d81d301c216940ee838b03f20e7c8df86690f2214e465e924b207242b45fd8c95096507e60708047071631b20eec05100761f141ab817d06e20dcc0dc82010222406c0e981710156069c42f804703ba0e7c8df8539197a475a0eec2d301c2011c0ee84b905de)))) (q (q (q (ReplayFast.packedGroup 6 0x3caa14cc0210b310a562308f4b052a008415184631bb50a562308f4b07ce010c3844289928e298213ec4b91fa109ce0038b2280070de418185550d5a16bc1de87710ee61d3439d82730006086a130c96300ad08c68bb881f046109362ff91771cc5079e04684070085076618782fb062237ea0d3c27d04f624f2089ceb70532038204ac5550a9e3d2a037c4031e69002e1218e551bd10026190806e800f076464d800723662ff404a8c8f0a9e044c5ed800918ca076464d8ca518c20c240d3800a83b3002c5fe811317b60c842ac800918ca06140d3c84516cd044e14480098012323c04ac419000d00261ab800703ce07642c68095001246cc0c340098b1a0024630809517b64734644800b049a15cc64d8681063218d4264865c812b0d5c005821d07960254132829d03421c5a004c00900160cdc167824d0b1a0d5c10e83cb17fa099417e89bb02a20a52004c00b034e00240898c9a834f0d5c5b94009a366001e005826100123194126800718e202ac5fe829d08b2320c210826100160a445b34009803a002402181a685570084155426180120d346388261057200821a6cb7d191e0d541a68ba486ab31c4226845918fa2e3c64141a784c231c2004c0ab0699001e0d3809500122ff4003831717a1001e005857318e22ddc0048bfd034e00d43d880950e6a2f445d58761066e001a004c009069b02540d341f38df207ca180c301235d0d263408257178d03ce6ee80f31e850d1e4548f92863f007405b431d803a010a185cc7b0ead0af62fb82bc859b1bc416642258a66336c11f400796fe001c1124049868a0122178c41308b637da120c38b008e0902051c0a301ca10ea177cf3b08963cac79d844508263d02037c031115a3f84037873c85db031487780c885d702543474207812a081a172c01d0fb50b8e0828c2281db0164076410b803a042a170c013043a002c37e868c818700f406181b5012a220a16fc1fb003a20d216ad00b15bd0b4e106894485a3158c6cc42c9803a232a161c36d22f9054e00981fd02a50b0671b80e1015e232a15cc08d0d990ad60f08a08855f1594563404f804e085c3f78735091e013a151c03718610a462a7812a84d706fc07041eb8832026a035c06b0d4d067625088a2826300740644095815607ac5bb8c71026206745fe80351936318426580950e761ee432f86ab18d107ae0f5819d879e05e40ce41eb803a07ac098826b19361b741e486d50796054435b8c6922b210741838c6083d70a4437281eb173a435c2009239058109ae0be841b0016087420c826a85231b9436a82910c5e18a4023800b043a02dc209817b01350a46005821d084610640be809a826304c4144c17d18c904c6144813106ae16b4148815107963f0c14ac00b07920f2c6308c69066e3aa44e542918796110a098c28907963f0c36e83c90daa0f34211841902fa04c43ac8cd9185631946238c6118d20de4418428982fa0d1c0054285a276010a140c61b158242a212fc2031a2e06da063c0c704be2a9451083971539097e3518bd3074a0ec454a42418482238c24288de848312242498a44846311e4161847a845f16e428c421f847e14cc7124219976230fa05ac6d70d9e0fb405a420f8b6e1a42104c007241d05de00e817702d63b7a0a3c251062a051a000c25500020f12102c559004e0c5c128821880031fb4000420184aa013405e41f99876059c64341e9911648aa0f0c0470832010a0eec1c10dcd074e6908e851c7d06e685c82ba817f06e48e981b9004202fc5ef91bd1d4906e635d82b10ace04d2099c6fd0c4d048e6718cea80a7048c35d81330abe004c029859f02461ce405c80c103fa02443a1815d0cd644bc320864322d206e400f81d304be10d411483b483a702e400980c102ba06e43d08c2b055106e60a48b9282670ac4091c021017e02345f24053834202fc010812302661aec0a88052824704cc20c81a101821aec2af80b9083e336467e85a90846103482f81230376075c23f89c883471b3c93a41a18562063e00e802082e70774749413581821d8a099c6fd0bc2004c3fa86b882630f2c0be8411013504ae02582470179048e0ef81910a6d04362aa85d4820704cc170402d805a009c6a741018a0e140452440fd8a5a14a44be8bc481df1bf42af86b10bae18745d98e3881c3250c27c894081bf16e476e401980320ac206ed1390a81036e2848c1517d9017615f805c817b009c10440bb841a05741438285067221ba05bc413008502d61a4823a815b36ec6a782551bb502965da8bf881171b9c1a48b2a8103115c735407d8a5214b465a4073843e28fa035c6ab115e3d3a022ca2b148100ee2a885491e990076035803b008a054400e83cb1a520baa035c08b003a079c005821d007601140a4801300d62d5c7b0807308163002039c08b003a002c10e826b02fa0112035c08b00e50116046801d0076078489180ab1802104c0d3401d803a011c022808117990116035808d0076011405f80b501760804408835f00fa1fc2040c06b011a00ec02280bf016a02ec100801310220d7c942807d9c020374347406b82fa007420f808d0076074c07e4045808a331a029c847237d011620f801d811a00ec1008053003a05440a78149021a379c02240538076080400e815100e6379c03e401d8402007401d87fb030d0116176868e803b) (ReplayFast.packedGroup 6 0x1abc46884a11c4639c478c81238636483a090c1fd0146290c0dd40a3831e07f402980bf0086007400981510292053c89780a3056202e40d9873902ba33ac0f780e50339028e0fe80a31ef207bc0ae80b9159d010e02186ba80b31cac065404387da016402185a71a361bf463390e4820f05ec13640598fb2016435d40e7857e42c202cc01d00360164050c01d0509016637e80430026048c2ce86b480871aec02191d30d760c7402c80a103ca023c021801d040d028602180a103660ec2050c10700b3028402c808f0dc6007404780a100b2010c0bd8d9f142a237450e903b0f35028635d808f008600740a6812103ca081c00986170b76028465e80e70e3505360d9819500d104861d88042820f05f40214105943a13e450c40c3a1b6110a04fc2bf073d010e047805900861b8c021808f00b200740fc8a1511ba28740fd900b0efa1ebc04f8a1f092e326204fca1d0dfa383c2748a1a8087023c35d81fd0086075430b90870b760f2c1434043811e007428b81fd0d76004c51c905f05de0e3401b803f00860d7a047c18f0d7501660a881bf00b2007414286ba80b3016400e8333029a1aec196907d0d6e1bf400d40598026027c061836f066602640aa88a100b2023a061c0370e81027e1b7809f007a0cca04fc013013e0584177409f803a003400a816511420dbc199808f0fa6030a04bc1ab1a5d00161c98005081231e2002c00519160d4c6398393083e324404f80970c820a6433582f907e21e4c39f8097020e04145af83290fd62dc2083c2f907e21c0c3c187930e7e0f5c36d8107099a2f52083c2f907e21e4c39f86db012e0e4c171812908c211246138c17182a071c19d410596b61334082409f813e025c2af856308c2350204fc0970ac614ac320839305c60fc4381878308c2309c29784491a56027c80c8473099a0d6c5fa8107036a435a002c353000a073c0908be6839f0a8c91b879f0f1e00140e742a3800a048426182a2839f073c1c04121800a0e04251835502421e7c3c781cf87ca073a1aac0970a22144c2878ca723be465459e4353812e474417142a385c6143404b4005897e00143c1870305450016288851306a612ac25480050a3e0fa21a9c79f0f1e0a8e1f8835307ca0a8c20f837e86a71084211837c867f008406f433b87c6037a171c2e308c62e9a130c3270c860982171c33b174e144c28782e313122c7424d80af12310b8e17181be86770b8c1c0809723660dfc2b383c308621064201833f06fa0cec2a783f1009a1e4c5bd873f06f61b6c3c8835285c731cc84e809685470fc41f28b8c824318ec09084b0820b04145b040978726104c04b4175818a05a40ba838c853310841c9409798e6118464b8097174e0a8c23182988547327420984190836100c1be837f06760fc43c9873f23a60f0c91d833e85330e0464e8513083e10242108cff19de2de42a583f7063e33120e7c42116f1071e30f8625077104167f783f0812f32740e781c7072631245ff8c6b053204145b480270f9a1cd43c6809718fe0f8c60a42998042071e00e82e30bd203240e38f75053230c4151900f18e6010c01e8b691922470c566835485c7011c0108393008e073c0648c6b09320b8a1aac88917fd0b8e28a85110a1e30545228b1f1eea357c1aa41cf993a0fb41c9801d054a02745c482e30c46042c6398b6917fe324401e8bdd09a2073a1f6c01d0035073e1908888838f1b2428881c7039e1b0c2878a53123616545a143e58a2a144c1f943e389360082185c30b0c710f86455841f1c7a3c3c6c48e67200615542028f5d009a3c121cdd1d3037d0e561ca8a9f152e0e6c55b43df8dc211546da43b5876a026a09ec031027a086a1eec1f724250b5e009833904ee0b5a042c013010a01e417742d782ba07ba126c2d714e5052e2068419049a052a16bca7907ba0b5c3cd43dd803a124c47442d787ba29f4539836b06ce26dc16b8a6287bb29f453983dd06d60d9c1b089b714c629a4048874114f214044a543dd803a29cc53d88e90a7e29e21e8ccdb0a9a192463b42bd8b1a1aba0f9c2bd203e07ca036cc25009a01b21e7c923166d0f3636d80271715087e32886ba800f001c10f4177800e05da1e5c00710f9077600381dc81df001c07741e9800e07a2045c0070115032e00380ca8793001c20b43bf800e3b7a1ddc00715a10ee60038ce8825b001c09643b1800e2fba1d2c00718e90e8e003888a873f001c1fa439d800e21ca1cbc00710d90e3e003886a871b001c42f438b800e216a1c4c00710ad00e60038038870b001c37341ef800e07ba1b6c49722890d760038afa86b7001c625435595aa2b8c1cb8af8841b083404e801d21ae083400e809d0cd21f542af80c51f2e00dc3848948841b0d341aa8669041a030404e89ef03fa01ec933801e86ab0544334434d813a0d346288286869b0074106809d0192145c38d81fd22a108066fc8e1f1c4e357404a8200808b0eec0708a0b00890c1e18283071c550d0e73a829b1e950cde2dd801d004217aa18cc7790eee1d9c3b7838506850c0e33086630a890bee01082a885df001c0fe8aea85870b0c546884e85af169c849426b853e0b5c135429d8d66365414e86b31b2a104c22d8d908573286450e84fd09ce038456c8a1a849f436c127429d88c2363214ac29505de3d2c209804308421c2214ac2950826)) (q (ReplayFast.packedGroup 6 0x46fc31e8643049d05de6b7817683c304dc7388aa906123c243c88ef682ef3cfc08e804d1b2200940a187210e2605dc7a08b911fea07547934177809a10340f18d90821710647a040bd8f8639c2026c1850836108c025cf27005700ac1f3817b03c100ae0158e710ab63644025804d117202f2026c3e703c23d04026810b084901366c883e71e123b2404d867d07ae0134001809f0996347c7a2404d807a05da025cd91009601347648f31021709b461783e703c207945f68509007a3054085907883cb0f9c04f41e180563c247118aa903c9055e0ab80030cd106a66ec81a91e31018e21181ed0abe3c9c79f84c7026e39c46b787c30486033483581e100c63c620f6cf451e7e3c9c2ab8e71064206320f2ce71026e48343e18f2683c73fd479841d588063cc2081d1c320ba040a0b4c6b102d1074605780b101c1073e16f915512e9071e18983111c55026604c8b9e838b399c7818a170f85037600e82fa80b71bd43458cb30b1d00ce01a805a806300cc0188c1e80e3071406e88cf051201c4792895e81bb451406e895d03e223d20e2c8f1154629847928aa081bb451453280dd157d070605790d4837b1bd43778b4a83770ac413541b580420aba0d5c45f05e10676010822f1aea11e201fc41b033a066420c8709007d022e001808a833b06643b5403f807e3f2c89d86bb0115066600e803f1f9605c40628fb30a5a05f40fe800314720bdc34283310fad064e468926b1941022e7188a030a0a27ca00dc08b0d66006a0c8c2f9103505e63878ba082eb303416540c5807e0324062802121dd05ce8bb8480820b04142f441698d660e12017c02f005200d46a54165840e185a0aac54b0f75054e37d81ec829712640f0814a829b39e46cb812b1d9900262a582550011051e5d6823882833c246c88e231e4e051c79f413f8ed21a2a096c03d02e9041600180c881df009c2bc40639e7e388c892853b23f1016661e890d06ce0a32029d13b0735010e15982490e15000e082800300a6010c00e805900c644645f091a880c7041409681fd0006014c021912f22a2080a02cc1050006014c0219169027e04b4077800300a6016437e91d7202a018a03cc555023604f202cc12d01de000c02c8053003a02fc8eb86e300f104fe8978202820b04b40fe8003008607545ef886f03de06448d480ef0006014c14f80bf020904b6029814f03fa03bc0018043025a09848b481bd032e46ac14f82b9145e3c7c2338dd081df000c0298043003a07f4077813f028200f40b48272828344ec0fe905f147206ec4378197032246a475a9011012e02fc7e28199155d04fe0fe80430ac604fc0ca88a722d104fe077913b03fa010c2b1800300b2014c00e813f20be41840dd838d006e065c0c881c118623ad48d481e3012e05cc725413f81de04b6029801d02d6081a077c1fd0086000c02c8053037e06f48228197032605348ef8c130dc605f40e28f01145e284a051c6b10d6603bc1dd400382a2000c0fe80a300a6007482f9061024300dc1394003814600741428043064a45a41b78357102e05440fe80a305f2016402981a5025a1bf482f8a3924ce0e3425d80030a86080c302853119b219b423a9057053a05040908df91cde39d426184d7027e2cc42c88b2e824304840aa829b068638a46d8815282ab3c7470d825502a704746424121812a048410041419e8e113c79c412d80860c948b4881702a207f405182f900a6069439c9117147204b42e18003a3ae05047398f1b1e8e3be40018ee68283475c0aa81411bf239a473081531cc905567148f1f1dfa3bac0a9c4c306f228b20a0c5550242385c70d80031c25048608e813c814705440df40598242010c02c86b30d62158c05186df0e860772051c043037e054c88c91df0282014c051866102fa041c86d841f0832244c8fe40a38086016435886b3070a0e742b180130a8a1ccc2c180a282a7016402985bb03fa45e20a0c053024206fc7e08fbb029a07f40f74121808601643a18053024205040ff82448283418482f8a390109048605080588147028c13240e79dfa39dc1848e28800b00148a140cb800a074204cc0050f69018e05f806280f3237450a8a1d0a7e287a02cc05300f207f40098739222e039c0d9812100b20b9427283891fba032a02cc1b3029e05240fe809906721c6c01c8058824305f4073410782fa041a073c7430086014c0fe81bb032e06540c891a91d6a44bc12f91d7017e0ae203cc1bf02fa01e205dc1fd079602ea03cc14f008609840a8824300a6445c0a9829f21b601e4136891307c102fe1158c8d04c637e2051c26702da05e451c80e6813f027c1748f42813f118422d8f2680a7063c158818f0552030404f82790b8a3dd40c7853100a602fc163801303fa028c76c815d0516010c0d28a3903760bbc0c8912f1d6a0be43a180971c420504391873b02421abc6208bfa824301547ed823a81cf0214133409f813e004c0fe80a31db203040ae818f0086198433185450e7228e40dd926722a20bbc1c182350f41027e0fe80a30182014c0218387013e039c521809108ee0e2c13340e7802607f40518ed902ba014c09080e705dd0486114807904cd027e021838700a602fc163801d002607f40518ed90182063c090908f013e005c39c880122c20dd4173409f802605740fe81a505de007c04f80eb022a) (ReplayFast.packedGroup 6 0x356c12d8d710e9213443f28688816f007c00e8003161a28ec20f84210e1202dc2e98db1052901a61b78aca803f037400e8013018e02e40608069090632a40108ae70b4618ac00f85a10b360d8c2068173055101a60148003161a004c06380b901820574585803903fa039415e821d160a19c4210818706ae2bf432a86870fba1d948c68acb06de0d14550866900d23bfa072c4211616000c3b48013018e02e4060815d007207f40c3803f083e2c141ab8afd0d5e335410e87dd0eca4634565836f0cd226a206ecb0b003a24045848591092a000c0148b0d0b9a008420f8f4a818f00e40df40bb8f461c7426981cd038603e2034c3071e420c1c1868e1a80b3214c1e4403980720374034403980d205240a781fd00720b5c0d981a0807300e42b0806902a207f402c80bb017230ac14080030a5614e46018135086e040c1ca40bb83fa01a41588059854a16ec1d0403982fa01a400e802100d20aa40a880030cd201a40ca80590292053c0fe801304f61c6c01c83a301ea0d6414580131e22110c0d38547029901a602c8149029e05440fe801d002605ac034817d000602ec0ca886f0cd2039406391d7079603b401c80f5134a058c4fc82711e41031e33480630dc63c4205dc05902d607f40a4814f017607bc19c838f000605f40348151018e3c048eb86e28177000c13f81970366000c0be806902d605440a4814f052e02ec29c8c0303220eb2034c06902d605240a785bb017501a60be815100d2016437180031e02031c49080631e2101a60b5801d02c901660be817b04da169c0a4814f02a200740b5817d083e1034084800302ae01a401480590c0e3c42034c003081a107c0b58149029e05440fe801d0026039423f83b105d6214c1a08069055609fa084c01302be1ff2077c17718ed038e00682d88193071c0e940558a520152061c6f90379029e01080c8806b00d407740a38b4e052a046c0670411020e009821880d30a2c03440558a661ea2021c20b08d9002e05180430846023420d840f08420614014924502f6021c03d80a7001601547e88a2309720cbc06140558d5e2b3402a832f21b6051c0714055959a0f1c25c8083023e0154009836b141a04241e7411f80262a7c41b810985ba162a053cacd02c6029c86d84b91fa20714149868100bd029e566808309720cbc2218a231381028e211808d0836103c2108185008600a40bd818102de2b340518de9196e042465f40a3959a01ec043808d2386004c15b887522ee051c19782dd1736029a041c3c7159a3f4404180559c323c0c0c68f0a8087108c02a8421008600743578ca10051015602380430ac60084051817e8087010c2b18055030a047c335404380aa158c0c2811f008605ec0ea86b30d6205a4195834b0749047e1058533047e14e43218d328147004c05186b100061acc20d8421011a008406486af0582374408f866103ba0cfc22341dd802613c208fc563225e19ac0ee8245023e190c3008b9683ab19a41128664835345fc6e7416382c628020bbc67907a1058e0b18501126d058e00184ff140d05161ab879a828708743ba4141882600a2021c0431af9033611e80cc826f108c0f541298ace1e4208ec4210051046e18a830f1c35042e1e990bf131900be6128f2a804700bc3f18d71004636fa053c0e5003e1d1c05381ee819b1abc46840cb8ace19aa05ec6f50de228f2049c0cf0195018e1098a4c809b0d0c78e404b9c3638ec18a82ff1cf900a6031802900561064793804b0996349c7a2404b805610649068028805700a4015804b08064832025c02b02c6012a015cf4100c601346c881291ce22ef4013817d1e1200ac79384031e62024c02ec3170d020f6a025c04d1b223d0473886db0e7a1c540138bbd03c500a605e8e2300523d0403181291ce2012c784805d01271b2c7a2405d8a9e018c0268d91040a1a0439d87b90602042a025c0bd02fa388a014c029017a388c20c8f091e4e01347388e4100961f3c7a24029809a364405e8e2308323c9c01480630cfe3d14738852f0f161cfc08d8f1901263eb43e687c3199a376477280cd05162c5400e805c823701346c88f2700523d0c7fb8f18817b018c0268d91004a02f43918e71026e047441081430236042a08ec04d026e04742b3855f02c61a6a08ec063017a1c8c0268d91004a07840a181150d95042e25c8ef6817b1e1c39d804d1b2239c405e8f45023a159c0f086db021504762978f26817b39c43c3873b009a364401288ad177a10646498f2680c73cfc0268d9100c63d1431a8e71004e15640a08e231042047426480bd0e6a1cf439d879d0e4a1ee4257814509ee47aa05ec1411c4639c40318f45009a22b405e8bbc828305f403181411e823d147388559009a3644784802b040a3c9c39b87bf069207520a0cf3f00c63d1420c8f27098a10647938e711e8a01340be8f091c821f3a05ec41903d9018e05e80631e7e05047118177083212fc7934177809a36447388e411e123d040158f270ace100c79885251dee0bf41e64141809a36447388027017a39047848137028210647a083c50e7a1c547fa81d4817b018c79f804d02fa388c263811d1e4e159c20c8fb30f223d0478c81a9191a39c45de8c8480c7013405e817702fa388c5de841900c505de05e804d1c8102f60bb8e23213a012e0be8f27009602f40be8f0905f2))) (q (q (ReplayFast.packedGroup 6 0x11e005862a808b002c2f44011815e0042015c34f045a004c161400b8016006c0158423026e029c010402b80c200ac0c7800b000627c403084830026159400784190866200a005c12100161874030802b890600ac21280910265002e03084830016439437e81588017011403080470036002c04d870911a1026e03080450906031a022c18f00c2120c01580470bfe49ac23f8231014618bc0ef81d70b561bf40da842502f60e4409a81b7008a1912030c11d0052018400d862304d90186014862300360432015c01b0056103c2019055013500ae207818f00c227c41fc8403081a102400d80f509de00ac075880a81eb006c206826c8057006c201809b081a10240c7804709de19b4015914f0e1249bc6cf80f480c3004c00d85dd0dfa175c201813f0bfe103c04d8061087e209c1ae413f8806006c82a840f013504d691c8bc08267002c212412589062424201819c8243003c20c801b23661dac086c70900d1012e02581d91c320c6c1828e7a820b063c08240f7868e386a066c0c104cd02f6060826c8173178c2b440758df202f451f405d8a920494086405984da058a008c4892251003e0a0800f0836474c201803f003610646a4801108ba35646a58d511aae01746aa401188ba02e2007c419001e106c8e98403007e006c209801100b2117475687ab1d62380c03a868101ee133c38340599a9202e46e28dc11b8e2bcc0aa4011803636f422e8e8a801f106400d8429001e1064008400f8242106c8e984190826063c066800f134e04cc02c89ac801f048420c84130aca1d8c007803f054e063c2b283371a0249248b541339f523e942648e52819b006c13640b58eda1e543de84892375004620d84030036104c00e818f00220abc136819300550046099801d0aca1d8c008800d0836006c37e83b90bfa02d430085ff04da0332099c18f0aca1d8c00884532091048612a858d0836006c1368068817302e46f1411f806a086a084c1f703f6238a018c0311bfd040e2fb86f10c3103de6b98ea30a46380a060c41f018103a600e8caa81b7157435d40a78afe169c31b4089814e02244c240a7966a02842748b2e814300e488340898a022cd2029c01b0559008601c9050800b00143bb401b831e006c001802101ee3ee2010c0a1063a159400d8003031e004c18f86170bd600a4120840301b5006e0c78159063a006c02380a70aca014c37e8763104e003c0448775063e439405a8a9b0c2e090200dc31f00520c7400e8021045e159418f801300a624242f489551aea083c0ce80e908fa10140f3801b04cd03de2b2831c815337e412a8e2680a7014c05440b58c3e00a2054c1410639014e00e8021056a02a4029831c8153007418e80a70152159401080f7016a17fc2fe8241019a39fc30b40b5803a008418e8565014e03dc24180b50c5e1abc37e82c102f2374207bc891066902d600e831d015200842b28013016a474c3b1800d047a08e4298853312aa194c1688d6d05c207e434a85848153002c054801d00420c7424192490ebe06d423e801d063a00842b282411f72185a054c01d00420c74241822f015103d64668493138503b6076893513fe000c50284fb13e903b64ff84fd13e9039601c881c81bb000c4b940db8a5614e42dc896e819308545d1919f1c91030606080c78832036c04f40c1803a106404f85090042028c80740b98e5e094c1288d56816f02e407080b714aa13ec52540b9949613f452a40b780062972045c0c908dd01fe59d8a4b167617345274069811601fa02cc4930922232c02389ae80ab00e4173401f803e278c048801f13c62c2c063801d120200e40fe801308ee2b2c339805504de027402c8a3b018227bc001835706e62c3455081c918422b6c3ee8275203a1d9453a866905761a1458482cf0eea08748ae405980060a2c02a826f03fa007c4f1803908ee031c055806900b22a82034c03906e60d34199405996162c3457e8acb05f222943ef875115420edc2e982a080ab01540ef80392209015601c80c70026015406080b913de0e5c0cb84ea80ab01540348aa116162bf432c80c703fa007c4f1803908ee19dc5658b0502b619cc055801d120228ec01480592142126453a8af50bf2050c185405982b619cc4808b091ec612842e88fc908d21f9c3ee87e50f461c743b287c709aa03dc8c68c350e8a185202ac0691542031c01f81fd003e278c01c8477003a240400984831952125402a8b090b4e42842ff83b502e20a1402c81330cd20f7a034c1fd003e278c01c80c7003a24040098373007e1ba40148ca9092a41e402a83b51611007e121801f1616031c0fe801d00d20da42bb8aa102c204843a04069848600e40fe8069016e3c342119065242207a407a40b780d202dc1218b0b018e16342c88b0901ba18ac0058d8881bb090c01c81fd00ca3974908866d007e1092034c0b71616031c00e828500d216342c8862b161101a60728419003e03745858b050ce22bf451d803900062c3409f86550fba1d940348e6b1bf239e42638b550c8239ca072c0c7003a0a1405b801f1476000c3158f4b03ea2c32034c211048e2a848c6806881bb06146c9818516162c143388afd003e28ec01c841901ba0844550836f1596039412c821d13a2000c6ae813f098e1f9c3d1867481cb19c43a587490f461f942528675027e2c1c2518ad881bb) (ReplayFast.packedGroup 6 0x41e489f825d043a09bc54c8a93063201fc001842a80d700b40ae807f015e000c4ae405382ba0404059819b0efa1c740238a1d00d601bc8b18b4f04de02ac029404d82ba0134080406b820201bc0ae80b3033601ac4e185ed156901ae03786e900510136059819b156a01bc2f689c2806f0f6426a4027808e02da00fc01f0842009a00fc42100520244026803702de106c0c0818502260644781811d06d604a400f404d88ae026c012404780d60304014800b004a01343088099008e475c14f828b013a06ca04cc18500b901ae005829f051606f4005829f0516475c0b8848301320d340fc91c300d62adc59c8b03028a0cca04cc03900160a2c14f817923ad009e0058026807b3094234803c80bf170402f4027804e03fa040c0af11920f7406880d301e21c12002c005217d01b6266847080bb006c0128029004e020400d80250052115c00d8025004e00bc018815f02d201b400d80250052184474f835704361cdc3df84571b1a31bc238805d0a3a2e0c375856f0ada3c4c35286a9013105a600d8027004a00a422b802f1c3a0c6c789415f804e006c012802908ae3caa0acc5cd004905064f189fb21be04da091d1ef0111028609180288113028404440ed814203b209cc0a114b502de05080b682170284085401981420062061c0a1018504ce050818c80e3028403840a581420292098c0a1067904b60508194825302840c9412581420b52091c0a102e504760508168822b02847b141138142057a088c0a120d5043e050898e820b02844bb410181422afa07dc0a1161103d60508a8681e7028409240e781422a0205ac0a1129d02c60508b46815b02844ca40a781422c3a051c0a11511025600d8e9f0d5e2d946c6812b1d89009e013802d80160092013c027083200fc04a85490826100c20d8dbb015a00a46ea8d4f005a041405a4095883206ac0a0400f88360254051800f0049028e013803f1bb50256050870904da03b40a080a3011b184401240598e12016203fc0a11586173455f406f8142061a01ec0a1023900be00d802f0836029c5c0402f803600f4037817d004a00bc013c413004d00be0128027004a03043848b630e6a1c0c0128465005e3632037c0a1053e00b401285551a9e03040be80ad1bb609b410b80ed0c2200a42098dd3183610246ea406d85363c4a017c0a1081204747918469083e00ba013c45f0051009601281111b290096012803f004a39dc01380c100ca397c7a58413080600a40798f3500da121c4bd4025814239dc01380c100ca397c7a580251bba03fc204811d1e6a11a4612806d0f2602c491a4025807a000607d80011e5a38a40888d951a6e040473b8db101ea043c0d2811502463c7a000c1111cee106472f80951e9638a46ca802500021ec420987350e7a1cdc01487030e2a1efc5f4806e800339dc0008e290642039c0948f4e800338a40888d951e1e39dc18a80c11e9602541e2800100fe2dec0468f35034a100c07ac1111b2a3cb407a80e9021d04460508091022210840b480288223061421183a881eb028439a870301fe102407a811c821f1cf43c48e2907ae359426386cb1e8d04067148e7701f61b6c18d8f1e81f703047a540f588d2309479a40c781a603ea050c0c702b2028407a403d807200f40da40e3803e25d2023c26d0e12011a06fc1390361036e6eb8c990d8e0442059caa109f22a7a008c1f1002101d630780748153157c06d40a7807204b200ac01501c5013e123804e80ff09541e640458006011401c8331097206fc01f8fd0808b01141b980c106ae01fc0148413014e0be43cd800b13e62ce42e08e5f08e2174c35483a6814f043c00f407f8182029a022c37305f203041ab8039034a0cc425c80450516070c00583511fa227ac7468471107602a2022c7d9000600e419884b906e603041ab800b03323f444f5807f1cbd00ce0b582df0066067201ac4771225008e24b926c8017063c02280350a0200d4001818f0262002c00d84f902ee044c0148413083e10842048dd31bb6353c6ea80230e122f3a01ac003031e04c40058035130604cc4c781d1092a00a42098dd31aa6132c06f8dde806b000c0c781310016114c080801b0166262c34a8c9f01be403c0d48034839f05440e4c4fd02ad0406001818f020203820e3cd6d0ea9070e00d803f0561017612a8b4d2202017201ad067166d00ce0fb8132806300cc01a8030837b000c09841b79a4623fa084cd5d1c160a44713401d803a04220dac01d05d906ce00e8bc0834f0074281401380260c0a0cec01d039d031600e80c480e30074038412d803a04b202ac01300a9044e00e8112832f004c1774195803a0bca0c9c01d051d064600e83be831b00743014187803a1eca0bfc013050505ee00e83b282f300743864177803a330a0b9c01d121105c600e8b8682d700748aa4169803a32820b2c01d2081057e00e916682bb007447a415b803a22ea0abc01d11c1055600e88e682a30074471414f803a22f20a6c01d11b5052e00e88ee829300744754147803a247a0a1c01d11a504fe00e8914826f007446a4135803a231a099c01d1189049600e88ec82430074480411d803a1282082c611035503d627684f280af00e402b4047808e03b2075c36506ce058a063c00b0e72030467540a78906011a051c00b003a049204dc00b003a0412030c221134d)) (q (ReplayFast.packedGroup 6 0x49421284830bda04ba01ac0ed06ae050c29f89f280530044754896b010a275a00bcd0901b2088c6b0400d818200a40108035003600942aa8017001a00bc024c047003e012418d81088093011c00f8d8b02563b0a00bc0c1002d00de01781f8802f00bc02380370052008401a801f03f202548f38017009100de0148035006e003400f80cc801b0084326834500fa459403f812700ae00340db4037805e011c121802900422d9401b831b1c3900a6028801f006a0c8c00d832505ea011c02981c7083e103401481e513a23634791804f1d89014e01a8323064a0be413e8009808e007c6668e8d00be38740048f2a80a30dcc01a4037808e2faa01ac02b003e030438480008057007c05e4027803e008408d8e1906363d9451484cd033d00760608708800b011c25c805080070db400882270056008a000c001031e03b4008802500060014016812d0a7e04c2002c001031e0094001802302620044076800506da069a002c0ed02f60aa413780aa800700040c780230006001424180271d720354001801101da24cc0e0800300220eac154802104de0072013c13702b613f40a1401d81da004437c80ab22c60aec2bb901d01de1ddc4eb9214800b04740144001808e000400180e1000a14044d64005804e011c03a80910002000c0708033004600741b880350046011c013800301c20dc401b80330bee054451d8a5701aa0d9c010805300b6019433786c51a8e062c2908005146101960238a571476054401380750016000c0118683011a01bc38e81d1169d016e01987dd0fd240743bf8639021608740ed852080a729241b886510d02014c017841906e23f4425c808a80a7003c01789a8806f01d4017803502a228ec52b8a4914a219c486f805b0ca216340078a22806b00ac0e4401d839e00741ab83730042140451d8a57144e292433980a4803b035403a802b1476295c3d68a2703e619cc89e805a8003009c0238023006e024402981a5007207f4005800108ee00d41b9801d02a2055427d8156803b01ec01580e30f5a007429f8a5914ae289c5248655163100d604881fd007200d42e68a4102aa14fc52c405380a6019c0134053808e03842808a58806f011c4d980470a1600dc070402b892e208c0374023812629d401580651506014c0114065804201941b380710a7e020a038c02100e20d9c0198065010e05244328861129a066c3be871d0df21254040818903361df438e872907561be424a80af01be0202038c0710006008c5424071804213fc0a480710499019612680e700ca13f405a406580ca000c05140658d46039c011c02309fe2a2a029c24d000613f44a8402b810e01a4048808700d20dcc05e4023810613fc043806914ee028c29f805306da0d5c1b0802114d600ac4a9803900460192015c08700d20ebc1cc8a0f005629c2041c4ff0296000c041408583f6002c3398361043e315a032c03903fa058404292108047033c44c80650045021e121801100d2023c043836b01e9021e043808f01ce124c3cd8010811f002c01285cd011e04cc5428a8b0022021c0fb80690b220dac06d408f8006023c4a6809389f20932047c011010e07dc37c80690006023c1ea84950a0217b4541408f86d62a0c2808950810f011c079814d031e00942e6814b00060524041c501029d013e02780ec80f71da40618153161501e60b1801101d61e6c4d58659028101c653a8a83116229fa017c01f018201c4060801b005e009400f805d08261184735407184da0432031c0b300e100ee02e826c806f03040168047016e01d4008801d07aa002c01b8d6b113617b40394037808e02dc00580250006026c00580250072000c0d280471c4e00dc334832505f23bec03c8e74806f00e4713802d008e02dc03a8011003a0f543be800b004a000c0d283c11e9a00ec03182f9008a39d4043807b02da04f40cb8119022e024a016c01101d60344010401181a6048400881f101c5004606980e301a6029c0348b0b15fa011c51d88930242031c5828671002211a404782cd13da17c42f980830fce1e8c38e802d0b9602bc05d80f9094e073401b408381a601a40538b0b008e28ec57e8b050ce204542c88082811f19c408a85910f961f84041c6830ca219540478b0c802304840088af4802b0dbc66d82a9002a09dc13c8083219a18b405482d307d602e2069c4f9046e140406e40d1803e0d5c023874102fe1c5a054c0a90221029e06881050006022407d84fb014d034607d84fd0111031e063812901f5031e0948495024102ce904804a815706e491040a58cb2315a025c32b00960082045c32f0116008204ec3310041026e09c8591014901fe594816701ed01c6566806b86660082029c3670a7d0046008871f0dd90086010805300d6092a037c5f70eb61f4431c8619043a16348db406b8006136a033c00b02b1015600f805480a713e4010402d80ce031a010c0b3005a28344e18ab5005a19dc080806f06ae014c55c867102c20244010895d14ca02cc0ae806b0b1a17dc0fb8269043a18e43ad901d0e3a1ddc5a781af217d01ae0808a650bee02cc37c806f02ba002c08180710f961f243f0901d0d0618e4328821d03462c6a029c22717e600a2026c6f90bee1c6431c82570bdd00b60238a1d009a0404037815d01661be40cd802d00a6299403583dd0396073406b8aab22a6) (ReplayFast.packedGroup 5 0x60801f0016001401780470002000c00c808d000e0d5c00685910021001e0028003008e0004005808d0e12003c004802d008e06b400a400580560014015818500ba090c01780070812004a000c001016d005600080e080230004039400d8002226a004c0010de5001620c801b083e027a000c0c1001200040028357180900060068009003a0044016800106d61abc10e8015002e04fc09a84fd028d005e000836b0226013200ac0ad011213f4058400d805e00241ab800d180a0012006c18f00120074016801f00420aa41ab870900b20ac400b806b005200541064009801e002400680990122090c01c84090826004a006c00f0132004400780090072108420980310812120c00180190f3600340368122801302640048091048610242098107002700c4006c003002600347fa87110e0600f2004c099004600bc210841300120062011c00f013200740d080c5081210840178023004a025c07486ca804b09f404e40238022013c01a40219332008a000c2b30001005601080150045007684980208007000c73a4019800637e200bc0031cd1004e0018d68801f000c733400d800639b2004c0110066049424184090f3601e4004813b021e17b44c840098022013c4f9400581d60042001c00b005e0014001804a800b0094002801f01820174209846108e10016034802b06e6008401780bf0007000c01f800500120c9c00581ba8013000c20c800f0006007c20c800788260172002c003000a008400181f90082015a002c6430195000e00f804700060084002801b02fa030400382430d5e3794813831b0401001e002801b000e030474f817d0c86000c0108009009203f43354009801a001400d80030182007c605900502fa008400f80470076002418d84090401002602385e4800f000c01b8020800b03040018047005e009a001c003001a103420f91770141000e00f8003000a0c8c17c8047064a006c17a811f0e761dcc6f28e5f06de1704354800723960ddc1de85070011001e0018005064a0c8c7e88008800b007c00e40038182424c006801f0006006c1b783250306011400280190552266400982bf02ca001a002c325005e0012009c003064a007c1b7801b008e0be401780c90e6a1d8400682b31332472c00b8009864a00bc17c8008800700bc84982f9008e003400f83330c8601440058013000612e438b81c48007011c16480ed00221be416d8043134226b407083990005004e0069093005e0ccc321805100260154158899901d2018a009c3330466002c15882a904f2004c1064051803e3034023870102ea0b142b185690dbe083403b82b101ca0182027c0890066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27992 : (runProg 6 (evenMask 217) (s27992,get4 s27992 0) p27992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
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
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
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
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h46 h76 h82 h88 h94 h96 h100 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2283 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27992 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3986,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 (R u76 Z789 76) 79),(R (R Z5308 u112 112) u124 124),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u100 Z1845 100),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u127 Z2841 127),(R Z7044 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z179,Z4482,Z179,Z179⟩,⟨Z1070,(R Z5503 u112 112),Z1070,Z1070⟩,⟨Z2029,(R (R Z6372 u24 24) u88 88),Z2029,Z2029⟩,⟨Z3086,(R Z7218 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z383,(R (R Z4855 u96 96) u112 112),Z383,Z383⟩,⟨Z1292,(R (R (R Z5736 u96 96) u106 106) u124 124),Z1292,Z1292⟩,⟨(R u46 (R u38 Z2363 38) 46),Z6562,(R u46 (R u38 Z2363 38) 46),(R u46 (R u38 Z2363 38) 46)⟩,⟨Z3317,(R (R (R Z7501 u24 24) u88 88) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z5173 u106 106),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1465,Z5998,Z1465,Z1465⟩,⟨(R u113 Z2632 113),Z6776,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3620,Z7672,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z4142,Z35,Z35⟩,⟨Z939,Z5339,Z939,Z939⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z6212 u82 82),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2896,(R (R Z7087 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z232 65),(R Z4656 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1100 u24 24),(R (R Z5538 u96 96) u112 112),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z6406 u94 94),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u127 Z3166 127),(R Z7256 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4900 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1308,(R Z5832 u112 112),Z1308,Z1308⟩,⟨(R u49 Z2514 49),Z6600,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3413,(R (R (R Z7521 u24 24) u88 88) u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z660 79),Z5196,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1507,Z6040,Z1507,Z1507⟩,⟨(R u100 Z2685 100),(R Z6836 u94 94),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3719,Z7768,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4254,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z969,(R Z5372 u96 96),Z969,Z969⟩,⟨(R u38 Z1925 38),Z6272,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2946 113),(R Z7118 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z290,(R Z4757 u96 96),Z290,Z290⟩,⟨Z1168,(R (R Z5582 u112 112) u124 124),Z1168,Z1168⟩,⟨(R u46 Z2142 46),(R Z6452 u94 94),(R u46 Z2142 46),(R u46 Z2142 46)⟩,⟨(R u63 Z3234 63),(R (R Z7308 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z482 u12 12),(R Z5081 u106 106),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1364,(R (R Z5859 u107 107) u112 112),Z1364,Z1364⟩,⟨(R u113 Z2538 113),Z6703,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3498,(R (R Z7549 u24 24) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),(R Z5228 u106 106),(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6070,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2743 113),(R Z6908 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4353 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1006,(R Z5420 u96 96),Z1006,Z1006⟩,⟨(R u46 (R u38 Z1941 38) 46),(R (R Z6350 u24 24) u88 88),(R u46 (R u38 Z1941 38) 46),(R u46 (R u38 Z1941 38) 46)⟩,⟨Z2998,(R (R (R Z7188 u24 24) u82 82) u88 88),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z335 79),(R Z4792 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1267,(R Z5662 u96 96),Z1267,Z1267⟩,⟨(R Z2344 u110 110),(R Z6504 u94 94),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3258 127),(R (R Z7401 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5114,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1401,(R Z5964 u82 82),Z1401,Z1401⟩,⟨(R u113 Z2570 113),Z6738,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3557,Z7617,Z3557,Z3557⟩⟩,⟨⟨(R u79 Z749 79),(R Z5263 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6118,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2794,Z6972,Z2794,Z2794⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4002,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5316 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z6188 u82 82),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u127 Z2850 127),(R Z7052 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u100 Z183 100),Z4502,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1075,Z5507,Z1075,Z1075⟩,⟨(R u38 Z2034 38),(R (R Z6378 u24 24) u88 88),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z3095 u44 44),(R (R Z7227 u82 82) u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4879 u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1296,(R (R Z5747 u96 96) u112 112),Z1296,Z1296⟩,⟨(R u46 Z2367 46),Z6568,(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨Z3324,(R (R Z7505 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z5179 u107 107) u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1492,Z6008,Z1492,Z1492⟩,⟨(R u113 Z2636 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3639,(R Z7695 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4178,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z949,(R Z5350 u124 124),Z949,Z949⟩,⟨(R u38 Z1873 38),(R Z6228 u82 82),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2907 u88 88),(R (R Z7093 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4674 u107 107),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),Z5561,(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2104,Z6412,Z2104,Z2104⟩,⟨Z3195,(R Z7270 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z441 65),Z5059,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1330,Z5836,Z1330,Z1330⟩,⟨(R u113 Z2525 113),Z6622,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3456,(R (R Z7525 u24 24) u88 88),Z3456,Z3456⟩⟩,⟨⟨Z688,(R Z5202 u107 107),Z688,Z688⟩,⟨Z1511,(R (R Z6048 u24 24) u88 88),Z1511,Z1511⟩,⟨(R Z2695 u124 124),Z6856,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3758,Z7831,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4270 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z974,(R (R Z5399 u106 106) u112 112),Z974,Z974⟩,⟨(R u46 (R u38 Z1929 38) 46),(R (R Z6295 u24 24) u88 88),(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,⟨(R u113 Z2955 113),Z7134,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z297 u102 102),Z4767,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1179 u88 88),(R (R Z5601 u96 96) u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2146,Z6458,Z2146,Z2146⟩,⟨(R u63 Z3244 63),(R (R Z7313 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u76 Z486 76),(R Z5091 u96 96),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1376,(R Z5870 u112 112),Z1376,Z1376⟩,⟨(R u49 Z2542 49),Z6713,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3512,(R (R Z7556 u24 24) u88 88),Z3512,Z3512⟩⟩,⟨⟨(R u15 Z731 15),Z5235,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6091,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u38 Z2756 38),Z6920,(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3826⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4362 u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1020 u82 82),(R Z5436 u106 106),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z1977,(R (R (R Z6358 u24 24) u88 88) u94 94),Z1977,Z1977⟩,⟨(R (R Z3014 u106 106) u124 124),(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4806 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1274,(R Z5692 u106 106),Z1274,Z1274⟩,⟨(R u46 (R u38 Z2350 38) 46),(R Z6528 u94 94),(R u46 (R u38 Z2350 38) 46),(R u46 (R u38 Z2350 38) 46)⟩,⟨Z3264,(R (R Z7408 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u76 Z594 76),(R Z5131 u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1409,(R (R Z5975 u24 24) u88 88),Z1409,Z1409⟩,⟨(R Z2593 u82 82),(R (R (R Z6750 u24 24) u82 82) u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3577,(R Z7636 u94 94),Z3577,Z3577⟩⟩,⟨⟨(R u79 Z753 79),(R Z5285 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1736 u36 36),Z6134,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2803 u102 102),Z6980,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4034 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,Z5327,Z875,Z875⟩,⟨(R u100 Z1854 100),(R Z6196 u82 82),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2871,Z7067,Z2871,Z2871⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R Z4534 u96 96),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1083,(R Z5514 u106 106),Z1083,Z1083⟩,⟨(R u38 Z2044 38),(R (R Z6391 u24 24) u88 88),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z3151 127),(R (R Z7241 u82 82) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4885 u106 106) u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1300,(R (R Z5752 u96 96) u124 124),Z1300,Z1300⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6575,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3351,(R (R Z7511 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5188 u112 112) u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1497 u94 94),Z6024,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2665,(R (R Z6799 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3649,(R Z7717 u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4190,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z960,(R Z5359 u112 112),Z960,Z960⟩,⟨Z1897,(R (R Z6240 u24 24) u88 88),Z1897,Z1897⟩,⟨(R Z2911 u88 88),Z7097,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4696 u112 112),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R Z5568 u106 106) u112 112),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2109,Z6420,Z2109,Z2109⟩,⟨Z3208,(R Z7277 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z450 65),(R Z5066 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5845 u106 106) u124 124),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u113 Z2530 113),Z6642,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,(R (R Z7532 u24 24) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z692,(R Z5206 u124 124),Z692,Z692⟩,⟨Z1515,(R Z6058 u94 94),Z1515,Z1515⟩,⟨(R u49 Z2718 49),Z6873,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4298 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z984,(R (R Z5404 u107 107) u112 112),Z984,Z984⟩,⟨(R u46 (R u38 Z1933 38) 46),Z6310,(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨Z2965,Z7152,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z302 15),Z4776,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1236,(R (R Z5636 u106 106) u124 124),Z1236,Z1236⟩,⟨Z2156,Z6472,Z2156,Z2156⟩,⟨(R u127 Z3250 127),(R Z7344 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z497 76),(R Z5100 u124 124),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1390,Z5919,Z1390,Z1390⟩,⟨(R u49 Z2546 49),Z6719,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3528,(R Z7567 u94 94),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z741 15),(R Z5245 u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1629,Z6098,Z1629,Z1629⟩,⟨(R u38 Z2769 38),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3831⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4378 u96 96),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1025,Z5453,Z1025,Z1025⟩,⟨Z2006,(R (R Z6362 u24 24) u88 88),Z2006,Z2006⟩,⟨(R u63 Z3024 63),(R (R (R Z7208 u24 24) u82 82) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z360,(R Z4815 u96 96),Z360,Z360⟩,⟨Z1283,(R Z5707 u124 124),Z1283,Z1283⟩,⟨(R u46 Z2355 46),Z6536,(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R u63 Z3269 63),(R (R Z7489 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z5137,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u76 Z1428 76),Z5983,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u49 Z2597 49),(R Z6754 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3598,Z7644,Z3598,Z3598⟩⟩,⟨⟨(R u15 Z760 15),(R Z5293 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1786 u36 36),Z6143,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2808 63),Z6993,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4126,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z888,(R Z5333 u106 106),Z888,Z888⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z6204 u82 82),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R Z2884 u24 24),(R (R Z7083 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4546 u96 96) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1093,(R Z5528 u112 112),Z1093,Z1093⟩,⟨(R u100 Z2062 100),(R (R Z6396 u24 24) u88 88),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u127 Z3162 127),(R Z7250 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4890 u107 107) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1304,(R Z5820 u106 106),Z1304,Z1304⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6590,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3392,(R (R (R Z7515 u24 24) u88 88) u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z656 79),(R Z5192 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1503,Z6031,Z1503,Z1503⟩,⟨(R Z2673 u36 36),Z6817,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3684,Z7753,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4210 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z964,(R Z5368 u96 96),Z964,Z964⟩,⟨(R Z1919 u102 102),Z6256,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2927 49),Z7106,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z281,(R Z4718 u112 112),Z281,Z281⟩,⟨(R Z1150 u24 24),(R (R Z5573 u107 107) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R Z2133 u106 106) u107 107),Z6444,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R (R Z3227 u94 94) u110 110),(R Z7292 u82 82),(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨Z465,Z5072,Z465,Z465⟩,⟨Z1350,(R (R Z5849 u106 106) u112 112),Z1350,Z1350⟩,⟨(R u113 Z2534 113),Z6668,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3491,(R (R Z7540 u24 24) u88 88),Z3491,Z3491⟩⟩,⟨⟨(R Z719 u110 110),(R Z5218 u112 112),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1519,Z6064,Z1519,Z1519⟩,⟨(R u113 Z2732 113),Z6894,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4318,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z995 u24 24),(R Z5414 u112 112),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u38 Z1937 38),Z6320,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2981,Z7171,Z2981,Z2981⟩⟩,⟨⟨(R u15 Z320 15),Z4783,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1260,(R Z5658 u96 96),Z1260,Z1260⟩,⟨Z2339,(R Z6495 u94 94),Z2339,Z2339⟩,⟨(R u127 Z3254 127),Z7361,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z512,(R Z5108 u106 106),Z512,Z512⟩,⟨Z1395,Z5958,Z1395,Z1395⟩,⟨(R u49 Z2550 49),Z6730,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3540,(R Z7587 u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z745 79),(R Z5256 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6110,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2783,(R (R Z6952 u24 24) u88 88),Z2783,Z2783⟩,Z3848⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4426 u96 96),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1053,(R (R Z5490 u106 106) u112 112),Z1053,Z1053⟩,⟨Z2024,(R (R Z6367 u24 24) u88 88),Z2024,Z2024⟩,⟨(R u127 Z3062 127),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4825,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1288,(R Z5731 u96 96),Z1288,Z1288⟩,⟨(R u46 (R u38 Z2359 38) 46),Z6547,(R u46 (R u38 Z2359 38) 46),(R u46 (R u38 Z2359 38) 46)⟩,⟨(R u63 Z3273 63),(R (R Z7495 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z5146 u96 96) u124 124),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1452,Z5991,Z1452,Z1452⟩,⟨(R u113 Z2621 113),Z6764,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3616,Z7665,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z767 15),(R Z5297 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1797 100),Z6168,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 Z2826 63),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3990,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5309 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z6182 u82 82),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u127 Z2846 127),(R Z7046 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4486 u106 106),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1071,(R (R Z5504 u112 112) u124 124),Z1071,Z1071⟩,⟨Z2030,(R (R Z6374 u24 24) u88 88),Z2030,Z2030⟩,⟨(R Z3092 u44 44),(R Z7220 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z390,(R Z4856 u96 96),Z390,Z390⟩,⟨Z1293,(R (R Z5737 u96 96) u106 106),Z1293,Z1293⟩,⟨(R u46 Z2364 46),Z6563,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨Z3318,(R (R Z7502 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z5174 u106 106) u112 112),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1470,Z6000,Z1470,Z1470⟩,⟨(R u113 Z2633 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3632,(R Z7689 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4146 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z940,(R Z5341 u96 96),Z940,Z940⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z6222 u82 82),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2897,(R (R Z7088 u24 24) u88 88),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4658 u106 106) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1102 u24 24),(R Z5539 u96 96),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2083,(R Z6408 u94 94),Z2083,Z2083⟩,⟨Z3177,(R Z7258 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z434 65),(R Z4901 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1317,(R (R Z5833 u112 112) u124 124),Z1317,Z1317⟩,⟨(R u49 Z2515 49),Z6602,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3417,(R (R Z7522 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨Z669,(R Z5197 u96 96),Z669,Z669⟩,⟨Z1508,Z6042,Z1508,Z1508⟩,⟨Z2686,Z6841,Z2686,Z2686⟩,⟨Z3722,Z7780,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4258,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z970,(R Z5390 u106 106),Z970,Z970⟩,⟨(R u46 (R u38 Z1926 38) 46),Z6288,(R u46 (R u38 Z1926 38) 46),(R u46 (R u38 Z1926 38) 46)⟩,⟨(R u113 Z2947 113),(R Z7121 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z294,(R Z4761 u106 106),Z294,Z294⟩,⟨Z1171,(R Z5583 u112 112),Z1171,Z1171⟩,⟨(R u46 Z2143 46),Z6454,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u63 Z3235 63),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z483 u12 12),(R Z5084 u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1366,(R Z5863 u112 112),Z1366,Z1366⟩,⟨(R u113 Z2539 113),Z6706,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3500,(R (R Z7550 u24 24) u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z727 15),(R Z5231 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6076,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2744 113),(R Z6909 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3800⟩⟩,⟨⟨⟨Z139,(R Z4354 u112 112),Z139,Z139⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5424 u106 106),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u46 (R u38 Z1942 38) 46),(R (R Z6352 u24 24) u88 88),(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,⟨Z3009,(R Z7195 u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z340 79),(R Z4795 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1268,Z5686,Z1268,Z1268⟩,⟨(R Z2345 u110 110),(R Z6508 u94 94),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3260 127),(R (R Z7403 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z5116 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1403,Z5968,Z1403,Z1403⟩,⟨(R u113 Z2572 113),Z6742,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3559,Z7631,Z3559,Z3559⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5264 u96 96) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6126 u94 94),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2797,Z6974,Z2797,Z2797⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4006 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5320 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1850 100),(R (R Z6190 u82 82) u94 94),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u127 Z2852 127),(R (R Z7054 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u76 Z184 76),(R Z4506 u124 124),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1076,(R Z5508 u124 124),Z1076,Z1076⟩,⟨Z2038,(R (R Z6379 u24 24) u88 88),Z2038,Z2038⟩,⟨(R Z3096 u44 44),(R Z7231 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z401,Z4880,Z401,Z401⟩,⟨Z1297,(R (R (R Z5748 u96 96) u112 112) u124 124),Z1297,Z1297⟩,⟨(R u46 (R u38 Z2368 38) 46),Z6570,(R u46 (R u38 Z2368 38) 46),(R u46 (R u38 Z2368 38) 46)⟩,⟨Z3325,(R (R Z7506 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z621 15),(R Z5183 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1494 u94 94),Z6018,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2645,(R (R (R Z6795 u24 24) u88 88) u94 94),Z2645,Z2645⟩,⟨Z3641,(R Z7696 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4182 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z950,(R Z5352 u96 96),Z950,Z950⟩,⟨(R u38 Z1874 38),(R Z6230 u82 82),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z2908 u88 88),(R (R Z7094 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z247,(R (R Z4678 u107 107) u112 112),Z247,Z247⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5562 u112 112),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2105,Z6414,Z2105,Z2105⟩,⟨(R u46 Z3196 46),(R Z7272 u82 82),(R u46 Z3196 46),(R u46 Z3196 46)⟩⟩,⟨⟨(R u65 Z446 65),Z5060,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R (R Z5839 u106 106) u107 107) u112 112),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u113 Z2526 113),Z6623,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3460,(R (R Z7528 u24 24) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u46 Z689 46),Z5203,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1512,Z6050,Z1512,Z1512⟩,⟨Z2700,Z6861,Z2700,Z2700⟩,⟨Z3760,Z7841,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4282,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z978,(R Z5400 u106 106),Z978,Z978⟩,⟨(R u38 Z1930 38),(R (R Z6296 u24 24) u88 88),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2956 113),Z7136,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4768,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1180 u88 88),(R (R Z5604 u96 96) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u46 Z2153 46),Z6460,(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨(R u63 Z3247 63),(R (R Z7317 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u76 Z488 76),(R Z5095 u106 106),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1382,(R Z5872 u124 124),Z1382,Z1382⟩,⟨(R u49 Z2543 49),(R Z6714 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3514,(R (R Z7564 u24 24) u88 88),Z3514,Z3514⟩⟩,⟨⟨(R u15 Z732 15),(R Z5236 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6094,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u38 Z2765 38),Z6929,(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4366,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1021 u88 88),Z5442,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z1978,(R (R (R Z6359 u24 24) u88 88) u94 94),Z1978,Z1978⟩,⟨(R (R Z3015 u106 106) u124 124),(R (R (R Z7205 u24 24) u82 82) u88 88),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4809 u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1277,(R (R Z5694 u107 107) u112 112),Z1277,Z1277⟩,⟨(R u46 Z2351 46),(R Z6530 u94 94),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u63 Z3265 63),(R (R Z7409 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z5134 u112 112),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1412,(R (R Z5976 u24 24) u88 88),Z1412,Z1412⟩,⟨Z2594,(R Z6751 u82 82),Z2594,Z2594⟩,⟨Z3578,(R Z7640 u94 94),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z754 79),(R Z5288 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1754 100),Z6136,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2804 u102 102),(R Z6982 u94 94),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4038,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z885,Z5328,Z885,Z885⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z6200 u82 82),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2880,(R (R Z7068 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4537 u96 96) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1084,(R Z5517 u112 112),Z1084,Z1084⟩,⟨(R u38 Z2045 38),(R (R Z6392 u24 24) u88 88),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3152 127),(R (R Z7245 u82 82) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4886 u106 106),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1301,(R (R Z5817 u106 106) u107 107),Z1301,Z1301⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6576,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3352,(R (R (R Z7512 u24 24) u88 88) u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z646 79),(R Z5189 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1499,Z6026,Z1499,Z1499⟩,⟨(R Z2670 u36 36),(R (R Z6803 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3651,(R Z7722 u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4194,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z961,Z5362,Z961,Z961⟩,⟨Z1911,Z6244,Z1911,Z1911⟩,⟨Z2912,Z7098,Z2912,Z2912⟩⟩,⟨⟨(R u38 Z267 38),Z4706,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1129,(R Z5569 u106 106),Z1129,Z1129⟩,⟨Z2128,Z6426,Z2128,Z2128⟩,⟨Z3214,(R Z7282 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u65 Z452 65),(R Z5069 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5846 u106 106),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u113 Z2531 113),Z6643,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3467,(R (R Z7533 u24 24) u88 88),Z3467,Z3467⟩⟩,⟨⟨Z702,Z5207,Z702,Z702⟩,⟨Z1516,(R Z6060 u94 94),Z1516,Z1516⟩,⟨(R u49 Z2719 49),(R Z6884 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4302,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z985,(R Z5408 u112 112),Z985,Z985⟩,⟨(R u38 Z1934 38),Z6311,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2968,Z7155,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z305 15),(R Z4777 u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1256,(R (R Z5648 u112 112) u124 124),Z1256,Z1256⟩,⟨(R Z2212 u44 44),Z6482,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3251 127),(R Z7346 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z499 76),Z5101,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1392,Z5954,Z1392,Z1392⟩,⟨(R u49 Z2547 49),Z6721,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3531,Z7571,Z3531,Z3531⟩⟩,⟨⟨(R u79 Z742 79),(R Z5247 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1630 u24 24),(R Z6102 u82 82),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u38 Z2773 38),(R (R Z6949 u24 24) u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3832⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R Z4406 u112 112),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1048,(R (R Z5457 u96 96) u106 106),Z1048,Z1048⟩,⟨Z2007,(R (R Z6363 u24 24) u88 88),Z2007,Z2007⟩,⟨(R u63 Z3025 63),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z366,(R Z4819 u106 106),Z366,Z366⟩,⟨Z1285,(R (R Z5725 u96 96) u106 106),Z1285,Z1285⟩,⟨(R u46 (R u38 Z2356 38) 46),Z6540,(R u46 (R u38 Z2356 38) 46),(R u46 (R u38 Z2356 38) 46)⟩,⟨(R u63 Z3270 63),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z5141 u96 96) u106 106),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u76 Z1434 76),(R Z5986 u94 94),(R u76 Z1434 76),(R u76 Z1434 76)⟩,⟨(R u49 Z2598 49),(R Z6757 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3602,Z7645,Z3602,Z3602⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5294 u106 106) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1787 u36 36),Z6162,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2811 63),Z6999,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4130,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z889,Z5335,Z889,Z889⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z6206 u82 82),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R Z2885 u24 24),(R (R (R Z7084 u24 24) u88 88) u94 94),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4550 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1094,Z5529,Z1094,Z1094⟩,⟨(R u100 Z2063 100),(R (R Z6398 u24 24) u88 88),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u127 Z3163 127),(R Z7251 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4894 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1305,(R (R Z5821 u106 106) u124 124),Z1305,Z1305⟩,⟨(R Z2479 u44 44),Z6594,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3395,(R (R (R Z7516 u24 24) u88 88) u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z657 79),Z5193,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1504,(R Z6034 u82 82),Z1504,Z1504⟩,⟨(R u100 Z2679 100),(R Z6818 u94 94),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3686,Z7756,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4238 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z965,(R (R Z5369 u96 96) u112 112),Z965,Z965⟩,⟨(R Z1920 u102 102),Z6260,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2932 49),(R Z7107 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z284,Z4751,Z284,Z284⟩,⟨(R Z1153 u24 24),(R Z5577 u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2134 u106 106),Z6446,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3228 u94 94) u110 110),(R (R Z7293 u24 24) u88 88),(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨Z478,Z5074,Z478,Z478⟩,⟨Z1355,(R Z5851 u106 106),Z1355,Z1355⟩,⟨(R u113 Z2535 113),Z6670,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3493,(R (R Z7543 u24 24) u88 88),Z3493,Z3493⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z5222,(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨Z1520,Z6066,Z1520,Z1520⟩,⟨(R u113 Z2733 113),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4322,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z996 u24 24),(R Z5415 u124 124),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u46 (R u38 Z1938 38) 46),Z6342,(R u46 (R u38 Z1938 38) 46),(R u46 (R u38 Z1938 38) 46)⟩,⟨Z2984,(R (R (R Z7174 u24 24) u82 82) u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z328 79),Z4784,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1262,(R (R Z5659 u96 96) u112 112),Z1262,Z1262⟩,⟨Z2341,(R Z6496 u94 94),Z2341,Z2341⟩,⟨(R u127 Z3255 127),Z7387,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z531 15),Z5110,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1396,Z5959,Z1396,Z1396⟩,⟨(R u49 Z2551 49),(R Z6731 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3542,Z7596,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z746 79),Z5257,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6114 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2788,(R (R Z6956 u24 24) u88 88),Z2788,Z2788⟩,Z3854⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),(R Z4454 u112 112),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1057,(R Z5491 u106 106),Z1057,Z1057⟩,⟨Z2025,(R (R Z6368 u24 24) u88 88),Z2025,Z2025⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z7215 u82 82),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4842 u106 106),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1289,(R (R Z5733 u96 96) u106 106),Z1289,Z1289⟩,⟨(R u46 Z2360 46),Z6548,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u63 Z3274 63),(R (R Z7498 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z5147 u96 96),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1454,Z5992,Z1454,Z1454⟩,⟨(R u113 Z2622 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3617,Z7667,Z3617,Z3617⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5299 u107 107) u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1798 100),(R Z6172 u82 82),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2834 127),(R Z7040 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3994,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5311,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1847 100),(R Z6184 u82 82),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u127 Z2847 127),(R Z7047 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u76 Z181 76),Z4494,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1072,(R Z5505 u112 112),Z1072,Z1072⟩,⟨(R u38 Z2032 38),(R (R Z6375 u24 24) u88 88),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z3093,(R Z7224 u82 82),Z3093,Z3093⟩⟩,⟨⟨Z392,(R Z4858 u96 96),Z392,Z392⟩,⟨Z1294,(R (R (R Z5739 u96 96) u107 107) u112 112),Z1294,Z1294⟩,⟨(R u46 (R u38 Z2365 38) 46),Z6564,(R u46 (R u38 Z2365 38) 46),(R u46 (R u38 Z2365 38) 46)⟩,⟨Z3319,(R (R Z7503 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z5175 u106 106),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1471,Z6002,Z1471,Z1471⟩,⟨(R u113 Z2634 113),Z6790,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3633,(R Z7690 u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4170,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z941,(R Z5345 u106 106),Z941,Z941⟩,⟨(R u100 Z1867 100),(R Z6226 u82 82),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2899,(R (R Z7089 u24 24) u88 88),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4660 u106 106) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1112,(R Z5541 u96 96),Z1112,Z1112⟩,⟨Z2084,Z6410,Z2084,Z2084⟩,⟨Z3186,(R Z7264 u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z437 65),Z4902,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1318,(R Z5834 u112 112),Z1318,Z1318⟩,⟨(R u49 Z2518 49),Z6608,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3418,(R (R Z7523 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨Z671,Z5200,Z671,Z671⟩,⟨Z1509,(R (R Z6046 u24 24) u88 88),Z1509,Z1509⟩,⟨(R u100 Z2689 100),Z6842,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3724,Z7820,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z88,Z4262,Z88,Z88⟩,⟨Z972,(R Z5393 u112 112),Z972,Z972⟩,⟨(R u38 Z1927 38),Z6292,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2952 113),(R Z7127 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4764 u112 112),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1176 u88 88),Z5585,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2144,Z6455,Z2144,Z2144⟩,⟨(R u63 Z3237 63),(R (R Z7310 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z484,Z5087,Z484,Z484⟩,⟨Z1369,(R Z5865 u112 112),Z1369,Z1369⟩,⟨(R u113 Z2540 113),Z6710,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3505,(R (R Z7551 u24 24) u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z728 15),Z5232,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6078,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2745 113),(R Z6914 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3813⟩⟩,⟨⟨⟨Z141,(R Z4355 u112 112),Z141,Z141⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5427 u112 112),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u38 Z1943 38),(R (R Z6354 u24 24) u88 88),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R (R Z7202 u24 24) u82 82) u88 88),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z341 79),Z4796,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1271,(R (R Z5689 u106 106) u112 112),Z1271,Z1271⟩,⟨Z2347,(R Z6510 u94 94),Z2347,Z2347⟩,⟨(R u127 Z3261 127),(R (R Z7404 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z5125 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1405,Z5970,Z1405,Z1405⟩,⟨(R u113 Z2573 113),Z6747,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3572,(R Z7633 u94 94),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5266 u96 96) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6130,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2800 u102 102),Z6975,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4018,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5323 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z6192 u82 82) u94 94),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2855,Z7058,Z2855,Z2855⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z4510,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1081,Z5509,Z1081,Z1081⟩,⟨Z2039,(R (R Z6380 u24 24) u88 88),Z2039,Z2039⟩,⟨(R Z3097 u44 44),(R Z7235 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4881 u124 124),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1298,(R (R Z5749 u96 96) u112 112),Z1298,Z1298⟩,⟨Z2401,Z6572,Z2401,Z2401⟩,⟨Z3326,(R (R Z7509 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z622 15),Z5186,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1495 u94 94),Z6019,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2647,(R (R Z6796 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3642,(R Z7710 u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4186,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z951,(R Z5356 u106 106),Z951,Z951⟩,⟨(R u38 Z1879 38),(R Z6232 u82 82),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z2909 u88 88),Z7095,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z250,(R (R Z4680 u107 107) u112 112),Z250,Z250⟩,⟨(R (R Z1126 u88 88) u94 94),Z5563,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2107,Z6416,Z2107,Z2107⟩,⟨(R u46 Z3197 46),(R Z7275 u82 82),(R u46 Z3197 46),(R u46 Z3197 46)⟩⟩,⟨⟨(R u65 Z447 65),Z5061,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5843 u106 106) u112 112),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u113 Z2527 113),Z6628,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3463,(R (R Z7529 u24 24) u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u46 Z690 46),(R Z5204 u112 112),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1513,Z6052,Z1513,Z1513⟩,⟨(R u49 Z2706 49),Z6866,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3761,Z7852,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4286 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z979,(R (R Z5401 u106 106) u124 124),Z979,Z979⟩,⟨(R u38 Z1931 38),Z6298,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2958 113),Z7144,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z299 u102 102),Z4770,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1181,(R (R Z5606 u96 96) u124 124),Z1181,Z1181⟩,⟨(R u46 Z2154 46),Z6464,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u127 Z3248 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z491,(R Z5098 u112 112),Z491,Z491⟩,⟨Z1388,Z5890,Z1388,Z1388⟩,⟨(R u49 Z2544 49),Z6715,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3517,(R (R Z7565 u24 24) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z735 15),(R Z5240 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6095,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u38 Z2767 38),(R (R Z6932 u24 24) u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3829⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4370,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5443 u96 96),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2001,(R (R (R Z6360 u24 24) u88 88) u94 94),Z2001,Z2001⟩,⟨(R (R Z3017 u106 106) u124 124),(R (R (R Z7206 u24 24) u82 82) u88 88),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨Z349,Z4810,Z349,Z349⟩,⟨Z1280,(R Z5704 u112 112),Z1280,Z1280⟩,⟨(R u46 (R u38 Z2353 38) 46),Z6534,(R u46 (R u38 Z2353 38) 46),(R u46 (R u38 Z2353 38) 46)⟩,⟨(R u63 Z3267 63),(R Z7437 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u76 Z599 76),Z5135,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1422,Z5978,Z1422,Z1422⟩,⟨(R u49 Z2595 49),(R Z6752 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3579,(R Z7641 u94 94),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z755 79),Z5289,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6138,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2805 u102 102),(R Z6985 u94 94),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4046,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z886,(R Z5329 u96 96),Z886,Z886⟩,⟨(R u100 Z1856 100),(R Z6202 u82 82),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R Z2882 u24 24),Z7075,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4538 u96 96) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1085,(R Z5521 u96 96),Z1085,Z1085⟩,⟨(R u38 Z2046 38),(R (R Z6394 u24 24) u88 88),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3153 127),(R (R Z7247 u82 82) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z406,(R (R Z4887 u106 106) u124 124),Z406,Z406⟩,⟨Z1302,(R Z5818 u106 106),Z1302,Z1302⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6578,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3357,(R (R (R Z7513 u24 24) u88 88) u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z647 79),(R Z5190 u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1501,Z6028,Z1501,Z1501⟩,⟨(R Z2671 u36 36),(R (R Z6804 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3661,Z7734,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4198,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z962,(R (R Z5366 u96 96) u106 106),Z962,Z962⟩,⟨Z1912,Z6248,Z1912,Z1912⟩,⟨(R u49 Z2920 49),Z7100,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z275,Z4708,Z275,Z275⟩,⟨Z1141,(R (R Z5570 u106 106) u124 124),Z1141,Z1141⟩,⟨(R (R Z2130 u106 106) u107 107),Z6438,(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨(R Z3225 u94 94),(R Z7290 u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z455,Z5070,Z455,Z455⟩,⟨Z1341,(R (R Z5847 u106 106) u112 112),Z1341,Z1341⟩,⟨(R u113 Z2532 113),Z6648,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3488,(R (R Z7537 u24 24) u88 88),Z3488,Z3488⟩⟩,⟨⟨Z708,Z5208,Z708,Z708⟩,⟨Z1517,Z6062,Z1517,Z1517⟩,⟨(R u113 Z2727 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4310,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z986,(R Z5412 u112 112),Z986,Z986⟩,⟨(R u46 (R u38 Z1935 38) 46),Z6314,(R u46 (R u38 Z1935 38) 46),(R u46 (R u38 Z1935 38) 46)⟩,⟨Z2977,Z7157,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z308 15),(R Z4780 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1257,(R Z5655 u96 96),Z1257,Z1257⟩,⟨(R Z2214 u44 44),Z6488,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3252 127),(R Z7350 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z502,Z5103,Z502,Z502⟩,⟨Z1393,Z5955,Z1393,Z1393⟩,⟨(R u49 Z2548 49),Z6722,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3536,Z7577,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z743 79),(R Z5251 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1631 u24 24),(R Z6103 u82 82),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2775,(R (R Z6950 u24 24) u88 88),Z2775,Z2775⟩,Z3843⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4410,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1051,(R (R Z5460 u96 96) u112 112),Z1051,Z1051⟩,⟨Z2015,(R (R Z6364 u24 24) u88 88),Z2015,Z2015⟩,⟨(R u63 Z3037 63),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4822 u112 112),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1286,(R (R Z5728 u96 96) u112 112),Z1286,Z1286⟩,⟨(R u46 (R u38 Z2357 38) 46),Z6543,(R u46 (R u38 Z2357 38) 46),(R u46 (R u38 Z2357 38) 46)⟩,⟨(R u63 Z3271 63),(R (R Z7491 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z5144 u96 96) u112 112),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5988 u94 94),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u49 Z2609 49),(R Z6761 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3613,Z7650,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z762 15),(R Z5295 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1788 u36 36),Z6163,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2814 63),Z7014,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4134,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R Z5336 u112 112),Z917,Z917⟩,⟨(R u100 Z1860 100),(R Z6207 u82 82),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2886,(R (R Z7085 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z226 65),(R Z4634 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,Z5531,Z1095,Z1095⟩,⟨Z2066,(R (R Z6399 u24 24) u88 88),Z2066,Z2066⟩,⟨(R u127 Z3164 127),(R Z7254 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4898 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1306,(R (R Z5824 u107 107) u112 112),Z1306,Z1306⟩,⟨(R u49 Z2509 49),Z6596,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,(R (R (R Z7519 u24 24) u88 88) u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z658 79),Z5194,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1505,(R Z6035 u82 82),Z1505,Z1505⟩,⟨Z2680,Z6822,Z2680,Z2680⟩,⟨Z3697,Z7766,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4242,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z966,(R Z5370 u96 96),Z966,Z966⟩,⟨(R Z1922 u102 102),Z6264,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2940 113),Z7111,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z285,Z4753,Z285,Z285⟩,⟨(R Z1154 u24 24),Z5580,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2135 u107 107),Z6448,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R (R Z3229 u94 94) u110 110),Z7304,(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨(R Z480 u12 12),Z5076,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1356,(R (R Z5853 u107 107) u112 112),Z1356,Z1356⟩,⟨(R u113 Z2536 113),Z6672,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3495,(R (R Z7544 u24 24) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),Z5223,(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨Z1525,Z6067,Z1525,Z1525⟩,⟨(R u113 Z2738 113),(R Z6905 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4326 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1004,Z5416,Z1004,Z1004⟩,⟨(R u46 (R u38 Z1939 38) 46),Z6344,(R u46 (R u38 Z1939 38) 46),(R u46 (R u38 Z1939 38) 46)⟩,⟨Z2989,(R Z7176 u82 82),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z331 79),Z4785,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1264,(R Z5660 u96 96),Z1264,Z1264⟩,⟨(R Z2342 u110 110),(R Z6498 u94 94),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3256 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5111 u112 112),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1398,(R Z5962 u82 82),Z1398,Z1398⟩,⟨(R u113 Z2568 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3553,Z7604,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5261 u96 96) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6115 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2790,(R (R Z6957 u24 24) u88 88),Z2790,Z2790⟩,Z3858⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4458,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1058,(R (R Z5492 u106 106) u124 124),Z1058,Z1058⟩,⟨Z2027,(R (R Z6370 u24 24) u88 88),Z2027,Z2027⟩,⟨Z3073,(R (R Z7216 u82 82) u94 94),Z3073,Z3073⟩⟩,⟨⟨(R Z379 u24 24),(R Z4851 u96 96),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1290,(R (R (R Z5734 u96 96) u106 106) u112 112),Z1290,Z1290⟩,⟨(R u46 Z2361 46),Z6558,(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨(R u127 Z3292 127),(R (R Z7499 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z5165 u106 106),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1456,Z5994,Z1456,Z1456⟩,⟨(R u113 Z2623 113),Z6767,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3618,Z7670,Z3618,Z3618⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5303 u112 112),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u100 Z1801 100),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u127 Z2837 127),(R (R Z7042 u82 82) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3998,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5312 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1848 100),(R Z6186 u82 82),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2849 127),(R Z7050 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4498 u112 112),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1074,(R Z5506 u124 124),Z1074,Z1074⟩,⟨(R u38 Z2033 38),(R (R Z6376 u24 24) u88 88),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z3094 u44 44),(R Z7226 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z394,(R Z4876 u106 106),Z394,Z394⟩,⟨Z1295,(R (R Z5743 u96 96) u112 112),Z1295,Z1295⟩,⟨(R u46 (R u38 Z2366 38) 46),Z6566,(R u46 (R u38 Z2366 38) 46),(R u46 (R u38 Z2366 38) 46)⟩,⟨Z3320,(R (R Z7504 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z612 76),(R Z5177 u106 106),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1490,Z6003,Z1490,Z1490⟩,⟨(R u113 Z2635 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3637,(R Z7691 u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4174 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z948,(R Z5348 u112 112),Z948,Z948⟩,⟨Z1871,(R Z6227 u82 82),Z1871,Z1871⟩,⟨Z2906,(R (R Z7092 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨(R u65 Z238 65),(R Z4672 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z5559 u106 106),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2086,Z6411,Z2086,Z2086⟩,⟨(R u46 Z3194 46),(R Z7265 u82 82),(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨(R u65 Z440 65),Z5057,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1324,(R Z5835 u124 124),Z1324,Z1324⟩,⟨(R u49 Z2524 49),Z6618,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3420,(R (R Z7524 u24 24) u88 88),Z3420,Z3420⟩⟩,⟨⟨Z683,(R Z5201 u106 106),Z683,Z683⟩,⟨Z1510,(R (R Z6047 u24 24) u88 88),Z1510,Z1510⟩,⟨(R u100 Z2692 100),Z6847,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3756,Z7830,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4266,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z973,Z5394,Z973,Z973⟩,⟨(R u38 Z1928 38),(R (R Z6294 u24 24) u88 88),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2953 113),Z7130,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4766 u124 124),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1177 u88 88),(R Z5591 u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2145,Z6456,Z2145,Z2145⟩,⟨(R u63 Z3241 63),(R (R Z7311 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z485 u12 12),Z5088,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1370,(R (R Z5869 u112 112) u124 124),Z1370,Z1370⟩,⟨Z2541,Z6712,Z2541,Z2541⟩,⟨Z3506,(R (R Z7555 u24 24) u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z730 15),Z5234,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6090,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2753,(R Z6916 u82 82),Z2753,Z2753⟩,Z3823⟩⟩,⟨⟨⟨Z147,Z4358,Z147,Z147⟩,⟨(R (R Z1019 u82 82) u88 88),Z5430,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u46 (R u38 Z1944 38) 46),(R (R Z6356 u24 24) u88 88),(R u46 (R u38 Z1944 38) 46),(R u46 (R u38 Z1944 38) 46)⟩,⟨(R Z3013 u124 124),(R (R (R Z7203 u24 24) u82 82) u88 88),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u79 Z343 79),Z4798,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1273,(R (R Z5691 u106 106) u124 124),Z1273,Z1273⟩,⟨(R u46 Z2349 46),(R Z6512 u94 94),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u127 Z3263 127),(R (R Z7405 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u76 Z593 76),(R Z5127 u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1407,(R (R Z5974 u24 24) u88 88),Z1407,Z1407⟩,⟨(R u113 Z2575 113),(R Z6748 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3575,(R Z7635 u94 94),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z752 79),(R Z5267 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1712,Z6131,Z1712,Z1712⟩,⟨(R Z2802 u102 102),Z6979,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4030,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5326,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z6194 u82 82),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2859,Z7062,Z2859,Z2859⟩⟩,⟨⟨(R u100 Z186 100),(R Z4522 u96 96),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1082,(R Z5510 u96 96),Z1082,Z1082⟩,⟨Z2040,(R (R Z6390 u24 24) u88 88),Z2040,Z2040⟩,⟨(R u63 Z3128 63),(R Z7237 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z403 u88 88),Z4882,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1299,(R Z5751 u96 96),Z1299,Z1299⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6574,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3328,(R (R Z7510 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z634 15),(R Z5187 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1496 u94 94),Z6022,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2656,(R (R Z6798 u24 24) u88 88),Z2656,Z2656⟩,⟨Z3644,(R Z7711 u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4188,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z952,Z5358,Z952,Z952⟩,⟨Z1887,(R (R Z6238 u24 24) u88 88),Z1887,Z1887⟩,⟨(R Z2910 u88 88),(R Z7096 u94 94),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4694 u112 112),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z5567 u106 106),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2108,Z6418,Z2108,Z2108⟩,⟨Z3199,(R Z7276 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z449 65),(R Z5062 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1338 u82 82),(R Z5844 u106 106),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u113 Z2529 113),Z6632,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3464,(R (R Z7530 u24 24) u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u46 Z691 46),Z5205,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1514,Z6054,Z1514,Z1514⟩,⟨(R u49 Z2707 49),Z6867,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4294,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z980,(R Z5402 u106 106),Z980,Z980⟩,⟨(R u46 (R u38 Z1932 38) 46),Z6302,(R u46 (R u38 Z1932 38) 46),(R u46 (R u38 Z1932 38) 46)⟩,⟨Z2961,Z7145,Z2961,Z2961⟩⟩,⟨⟨Z300,(R Z4773 u96 96),Z300,Z300⟩,⟨Z1235,(R Z5625 u106 106),Z1235,Z1235⟩,⟨(R u46 Z2155 46),Z6467,(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R u127 Z3249 127),Z7340,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u76 Z496 76),Z5099,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1389,Z5918,Z1389,Z1389⟩,⟨(R u49 Z2545 49),(R (R Z6717 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3521,(R (R Z7566 u24 24) u88 88),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z739 15),(R Z5243 u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1628 u24 24),Z6096,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2768,(R (R Z6947 u24 24) u88 88),Z2768,Z2768⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4374,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1023,(R Z5447 u106 106),Z1023,Z1023⟩,⟨Z2004,(R (R Z6361 u24 24) u88 88),Z2004,Z2004⟩,⟨Z3018,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z353,Z4812,Z353,Z353⟩,⟨Z1282,Z5706,Z1282,Z1282⟩,⟨(R u46 Z2354 46),Z6535,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u63 Z3268 63),Z7472,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z5136 u124 124),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u76 Z1423 76),Z5982,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u49 Z2596 49),(R (R Z6753 u82 82) u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3589,(R Z7642 u94 94),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5292 u106 106) u107 107),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1765,Z6142,Z1765,Z1765⟩,⟨Z2806,(R Z6991 u94 94),Z2806,Z2806⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4122,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z887,Z5332,Z887,Z887⟩,⟨(R u100 Z1857 100),(R Z6203 u82 82),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2883 u24 24),(R (R Z7082 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4542 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1086,(R Z5525 u106 106),Z1086,Z1086⟩,⟨Z2050,(R (R Z6395 u24 24) u88 88),Z2050,Z2050⟩,⟨(R u127 Z3154 127),(R Z7249 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4888 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1303,(R (R Z5819 u106 106) u112 112),Z1303,Z1303⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6580,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3359,(R (R (R Z7514 u24 24) u88 88) u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z648 79),Z5191,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1502,Z6030,Z1502,Z1502⟩,⟨(R Z2672 u36 36),(R (R Z6805 u24 24) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3680,Z7746,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4206,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z963,(R (R Z5367 u96 96) u107 107),Z963,Z963⟩,⟨(R Z1918 u102 102),(R Z6252 u94 94),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2921 49),Z7104,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z276,(R Z4710 u112 112),Z276,Z276⟩,⟨Z1142,(R Z5571 u106 106),Z1142,Z1142⟩,⟨(R (R Z2131 u106 106) u107 107),Z6442,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R (R Z3226 u94 94) u110 110),(R Z7291 u82 82),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨Z459,(R Z5071 u124 124),Z459,Z459⟩,⟨Z1343,(R (R (R Z5848 u106 106) u112 112) u124 124),Z1343,Z1343⟩,⟨(R u113 Z2533 113),Z6652,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3489,(R (R Z7539 u24 24) u88 88),Z3489,Z3489⟩⟩,⟨⟨(R Z718 u94 94),(R Z5215 u106 106),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1518,Z6063,Z1518,Z1518⟩,⟨(R u113 Z2731 113),Z6891,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4314,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z990,(R (R Z5413 u112 112) u124 124),Z990,Z990⟩,⟨(R u38 Z1936 38),Z6318,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2978,Z7160,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z309 15),Z4781,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1259,(R (R Z5656 u96 96) u106 106),Z1259,Z1259⟩,⟨(R u46 Z2300 46),(R Z6494 u94 94),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u127 Z3253 127),Z7356,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z5104 u96 96),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1394,Z5956,Z1394,Z1394⟩,⟨(R u49 Z2549 49),Z6728,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3539,(R Z7581 u94 94),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z744 79),(R Z5254 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6108,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2781,(R (R Z6951 u24 24) u88 88),Z2781,Z2781⟩,Z3847⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4418,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1052,(R Z5463 u96 96),Z1052,Z1052⟩,⟨Z2016,(R (R Z6366 u24 24) u88 88),Z2016,Z2016⟩,⟨(R u127 Z3057 127),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z376 u24 24),Z4823,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1287,(R Z5729 u96 96),Z1287,Z1287⟩,⟨(R u46 Z2358 46),Z6546,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u63 Z3272 63),(R (R Z7494 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z5145 u96 96),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1447,Z5990,Z1447,Z1447⟩,⟨(R u49 Z2610 49),(R Z6763 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3614,Z7660,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5296 u106 106) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1789 u36 36),Z6164,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2815 63),Z7019,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4138,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z922,Z5337,Z922,Z922⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z6208 u82 82),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2888,(R (R Z7086 u24 24) u88 88),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z227 65),Z4638,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1096,(R (R Z5535 u96 96) u106 106),Z1096,Z1096⟩,⟨(R u100 Z2075 100),Z6404,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u127 Z3165 127),(R Z7255 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4899 u112 112) u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1307,(R Z5828 u112 112),Z1307,Z1307⟩,⟨(R u49 Z2511 49),Z6598,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3399,(R (R (R Z7520 u24 24) u88 88) u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z659 79),Z5195,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1506,(R Z6036 u82 82),Z1506,Z1506⟩,⟨(R u100 Z2683 100),Z6826,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3699,Z7767,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4246 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z967,(R (R Z5371 u96 96) u124 124),Z967,Z967⟩,⟨Z1923,Z6268,Z1923,Z1923⟩,⟨(R u113 Z2943 113),Z7117,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z287,Z4754,Z287,Z287⟩,⟨Z1167,(R Z5581 u112 112),Z1167,Z1167⟩,⟨(R u46 Z2141 46),(R Z6450 u94 94),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u63 Z3233 63),(R (R Z7307 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z481 u12 12),(R Z5077 u96 96),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1363,(R (R Z5857 u107 107) u112 112),Z1363,Z1363⟩,⟨(R u113 Z2537 113),Z6702,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3496,(R (R Z7546 u24 24) u88 88),Z3496,Z3496⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),(R Z5224 u96 96),(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨Z1553,Z6068,Z1553,Z1553⟩,⟨(R u113 Z2739 113),(R Z6907 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4350,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1005,(R Z5417 u124 124),Z1005,Z1005⟩,⟨(R u38 Z1940 38),Z6346,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2990,(R Z7185 u82 82),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z334 79),Z4791,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1265,(R (R Z5661 u96 96) u124 124),Z1265,Z1265⟩,⟨(R Z2343 u110 110),(R Z6500 u94 94),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3257 127),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5112,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1399,(R Z5963 u82 82),Z1399,Z1399⟩,⟨(R u113 Z2569 113),Z6735,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3555,Z7612,Z3555,Z3555⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5262 u96 96) u107 107),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6116 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2792,(R (R Z6958 u24 24) u88 88),Z2792,Z2792⟩,Z3859⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4470 u96 96),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1063,(R (R Z5495 u107 107) u112 112),Z1063,Z1063⟩,⟨Z2028,(R (R Z6371 u24 24) u88 88),Z2028,Z2028⟩,⟨Z3082,(R Z7217 u82 82),Z3082,Z3082⟩⟩,⟨⟨Z380,(R (R Z4852 u96 96) u106 106),Z380,Z380⟩,⟨Z1291,(R (R Z5735 u96 96) u106 106),Z1291,Z1291⟩,⟨(R u46 (R u38 Z2362 38) 46),Z6559,(R u46 (R u38 Z2362 38) 46),(R u46 (R u38 Z2362 38) 46)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R Z7500 u24 24) u88 88),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u76 Z608 76),Z5169,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1464,Z5996,Z1464,Z1464⟩,⟨(R u113 Z2624 113),(R Z6768 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3619,Z7671,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z786 79),(R Z5307 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1817 u107 107),(R (R (R Z6179 u24 24) u82 82) u88 88),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u127 Z2840 127),(R Z7043 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3982⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27992 ok27992)
