import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s39167 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 7674647266661679644710) (lf 57349)) (node (lf 1269903) (lf 376848) (lf 1269903) (lf 1269903)) (node (lf 12027736550504384708614) (lf 136353133035584) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772246187) (lf 1004418178912763974) (lf 15772246187) (lf 15772246187))) (node (node (lf 13490004103) (lf 3514795) (lf 9002947967751213940810) (lf 13490004103)) (node (lf 129754989936780) (lf 837753101091291160) (lf 129754989936780) (lf 129754989936780)) (node (lf 1062963875027697860) (lf 1135043453861691504) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 139104664576181) (lf 8559919828922833928200) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013707411) (lf 117658683621392) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675319574676) (lf 109961632677916) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 103367511432038939215151126) (lf 891794096455729172) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599003) (lf 846753701934104588) (lf 16980599003) (lf 16980599003))) (node (node (lf 84122774184073) (lf 981886984287633466) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150620029082) (lf 13691682868) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 1004410480183771174) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 11946131506) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204359) (lf 3506497) (lf 7453331375972059414570) (lf 1204359)) (node (lf 10805813401) (lf 13691846672) (lf 10805813401) (lf 10805813401)) (node (lf 8486466157489704943750) (lf 13691846768) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1135037413930598604) (lf 122609103241290) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13624254603) (lf 3260781) (lf 13624254603) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 927853683625541656) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405532717255) (lf 891817738707189768) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147479) (lf 9127526408) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182836931262867980292) (lf 13087473688) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135801968418983) (lf 136349911810076) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278219) (lf 1099000914557960212) (lf 51133398278219) (lf 51133398278219)) (node (lf 68726792364093) (lf 111060607123476) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3959644179) (lf 136350381572160) (lf 3959644179) (lf 3959644179)) (node (lf 12685107357) (lf 100063074844726) (lf 12685107357) (lf 12685107357)) (node (lf 7986815079) (lf 1062972119015325738) (lf 7986815079) (lf 7986815079)) (node (lf 3195149) (lf 108864268189756) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000343173) (lf 3195211) (lf 7674755362948341383224) (lf 10000343173)) (node (lf 15503515783) (lf 917520) (lf 15503515783) (lf 15503515783)) (node (lf 1663051) (lf 1135043458961997944) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 115455097012306) (lf 1990771) (lf 1990771))) (node (node (lf 112710479093893) (lf 3309941) (lf 112710479093893) (lf 112710479093893)) (node (lf 8929061900174174208146) (lf 112160655392796) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14027440332) (lf 1062924286098661384) (lf 14027440332) (lf 14027440332)) (node (lf 66528440295513) (lf 936823495189987336) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12147925125) (lf 1597486) (lf 12147925125) (lf 12147925125)) (node (lf 66524279119897) (lf 1671214) (lf 66524279119897) (lf 66524279119897)) (node (lf 1567320846287716380) (lf 13154902084) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1056879) (lf 93469628776486) (lf 1056879) (lf 1056879))) (node (node (lf 51129237020685) (lf 1135020366734786638) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705601592) (lf 109963645550650) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1908841) (lf 1004418177973239864) (lf 1908841) (lf 1908841)) (node (lf 3490073) (lf 134153572876356) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208351879) (lf 3277139) (lf 936852082492309564) (lf 11208351879)) (node (lf 10994736881380117200906) (lf 810731500105793560) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 129207314768011) (lf 138552156323952) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846315699) (lf 129749620613212) (lf 16846315699) (lf 16846315699))) (node (node (lf 44531361882121) (lf 3408255) (lf 44531361882121) (lf 44531361882121)) (node (lf 11363716797751741530132) (lf 918836589034422300) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 133605092909203) (lf 76972190040076) (lf 133605092909203) (lf 133605092909203)) (node (lf 141303956283577) (lf 108861046964236) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429642899) (lf 109963377139766) (lf 14429642899) (lf 14429642899)) (node (lf 33539064422427) (lf 900822192135553076) (lf 33539064422427) (lf 33539064422427)) (node (lf 942187) (lf 778328) (lf 942187) (lf 942187)) (node (lf 2023663) (lf 108863060230186) (lf 2023663) (lf 2023663))) (node (node (lf 846764701413179532) (lf 138549404860528) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1459221259480481796) (lf 117660227125306) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1117020816129425608) (lf 1004411581708681284) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3309867) (lf 129756331606096) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548869) (lf 3309881) (lf 846767995316830246) (lf 548869)) (node (lf 1564823) (lf 12080021520) (lf 1564823) (lf 1564823)) (node (lf 113812943986823) (lf 1135020364117164096) (lf 113812943986823) (lf 113812943986823)) (node (lf 68727060930661) (lf 108858027245638) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13490135177) (lf 3260771) (lf 114355384025168) (lf 13490135177)) (node (lf 11142112669538808283150) (lf 112160387104792) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1062962225558880396) (lf 860264503768612872) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104933028021) (lf 7674512142180183867400) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12013756563) (lf 10939662352) (lf 12013756563) (lf 12013756563)) (node (lf 31339772698647) (lf 963882480913006620) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 945860935041040404) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250203) (lf 9002947933666353479692) (lf 16846250203) (lf 16846250203))) (node (node (lf 101715094446217) (lf 1116994973108994106) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738222026805) (lf 117659824472116) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852630117) (lf 1044926379995160614) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 103366441533496) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335435) (lf 3195205) (lf 6936804531906789441586) (lf 1335435)) (node (lf 352291) (lf 138551887888400) (lf 352291) (lf 352291)) (node (lf 128107132035271) (lf 13826064462) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584210991) (lf 1099000918181838922) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624369291) (lf 3285391) (lf 13624369291) (lf 13624369291)) (node (lf 100617462112403) (lf 113259898847256) (lf 100617462112403) (lf 100617462112403)) (node (lf 8191291231262545068174) (lf 936823495659749384) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7986667575) (lf 134149546344456) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268876947) (lf 810737553593761820) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925142) (lf 9298275991627431346204) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 11409285162) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245805) (lf 9932865556) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550643867) (lf 1638563) (lf 12550643867) (lf 12550643867)) (node (lf 16980091061) (lf 1117002670965456950) (lf 16980091061) (lf 16980091061)) (node (lf 7986798631) (lf 891810589130145842) (lf 7986798631) (lf 7986798631)) (node (lf 3375377) (lf 12617187388) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221666949) (lf 3342667) (lf 936849883737489464) (lf 13221666949)) (node (lf 1908903) (lf 6862891440528599253016) (lf 1908903) (lf 1908903)) (node (lf 12175328513094792527882) (lf 113263388786766) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7986896979) (lf 1062972121699680338) (lf 7986896979) (lf 7986896979))) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 31339638579221) (lf 810733699129049116) (lf 31339638579221) (lf 31339638579221)) (node (lf 50033618214931) (lf 12818939916) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528305946681) (lf 74772965425160) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1677910023) (lf 109964250480692) (lf 1677910023) (lf 1677910023)) (node (lf 12416639157) (lf 14630469678) (lf 12416639157) (lf 12416639157)) (node (lf 778331) (lf 13288333382) (lf 778331) (lf 778331)) (node (lf 974959) (lf 108862791794726) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280084) (lf 117658683834454) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1597507) (lf 12482773050) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860044900) (lf 1044940129259290680) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440927) (lf 127556637229126) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3178841) (lf 9002947960054632546364) (lf 13356032135)) (node (lf 129205167022219) (lf 810731503327019032) (lf 129205167022219) (lf 129205167022219)) (node (lf 8634058123378647646346) (lf 13825343566) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727597867123) (lf 1062977062656868447) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10035389081661512728588) (lf 3539327) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 101716973740181) (lf 9150422815860589019164) (lf 101716973740181) (lf 101716973740181)) (node (lf 14161584277) (lf 12819005460) (lf 14161584277) (lf 14161584277)) (node (lf 1153058410315284664) (lf 9395961868) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7896026202252887867526) (lf 963870386754863158) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558541550665754) (lf 9297996781644673400884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990885) (lf 1826908) (lf 1990885) (lf 1990885)) (node (lf 1958079) (lf 11409260586) (lf 1958079) (lf 1958079))) (node (node (lf 221207) (lf 83567178874896) (lf 221207) (lf 221207)) (node (lf 125907840344261) (lf 1135009369001164858) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315742763) (lf 945863680263340100) (lf 7315742763) (lf 7315742763)) (node (lf 3457327) (lf 127557442535506) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155659) (lf 3440955) (lf 8707755006783841157158) (lf 155659)) (node (lf 8191210140627507527822) (lf 1116992771199516688) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023109831) (lf 16643981376) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639378441600868452) (lf 1099000917913403462) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 2885787659) (lf 3211625) (lf 1062963868517236816) (lf 2885787659)) (node (lf 1466419) (lf 1116976278525181976) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 1004384089891045384) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980549861) (lf 97865662087176) (lf 16980549861) (lf 16980549861))) (node (node (lf 1220629) (lf 819744752580083736) (lf 1220629) (lf 1220629)) (node (lf 65424633258007) (lf 1117004868243882012) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568553853078) (lf 122605479329812) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072701) (lf 9003056020057410568204) (lf 2072701) (lf 2072701))) (node (node (lf 828750302635278484) (lf 13691543616) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 68723570860085) (lf 138550545711156) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443580645) (lf 882798991828877354) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 114361557975096) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3342661) (lf 936846584934170674) (lf 1089541)) (node (lf 1466531) (lf 13691125776) (lf 1466531) (lf 1466531)) (node (lf 114912455598217) (lf 117661166862422) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911055) (lf 114355585351760) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944059559947) (lf 3457393) (lf 15944059559947) (lf 15944059559947)) (node (lf 133602810945683) (lf 9298140881439586730008) (lf 133602810945683) (lf 133602810945683)) (node (lf 1712209) (lf 74773166751752) (lf 1712209) (lf 1712209)) (node (lf 16712130743) (lf 6936804508817045258248) (lf 16712130743) (lf 16712130743))) (node (node (lf 86321931657349) (lf 963859940924637212) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953558581) (lf 12080021550) (lf 35737953558581) (lf 35737953558581)) (node (lf 999919527894007962) (lf 14966734898) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 139104664527037) (lf 6936804515414115024916) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12550627467) (lf 138551888207996) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 117659958689846) (lf 1564735) (lf 1564735)) (node (lf 15638257863) (lf 122607492595762) (lf 15638257863) (lf 15638257863)) (node (lf 3490065) (lf 134153036005436) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1543577607) (lf 3211601) (lf 101161244491832) (lf 1543577607)) (node (lf 1908921) (lf 7895909108658213191704) (lf 1908921) (lf 1908921)) (node (lf 129206509478091) (lf 117661435297878) (lf 129206509478091) (lf 129206509478091)) (node (lf 7718199347) (lf 14966030424) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301723143) (lf 3219847) (lf 5301723143) (lf 5301723143)) (node (lf 64324987412501) (lf 810733702350274588) (lf 64324987412501) (lf 64324987412501)) (node (lf 12470512451469747699730) (lf 1004400582834143244) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 113643749955258445950943288) (lf 7674512144379207122956) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3691175943) (lf 981883685752750132) (lf 3691175943) (lf 3691175943)) (node (lf 136901614297241) (lf 6863008549512073887796) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827031) (lf 14966931530) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 11140825126) (lf 2105591) (lf 2105591))) (node (node (lf 88521223348365) (lf 1135026963804553306) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 13423296570) (lf 680003) (lf 680003)) (node (lf 1621361844068098148) (lf 1062972119954849848) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3162407) (lf 13556744266) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13745036271621) (lf 3391835) (lf 1098981670956761148) (lf 13745036271621)) (node (lf 1941675) (lf 918834389742698520) (lf 1941675) (lf 1941675)) (node (lf 114912724082829) (lf 9150566962934502342742) (lf 114912724082829) (lf 114912724082829)) (node (lf 13724936103172250681396) (lf 76974940848136) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1543675923) (lf 138549404860483) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573461) (lf 927827290380304412) (lf 134702322573461) (lf 134702322573461)) (node (lf 14094467220) (lf 1004396185324437524) (lf 14094467220) (lf 14094467220)) (node (lf 2056315) (lf 134149814779916) (lf 2056315) (lf 2056315))) (node (node (lf 18143619751945) (lf 100066497790006) (lf 18143619751945) (lf 18143619751945)) (node (lf 138001394393267) (lf 98963563216948) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990887) (lf 15839256684) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 101167015591986) (lf 8658067569) (lf 8658067569))) (node (node (lf 778255) (lf 837755296490422288) (lf 778255) (lf 778255)) (node (lf 15369609413) (lf 1638464) (lf 15369609413) (lf 15369609413)) (node (lf 16040960235) (lf 107758515617860) (lf 16040960235) (lf 16040960235)) (node (lf 3227955) (lf 15838576728) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 9002947947960004640806) (lf 1204357)) (node (lf 4362346525) (lf 13690732560) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489772093634) (lf 1135043453861691456) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104127590605) (lf 1004418179181199434) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5033517067) (lf 3342697) (lf 1044950569250947154) (lf 5033517067)) (node (lf 63225878454323) (lf 13423018008) (lf 63225878454323) (lf 63225878454323)) (node (lf 114912858300559) (lf 860280996443275272) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298276040563618513076) (lf 108860778528776) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 29139004497941) (lf 109961363873816) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957927) (lf 927827292662120476) (lf 101717107957927) (lf 101717107957927)) (node (lf 189121973370904) (lf 1044916484390510612) (lf 189121973370904) (lf 189121973370904)) (node (lf 70926889492573) (lf 101165002326036) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1269787) (lf 119857706909760) (lf 1269787) (lf 1269787)) (node (lf 68723839311901) (lf 109963377115190) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547845) (lf 1004418177033715754) (lf 16443547845) (lf 16443547845)) (node (lf 3260681) (lf 127555697705016) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409392645) (lf 3260743) (lf 8560136028093227171896) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 113257214492688) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 936859236700815496) (lf 1638512) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129722695761) (lf 1044949469739343952) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537246859) (lf 3178869) (lf 10537246859) (lf 10537246859)) (node (lf 133603213598867) (lf 1116976278525575192) (lf 133603213598867) (lf 133603213598867)) (node (lf 1513271052884099088) (lf 122604674056200) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577781943) (lf 846751502642413576) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268876933) (lf 1134996726765027356) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023607) (lf 12482723886) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605853) (lf 12616982588) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606910140) (lf 846758099712180244) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1286173) (lf 138552156643452) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 12214730806) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 1004410481391730744) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 13154058308) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597689991) (lf 3342673) (lf 891816086486958140) (lf 9597689991)) (node (lf 1400875) (lf 9297861658262689251352) (lf 1400875) (lf 1400875)) (node (lf 129206375243915) (lf 1671280) (lf 129206375243915) (lf 129206375243915)) (node (lf 16443662515) (lf 129757338239064) (lf 16443662515) (lf 16443662515))) (node (node (lf 113259295359110) (lf 3506557) (lf 113259295359110) (lf 113259295359110)) (node (lf 64325524299797) (lf 100066027552796) (lf 64325524299797) (lf 64325524299797)) (node (lf 14430134419) (lf 909804096918732812) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955257345633878072) (lf 97865930522636) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10268893319) (lf 98966986162228) (lf 10268893319) (lf 10268893319)) (node (lf 16711622809) (lf 100067638165556) (lf 16711622809) (lf 16711622809)) (node (lf 942181) (lf 14094426194) (lf 942181) (lf 942181)) (node (lf 2056439) (lf 97867943788586) (lf 2056439) (lf 2056439))) (node (node (lf 720662262378037388) (lf 16644595832) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1728707) (lf 1135019268766662714) (lf 1728707) (lf 1728707)) (node (lf 136904835899593) (lf 122608163684412) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326247) (lf 115462680232016) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1188963496839159814) (lf 3277149) (lf 936856480538820676) (lf 1188963496839159814)) (node (lf 1548429) (lf 9150404799263056248856) (lf 1548429) (lf 1548429)) (node (lf 130306155323589) (lf 136354072559706) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104933028083) (lf 7453115184498247565320) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422773267) (lf 100066497314832) (lf 3422773267) (lf 3422773267)) (node (lf 134702859460757) (lf 1134992876326354972) (lf 134702859460757) (lf 134702859460757)) (node (lf 16376168596) (lf 828743701672427540) (lf 16376168596) (lf 16376168596)) (node (lf 8255332411) (lf 828739303424589836) (lf 8255332411) (lf 8255332411))) (node (node (lf 48932092846089) (lf 109964250529850) (lf 48932092846089) (lf 48932092846089)) (node (lf 138001260109979) (lf 13423247412) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925283) (lf 16375513183) (lf 1925283) (lf 1925283)) (node (lf 8657969217) (lf 111062620389426) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319055) (lf 10469212176) (lf 1319055) (lf 1319055)) (node (lf 47834057990151) (lf 117661435084864) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943819) (lf 1062972120760156228) (lf 16040943819) (lf 16040943819)) (node (lf 3391797) (lf 16375513180) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 6936804525309719674918) (lf 90117)) (node (lf 1564827) (lf 837768490630152208) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 138552156323904) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224444023324234301610) (lf 108864469663814) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268778629) (lf 3162467) (lf 945870276863344720) (lf 10268778629)) (node (lf 25841409253391) (lf 9150422813661565763608) (lf 25841409253391) (lf 25841409253391)) (node (lf 936861435992506508) (lf 1564767) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16443662517) (lf 9002641686692668473352) (lf 16443662517) (lf 16443662517))) (node (node (lf 14161191059) (lf 119857706909712) (lf 14161191059) (lf 14161191059)) (node (lf 1098981675520925844) (lf 1117002669220626460) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 103367511432038939215052822) (lf 909808494965243924) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980598971) (lf 882782498953134092) (lf 16980598971) (lf 16980598971))) (node (node (lf 101715094462613) (lf 12483584058) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227824150619963546) (lf 112162266546228) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315726437) (lf 909818390569893926) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 127555295051826) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335431) (lf 3522881) (lf 7674692304856976687146) (lf 1335431)) (node (lf 10805805208) (lf 119860189937680) (lf 10805805208) (lf 10805805208)) (node (lf 114912455614661) (lf 136353133691000) (lf 114912455614661) (lf 114912455614661)) (node (lf 7584211051) (lf 1062960575552520266) (lf 7584211051) (lf 7584211051))) (node (node (lf 11476787339) (lf 3309933) (lf 11476787339) (lf 11476787339)) (node (lf 92487031319405306755432466) (lf 13691453464) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 113813078204559) (lf 891787499385962504) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147447) (lf 9127559176) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182836931263069331460) (lf 89620399128600) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 135801968418967) (lf 138548935098396) (lf 135801968418967) (lf 135801968418967)) (node (lf 104576584825608357357961242) (lf 12819152934) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419772) (lf 114359142055956) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6107389979) (lf 138549404860480) (lf 6107389979) (lf 6107389979)) (node (lf 16980091067) (lf 1116992771199598646) (lf 16980091067) (lf 16980091067)) (node (lf 7047274567) (lf 1099000916034355242) (lf 7047274567) (lf 7047274567)) (node (lf 3244301) (lf 111063291478076) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3244363) (lf 909828285704781880) (lf 13221568645)) (node (lf 1035927981061849222) (lf 16643981328) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979639883) (lf 963883583645859918) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986913395) (lf 122609640112210) (lf 7986913395) (lf 7986913395))) (node (node (lf 13758472325) (lf 3252619) (lf 13758472325) (lf 13758472325)) (node (lf 8929061901273685835922) (lf 927827290380156956) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14027440328) (lf 1098983321566609416) (lf 14027440328) (lf 14027440328)) (node (lf 70926621122665) (lf 936823495458422792) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 6641530511650192507012) (lf 819754099167117364) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 66524816023577) (lf 138552156323886) (lf 66524816023577) (lf 66524816023577)) (node (lf 1567320846287716380) (lf 13154115652) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1056863) (lf 101166210285606) (lf 1056863) (lf 1056863))) (node (node (lf 51131384569877) (lf 981902377450422358) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268288241696) (lf 112162668806202) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642343) (lf 105015709204536) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490077) (lf 114362497499206) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3293523) (lf 936852082760745020) (lf 13355835527)) (node (lf 12550758539) (lf 900818891721572376) (lf 12550758539) (lf 12550758539)) (node (lf 8634058124478226456770) (lf 1135043459230433400) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16309182643) (lf 129757338239068) (lf 16309182643) (lf 16309182643))) (node (node (lf 44532435656717) (lf 3441023) (lf 44532435656717) (lf 44532435656717)) (node (lf 11363716799950764785684) (lf 8043618171436002656284) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 133605361344659) (lf 1044912086343999500) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905641238713) (lf 111060070252556) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12282159239) (lf 109964250497078) (lf 12282159239) (lf 12282159239)) (node (lf 32439015923739) (lf 918836590645035060) (lf 32439015923739) (lf 32439015923739)) (node (lf 106994141370981130044981282) (lf 1826904) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023647) (lf 111062083518506) (lf 2023647) (lf 2023647))) (node (node (lf 270363) (lf 1135043456478969976) (lf 270363) (lf 270363)) (node (lf 1459221259480481796) (lf 9150548933142830039098) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925227) (lf 909834883244310596) (lf 1925227) (lf 1925227)) (node (lf 3326251) (lf 134154378182736) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 90119) (lf 3326265) (lf 9002857875967457067046) (lf 90119)) (node (lf 1826967) (lf 100059853537296) (lf 1826967) (lf 1826967)) (node (lf 127008023060679) (lf 14362001472) (lf 127008023060679) (lf 127008023060679)) (node (lf 1639371844329750628) (lf 122608834805830) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 900803497552822404) (lf 3309923) (lf 1044949469739286608) (lf 900803497552822404)) (node (lf 11142328850567594852390) (lf 927825091357048856) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1062963875027648652) (lf 630578720997998600) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16712114405) (lf 666607517815701512) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161240211) (lf 136350381572112) (lf 14161240211) (lf 14161240211)) (node (lf 65424767508519) (lf 981896879422521372) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553951430) (lf 945837291984273428) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250171) (lf 76971988680716) (lf 16846250171) (lf 16846250171))) (node (node (lf 101715631349897) (lf 1135009371618508858) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738222026781) (lf 119858847760436) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693637) (lf 1062940778773078054) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 107764488110136) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3227973) (lf 7674674294856513683506) (lf 1335443)) (node (lf 417827) (lf 113263388508176) (lf 417827) (lf 417827)) (node (lf 114912455614601) (lf 113263120351310) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449731119) (lf 945870277333106768) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624500363) (lf 3375473) (lf 13624500363) (lf 13624500363)) (node (lf 133602945179827) (lf 9150512885654113337368) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092566125297806) (lf 945860934235734024) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16712130803) (lf 7674593206973476683784) (lf 16712130803) (lf 16712130803))) (node (node (lf 99516339626131) (lf 819744752848519196) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651826838) (lf 819754091852234798) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855771) (lf 14966669354) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067245757) (lf 127553281785876) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698127515) (lf 1638595) (lf 14698127515) (lf 14698127515)) (node (lf 139100905971869) (lf 13691699254) (lf 139100905971869) (lf 139100905971869)) (node (lf 6912794663) (lf 1004411580500721714) (lf 6912794663) (lf 6912794663)) (node (lf 3408145) (lf 12617220156) (lf 3408145) (lf 3408145)))) (node (node (node (lf 882786900221427845) (lf 3359055) (lf 8560226100085774745656) (lf 882786900221427845)) (node (lf 12416508041) (lf 702645109048705048) (lf 12416508041) (lf 12416508041)) (node (lf 12175328519691862294538) (lf 1117005970976735310) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7986896947) (lf 1098993770618060882) (lf 7986896947) (lf 7986896947))) (node (node (lf 3154255887) (lf 3506553) (lf 3154255887) (lf 3154255887)) (node (lf 64325255864371) (lf 900818891990007836) (lf 64325255864371) (lf 64325255864371)) (node (lf 63227757748243) (lf 9396019212) (lf 63227757748243) (lf 63227757748243)) (node (lf 70926621024345) (lf 81373255860236) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 3691192343) (lf 112162266964020) (lf 3691192343) (lf 3691192343)) (node (lf 101717107974297) (lf 917550) (lf 101717107974297) (lf 101717107974297)) (node (lf 778327) (lf 14966898758) (lf 778327) (lf 778327)) (node (lf 909407) (lf 111061815083046) (lf 909407) (lf 909407))) (node (node (lf 85837127663781805736280076) (lf 1135024764781297750) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 565315) (lf 102262098100282) (lf 565315) (lf 565315)) (node (lf 1621357445551800420) (lf 1044936275599810616) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3473695) (lf 134153707094086) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7305658333200028598407) (lf 3211609) (lf 945859282015502396) (lf 7305658333200028598407)) (node (lf 1053944578863022218) (lf 9150395792063801491480) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8634058124478159274122) (lf 136353267253326) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867061) (lf 1099005865245966440) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10035389081661512728584) (lf 100066497421366) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 134702591025331) (lf 9297996768450533867548) (lf 134702591025331) (lf 134702591025331)) (node (lf 16443400341) (lf 9932890132) (lf 16443400341) (lf 16443400341)) (node (lf 1121531563521933496) (lf 9395994636) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1253401) (lf 981884785264377910) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 109963242897460) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876163) (lf 15570821224) (lf 1876163) (lf 1876163)) (node (lf 9445859000902036996286) (lf 127554758180906) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221199) (lf 112160386777104) (lf 221199) (lf 221199)) (node (lf 112713432342661) (lf 9298276008120105762874) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449960523) (lf 1004418178778546244) (lf 7449960523) (lf 7449960523)) (node (lf 3506479) (lf 129756465823826) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 9002902911963730853926) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 102258876825616) (lf 1318945) (lf 1318945)) (node (lf 118211393151111) (lf 16912449600) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104127639757) (lf 936859779543466058) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5033271307) (lf 3228009) (lf 1098992666073071696) (lf 5033271307)) (node (lf 32439284441139) (lf 1134990677303099416) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929432590) (lf 12818907144) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104664461493) (lf 101164197019656) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15944596496403) (lf 837759151089598488) (lf 15944596496403) (lf 15944596496403)) (node (lf 65424633159703) (lf 1135019266753396764) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 81370236551188) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732084845) (lf 91269397528596) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 828746454143238280) (lf 13691805760) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723570860061) (lf 837769590544482358) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638241477) (lf 1004410480452206634) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 115461069619256) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3162439) (lf 7674692312553558081592) (lf 872488965)) (node (lf 1368103) (lf 136353133035536) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 1117010368754810966) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407344877774) (lf 122609505861712) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 15944059559941) (lf 3482023) (lf 15944059559941) (lf 15944059559941)) (node (lf 102816619585683) (lf 10201464856) (lf 102816619585683) (lf 102816619585683)) (node (lf 62127843434513) (lf 122604674023432) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880279) (lf 7674674271766769500168) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339658901) (lf 10940022812) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772813337) (lf 12214255662) (lf 31339772813337) (lf 31339772813337)) (node (lf 1126021967331868826) (lf 12819300408) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1153060609606975724) (lf 7674674278363839266836) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698111115) (lf 117661435715670) (lf 14698111115) (lf 14698111115)) (node (lf 532543) (lf 963870383332311094) (lf 532543) (lf 532543)) (node (lf 15638257831) (lf 122607492628530) (lf 15638257831) (lf 15638257831)) (node (lf 3522833) (lf 111063828348996) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617319431) (lf 3244369) (lf 1062950674377703480) (lf 2617319431)) (node (lf 1908873) (lf 85772107743256) (lf 1908873) (lf 1908873)) (node (lf 113813212455051) (lf 1117010369023246422) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577896691) (lf 127556167467096) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301985295) (lf 3375485) (lf 5301985295) (lf 5301985295)) (node (lf 33538930286613) (lf 9297969746852769595420) (lf 33538930286613) (lf 33538930286613)) (node (lf 12470512453668770955282) (lf 1004403881369075724) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 113643749955258445950812216) (lf 666609716570521612) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5838659591) (lf 12080021539) (lf 5838659591) (lf 5838659591)) (node (lf 12416622745) (lf 819754092523339828) (lf 12416622745) (lf 12416622745)) (node (lf 1827023) (lf 13960208464) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 127554489745446) (lf 2105583) (lf 2105583))) (node (node (lf 103914654638229) (lf 1335408) (lf 103914654638229) (lf 103914654638229)) (node (lf 1614019) (lf 1135017069743407162) (lf 1614019) (lf 1614019)) (node (lf 136904835915977) (lf 1098983324787834936) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211559) (lf 127556905664586) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9739988966106397196292) (lf 3490139) (lf 1044938474623041596) (lf 9739988966106397196292)) (node (lf 12684976269) (lf 7896026202248525037592) (lf 12684976269) (lf 12684976269)) (node (lf 130305886871749) (lf 14362214486) (lf 130305886871749) (lf 130305886871749)) (node (lf 13724918087124272316468) (lf 6789032397843495747592) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3422724115) (lf 89620398407696) (lf 3422724115) (lf 3422724115)) (node (lf 103916265447573) (lf 10469507100) (lf 103916265447573) (lf 103916265447573)) (node (lf 16376283284) (lf 801722103908155412) (lf 16376283284) (lf 16376283284)) (node (lf 8389615731) (lf 6936804511016068513804) (lf 8389615731) (lf 8389615731))) (node (node (lf 31337759285257) (lf 1116992774085738550) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001394393243) (lf 1116991671687970868) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892547) (lf 15838576735) (lf 1892547) (lf 1892547)) (node (lf 8658067521) (lf 103366038880306) (lf 8658067521) (lf 8658067521))) (node (node (lf 86441664369572614215221262) (lf 85766202163216) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13758931077) (lf 13422690368) (lf 13758931077) (lf 13758931077)) (node (lf 16846266603) (lf 122608700588100) (lf 16846266603) (lf 16846266603)) (node (lf 3309875) (lf 16375513176) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 1044926379995103270) (lf 1335429)) (node (lf 2214797329) (lf 524304) (lf 2214797329) (lf 2214797329)) (node (lf 7896134315035445444742) (lf 117661436018774) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16980484325) (lf 111057050468426) (lf 16980484325) (lf 16980484325))) (node (node (lf 9597722763) (lf 3178861) (lf 9597722763) (lf 9597722763)) (node (lf 32439284424723) (lf 109961364242456) (lf 32439284424723) (lf 32439284424723)) (node (lf 131405666967751) (lf 860288693024784392) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023543) (lf 111059801817096) (lf 2023543) (lf 2023543))) (node (node (lf 10182728842672787832836) (lf 109964250251288) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101717107957911) (lf 117658213859356) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549304248486510616) (lf 1062930883168428052) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 68727329366109) (lf 103364025614356) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1946378259) (lf 1335360) (lf 1946378259) (lf 1946378259)) (node (lf 68723570810909) (lf 112162400370742) (lf 68723570810909) (lf 68723570810909)) (node (lf 1099008067021611204) (lf 122606955724842) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3293449) (lf 129754720993336) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 8707709980683172020280) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 14362001424) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1044945627757707400) (lf 16644636792) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13577380161132323242088) (lf 1062963868517261392) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 112710479093899) (lf 3195253) (lf 112710479093899) (lf 112710479093899)) (node (lf 6863008549520194945170) (lf 1134990677303492632) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 184725470322704) (lf 1044940126038065160) (lf 184725470322704) (lf 184725470322704)) (node (lf 16577650871) (lf 846751502910849032) (lf 16577650871) (lf 16577650871))) (node (node (lf 12147957909) (lf 376867) (lf 12147957909) (lf 12147957909)) (node (lf 66524279136281) (lf 524334) (lf 66524279136281) (lf 66524279136281)) (node (lf 191323345494106) (lf 12819333180) (lf 191323345494106) (lf 191323345494106)) (node (lf 1139548161054703804) (lf 882786896999645204) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15944730714125) (lf 981897979403911246) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564859) (lf 136351656640566) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 1004411580903374904) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 13154091076) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10134560903) (lf 3162451) (lf 7674755365147364638780) (lf 10134560903)) (node (lf 32438747488267) (lf 83567179055128) (lf 32438747488267) (lf 32438747488267)) (node (lf 129207314800843) (lf 16644669560) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880275) (lf 134153237332056) (lf 16577880275) (lf 16577880275))) (node (node (lf 9346855575561) (lf 3539325) (lf 9346855575561) (lf 9346855575561)) (node (lf 11363464596172608782356) (lf 9150404801462079504412) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 16309248211) (lf 945832893937762316) (lf 16309248211) (lf 16309248211)) (node (lf 136905775554793) (lf 101164465455116) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282175639) (lf 1135006073083625524) (lf 12282175639) (lf 12282175639)) (node (lf 1116994424628740248) (lf 819754095744565300) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 827459) (lf 14093639762) (lf 827459) (lf 827459)) (node (lf 2056431) (lf 101166478721066) (lf 2056431) (lf 2056431))) (node (node (lf 846764701413228692) (lf 16912769148) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1613893) (lf 113262180548666) (lf 1613893) (lf 1613893)) (node (lf 16712016101) (lf 105015977672764) (lf 16712016101) (lf 16712016101)) (node (lf 3162411) (lf 13959364688) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1188963496839159812) (lf 3293533) (lf 9002947965552190685254) (lf 1188963496839159812)) (node (lf 1941693) (lf 837753097870065688) (lf 1941693) (lf 1941693)) (node (lf 114912724033677) (lf 16643981424) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712114419) (lf 7748263089678137262088) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570453523) (lf 102265520603152) (lf 5570453523) (lf 5570453523)) (node (lf 846777897163571348) (lf 927851484870721564) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1761367) (lf 1004406080929234964) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 8560117989505461846028) (lf 8255135803) (lf 8255135803))) (node (node (lf 84626873552489231146975240) (lf 112162669617210) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001260044443) (lf 109963243290676) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990851) (lf 16376389748) (lf 1990851) (lf 1990851)) (node (lf 17249050873) (lf 114361155321906) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564833) (lf 85769423388688) (lf 1564833) (lf 1564833)) (node (lf 12027736550504854511682) (lf 119860458373184) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943787) (lf 1099000917779185732) (lf 16040943787) (lf 16040943787)) (node (lf 3424565) (lf 129757942218856) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 7674674288259443916838) (lf 155653)) (node (lf 1826971) (lf 109963242799120) (lf 1826971) (lf 1826971)) (node (lf 118211393167559) (lf 13825065024) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941613) (lf 108858027212870) (lf 1941613) (lf 1941613))) (node (node (lf 110511187370117) (lf 3195235) (lf 945870277131780176) (lf 110511187370117)) (node (lf 61026049810471) (lf 9297996766251510611992) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707800064226900869260) (lf 105015709261880) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104933028069) (lf 81372987424776) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013723795) (lf 1335312) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 1135017067730141212) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 1004413777510744084) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315739) (lf 936825694213242892) (lf 16846315739) (lf 16846315739))) (node (node (lf 88520954912905) (lf 13087752250) (lf 88520954912905) (lf 88520954912905)) (node (lf 9224227823600260169882) (lf 1135019268364009524) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852597349) (lf 936839988334166054) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 129754318340146) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597575) (lf 3547567) (lf 846770194608521258) (lf 1597575)) (node (lf 1335331) (lf 1638416) (lf 1335331) (lf 1335331)) (node (lf 128106595147973) (lf 138552156946556) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584211047) (lf 1062960569982378058) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624270987) (lf 3342701) (lf 13624270987) (lf 13624270987)) (node (lf 92487031319406406267060242) (lf 112160387498008) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 131405532717199) (lf 909832137216704520) (lf 131405532717199) (lf 131405532717199)) (node (lf 7986896983) (lf 127552476479496) (lf 7986896983) (lf 7986896983))) (node (node (lf 86321931657363) (lf 1116982327987077144) (lf 86321931657363) (lf 86321931657363)) (node (lf 7010591510958326464662) (lf 1116978477548830748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 14966636582) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658288700) (lf 115458653700116) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361555) (lf 117661167542358) (lf 10537361555) (lf 10537361555)) (node (lf 139100906021021) (lf 1135007169977516086) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274535) (lf 882803389875388466) (lf 7047274535) (lf 7047274535)) (node (lf 3293453) (lf 114361826410556) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000375941) (lf 3260747) (lf 7748569360841078079544) (lf 10000375941)) (node (lf 1515687) (lf 16912449552) (lf 1515687) (lf 1515687)) (node (lf 12175328519692063694914) (lf 981897982155374670) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7852679251) (lf 1044950569250971730) (lf 7852679251) (lf 7852679251))) (node (node (lf 13758603405) (lf 3375481) (lf 13758603405) (lf 13758603405)) (node (lf 1482805) (lf 10469359644) (lf 1482805) (lf 1482805)) (node (lf 14027423944) (lf 1099000913752653832) (lf 14027423944) (lf 14027423944)) (node (lf 66528306077785) (lf 8707800026287440527368) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1237015) (lf 837768497676632116) (lf 1237015) (lf 1237015)) (node (lf 11511308765289750364184) (lf 13825065006) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 191323345494044) (lf 14966882372) (lf 191323345494044) (lf 191323345494044)) (node (lf 1007735) (lf 103365233573926) (lf 1007735) (lf 1007735))) (node (node (lf 51131384569869) (lf 14362632278) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705601568) (lf 927843783054721082) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642341) (lf 122607895248952) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522845) (lf 13288276038) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 8560226102284798001212) (lf 11208417415)) (node (lf 15772115115) (lf 918833290231054360) (lf 15772115115) (lf 15772115115)) (node (lf 8043708269824413548682) (lf 117661569302606) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9224480056519836713138) (lf 134155384815708) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035172900632860393480) (lf 3473791) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11363716799950966136852) (lf 102265050841116) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 8929206034056095482002) (lf 1062926485121916940) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058410315284712) (lf 114358605185036) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429642887) (lf 112162401181750) (lf 14429642887) (lf 14429642887)) (node (lf 67623924949035) (lf 102266661453876) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892581) (lf 1564764) (lf 1892581) (lf 1892581)) (node (lf 2023615) (lf 114360618450986) (lf 2023615) (lf 2023615))) (node (node (lf 270351) (lf 702645106632753168) (lf 270351) (lf 270351)) (node (lf 1459221259480481796) (lf 12483166266) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449976939) (lf 1004413780731969604) (lf 7449976939) (lf 7449976939)) (node (lf 3359023) (lf 14093582418) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 155655) (lf 3359035) (lf 7674737338654227218470) (lf 155655)) (node (lf 1564815) (lf 109963377033232) (lf 1564815) (lf 1564815)) (node (lf 118210990497927) (lf 14630469696) (lf 118210990497927) (lf 118210990497927)) (node (lf 1639378441600868458) (lf 1044943972181205062) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 1138699) (lf 3342691) (lf 1062963868517204048) (lf 1138699)) (node (lf 11142328850567594852366) (lf 10201071640) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1695823) (lf 860268901815189512) (lf 1695823) (lf 1695823)) (node (lf 136905641205941) (lf 91268592222216) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14161436819) (lf 138549404860432) (lf 14161436819) (lf 14161436819)) (node (lf 30239992635415) (lf 13691486236) (lf 30239992635415) (lf 30239992635415)) (node (lf 999917328870719638) (lf 1004418175557320724) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846119099) (lf 1044912086343942156) (lf 16846119099) (lf 16846119099))) (node (node (lf 6789122479188201341064) (lf 13422297123) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723839311931) (lf 12080513076) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564549) (lf 1099000915765919782) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 108863999754296) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 3260741) (lf 7674737345251296985138) (lf 1597587)) (node (lf 1368227) (lf 117661435084816) (lf 1368227) (lf 1368227)) (node (lf 128106595147913) (lf 981902379933450326) (lf 128106595147913) (lf 128106595147913)) (node (lf 110620845065368920025317422) (lf 1004418179583852624) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7453250302387237781643) (lf 3408241) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816485367955) (lf 963853890657894424) (lf 102816485367955) (lf 102816485367955)) (node (lf 8781650092566125265038) (lf 945830694914506760) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712130791) (lf 747672310840082440) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312403) (lf 837759151358033948) (lf 10537312403) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 837768490630152238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407790235) (lf 12819251250) (lf 138003407790235) (lf 138003407790235)) (node (lf 141304224719085) (lf 129752305074196) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550627475) (lf 136352864600131) (lf 12550627475) (lf 12550627475)) (node (lf 16980091037) (lf 1117004869988712502) (lf 16980091037) (lf 16980091037)) (node (lf 16040927463) (lf 1004417078058942514) (lf 16040927463) (lf 16040927463)) (node (lf 3440913) (lf 127555966140476) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1105927) (lf 3408207) (lf 9002947957855609290808) (lf 1105927)) (node (lf 15637733513) (lf 900805697581842456) (lf 15637733513) (lf 15637733513)) (node (lf 99740291233317385788735498) (lf 1135020369486250062) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255332435) (lf 1099000918718709842) (lf 8255332435) (lf 8255332435))) (node (node (lf 5301739535) (lf 3539321) (lf 5301739535) (lf 5301739535)) (node (lf 33538661834773) (lf 918833290499489820) (lf 33538661834773) (lf 33538661834773)) (node (lf 12470512453668972421186) (lf 14966423564) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66527500640313) (lf 6789068428839538032652) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5838675991) (lf 927840490224205876) (lf 5838675991) (lf 5838675991)) (node (lf 12416639129) (lf 16643981358) (lf 12416639129) (lf 12416639129)) (node (lf 778319) (lf 13557555274) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 114360350015526) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86322065875085) (lf 14631067738) (lf 86322065875085) (lf 86322065875085)) (node (lf 581699) (lf 1116994970222854202) (lf 581699) (lf 581699)) (node (lf 1621361843598311524) (lf 1062954527768805432) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3490079) (lf 114362765934666) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1122313) (lf 3227993) (lf 103360267747388) (lf 1122313)) (node (lf 1548459) (lf 819738699360550936) (lf 1548459) (lf 1548459)) (node (lf 114912724082885) (lf 138552290541646) (lf 114912724082885) (lf 114912724082885)) (node (lf 13724936103172250681444) (lf 1099008066416705644) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10035389081661512712200) (lf 113260637044803) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 103915996995733) (lf 109961632284700) (lf 103915996995733) (lf 103915996995733)) (node (lf 16443285653) (lf 14966489108) (lf 16443285653) (lf 16443285653)) (node (lf 1153058410315186360) (lf 127552744914956) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 13745439023113) (lf 12215148598) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916399648939) (lf 112162266153012) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876131) (lf 15570108511) (lf 1876131) (lf 1876131)) (node (lf 2105473) (lf 129753781469226) (lf 2105473) (lf 2105473))) (node (node (lf 188431) (lf 10200743952) (lf 188431) (lf 188431)) (node (lf 15369576645) (lf 13691846720) (lf 15369576645) (lf 15369576645)) (node (lf 8255266891) (lf 107758515585092) (lf 8255266891) (lf 8255266891)) (node (lf 3522863) (lf 753752) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 7748569350945473429542) (lf 1106053)) (node (lf 2214830105) (lf 1135009369000722448) (lf 2214830105) (lf 2214830105)) (node (lf 127007486173319) (lf 136347495825472) (lf 127007486173319) (lf 127007486173319)) (node (lf 16980484331) (lf 1004417079669555274) (lf 16980484331) (lf 16980484331))) (node (node (lf 2885804043) (lf 3260777) (lf 9003056057440805912656) (lf 2885804043)) (node (lf 63225610018867) (lf 112163609051160) (lf 63225610018867) (lf 63225610018867)) (node (lf 114912858300615) (lf 9127583752) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980549813) (lf 103363220307976) (lf 16980549813) (lf 16980549813))) (node (node (lf 29138736029715) (lf 89620398735384) (lf 29138736029715) (lf 29138736029715)) (node (lf 93696104730989123407855638) (lf 7896134290838605381660) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882073) (lf 122605479362580) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727732019261) (lf 93468420816916) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 828750302635278472) (lf 113260637044800) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738221977629) (lf 918836590779252790) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443613413) (lf 1004413778987139114) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 12348751928) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 846777890921480248) (lf 1409359877)) (node (lf 56628540203047) (lf 138552156323856) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107132035209) (lf 14631370842) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129856946281) (lf 114362027835472) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1206973497100812292) (lf 3506545) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 133603213631667) (lf 136349643374616) (lf 133603213631667) (lf 133603213631667)) (node (lf 184725470322766) (lf 105012488011784) (lf 184725470322766) (lf 184725470322766)) (node (lf 16577880247) (lf 8560117987306438590472) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537345173) (lf 13087506460) (lf 10537345173) (lf 10537345173)) (node (lf 66524279136309) (lf 112162668757038) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126021967331803290) (lf 12348809272) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 9445872513900345131196) (lf 828743701471100948) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14698373275) (lf 1671331) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 9150548930943806783542) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 1062972119552196658) (lf 16040911047) (lf 16040911047)) (node (lf 3178773) (lf 114362363281476) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764803079) (lf 3260753) (lf 1098979471933538360) (lf 4764803079)) (node (lf 15637880969) (lf 702645112269930520) (lf 15637880969) (lf 15637880969)) (node (lf 129207314784459) (lf 1135024767532761174) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846332147) (lf 127550328922200) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706443) (lf 3391869) (lf 13892706443) (lf 13892706443)) (node (lf 64325524332597) (lf 819740898383806492) (lf 64325524332597) (lf 64325524332597)) (node (lf 14698602707) (lf 882782499154460684) (lf 14698602707) (lf 14698602707)) (node (lf 113643491687329514818043960) (lf 91268860657676) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5838921751) (lf 12080144436) (lf 5838921751) (lf 5838921751)) (node (lf 16711622837) (lf 900819993112264756) (lf 16711622837) (lf 16711622837)) (node (lf 843877) (lf 13959422032) (lf 843877) (lf 843877)) (node (lf 2105567) (lf 129753513033766) (lf 2105567) (lf 2105567))) (node (node (lf 103914386137229) (lf 1597552) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630403) (lf 13691732026) (lf 1630403) (lf 1630403)) (node (lf 16712016103) (lf 1099000916973879352) (lf 16712016103) (lf 16712016103)) (node (lf 3227943) (lf 129755928952906) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1188959098322862084) (lf 3178845) (lf 1098981670956793916) (lf 1188959098322862084)) (node (lf 15906349227) (lf 100065759117336) (lf 15906349227) (lf 15906349227)) (node (lf 112713566560397) (lf 138552827412566) (lf 112713566560397) (lf 112713566560397)) (node (lf 13724936101522781798452) (lf 6936606350433440595976) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5570207763) (lf 89620666875920) (lf 5570207763) (lf 5570207763)) (node (lf 134702859493557) (lf 85769423683612) (lf 134702859493557) (lf 134702859493557)) (node (lf 134154513055892) (lf 1004400583371014164) (lf 134154513055892) (lf 134154513055892)) (node (lf 8389615707) (lf 7674674273965792755724) (lf 8389615707) (lf 8389615707))) (node (node (lf 48929945329673) (lf 1135007172595253302) (lf 48929945329673) (lf 48929945329673)) (node (lf 102816351084699) (lf 1135006070465888308) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892515) (lf 15839518828) (lf 1892515) (lf 1892515)) (node (lf 8658034801) (lf 107764085456946) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319067) (lf 109961631989776) (lf 1319067) (lf 1319067)) (node (lf 8412634141899923931268) (lf 136352864600128) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726091) (lf 1044942872669577284) (lf 15906726091) (lf 15906726091)) (node (lf 3326259) (lf 15570108508) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 6936804527508742930474) (lf 1597573)) (node (lf 4362346521) (lf 136347495432208) (lf 4362346521) (lf 4362346521)) (node (lf 8486430125394151096454) (lf 119860459274330) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676941) (lf 122609103208522) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403029131) (lf 3195245) (lf 10403029131) (lf 10403029131)) (node (lf 63225878470707) (lf 1117002668952191000) (lf 63225878470707) (lf 63225878470707)) (node (lf 114912858267791) (lf 1004406080123928584) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121147507) (lf 114358336749576) (lf 8121147507) (lf 8121147507))) (node (node (lf 10182836931263069331474) (lf 10939990040) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 135802102669491) (lf 119857237147676) (lf 135802102669491) (lf 135802102669491)) (node (lf 189124053770264) (lf 1062972117538930708) (lf 189124053770264) (lf 189124053770264)) (node (lf 68727329366077) (lf 107762072190996) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959660571) (lf 1597504) (lf 3959660571) (lf 3959660571)) (node (lf 12685107381) (lf 981884780365217846) (lf 12685107381) (lf 12685107381)) (node (lf 1892455) (lf 122606955757610) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 134152767569976) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 9002857885863061717048) (lf 4630683653)) (node (lf 12282290311) (lf 1135024762163740688) (lf 12282290311) (lf 12282290311)) (node (lf 1044949476249747592) (lf 16913072252) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13577380161132323242064) (lf 115455096979538) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13758472331) (lf 3228021) (lf 13758472331) (lf 13758472331)) (node (lf 8929061901273753084066) (lf 9298275989428408090648) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 114912858317001) (lf 1044909887320743944) (lf 114912858317001) (lf 114912858317001)) (node (lf 9150697582724241866934) (lf 7674737322161552801800) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537312389) (lf 1335342) (lf 10537312389) (lf 10537312389)) (node (lf 35737953542169) (lf 13691846702) (lf 35737953542169) (lf 35737953542169)) (node (lf 191321265094684) (lf 12617244732) (lf 191321265094684) (lf 191321265094684)) (node (lf 1153060609204256956) (lf 936830092259754004) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 33537051025421) (lf 13825761358) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564855) (lf 138550679928886) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 1004413779926663224) (lf 15503777959) (lf 15503777959)) (node (lf 3326229) (lf 127556503011396) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208302727) (lf 3195219) (lf 909830484996472892) (lf 11208302727)) (node (lf 58827831894059) (lf 10200924184) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410416439435) (lf 16913105020) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577880243) (lf 134155384815704) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361898505) (lf 3359103) (lf 44531361898505) (lf 44531361898505)) (node (lf 11363716799950966136882) (lf 837755296893321244) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14698569875) (lf 76972190007308) (lf 14698569875) (lf 14698569875)) (node (lf 136905775554745) (lf 103363488743436) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429659287) (lf 837769597188259894) (lf 14429659287) (lf 14429659287)) (node (lf 1531963) (lf 9150404814656219037748) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 14966997074) (lf 876647) (lf 876647)) (node (lf 2056415) (lf 103365502009386) (lf 2056415) (lf 2056415))) (node (node (lf 846764701413228684) (lf 16913031292) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 178127595151426) (lf 927843785336537146) (lf 178127595151426) (lf 178127595151426)) (node (lf 15638241481) (lf 1098981670956818492) (lf 15638241481) (lf 15638241481)) (node (lf 3195179) (lf 13959397456) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10268778631) (lf 3342685) (lf 1044943972181147718) (lf 10268778631)) (node (lf 1941645) (lf 900822190256504856) (lf 1941645) (lf 1941645)) (node (lf 130306155323533) (lf 16912449648) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905641320629) (lf 630578720528236552) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10134659219) (lf 10939269136) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675520925874) (lf 963880281889751068) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 48934106587207) (lf 882786897200971796) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599027) (lf 9002839847275296391180) (lf 16980599027) (lf 16980599027))) (node (node (lf 84628054252200188107210772) (lf 927843788759089210) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 7010609527555859234970) (lf 1135017069340753972) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990819) (lf 1004403883113906214) (lf 1990819) (lf 1990819)) (node (lf 17249042680) (lf 115460666966066) (lf 17249042680) (lf 17249042680))) (node (node (lf 1826977) (lf 1134992876326060048) (lf 1826977) (lf 1826977)) (node (lf 12027664488512300269574) (lf 1671232) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846250187) (lf 936857580520210502) (lf 16846250187) (lf 16846250187)) (node (lf 3506485) (lf 134155988795496) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 286725) (lf 3178809) (lf 7674692302657953431590) (lf 286725)) (node (lf 1237135) (lf 112162266054672) (lf 1237135) (lf 1237135)) (node (lf 127007486189767) (lf 113257214492736) (lf 127007486189767) (lf 127007486189767)) (node (lf 68727060930667) (lf 122608834773062) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13490004101) (lf 3228003) (lf 9002956978249003581520) (lf 13490004101)) (node (lf 61026049777679) (lf 109961363849240) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062963875027697804) (lf 134155384815679) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16980582645) (lf 6936642379230459625480) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161207443) (lf 1597456) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796967) (lf 927853683893977116) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 936830092729516052) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315707) (lf 936825694481678348) (lf 16846315707) (lf 16846315707))) (node (node (lf 101715631349909) (lf 102265521045562) (lf 101715631349909) (lf 101715631349909)) (node (lf 1548349) (lf 113261777895476) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 122606687322150) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 134152364916786) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3178821) (lf 9002857878166480322602) (lf 1204363)) (node (lf 319523) (lf 136352864600080) (lf 319523) (lf 319523)) (node (lf 110514274869385) (lf 981897981886939214) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584211023) (lf 1062972121162809418) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476885643) (lf 3211631) (lf 11476885643) (lf 11476885643)) (node (lf 102816619602099) (lf 1117004867975446552) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092566125297862) (lf 909801897895477256) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986896951) (lf 129751499767816) (lf 7986896951) (lf 7986896951))) (node (node (lf 99516071190675) (lf 1134996726496591896) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925158) (lf 1134992876326748188) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855819) (lf 12819185706) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672121417788) (lf 9932832788) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537361547) (lf 119860190797914) (lf 10537361547) (lf 10537361547)) (node (lf 12685058205) (lf 13423263798) (lf 12685058205) (lf 12685058205)) (node (lf 7986798663) (lf 1004410480989077554) (lf 7986798663) (lf 7986798663)) (node (lf 3326221) (lf 115461338054716) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221601413) (lf 3293515) (lf 936849883469054008) (lf 13221601413)) (node (lf 1368201) (lf 6715317487938654404632) (lf 1368201) (lf 1368201)) (node (lf 12175256455500754599946) (lf 13826097230) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7852679219) (lf 1062964968028889170) (lf 7852679219) (lf 7852679219))) (node (node (lf 918820095354028164) (lf 3424633) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 33538930286643) (lf 6862999529118679597084) (lf 33538930286643) (lf 33538930286643)) (node (lf 1728595) (lf 666609717040283660) (lf 1728595) (lf 1728595)) (node (lf 66528306077753) (lf 9002947931467330224136) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1677910035) (lf 98966985769012) (lf 1677910035) (lf 1677910035)) (node (lf 11511308769138242404376) (lf 14362001454) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1826911) (lf 13289119814) (lf 1826911) (lf 1826911)) (node (lf 1007711) (lf 107763280150566) (lf 1007711) (lf 1007711))) (node (node (lf 85835946946058649289785356) (lf 14362894422) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806492703664705568800) (lf 981886979388473402) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196226605860044900) (lf 122607895281720) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359007) (lf 13288308806) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355901063) (lf 3490135) (lf 8707800054874742849596) (lf 13355901063)) (node (lf 15771984011) (lf 98966247473176) (lf 15771984011) (lf 15771984011)) (node (lf 8634004080183119200394) (lf 119860592590926) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2007157) (lf 1062977068226936936) (lf 2007157) (lf 2007157))) (node (node (lf 10035389073414974177288) (lf 3506559) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 103916265447603) (lf 837755300114546716) (lf 103916265447603) (lf 103916265447603)) (node (lf 16443400389) (lf 1099000914021089292) (lf 16443400389) (lf 16443400389)) (node (lf 9445854497302812360888) (lf 115458116829196) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429905047) (lf 927841589735833654) (lf 14429905047) (lf 14429905047)) (node (lf 94902964506261946789871642) (lf 837768494254080052) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925349) (lf 778332) (lf 1925349) (lf 1925349)) (node (lf 1958111) (lf 11409227818) (lf 1958111) (lf 1958111))) (node (node (lf 778273) (lf 819738698689216528) (lf 778273) (lf 778273)) (node (lf 13758963909) (lf 138550948364346) (lf 13758963909) (lf 13758963909)) (node (lf 7315742795) (lf 936856481008582724) (lf 7315742795) (lf 7315742795)) (node (lf 3440943) (lf 14093615186) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 286727) (lf 3391803) (lf 891803991590617126) (lf 286727)) (node (lf 1826959) (lf 12214255632) (lf 1826959) (lf 1826959)) (node (lf 127007083520135) (lf 917568) (lf 127007083520135) (lf 127007083520135)) (node (lf 1639378441399517284) (lf 1062958370959122502) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1812045835) (lf 3178857) (lf 1098992666073038928) (lf 1812045835)) (node (lf 11142328850567594819598) (lf 83570400428056) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535523139655) (lf 666607518017028104) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712114357) (lf 93467615510536) (lf 16712114357) (lf 16712114357))) (node (node (lf 7748434236364146507923) (lf 734172511369134104) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 112160655933468) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553951382) (lf 81370236518420) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298289549712696230074) (lf 1098955282677694476) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 720660063086346376) (lf 13422321728) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 33539064504349) (lf 136351522422836) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906709733) (lf 1004400584847409194) (lf 15906709733) (lf 15906709733)) (node (lf 3326211) (lf 111063023042616) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 7748569357542543196210) (lf 7158066364012550996100)) (node (lf 1400995) (lf 1671184) (lf 1400995) (lf 1400995)) (node (lf 128107132035269) (lf 14362935382) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943823) (lf 114362027802704) (lf 16040943823) (lf 16040943823))) (node (node (lf 1155085) (lf 3441009) (lf 1155085) (lf 1155085)) (node (lf 133603213615283) (lf 119856968712216) (lf 133603213615283) (lf 133603213615283)) (node (lf 8781650092016033906830) (lf 105012487979016) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130775) (lf 7674611221371986198536) (lf 16712130775) (lf 16712130775))) (node (node (lf 12147925139) (lf 89620667170844) (lf 12147925139) (lf 12147925139)) (node (lf 1515577) (lf 109963242799150) (lf 1515577) (lf 1515577)) (node (lf 1126021967331868874) (lf 11946156082) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141304224719037) (lf 134150351650836) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698111123) (lf 136352865214584) (lf 14698111123) (lf 14698111123)) (node (lf 1135011022429913244) (lf 113261912113206) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16577798375) (lf 1004418177570586674) (lf 16577798375) (lf 16577798375)) (node (lf 3457297) (lf 129754989428796) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006706695) (lf 3490127) (lf 945857082723811384) (lf 1006706695)) (node (lf 1515657) (lf 918820096091324440) (lf 1515657) (lf 1515657)) (node (lf 120410416455883) (lf 14362968150) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255332403) (lf 6376095832) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301723147) (lf 3187075) (lf 5301723147) (lf 5301723147)) (node (lf 64325524299827) (lf 98966515908636) (lf 64325524299827) (lf 64325524299827)) (node (lf 12470404365078690807826) (lf 765688908842614796) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 113643749955258445950943320) (lf 7231790286609372577804) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3691175955) (lf 963869287243235380) (lf 3691175955) (lf 3691175955)) (node (lf 16711622839) (lf 16912449582) (lf 16711622839) (lf 16711622839)) (node (lf 1827035) (lf 13556768842) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 11140792358) (lf 2105595) (lf 2105595))) (node (node (lf 103914386186389) (lf 14631329882) (lf 103914386186389) (lf 103914386186389)) (node (lf 614467) (lf 1135009369000771642) (lf 614467) (lf 614467)) (node (lf 1621361844068098150) (lf 1062950674377728056) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3522847) (lf 13556711498) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13745036271623) (lf 3277145) (lf 1044938474623008828) (lf 13745036271623)) (node (lf 1400973) (lf 900819991233216536) (lf 1400973) (lf 1400973)) (node (lf 130306155323595) (lf 119861129461846) (lf 130306155323595) (lf 130306155323595)) (node (lf 112434676557187077582389300) (lf 5460866824533992112136) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1204243) (lf 1335363) (lf 1204243) (lf 1204243)) (node (lf 134702859460787) (lf 112160655540252) (lf 134702859460787) (lf 134702859460787)) (node (lf 16376283332) (lf 747678908379611156) (lf 16376283332) (lf 16376283332)) (node (lf 1153058410180968632) (lf 129751768203276) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 48929945346057) (lf 13087719478) (lf 48929945346057) (lf 48929945346057)) (node (lf 103916399648923) (lf 12080119860) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925351) (lf 15571083368) (lf 1925351) (lf 1925351)) (node (lf 8658067577) (lf 134151828045866) (lf 8658067577) (lf 8658067577))) (node (node (lf 778263) (lf 1116976278524854288) (lf 778263) (lf 778263)) (node (lf 13490495621) (lf 119860189937728) (lf 13490495621) (lf 13490495621)) (node (lf 7181262891) (lf 122608700555332) (lf 7181262891) (lf 7181262891)) (node (lf 3162419) (lf 15570108504) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 936839987864404006) (lf 1138821)) (node (lf 2214830097) (lf 13422297104) (lf 2214830097) (lf 2214830097)) (node (lf 127008023044231) (lf 138546787516480) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906726093) (lf 945866978798223434) (lf 15906726093) (lf 15906726093))) (node (node (lf 2885902347) (lf 3309929) (lf 9003074071839315427408) (lf 2885902347)) (node (lf 32439150206995) (lf 981894680130830360) (lf 32439150206995) (lf 32439150206995)) (node (lf 131405666967755) (lf 14966390792) (lf 131405666967755) (lf 131405666967755)) (node (lf 16443547829) (lf 107761266884616) (lf 16443547829) (lf 16443547829))) (node (node (lf 29139004465171) (lf 109961363611672) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407757334) (lf 113260167282716) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 189124053770326) (lf 1044940126843371540) (lf 189124053770326) (lf 189124053770326)) (node (lf 70926889558125) (lf 97866467393556) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 828750302635262088) (lf 117658683621440) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 68723839311925) (lf 9150422830154240180278) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906676933) (lf 936842187357421610) (lf 15906676933) (lf 15906676933)) (node (lf 3227913) (lf 12348784696) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3227975) (lf 846777891189915704) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 13825064976) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1044949476249747652) (lf 1117012567778066522) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 70926084186217) (lf 114355585384528) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1206980094170578948) (lf 3539313) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 133602945163411) (lf 138548666662936) (lf 133602945163411) (lf 133602945163411)) (node (lf 184723389923344) (lf 74773166784520) (lf 184723389923344) (lf 184723389923344)) (node (lf 16577781975) (lf 8707691939896383438856) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516071190661) (lf 89620667564060) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558553) (lf 927843783054671918) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956382669815962) (lf 14966784056) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975676) (lf 7674692292762348781588) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 8043618171440365453450) (lf 1671363) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 119858981978166) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 1099000916571226162) (lf 16040911015) (lf 16040911015)) (node (lf 3195157) (lf 115461874925636) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4765048839) (lf 3293521) (lf 9003074058645175894072) (lf 4765048839)) (node (lf 127555698213000) (lf 9150287705672744402968) (lf 127555698213000) (lf 127555698213000)) (node (lf 120410282221707) (lf 14631403610) (lf 120410282221707) (lf 120410282221707)) (node (lf 16443662547) (lf 129749620613208) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706439) (lf 3416479) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864341) (lf 918834390011133980) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 891789698409218060) (lf 16309215443) (lf 16309215443)) (node (lf 113643749955258445145505848) (lf 93467883945996) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10268893331) (lf 13087703092) (lf 10268893331) (lf 10268893331)) (node (lf 136901614280857) (lf 918834391621746740) (lf 136901614280857) (lf 136901614280857)) (node (lf 876645) (lf 14966980688) (lf 876645) (lf 876645)) (node (lf 2105535) (lf 134151559610406) (lf 2105535) (lf 2105535))) (node (node (lf 6936696433977169445004) (lf 16644333688) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1663171) (lf 112162669199418) (lf 1663171) (lf 1663171)) (node (lf 15638257865) (lf 882808887433527356) (lf 15638257865) (lf 15638257865)) (node (lf 3309863) (lf 134153975529546) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188963496369373188) (lf 3244381) (lf 9003056046445689634876) (lf 1188963496369373188)) (node (lf 15906201741) (lf 819738702581776408) (lf 15906201741) (lf 15906201741)) (node (lf 130305886871693) (lf 14630649946) (lf 130305886871693) (lf 130305886871693)) (node (lf 13724936103172250566708) (lf 7305541231908302716936) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 3422740499) (lf 98966985670672) (lf 3422740499) (lf 3422740499)) (node (lf 134702591025301) (lf 1116978477548437532) (lf 134702591025301) (lf 134702591025301)) (node (lf 134154513055892) (lf 860288693830090772) (lf 134154513055892) (lf 134154513055892)) (node (lf 8389615675) (lf 828739303156154380) (lf 8389615675) (lf 8389615675))) (node (node (lf 48932092846101) (lf 102265520652346) (lf 48932092846101) (lf 48932092846101)) (node (lf 138001260109995) (lf 112163609280564) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 16376127604) (lf 1990891) (lf 1990891)) (node (lf 8658034753) (lf 108863597101106) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319063) (lf 112160655245328) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 138551887888448) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 1062957271447494724) (lf 15906726059) (lf 15906726059)) (node (lf 3375413) (lf 15838576732) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 828755795830571050) (lf 1138823)) (node (lf 4362346513) (lf 138546787123216) (lf 4362346513) (lf 4362346513)) (node (lf 8486466154191170060422) (lf 1671368) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484301) (lf 111057050501194) (lf 16980484301) (lf 16980484301))) (node (node (lf 11476770955) (lf 3244397) (lf 11476770955) (lf 11476770955)) (node (lf 63225878437907) (lf 1135017067461705752) (lf 63225878437907) (lf 63225878437907)) (node (lf 131405666967695) (lf 882780300131205128) (lf 131405666967695) (lf 131405666967695)) (node (lf 8121147495) (lf 115457848393736) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182836929063844724740) (lf 10201096216) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 100617327796375) (lf 10469900316) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 1098983322371915796) (lf 1794139) (lf 1794139)) (node (lf 68727329235005) (lf 108861583835156) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107144219) (lf 10939662400) (lf 6107144219) (lf 6107144219)) (node (lf 103916399665309) (lf 12214337590) (lf 103916399665309) (lf 103916399665309)) (node (lf 7449944167) (lf 1062942977796333610) (lf 7449944167) (lf 7449944167)) (node (lf 3178765) (lf 107764756545596) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9463472261) (lf 3162443) (lf 7674737348549831868472) (lf 9463472261)) (node (lf 15503646887) (lf 14630469648) (lf 15503646887) (lf 15503646887)) (node (lf 1044949476249731208) (lf 138551887888496) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13577380161132323209296) (lf 122609640079442) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10537246853) (lf 3277173) (lf 10537246853) (lf 10537246853)) (node (lf 8929043885775664726162) (lf 109961632137244) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912791199944) (lf 1062954524547579912) (lf 114912791199944) (lf 114912791199944)) (node (lf 2039929) (lf 7748569334452799012872) (lf 2039929) (lf 2039929))) (node (node (lf 12147990677) (lf 548910) (lf 12147990677) (lf 12147990677)) (node (lf 66524816023605) (lf 1638446) (lf 66524816023605) (lf 66524816023605)) (node (lf 1567320846287716380) (lf 14966816828) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1056887) (lf 936830092528189460) (lf 1056887) (lf 1056887))) (node (node (lf 33537050976269) (lf 13826023502) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806208975238779568160) (lf 1116992771199991862) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9076870068535266164902) (lf 1004417078461595704) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424537) (lf 129755526299716) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355786375) (lf 3227987) (lf 7748569363040101335100) (lf 13355786375)) (node (lf 10994736874783047434250) (lf 6715425574329711493144) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 129206509461643) (lf 136353133035632) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846315731) (lf 127550328922204) (lf 16846315731) (lf 16846315731))) (node (node (lf 18143082815497) (lf 3383707) (lf 18143082815497) (lf 18143082815497)) (node (lf 93091568025198314593337364) (lf 900822190524940316) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309182611) (lf 122604942458892) (lf 16309182611) (lf 16309182611)) (node (lf 141303956283625) (lf 107761535320076) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12282159251) (lf 100066497396790) (lf 12282159251) (lf 12282159251)) (node (lf 33539064487979) (lf 837768491032854580) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 1564760) (lf 942183) (lf 942183)) (node (lf 2056383) (lf 107763548586026) (lf 2056383) (lf 2056383))) (node (node (lf 846763051944411276) (lf 136350381572208) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 178125514752004) (lf 9298086856935755857978) (lf 178125514752004) (lf 178125514752004)) (node (lf 16712016073) (lf 891820484734795844) (lf 16712016073) (lf 16712016073)) (node (lf 3244331) (lf 127557308317776) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110511187370119) (lf 3318163) (lf 936859779073704010) (lf 110511187370119)) (node (lf 15906349197) (lf 102264782405656) (lf 15906349197) (lf 15906349197)) (node (lf 130305886822541) (lf 138555109113976) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980549875) (lf 630578720796672008) (lf 16980549875) (lf 16980549875))) (node (node (lf 10403094675) (lf 113260637044752) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319124) (lf 13423050780) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 65426915254355) (lf 1004410478975811604) (lf 65426915254355) (lf 65426915254355)) (node (lf 16980599019) (lf 7674692288364302270476) (lf 16980599019) (lf 16980599019))) (node (node (lf 84628054252200188107210760) (lf 963872585778118714) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9224227824150620029098) (lf 927853685504589876) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8929278100447367282850) (lf 882796792805621798) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 11946098738) (lf 3162371) (lf 3162371))) (node (node (lf 1269911) (lf 13690585104) (lf 1269911) (lf 1269911)) (node (lf 12027736546106338197510) (lf 13691125824) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250155) (lf 945864779774967878) (lf 16846250155) (lf 16846250155)) (node (lf 3359031) (lf 134156257230956) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p39167 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x144e2a885128a231544288450f8aa2143a192c3bd06490ca61de8328858708c416142bd84620af2160c231058109ae117826a88430f54210441d87aa107220cc3d50831106e1ea841a88cf0f5c233446987ae11a2285c5510a1514362a8850c8a6f153c29b45338a9e14ca298c54f0a6114d62a78534a36b0f548da51b186a246c288ac5512229078611881e0a23f0ef488f4847808e211a8e9c5910d311efe46487bea3a313a47c951cf826a063a8e6c03d07c9472e09091c9a2da0f928e3c5710d31219e44088669007232440150efa1de0a828e2c1a903ad470e33991c187ca46fe41788c0a37b03cc1f151bb8f7623028dcc1b3220946de02e8069087546d603485bd084146ce11887030dfa0b0a8d8c3bd0d62056c19450a9836242a28d7c19d03911f1641287c49d171c0c1bf4e75877a056c19248c79192231a737ce751d16070c0e28e6e9d173a2c0df8e7e9ceb3a1c73a81c11d7546b63f78826a3571d443ac873287c70f2c01e811f22da0f8a8d4c3d907a613d28d3c1a70172075a8d2c5510d6e102c28851a3887610fc24a8420a3430f5c300857e87030eec1c0519f83ea07fc0c647e3902e1f8a8ced19b044207fc0ed45bb8b7616dc3b542a184560a828cdc221031946663818380a32f17a4114912aa32b168c02a85cd232701dc87bc8970f3721fc3cd47e5a1ee1f928c8c0cb051d16a62d4864b061e158c11d879111190e0e1dd8382a31f0eec3818382a31b1dbc3358724a317161c2e6451b89fa146a8c4c229012209828c3c43f0876126c2105185887e42c421d4b738a2a30ea5aec58707c529ae2f482290122458c1308a61a1d21e7a52fcba314be29845a9834316b9298619b833b16e5297e5d18a6b14be0ce453051838eb21d3c37651818ee21c928bfc15d0a1d45f61dd86550cb20e12868c3cf0bde43448bb43e180760f828bdc1f503fe063a8bcc3bb0caa19641bf51778452026413051758cae13c23c0c58b0bd20f2c114809100761e02417c87f105d45ce0fa81ff03291eee43f87baa2e316543988698a2df0f2c0e09119226645b641887bd902e1ef28b5c56f0ae21c3a8b4c6290772032c14648ad8c7a235446b88aca2cf1dcc1e1473d818a02e439e8061005d45961e583e18b160f828b1c091226144b62c4912ca2c31fbc3da515fa2921dec3b5515d87aa154c2a88420a2b705d408f51598132097a3f7c8cf0fdd065e7df85891f81064e0c981f7032d455e08684e4862b0edc18a51558dde20a28a9c03707c10ade01790bb056e0ca28a8c0a108c9453e40c914d91be1f928a5c63f21ee212a8a4c6ff0dfa15fa8a3c5f90c6545160508466a287067c2925141814211a289fc70509b614ca89ec3ad0e7544ee37d81a306d144e62a783bb0e1a1daa89bc04907e944d6343873683c3198c08682be83bf077c0fa81e0a257158c895860ea2670b4407981208f2b16ac02b84008ddf23443ca46eb8dde1d4437551318066038405a512f9066209a1eec3cb07b944b638e860ea257226c467888287cb0f2c1f251298bd2182a893c221032144961f0860f224720ac44fc8c3113d1f6e38e86748f131e2445f86748f0309843ed87812243209c1f2511f8d76059c194511d813a447241fc83f119e209a88ec01f002e026c045911b830a060410851198b1a00f41f251178cc21c3416051158d76059c28747b991521ee2889c83f119e1e7a888c6db0dbe1daa887c04707e944363e088811195441638085328c230f5c882460d8c22155c306510ba212061c0a15109a1fa08440c18142a20f179c30751058c0202ac233510387a611e421783f4a2031c2c1bf50ff8afe18cc32a876a8fb3001c00287d8a1fb03fc07e82109563148455850ef8fde233c45c509f8b9a1f4687787d08e7b07340e880b9042203f484f473b8e761d3c39e509f845a031c01781cd213d435e85c8194a13f074484f50af84620bc485740098012000c86b47d98c8e0a82255c55309551e463c887d8a1f71f5c41dc87f107543e63a6863f11ba43de46f88aaa1eb233c41f48338f0220ca879c0070002169411c50f1906643be467888ea1db09f47ea50eb8bd2179c7b150e9919e1f6a873c71b0c1d4396390860ea1c720d442050d38bd2434a405c791101543864038344a1bf223c45c90d890c31e2443050dd8012000486dc5a307fd22462e687858f0a224286cc5cd0abe19b2423c593108d20d63c28834a1af179c22450d59086230c42f50d39136183a868c449219f1e343f050cd8c1e432e41f88cf113543263b8863ea18f13b47f1484787a610bc23d83f48f1b1e3442347d38fa623443ee50c59dbe164c77650c3919e1f423f8c7f10fbf230c3ef50c18b4a173285fc009000a13423d7c8b30f5d42f60b08165005d42ee0b1815f005d42e60ac8157005d42de38081ab0a6542d606580ea878b0ecc1e250b385d2040415f4ba3a1662e8c1a0833514d92e8e8598ba306662a42859c33f06620cf453c50b1883e12f421050af8202196415f50a783ee07fc0ee50a583f208040ee50a3a146429c85250ad9f223e941638f7aa14f429c7d850ab8d9a05e455350a98eae1d3c1318382a147428c16a82c71f0d429e1658f72a14b3e24851cf9d059e3dc2850c061213f0194108509d869a056c0c943df87960f7a84dd09b213a00cc765509d9d0a426e01a80391ce1) (q (ReplayFast.packedGroup 6 0x1442402c315100a2372952d2a5255f1354956c7590a654aae1ec83d70a614aa60d481daa26707fc0ac8157240248fc89952a78d520c52952c4d50a62143c22b90bca2df45bc0ca8193027242e28b7c07d010642e48b752a38042050a94ec44f25394a860aa86a922a54a7e03680eaa53b1d3c3a9929b8a6a4a6610084aaa52f1f0c40a47c78f7e1f1a94ac0530b4a4562949c15d22494a461488328a51f080429a48858f0a2212946c4d522294a2e0d08368a51302d4943c7a710614a161308053245f1e2c3f04117822e48ba3c3c8430f0d4a0e2e692818f0a20a2785c0e11e1549fe3af873882ff05fc1e3527d8e1609941c152578776495a93dc04122b600ba93cc7bf103a0f1a901c701240549de0ad8190a4eb13b439d527184c649c20e5c3c5039649ce3e18820a4e30acc0175249833a4922937c1a5034e00ba924c393249149b63d787ca909b21c4426526b8352463a934c221026a0642933c1a5025a076a932c4ed0911498e12c8280a4c31d443ac8738a4bf1e9c452525d84d60a0292dc6b30ed549663158490a4af1c1c1c0865d8cba1daa92ac62b0519494e8ea8488a4a300ec05b524f8e160e0a926c4d50a661d64287520d87324832925c0cb01d1492637b836aa48f0f14393c727117e206a092c131024a00ba922c3e7087d490e09a8192a48313548bf523f818204f40ec523d8f0a227290fc779243d48ee8a687a8a473081c0c65237878605fe8ef817ea46b42ec195523381a6124a3d9c7b301d148c63868536a45f066c0e4522d8d520554281522b82b60ca28f4c62723d148a60659224a44f01140635225878a47b407452238e0e06b415c8384a44318a490fd1f5243b478431e47c58f8a236a90dc3e709dd48661f38484a42f07e4103818ea42b056c1955213880e15fa908c44f0a61483e8f683c4a41b1dcc1e2520b8b62129a904c6270921481e2de841ea40b0f9c8f34525833e14e437a8524a407113c29a5201844204d40ec51ff88a602b28fec44f23f706d43868534a3f3101425691f78ec214428fac21923e71de41e251f187ce122a8f7c0eb23db1ec441051eb8c321a4439951e9819a12428f3c27b04f2122a8f2c8b10c7d478e8df83dca3c3208c45b51df8f8220828eec8611059476e37a8522a3b3004405b51d7840e06528d1c82f0f9946463f187cea2df00bc8b3c1290321456e02c805b042145663c587cca2a707cc44647b38f6622da8a1c58d238544d611091cea26702ec0175125880a1442890c0cd01d5439e0b386bb222a135c196810d0581437e08686630581436e39285890e4d1cf6022873ca1b3163489050d187ae468a15bc3bd056d42c61e5912496bb161486c45a9844e16a2474c58521bd239e01a915a91cb162487348e3806e2d72470c09921a1237e1dc919091af0ecc8b348d58796454a468c03d22dd233e2f79158919315248a148c3879a436a459c03d226522063bd9134878f0ecc1e3428d87720a32130c22904c1097e114825e889b0f3c226487f843e42d21fdc3cd07f510061e68400862f0edc18b423b844e08ea11cc227047108de1138236851f0ee4147428987720a22224c3cf08910a2e1dc828a854b08ac15242a384560a8a1e1c3b307850f061d983c0877f0ecc1df487387aa42c2412c03d07bd13461e884d087fb0f341fe43ff879a0ffa201c3cd080513361e884cc899f0f4426745258a921492248c54d09211f2641287c8904720944114805904a20123f6c8250fd91ece41287b283e722040f947c391021f0a427c881109d205e44088728f6322043d847c191021f02009c81700251e9e40b87a68f3b205c3ce47f5902e1fd23c5c87f0f1521ee43f887a90af21fc42b47a590fe1e92431c87f10c522c645988b08fd322cc3f447fb91921fea432c8c910c922fe46b88d490e3235c438480f91ae203a3fcc8d70ff1222646f88888f1f237c3c7484b91be212a406c8df10191ffe46f87fe915322a445f4879915221e2437c8a910dd21de461887690a7230c42948439186210a3d1c8c30f4518b6468862c90d72344435485191a22142441c8cf11051dfe467877e90b7233c42d474d91ca1d3246ec8e90e99229e470874c911b239c3a6488b91c61d32444c8dd0e9918b6453862c8ac722242b14887910e158a442c8850ac5220e44185628f9f22342b147cd9116158a0f9c7cd03e51f2e3e581f28f931f3c0f947c78f9207ca3c7c7c703e5004e3c780128f171e2c00947878f0e004a3c1c78300251dfe3bf8012a3ab11ac234849509150d9e1da836686d30ed41b4436b876a0daa291c5490a4514062a585008a07152c28144938a9a124a223c3cf088d112e1e7844a888b0f3c22244d387a2134a8dcc54f23713a2e1dd8e8aa20b153c882517f8aa245fa8d0c22f234146661dd9198a2ef17bc8bb515187ae45428abc66322ad45061eb9140a2330f2c88c51178462445a89dc3b5227545161eb91448f2b0f343ca513787a644da887c3d3221d44fe2a7913ea207164c881510187764402257c553095d0fd61e983f48a5f153c297446b87ae11aa232c3d708c9118e1eb8462a16708c485944a98aa612a2253c553094d12b62a984ac864f0ef4193432b877a0caa196c3bd06590e161dd838486ff0eec1bf437d87760df2121c22d04850aee11882ba857f08c415f44e587b2139220fc3d5083d) (ReplayFast.packedGroup 6 0xdc02a936d1aee191c16882cf19d234ec327871107ca20c4416879d115201dc336932b82d64caa327c3bb075e06e40ea82751992193c693536d858a4dac6968c891a6632bc67482cd04f634ea8d1c4eb1ab132be6af8e531a8e092c6498055006e35ac2d183e5104e13ac4198d5909fa1002644c2c507760b2c16482c71aee33a469d8731075e06e40ea82751992349c01d864f87ca4a1c99645019a8214047298c891a8e35c46b58647048e324c64185a304560f2c1d8864f1a9a328469385e9195e1f32644c5011ad6394c6a38d2d1ae24d0c2d183cb07760ef46ac86451912090c2b785710586009c080826b19d2349c01e82290bd2468c1f24c8987960eec1de804d003e008402e82c3192615dc471826b104e349c1148c888a030eec1de85011a5a4db401082c30cb235da9b6d36d1a5a35041dd83bd048615c4161810101de0b146bb8ce905d60f8c699817319194db6696936b87760ef49b4c2bd057615c401082428a0314046b54e23813e09aa65ac091016914062808c8d848e324a280ce531a8e0ec46a08c831ae2193c2808d4c8c9f00dc2d18055079a08ac2f383e5104e20c4414883311061e746464501806e320c2d18055079a08ac1d88ca11a4e17a465788970f9a172c2e686510c9e192c3ba8635111a219c1f28827106220cc3ce84010a0201da657c82f11a932861dd8c9b8c0202ac1354c8d8f0a230c20086510c9e192c03b85cb0b9a189c280877510ce2232528ca5107da307a644c5a3079a20cc44188c30bde17a424684671c452ed63238885910a1732528cd231ca608243b28cb5195e14449af8bb5226e443c1fa8043194232345288c88976b4d7c6918c9b01122ed264dcd2326be1d947298209195e144465a8c9b26cf1afc9b0d367189d326e3b287571936092c3768c5a9937091465d8757077a1d943768c9b0d9a380a9afc2491a4532be65a8caf1a454d763dd81209c5f17bc2244caf848e32ba65acd2326ba32d46af4e03954e33de9b08bac996b01b467b8c1f085e2ed43ab8765196a13b43729366996b32d468bc03519d132d67298cf7183e10bc6a384fd1c0632d468b4e0382ea35ac6558d7709ce356267bc06d1ca608243b4820d0eae07ec1de8765095a33dc89b910f07ea063c00a8017048615bc2d984671992353412286ed26ce380c9af8e2e99ef01b467b536798b6145455153658ade119a9b1c52116154d8619b833b18014d7e070848f14554d763b28d231ca608242888c4ea37703cc1688e5b2376239a72dc58505a2396a735c4010abe134268fc4011a1313445f1c86110712ed63b28e53041214441dd81fb077a063c27684e902764ad46a387570eca1b946af83bb077a35ac6bb8d591a5a1b1427e8b8f17c60a4c5da4cf79ca6092421e4cc38a2a28ea65accb502f2091467b4cb580aa168c03b87931066100427e8d0909ce347c655c5850d8a4652528ca5102ee091464d4a51815e32d465d8caf03f608240c7875704061d945288cab09ce076466186e51cd529460fd820309fa0764528535b8a9a034c0f95345906a1e0a735c6c514ad279e4f3833913d132d60e08cb49cb7191c9a24e53877a374e2de8069048537266e48dd31cb61b1c7294dd38d9a1b247354dc99b8637243628dd2a6b317d48a052df81264b7c05b53578b2610bc89b535581164d4e00f80c6a6a349cc0e4534f82f201da9a6c5a307f54d2e02f841ea69302642f7844aa68f024c05b53458d8a19ca337c8a90cdd4d0e1dd83bd2683043433182c2a67f17d4310533d88664cee02183f4a67309e4181533788fe0fd299ac7110c414cce60a833b17414cc632c82bca65f0e2c5b4532d812202da569c5e923112b1e5648ac7071a2b4a995c6bf06b54ca62d1932780aa1002992c4ed0dd14c8e2d1918aa64316c420f531f8ca203ec268531d8eae1d94376531b96aa298c19b8b6aa6331d5c3b286e8a62f0d5c09d8190a62b18a431e45018a2a1402989c39711ad4c461da86f711114ae60fc820125714c3e9878b6b071a2d82987c391072e2f02986c38d02aa1aa41498331062a235c3ff8818a44b1de410f9224a61730e461484b314491976330865ca613166488753078b824a7c21d530583fe14da92cc0d324b14c0e4308562a603014c01b807722aa0f7a97fc1b50e1a14ca97ec77b0d0e1ba297dd1ed078d4be60ce86f706d14bde1d1918e8a0305343508500a5eb200c40852f38522199c18052f1a17600bc1548328a5df1a8c19d86d0a5db0cec975c14b0d460c5a974ca9925cf2dcc6174ed38386071476952e582ce144a971c6a10da5041e085810704214b8626a850aa5bf14e422552dd843a0e5c3b9833d07854b6e1dd81a904214b660d48382a57706ac22a8534a39f088489991ce9e1748fc95d802e9d933c2c76452d798f6290c2598c6aa5ab069c8ffc0d523fd4a9e0aa92a6a5a7074c87e52d1858a4ad485152cf901e206a941d28307c949ae1d2926aa42706a48cc5203843e45a43bc914d10320f1a8f5c3e70e02113c90191eb0a5e120410084db0c26484c25452cd825204e4017526da4da03a2965c4d50a1d4b262ca8698a58f014c11d52c589ba13c2961c119042a072294bd29703914b06020808aa57f057c19252bd864a1ad416052bb834a04b40ec52b9818a075a95bc29322754ad608082baa567059c28852b182ba))) (q (ReplayFast.packedGroup 6 0xa4c1c48d27174a17dc39c451f9a760b3c6bb875f07761d5c10184eb1ab214cc3f981350fea2f9c39c851f178e0e5457147f587760e5c1cd8adc8fe7350413983bd06b61afc37193791ad616943e7d36f231503e62ad8d2d01f2191c32891a31aed03e61dd8b691a76156c6968d411992218c69985e304de349c1af8251049e2d849bc83cb087e09cc1dd8b2d077a2d44186823505062d7c6648c83044e0ec4258827d1ae2280c2f4821f24da03e43e745e39a7634cc69682c50fe633a417b8d770b1a191c3fa8d270bee388c6b885e3117946b645488a08feb34cc17b8d770c8e16341628d3b235a00143fa91c10ce946b61af864705461fbc45c86750feb1c7c6b247f38fe634b23e7c2a30fea1f3a8b0c777225b1b4c4668823078d392e3bb83c68fe703cc16287f30ab24daa3f9cd3b058a03cc5cb8d2706be00f415187f30f764e625cbc5f71ae2162c896451f8a3e348c6b285211a992da613c8cc890c734b4139830719921d7c1018b690ab2162c2c68d711aee17dc69391ad172e392c8b08ce909d6356407d93a11aca14cc15093590fe6353443193978a42134a8b0c0f3007a047c8b082a09c9717dc6938273060e0eec1de83431c962e4a5cbc5f71a4e2e5c725c35f04fe34ea5cbc3bb077a2d443478b9696d334b45b48cc919d246b41398307065e1d5c1de87651c9635dc6af86e90d922eea725c273060e13ac6ac80fb1c9546b6163939e9c9713ac6ac8651054246b41ee4b699a5a03cc01e82c916d2472408f4b6982ee357a3edc55f0541156e2ad8d4119922da416287db1aee0bc41778ce91c9633a49b5cd3b225b00f41f288310f7a4e623edccc927364d0c6ac855b19922da41628d41225a4dac67493970fb64e7a9cbd39711814e8623b8d651a9a02642f7852109a64354225512da73615dc7118d270bd24d0c6ac8645058a4e8467482ed1a7622f638e8675117a227c89653a1a686356432282c5272e230433a871d273f09e469d4b69a68635041dd83bd05764ad415e80ef004e33a42bb865904d635dc6938b6904fe4e7c6b2871b1ae14e7e13f8d710bd24e769cb88a30c1d4d7621485e096d335dc6ac8d4119d234ec9ae8b69273709f46b8535d8ebe1d5c13e873496d300f41dd82d90e3a1f6c5b48b7511820e2c9ae455b8ab616346a0455ba6860eec1de8d411aee196416182bd05e203bc6ac8ce9007a161c2c585590ab609cc11383bb077a196416182bd00420b141778d3b1ad633246b885f71a4e4e643da885b09a2134c27d851f1a46353404c877f00a6015c6498d470b6210b420f53998242070c6b25397905e44629cac3a706054e4e2b885690bc14d5601f9354a7230f94891860aa71f47742684e4b81de392a9b9c54b09a14dc62c785e08fb719143ed4e238776388a9afc6c70ce54b7e00c80210115394e00c8027018d348e23b93588bef0eec2fb8e22973b227c5ce4c8d8bd22392603c0930a42112a5eec6390b952e7622580b70a72441a58cd1070bce4b7a280c07521ee172a265c6cd0b9909ce691824704e6132c6498033199109ce9b98b9d099600049af85011a46394c1dd8769041a35ac6a393891a824e3c23d84751a4e12b46a98d4d04e618e424780c51a762f74603838b16312e7626585011a462e749c8824727112e762658d23199200cc64644cb8a024dc42658b9d2723350423f8d70973b132c9b8935f0a02348c7298d6b1a8e350423d84751aa635342f393909187168c2e544cb918633246b8850126e235049af8d6b1a46394c6a393931a4e17a49c88d5308da3534101875f0a6a359404882290b06168c1de8247048a324c699805509961e4c3cf888f11364db499685cd220e0d0c19d85391739132e1e6883311061dfc2008641099603bc27d84e51ab14e4e9af8d6b0b0632846a680931aca09b469d81c50e4202dc92f9106a723160c2d186390b9648f430548c3918609c469348c3a6e24d7c2808d231ca635ac6a38d41199211e423980911aa6353424785ef0892210441a88c300aa32329c7c47b08ea11fc6a98d4d1ae2179c247809911864e368718448a7171f843d2932ca6e34d7c6b585871a46394c1f288290f0a09146a38d3326e24c8a280cd23049214029c4c03719254e1e5cc833b17e94e162bb826a9c9703d41dd83bd26860b0c32c8e4aa70703cc07a93819a5a4d0c6ac537f806e0f948aa8074a6fb20cc41383e4a32317bc8c89176a6f700dc41888290f3a1e1403b8a518676462a280ca510a024de66b585871a81140652885011a454dde2b78620a6eb0c0c9b582fca6e7091c691536b87760ef4886c101058532be0a692e30fcb44340be464fa62a1f9446f45018c9e14046a08d6b1ca6351c1de8caf1926017412582431a6615942b7936b26df225c41783dca6d74c8c3638d770d2a1882657c5a300aa0f2c471882710661004414878510621e7401b932300ee14546af464f8a02193c3ab876526de4dac9b986ed1a8208240fd824b195e063a9b9c5010c9e35049b78e5326e6092c6578c9319d2357c21d817514c54dce280864f26de4c749b5c3bd26d6297c1ad8d32a6d7193c5c78d411ad64dac696816b237a33a46578d3326e31b346af536f9ad635dc9b78b8f0d8a357a9b7c7570eca0914373536d80aa01da644c5770d31193e6a082c526d6394c1de8d471a5a3224699824b1926) (q (ReplayFast.packedGroup 6 0x1b9436285ec8837153c2a9848f184d08e658c823908361d543b186e50bd9106e20d8b1904721b2c2748d6f11ba1b1471f85210a9e4fc246ec54f1c9a14849f847ed8fda1b1c3628dc48fdb39743668dd48d9735bc71486cb0bda1b1470e46cb8eaa1d8c37245ed987617ae1f38c5a899313241fc877e8887123c6224275912222ea11cc41b163235bc3aa87630dca08e46f28dfb1bde1b142218d8104ea169411386c50b0a0f3c2908deb19ea33ec3208884888737ec6f786c50b0a0f3c2a8854f0aa646d46f085a304ea14846f583d922ae33d46d38cfb0c8208ac44242758a9e31e211ccb19083635bc11c82750d8a358a13acd0d04e908e66b782390b4a168c67f42399ade397401d858707ca209c87a8e29197220a43c288310f3a20cc1e585510a9e09d436586c10d9a37542778cf50ae208e41ec915707ee36dc1158883088636342f592e704964db466245eb849610ea221c3f70a9e1e549fe851508862abc61a8189087508e664390c31ade15442a3855319fe384411388830bde17ac2f688dd0fda280c20c915d0856013466285cb00ea45a411c4d0d8b4a168c682c5510aa634948da8d4a99ff15442a98d8d236a384213ac03b0b0e0f2c2a8854f04ea38a41f2882721ea32e427783d922ae36dc11588830bce17bc73682711b4533ee2a9844318d533d62a8854f278132e62a8854f0ac2190460393c11c9909d601d858707ca209c41688a904ea13ba5cec101058109d62c385510a9e0f648ab810309ca1904336871b0e3e161c1e58d511aea34c469f822b110617bc13a8d2a88372c646b78e211cca024c2c28b9d19ea106c6f983e510521e1472886c52315106e6b78e650b0a1d543b184e91c861b9472886c5173a0f3c2a8854f0aa633ec27e8e0b236a106c6c38cb9044e014c2e6888f0efe132463c4cfb8aa230cc1f38c5299eb2e740008005007600cc6f98cb909d2106c7218e511c16191427e8d1e973b15442a985a50b46361c8da8e0a963302bc6b781fd040a2c6468a8d0503b2024c5ce8d1d19ea139c67f858700760f9441887a7016e071413d8cfa99eb345405781fd040a07642a78d0d0a4209ec67d81c5163933c629085f6973b024c6b785830bce33c468684e719fe00ec1f28827106220ac87a87a7173933c62f38d6f0a42301c424884521ea1f8c430889b0bee33d46c78cf10b06441c390826d19f5363e6b7858315a6441c1ae87110e4233ec17783ae963335bc27684eb1c4e2c6404882291b3a39447218e211be60f442f7858700760f94413883121d2216c6c78d951b6603ec32884d10026220c27e804d0b3a45747054d9d9ade13b42758e27163235442f78d9d1bd614846038849108a1f8c43085f71b4e363c6ca4d9d8bde161c01d83e5104e43d46038d5c9b330d7c8bb4d958cb2040417882c09b1f0d748c44b198eba08146c98d951b3236742c3803b0a420f944138831105220ac87a885b0f4e1e1444f8c070bee2c642ae8d8f1b42196408082f105820e0c8b886bf2315389e27584ed015e153c13884891c4e398c6f58de5281637ca731cd6907960f84415889f10621e9c41390f5007635bc2c18b191aa1389e05784890a9e389c7318e492817148462b5409838a02daa03c8310f4e02daa02d32d250e4592a01c03f011550062a7855308e245429ffc551185d4ff602b85ab07fd4fee2f3885f10c2210c416844b000645929fcc5e70a42111220dc5510aa6106a9fbc2c5023d1e263c4882ca7eb123c623441b80be109c20d53f388624cea9f8cc5707ce30d29f7c57709c92d865b08830a7db153c2a993eb8156180423553e98cb20b02068c7b9105a0f7a067c0cf01a21dfa9f3c27903b14f962a8854f27754f8e34a8736a7c30ca419582ab27bf08fc2bf53dd94a62abc29c8ab6a7b704fc0ed53d98aa6130292ac0d324a94f5e19582bca7ab091c19553d3a2da046a9e8c519279f21ac41453cd841607f40c753cb8aa2313a9e4c7a30f2d4f1e3bc8627043e12cc9e2d1e5078d4f0e3bc83c0a3cb479440f52e78d7e154497353c1820613929dfc8a911294ef628a8b888feb191c07983e5104e20c441687ef0f7a1fd29ddc3d922ad4ee62a78553276f17d423153b580be106a9d9c70d036a0e0a9d8c399072629ea923c7730dea491a9c8c58b2721481e0349206a75f0d3419553ada502172a9d5c5870995330e6618a42a75309ec74a53a780ae08e29d2c2a30fe22b4a9d1ce9105a23a129d0c35d15a54e7e2b084d2a73716c420e539997c613329b7c6c50a2d1c06380852ea6d717d423353598c0211a2972c711117947062f386390c15468e38d853aa19b024c5e34e238b4601541ff4bc78bce11225d2c5a5258d2e5e2d185cc96d30c6415f4b618f7a047a5a8c7590ea21a4c39a4b2d8d764b92571c5670aca125420e801f08cd280e20c842100be10fa45ec0930bce4334224486384c606c41be47f591520a8c45983930ce91fce906878f1031072e10c81ca8bef03ec32884d28bc705d403b455b80220a8a28fc823119903e62ad8d2d1a8233244318d3316d2178c07c8ce91a760b340798d41079609cc1dd83bd0a3e349c1af8b2d16a208d4128824f26f235ac64988e307c620a40b5878506b61afc2e6451f9a760b340798b9681f3156c6a08cc910c62da42f18d3b1a6634b43af8757077a03e428f839106be) (ReplayFast.packedGroup 6 0x8406c5459854e447aa2bc167065951563a987610dc9512e795944b1ff9514e7f18f2305a23deaa28cdd500e9513e39187450da5513602f84a8a8970b447c14bbf86860cdc5df544983fe0cb2a23c14b06291e0e37787828a071a842815445a1fa05a236bc6a306761b5aa21c3ed0d2e166aa20c4050c651f1e3e3817ca87f1a5ca1ec3f10b354156390871d20a950ee3898888a87316ac201543782ce0caaa1ac3a50e714e9e2d593a6984708641cc88d690e321c440d4a95952a2fb41a18c22982b2a3c1a08c14a46f087491b543385a23c527bbcfcb1e3e0b447bb54318086022aa17c05b0a2550b60da8384a857455403d47d18fa2172a9d1d3a31d5150a626a84eea84f1efc40188c7062a05f416886d2a84b1dbc33586d2a8471a8c0a59152a8433f8c1658f7aa83f448c8b2541d8fae20ec3ca5407802e501aa0dc7530ec21a342ed86e6a83300d474b541782020afaa0ad0fd0285504e029937ea823041c272540f82760c0a9cdc42d00be4e6aa06d15511a9502e46388aea80f007c045540180be10729ffc64701e60a8a9fad3ad07c9132607984c8a7e32314369473d845a1cf286cc3cb21b14a0e2c39282a3230f3c8c84caf8a2a32ba15bc57b056d42c62c590b0a71f1acc9c7535f8b0a4d7a6e8c21f1ba14f6604894089a3f162468f4bdd8b062f72327c6290c9d44ce0fb9132a4431de49105229843e48a2719c5ad1c654f2e2c391cc9b770b446dd53ab8b4a4eaa9e0c03b07c94ef62c59106a383160c8e0535b87724d6a925c21f249537ce0b18df2a75f056c9d752f987264be2906c21924190f861e583e0919f08a446750b78a9e42da9dcd3b9277a262c1c58938a77b0e341cc892ca77325dc4d18393125d4ed62c388d4a73f02442f4825ea72f16341f2538f8afa15ec85e802f081a144299ec45301aa12a2959c6bb25654cde2d685af0ed54c0e2c9933ca5db164c88743158d460c52940c4d523bf06ac2994e5185ae3aa2726c1ff03ee076271fc5f908d538ce2f8858f0afd38762da841c9c33018c1084df3847a0caa6f5cf27059a3dfa6e8c3bf229e237a6e3c65d0581370610e817c93cb086410f821d13c936f643b885e9b672d340658a429b1f0e241c58ace85bf0a4c16f4cd38c5e15fa638c75b095530ae06684b30c4e124a585c7530eb61cca584c77b0dc92c1e34786ea91c70ce419b8ab48993191c150441b9a0a0f340fe82050a9e154c2e088e309ce106c6158cdf1c7e08e401c811103b239440e08c7116124d8c70e93ed08ca366c0468229016e2c2c58384c90f3d31c62e082391ca207047054c2b9a0a238c2a88c2b09fa31c46274b098aa22c22638c4fd0aa20f9c6174c2b91c6139c6ae441b91c6139c2cc8d050aa6363c20d8c2b18e2386466993f327ea38b2669c5c111c63414273841b18560fdc98493d9087931c627e93ca9857363c23f847b07ce0fdc615844389fa4ffa20dc8e31a0a0fdc7288d8f1c3a139c71f85210836110c9ec8e328837363c70e83e708f6106a221c54f0aa6110a618c0f5272d238e6b185c11c9a08e46668c710b82393467684eb1a0a36cc6a2858707ee34344718deb079a34c46ae8d751aa208ac27e865101f6179c6f948e38b8208e46828d25079a30c41258d311aba238c27e865101f64e3a471c8e3192d31c62e08e4d047233347268ced1a4a42bc18c8d371a0a0fdc2e08e4d047233b46d984eb1a4a42bc18c8c311bd6358c3b187550dda35746a88c710a4235a2618c7630b821d543768d630aa2153c6188c3b0d9a370466984fd280230b46de85211b8d30c66188dbf8d9a30ea618c5511b8237446df84fd0c7230c28aec2eb057d455e2a8854f21df195c2724e65848e3492731cdd904f63962726cd25048e39346b18175192d393608881fd0416063c68283f70b8210ec54c4e498cb21a62721cccd038235a2714c5210a85389e6b481c31a7d388617786989c2314849cf8c069c170f9c57f4afb960e0f9c57d4e0780020f92700c11109e137ce98184d09bd7363ca0084369b7703cc32390ef1cb50f8e01e83e5104e1fbc07982a125da0f8a3dbc6ef0f6d35f62a885531b7646d46be4de5a1861e4a20dce330836381a6f0c5510aa64ed26eac79d107936de9de8a6698e315442a786cd09fa31c26d9c23904fa33326d1c597008e4cda6d0c54f0aa63676050846a9b1f153c2a9847522a1171e44785c69857154c7248e2d1c32380431c848f1855294619e86cb82fa477c1e1423984724fb46c793b908e633b43658d2b277211bc6ab8d9d277211cc6b78d4511ba20c441688290f4e21bc3c28cb50b0e082c3b18553192e368c123824f1b4234941958d37096616945d78a511551368e0b58d63031214743668d369b43091c2e585a51a4936769dc84731ade36743d3883111ba35126ced3b908de32d40708d569b1f33b46ba823927da35bc6958d691b1e35142748d5d1ac636742768d7a9b3b160c3628645191a46b468f4d8f9a3a35ec01d85e90122160c85883e50f02209c418835d10b61e9c6ca80b71a6214e42fb8d8d89d635726c3c17926013486940918a9a3f1c6c3364d1d8796323489183e09a2b00cc8ca4cfb804e050a65cc8310f4e32d2643c101028530ce94083e49633501c1f24aaf89fa30ca46ec58707c91b2e01d8d4484732c6411c84f91a4235bc3aa87631a22)))) (q (q (ReplayFast.packedGroup 6 0x48741e0411d8246001408e55298b2e11e43104c0987aa558a5e2caf1178a0e4c6044b27871a2c9aa78d52929e155b65798c130a72303263bcc7718fa14e458f556b987a2fc41cc8afeaad300d41f2555b84c6556aa9ec6052a79541e10d9506a92f1acca4b54e18eea5382a23c33b288d51863599460a46718ac919547d806e4e5aa34c6b528d150de382947c8db31acc36c52bb8d7650da909c70925750e961d29212a60f18e498352a5a5564a928f5c4bd23d54616a969184a30f54b48c3542f80be50baab3c6950605559609d84f89c3b126c70e55638b6a15fa891d12307b932e665c83e4923b275c48e851513895296a529114aac3029c1ba8109036d557e20292b2aabb02a429481b6aab706c450e555987162f5231dc63b2a75555e0a5814d176154e6a9c8c10a6d74daca9d55558282012aaa9c13b032547862da849b0c6518ee8f0863aaaa347cc9b5d1e12a6538be04c8e2ea37346e49b5554f8b1a3ff2aa6c05300aa3d22aa5c409087155262c585871ff5551e01b9142aa8b191433a55438b063fbaaa0cf2702e63e528a3c4a1228d50ae46a80372855404602a8053202154fe01e9142aa7b162c0cb46938d26166aa61c9e5298547961a18aa295b71de48f291f48fcb0cec3f24a47948e2b6aa67c21d068654ea896d12d15b1291e1a18a4696531d842da9475299d238e4718b29068629d2a9dc779078d54e66058515151954de28892e8aa6b0ce41a18a70aa671de431e463b8ef218eaa98c1751e6154be3bc863b28d747848f9512d8eee1afc35188e322594f861a4948b27c14f7e1a4948b02ce50dca3593deaa5b0f541e9843aaa570f541e98438aa5354a41c6839915c954a65f3838b1645549e08684f497d71bd40cf85390a452b6e56d833714ad2ca64718bba95d32ca41c6839915d12ca6594838b17d554962ca8e48a88316d4a20547f8db251fa50fc9f1143d548e0ff8207015a42e2a6cc5f9092e118a3b3c7690ece17ec13594d901460842a90c31503d20da2a8fc39117851b5633592dd0a3e1b52a8ec51f2849546e14988a7101e4be2509c057047527ce09f81de8d97145436549f193e227cc1c98a1295f30e3c1c88af8aa0b1ddca825519819a032c5a247c587361f125fdcbfb180527c61c6839913e1545e335876f043e0cfc98995158a3e4b8aa83c21d042a27ca825d04b0d8a4132845d047211e1b1c84554398be2188250ec39d0705284630d857e93df541c54349e993de28741a089e893df0cf419f89ee9417015ca1c49e79422279c1a1833b1415284650e89ef066e2842a89c41300d554462f3912aa90b1d84a428cd2aa1f14545a3550d820613baa85d0df1b2a13c2a84c40900d54d4e00a9352aa0f0d045b554d78bd242c2760cec129ae411a523ca4b0672291aa82c76f1825540e1c78bc0aa030e741538862a9ff1a0415582fca9fb098c05654fb8ef20f0aa7cd3e921be13d2a7bc32904960cb2a6cc0a729b153d61498baaa9e71ddc1e154f195e62f241c98c12a9df2c4c1c68ae097bf0e2c5ef54ed871a2b7aa75cc7b156653a628a8c72a9cf16d421054e5a1862e92a71cf2d05a23e125e5c659057d2b465688b7117960e3c57a54e18eee303a999ca7706722a3a5dfcbbf2665537e26c850e97671a843518bb2a9bb37cc97854958a965252a6dc39b183153662fd826aa9af05cc79e54d5a5664ba2a69c591290d53462c99486982b30545b854cf8b6a1062a5fc565297d5336011801f002a08f485d806a982f305c57a83931795532e3bb821d195d5326525839b1525531e3ad87530cfe1cd2a62ca99068630ea15bcdf3056d1cfea39873e95d70e241ca839715d5403e2d2900ea9872a3410a8af28d9705343654a6386860cfc53154a78cb2529aa60c33f1751461e8c385b5087552fe2b38632a97b14e462b549d8b164dfa939c219072a527493981c696cf0e541cb8b2895a352f4568838b16cd52f61ca838915cd52ce3b4875b0ece1d4ca5954bb8bf2119aa5cc09d01360842a5bc015002e0362a5ac293254d52ce2dd8242a9630224a4f54af844204cc1a9919d03b6020c03e81a5034e00bc11882faa95b13c427c86570d3152ae1ec83d309dd52a6a3884eea94f51c427a54a582ce51c4196517da2fa1a62a51c19f03e51f1637a8539033e1f12433c86710412fee29c8bfaa84f052c35194269407280c21b54a1909e2082a4fc13b06a6064aa4ec219072a0f0aa34c34b28d146362b885770c651f160e487c523191f960a586a30fc9526e19e8b8ea9331a64851549789ae143aa4ac6a12621524e0ff9104a9230f9c27c548f89b6113c297548d808a050aa45c22d04620c9aa44d3110dee0e4c4698724a52f4be41c9819d252d521e2d685e0a90b1014a304cd38c62334aa41c7530ec2177c3725481855e0e02a3fd4730afd51f626d91de8d970874365547b8eb61d8426b86830cc91b2e08c83950d9551e63a9876106aa19f4373547789ae51d6287850b02ca1072a39c3d907aa142aa38c23107b2198c2bf546f8ea61d842ef86eca8db013c03a546b85560ca2a34c2ab2455519e16c8ff2a8cb0b447bf54638842019c196473fa17a144236cc4d722fd1b5636c873f0da9518626b850aa8bf135c88a545d8dea067c39287c50391513e46388bf0cd6513aa0dc355283551661a494588fcb1f94369545b804e) (q (ReplayFast.packedGroup 6 0x4492250d12509621c9c9e787610eb61284982850ea79f12c49e79125040e12ac2278c1ea79f12c4393841107aa449425a850f0eb21acc9e784ab08b626a42bf53cf8402128c29b51258a9a15242a584b1224a31bc63387272bda30d2393c50d0a16081c3b084ac87871c9c1e15335ab2615fa947c4070c6212b2892c549186a15244e6854d18ce152c63783d9096a12c4af69485095a081c62b95ad224a1d8435984a708a215fa918c4a709521d841038512a3bb129c254875b251d396e29785310eb64a6270dc1b5246137c638287090afd375e2c693c09b532f8c1fe4d9f8b1a477266ad4870bc216c42564ccf8ec2128428948538b5e1acc2bf4851a1ea226c8e0453d8a7a18e46b08d790d8a16146c8886f112a174229ecd790a7a214c4288df6917715342a495ee90a709f46b0853d1af216149e78d9119aa37c4436887710aa07146eb453d90a635e42a488bb199e11fc2398cdd1c9e386cae7884510c221e429e95eb038238f42748d0e999f395c45dc853117635e46c8886910da43d442d88772bd6391c4dd8ce508ea38942268d9e9377152473084e90a7a070468d48bb9af2152423f84731b2221a443690f510b621dcaf588bb2b9e387c70b853d09d2070468148bb999e3362429d5f11ae6214cafb8d79137612d499d842700860f4c2a6854909623644434886b1066580c45d934d09d2335c6808e5b1b5208c40868663266a57d4b00533599a6129c25680a11837035c01749bb87a612d46bc8d611b2221a442d95eb137613cc66d9603009244dcaf695ff183610242028407266a15fc382913f0a5e03fc054802e983758048a2852f0a621d640ff850e937735e46b08d9110d220cc9a685c1096a12c427489bb1836335a4ddc3d3008e443c21e89bb2bda137426d84d52c02102466995d9005d58062a6854b18c926ee2a68549266a101426a89baa66b152c4e24853abe235cc42993352c01580e419885b269a57ac6ff56018a9213ccafecc570a9613546275335896a4cec2138d7909d257f4ae195ff266a57ac6ff8e3d2be74d34aed8d9090a757c46b984b51af21534af984e92bfa570caff93352bd632b471e80e11b2212dc429886cabff17cc2fa852eabfb393c7208d912bf3577caf555f3abe257cc60dc54b09e6306cafc8c4eabf717d42bf55f98a9a152420295f589aa311260dc5490a96306aaf9c5c1096a15242a584b1087a44dc60d84f2abe357c4afd48518b0a2142af8cd790b0a57ca667c44d04e2333a41fc03b2b9e20fc1f2444d8a9a152404c85ef089957b62a685490a9631bc2028c66abd30b5c9af55c9abae5724af3536fabea393a2c0c047018d12d69b78d79096a160242ac5490a7912d62cb854d1ae618e425a8855183b21e4af84c1b9836135460e45c79066171a9b7c5810b2635b26c8c54b26dd1606af68d791be257f46fa858119aa163c6fb854d1b2257e425b4d9181c257a22c0d5ed1af237c4afe8df50b1e37dc38d858104de36442f4860f114621ecaf355fdabda57ee6bc8df10a92152cafd8df71bda1b1428b886d10ee14ec38f8dd784f6375aafdc54d0c7212d4afcc8552beb21e4af355ed9af257d4af64851a79e0f7441488511cae153431c84b4a1b34d3441990d8abef09f466e55f58b0257ce9e78d60abdf20dc4198843104e111c00183e4a79f152c36283dd279e145aae7c54d0a92573aaf6cd792bde57b4af94d9f84de367aaf9c58111aa3252af6c82d10f257b4af8d5e71acd57beaf6860504a6166aaf6d5ed1ad947761f291dd2bd557b62c78d72ab7b00fcade55eb8c8a15242a584ccabd3094c64f4dbd8a92152c32295e71b7a1332af3c54923455796050802eabc72184ae555e18a9605d428c95cb2bbf216c43455dd97c6572aaedc86f1071576604d80a10955575e2a685490bce1112aeac1750a31574e3ce8858a69b15342a5934caba321bc28c55cf8126111aae6d0d52b9715242a580f5099d572687a8874ab8f040c01755c590664ca2ae1c54918ad570602a83fca66b152442f8877266a14eaadfc833104e2352adec0a1018d0686874809704c206843bf55bb8b2e11e41fa42a18ca20a82adcc6cd0ba156de2f3844aab6b00cc03a537b8b4a014c413937b21864b1a92cc0d324b156ce2598b86ab630ef4358876aa6b302ac9ac55af87561cea850d0a1048556b635b8510ab573c741688f74ab53197415e465f8cbe196c3b555a78d661dac32f8512aa2b1954329876aa91f087c3bb9515078d3716382948e9b8737146e18210ab4b1ab4355857e9423185450855a38c4e12cc31e52fb843e4beaad0c3512429567e357959d880a449410384aca227444c86652fba5f603aa281c14d0a2a140aaccc4050879174e2e99598ab37094c37555998bb24522acbc77b0e65565676582d11db150cea198f58ab2700a423455918a0e019c20f44e38d5e144203dc4e30a6d01e603d800100f1563e2fa846aab1b16e43b5558ba66e1782ac1d30f2b0556268bd81d8ab0f087caa850ef89f243bc2785585843e0f12ac1cbf707122f4a92cc62b24b248741475581a5f603a20c6c15b0319483e10f920f01c955fe2d885e0aafb04d40ed557b89664892abcc41f00c612aaabbc3ad0c3e1ceaabac6870e7555ce34a873aaae30914196556f87521ceaab1c6871611487642787ea8837106c6b741238ef2) (ReplayFast.packedGroup 6 0x3e722adc35f0ab60982b1bc45f0955472e01e91caac6b437c88f563382ba58c6357850ea393472408e54578d76515a690cd2127694e2e9c58ad2ac5f09943858384a54f0e4414992b725ea4a9ab16c5a5099557460bc936ca69f014c9a75399a7324ca2ad0c5bd048a447c1215365aba220e2571cdd526d91076571849507ea005400b93650839528e21784c4a1971eec08e4da980aa13f46d484ce8923033410c83b30a9a54ec9e3882129461242307c6b12b41124640f88b11042213c3d88779043e568c31380cd0b06124407485e70162183c86595b6a3eb0e2c8fa5175866e4daa56ed1750d312b1e5638aeb15f22b72a04c093281158ae2c78620ac530a4c814525b8aa2496ab13c5690c415896259955086cf06741b355c7835e137429845098a1210820f2cbbf157103b602095c681cf039c0f280ec8f930edc0a587c8ac4707ec104818eac4307fc1c041cb8ee6067c29c81caaaf70334abd54818e0e5202b0fc0530b0e4dfa3ffc3910ffd264e4c98991005d2a9eb0f949b154d587e19f834314c949e610e9278854303ec150561d95122e6c1998b6cac3717542ed857eac331d641c05445a88a0842b0bc22f0501563e241958f091558562ba856d0bc1553e2c3954e8af315e42b68620ac2715bc2b385e0ac231ac4194560f85520c92b06c0890325582e01c81bf016d58262d285caac0f0eec1de82e90575581610e821f13d957de5088734abeb17a43075287a50e0f7aa90ccf509dd4a2694488d4a89f13f499448d78ee60cfc46b881d289e206a957c64509a54a662cb933ea4db11d42c047ff866a0a4c37b866b0ffe1fdc16e4ccf8f6a046a3ffc7ff101a5482634c0cb24d92316357850a8f831a2c33d857e894316c420c424b8cae45fa0f7c4a1049615342a58c6518d207bc667840d08164abc9cd84250a9a152463389bf137a37c42a58c65118a2aa43e09497190b07fc89f48c589aa26fc4de853303664b348bd47c18a9a26f44df857f0a9631942a48c6709aa44545d785c11be2199c3a187c1190a31ac97788c50ffe511c94c81b52bca2f6c1498b87028213c294cc9bf137a4a62642c4d50a8e1abc37192cb190a07fc88885f90a6d4abe63484a10a9a152463389bf137a152c63281ef199e102c6f8840d09aa4abc1f785332bcb06ccafb52af8a9615342508c65199e152463384d503de10344df89bd096210fc95781b3035e00bc02084f0a55f152c2a684a118ca333c2a48c6709aa31a44df89bd03de102c94ccdf10a65232e01f95e483df15342508c290942153463489bf137a152c632854918ce07bc1f795ee8f830cdc60241ef8942153463489bf137a152c632854918ce12c421c81ef010a57ba0f7c4a10a9a152463384b1086e10e4036854b18ca4acc5d785c10496199c0f381ef0e862aa494c92af0d5e31ac97788cb0f8205ec26a8e00a55f15342a58c650a924b846335299867657d2918c15d23bb08840c74c69849616546b9824b0b2231a431c8d6c98d312842a68c68999f1284252c54d1851128625291dd0962128460f84b1094a4a746674e5b8e5a4f3a667c4a50a92152c2588c6f094230d260dcaff153204645bc451384de4eca252d1dd0a92129428991dd049612c460d86570e4d306e8ee84a50a92333c60d89cd139e12c466984ad040e315c22895ad0afd333e1258549096216642c884371869306e2a484a5139a273c8ee824b0962333c60d9231094e195c6694ccf8496152425885990b2a120462b4c1b894a15248ee8513880a30d2252d1dd0962129426a8e5a894b47742278c1b0402129495785129837113c8ee84b1199e1d6c60d4ccf889e477425884d50a6607fc6678c1b983612b28eec54b138a271c2a48c6f049612c48ee96031b8a113c72d84e70902165466992992bf5580e2a58c4ea79f165431051dd8a92152c63793cf0a92152c63784b123ba101c61755fb9be215fc22d8534ab3b113c24054298caa195c8ef527b836a1c341c0512591b6208c1e24dcb8b624d2a6c4c51f0da1144e10682070a8e12c43b585131837101460f45138a26149c253453da1aa573a25ac3d70b2a57ea250c7530ea25672125c4a1049613ba250c24b2852128489284b50a8e152c25883d90a7a10e426a89c509ba136c66984a7095a117429481f9041a49ec27c453d87b250a42509125096a152c2588405080e27146f884db19a615fc22d929a849750a42509125096a152c25883d3049614f42028409138a137426d83ef005e334c22e80d5095514f61e9854b09aa271426e84db07de334c8ee84ad08ba306a125c54b096250a425084b50a7a44946bc824b1b12109439383e7189d36261e9854b1caa10f465e8e452bc2101420484071a3227146f880491cb614cc22e95f68497152c21384331caa383472295eb10ba20d443587950a2e3624364824b1b9550a62509125096a15342a58c65137a26fca14960309aa0fbcaf7840b1be214bab01d4290a9a26fc4de854b18ca128489284b509aa0fbcaf7840d081637c429980a92bef06bc0175429a8524492afac5df18d550a62a6854b28523192af8c4550c261202af7c4d528c24b8428687590d6e07fc85e857f08c214da250c54d094230a2982c4550a5d128689284a109aa4c12ac9c753290e095437453058a9630ba250d1250a96128498293cf889e313a982c4b11cb6))) (q (ReplayFast.packedGroup 6 0xa9c17d417b873e4aa2016c393235d00960628c16803b00941ea83d902f61434a398751028a1d64b309667165a00b41e9801d124227644b7833b09de13c43338111215e0f5c4ee86950286255c1d2898505260c5440087f905be0e1c39c827d214d0f5e1ec83d302f659841ea850d28e62484b3389d909de2cb427890af0222199c1eb87590a5e07fc2bd856b0e221dbcb3188c90d3224d417c8215070259a20bdc9d502f62674a5589dd0a46255c4a08907126a271c2a5857b005a0f5c1ec89790ee213fc70d852f130a0b0437891b112de1aa4a8d44ff82f62674a5589dd0ee225e448389350a46255c1cd83d907a613bc3338941138e152c46489cf033e1bd48c088d911a6205c27f8888933b05ec4ce83d307b204ec278499d92ae271c4ec86a1120e05ec1e983d909de199c49a89ab011254b42e0966f133a08641ca833f1b1253ca483c90702f5258e3139624920f0f4c1ec813509e105ee4e3817b2cda4b3a0bdd2cf133a4aac1e983d707b213bc27889630cce1a1c0888921139e255c4ee9237029a087496e833d0dea0e5c4d5881d10361efc45f817b0e4626dc0368605090254b425e85c1120e27549e389bea59f248428a89d8a46f1dcc4ee41cb8732072a8d4c4af098145de1298438854719441514e0183fe0642575c51b09fa03ec32889afabbe13424d3c3592c19148e1e983d90a4525061dc8940934b1de431f49798c5225024b1c13f0d1e46a2291c68f0a4525269a89584839308640cf81c891871bd43b987248fe34b3c97c478d840a1daa1afc6b1064d0a8e07d835f05461fc48bb4523827613d2224c1a906f90fe60c4808a87931e7c87a8c0683db4cbc57540b586a20afa012c0251ece02d40f68fa907b23f941eb8fcf07a63ee41e48ee907f250247f643f98f3e1e9c87a883107ca155c6038fec879300941378f6683db0f4c7dc803b04de3ba205ac02504da3d9a04cc48d098500961ea8fc507b23f941eb8fcf07a63ee4012857b005a0f2411480990bde02d43f0917706ba0b047bf835f1f5207b407d83df104e43d442d877f08920fe498f41ed87a63ee401d82791dd102d61eb8fcf0bde02641ec8fe50f1a26942254025804a3ba41eb8fcf129202d4002803d1e4e3fb44b181ed10be4fec4218ff1269209dc7b340b5804a3ba44a480b51fda258c1eb8fcf07be209c87a885b03da4d240088f672b6e09dc7f841ed87b23f941eb8fcf12c633c49578f7f05e23fca05ac3d907a613c2012c3d51f8a0f647f283d71f9e25e42588949058a148c0368025003a00ec04989a71e4e03d41ef883110521ef43d38785023e02d4b05816b011610d44ce8fef0b0e4c8c4618775068648dc0f692fa934f0f5c7e7894900760f647f283df104e20c442d87a71fda50246788fa905da3dfa4bcc3d307aa25e421b89aa92f3094c291496387ae0f647e785211fc915ce87491768a4725242918573060a3a8401b834907aa3f147ca899d07be015401b8827106220a4861879d0f0a01dc1a193231fde09245098f4e92370a9c19383250eb258822b9d52b0a46258c48d857b005a0f5c1ec857304923f3c7f28f4f1f2a0c1c7bf82c306ba25e22b9d52b12c6148c48d80250ae6090c12b491b865e0d541a989af133a246c351821d0eee052c1e3881d0f7e231c6e086d30222269a4a4c3d31f71148e1e98fb92a5625242bd802d07ae0f647e78fe50a46258c15f8f7f052625e64bc89a58a423fb2291d52b07aa3f147509679129226944ce833d29960cfc12485231fdd26961ec83d3134a199c27749a59f2a0f641e98e01134959e601b8ea0a9970cf4198833f1236258c30789ae934b0cbc1ea83d9165a0d3c1a689a5135e2674a65891aacef162c46a540da81a01dab3ac7590e9e1ba2a95c9d52a561de44ce552b87aa0f4c21d952b0b82241cb3a84b1133a177c4ec89410c5218fc45b88232a760d0c19f8921293e255ab3ac21f133959ce2909348942716ac50956718eb21cd2291c587232913fe27f8522934f199c8d448c9919227724bcc3d707b225e470d89a6acdf27643ba89d4acc715ec2b583d307b213c4b3184eeacdb00b41e9801d07b213c4277868f028559ae3d880eaacd3273c4c2839328b9232649a8539139d2136904884d1191599e3579472accb0a9c17e5663827e1a62b30c3d507b2597e0ae850c81cf1ec407354ab8d0e52aab2ec1ff03ee076a955c1ab2555596e9f490df0212441293bc35124ed4b6e11092daa65f0e645634aeb958e2bac9974c23a59e308ab2cd6591e5e0b3c78b5659859a0b647c351c587424712b2bc49d296d59562dc86bb269553f60d894fcaca702a423556518b721abc9a5441d88da1072ad5d5ab1f81593e2f885f30ed5593620594a58d765292644c61d0c2e15fa60bc3a703bd2fa63a78664964f1dec3764ae7982e2c9c573839917d12c9e1c58b26979f159c6444b7182560e9c1804a7794ee2f3c19b833316e1592e0b09630a9bf1abca6f56498ec21d4c376563781aa58daaa4d5491f7e160c7de46858cf21a142bf56479fde1b1c7f94a7b95260e4453d4bcf94d20cc45474ba187362f3a53bcb5b14ee0cf45d0564583aa5232b21c4210ade11aab20cf2b059a3e0aa2fc3d50816517c2bf563f87aa102c36c857e89c30f5420581610a1e13842bf563d8b0e16949fa563b8b160f72b1ccf990d8a) (q (ReplayFast.packedGroup 6 0x5254485430993361dcc011832f078e078c41083090616241218bc53925850c2e1e38819127a0ee44e9815303de0c4c4444309927a0ee43a586291212248c065814b03e5078e40e88031336008c197893d046208bc0f4819906fa078c3a48629130e2424491838d04ba25c418b82851eb90976118822d28ae2c4c1a489c913be256428a951683c7266c0aac819229a07ac49e828d046208bc0cc837d13060e341b18f7282a7207c45888210f6224f411795332956492a011c99b02aa24b4498893d046208b41178773126e008c47b894f12b2087cac2854b0c52208440c914d02a60664185837d064e4d444a24153927a23dc06583b9046208b418493d303e5008e4988155126e24b4118822d21465264333835f1272008c4a58773127a0ee447c88eb12e225a4065821f2b0a18a44108819103607cc8a688bf02a645a446f81e3131227744ae41e3901a18a437b83692622097439186090b51008e498822d046252641af90a30cce055449b8773125a008c014822f03c606641e2837d103622fc4a5895d0dee0674391892b0c0a0a04062892082ab24b4498893d077208c4116822f1346256c4f0890d13965264065821f0a960d7c4ba833102aa54ec40e8821100607cca5a819906fa262a496c931046208b41179457133624e4496819906fa25944ad8975131625ae1c4952a92cb08c41178931045a515c4cd8939125a06641be81e3127a1dcc49b83c5103245341859499129623e44ae897122d20d8c0d1902912d60cf426a96331221252e1988f8886174534118822f03320df449e83b911ee250c4ac894522d218a437b83631112237c18590289273276c49b8d3c925b266c118822d28ae24c449e83b9045e24b44ad89e1121a25d43148779043e0cc4a9d882110320c4c49c888907121bc41bf898a925b266c118822d28ae24c449e83b9126e24b410c920d1042206440d914d117e0c2485194990cce1abc596893911f225ac06592cb028a07ca49cc93d077208c4116822f066240a4801901d061a0a0c0f94309927a0ee411888f712862564065862903e60a3c1868309205124b6498899b126e1dcc118822d28ae24f449690a311ee250c4ac89292b0a18a44ee881906264c444a24937872e4a6a496c99b046208b4a2b8931127a0ee4496892911ea24ac4e880cb043e0cc441081f320520c34801492d8cce1dcc118822d28ae08bc4ee89371032206c40688bf12721c8c3028281018a24b41b4894b0526259249cc6f10dea1bdc9408980926f56144824931927a0ee4118822f05f60bf449c8931134623f44cf8977019618a43b8894106fe0df4a6589dd133213ac3ac86f1033207fc4af892f0a9224d4950850f132d24c649c823105fa0bec49e822f12fe04fc9dc894106fe0df4a6584eb0eb21bc40cc81ff126e18a43bc868f0276279428789b113860e64a79893d077223d449880cb043e4a8249bc93707322782189c819229a20841dc80cb043e237c18981f29387152c2a489c292ff08c417d813f04620bec09d897e93a31dccac2920d11e926264ba89d111b624aa4bfc93904620bf433382fb0222279434789b10ee60f1440d88bf1f1226244e894cb12fe244a4c4c337067224924bfc231045a515ca65897f13120d0c65749d192562574596894112d526c649e89e1121a262c49389e30196532c4e88974927308c417d8111127a0ee4116822f2a5a268c4f0890d0c521de4065821f2afa561441087c316ea24e40ce81c7015e0a0430295512a5e07bc2e081f31362095c0a28089064a249c0a58974aafb0d7409f93b8aa5b266c11882fb02220bf4333952d027e24ca9fdc36927f60daaa96c38d0ee61bdc1178219241a0674410881b0f8622fc0e394ab0e452dd61188b74aa570cc4b1454998afa08c42b682c529314a6e94d89dd072e0e644944b13846208b4589497b844255f2496c92d018a25eaa8dc03b265953ce4af83991255532e118822d045e0dfc1be8759289127463ba893d0c520ee4118822f12820dfc1be89d10de206642a49422a9571814a39c0af05014fee12e85a8a7a7051419253c58d0e1baa9a8c69b26214cbe1f38488919322c43d7822d0c4e448431f806d11914c8e34a95aea61b0d94186830f22a54bd606692faa5e712cc4de52cf87ce10da955c9330716260a954c21f2a754a6e4a3895b071a25124b1c21f12c548de1c69584a35f08c411783a31d153cde13d873296eb04fc17d48db91b6208c9064b2d8a72230a589c34f06bd2776118822f074211224ecc61f018a585a4ead44725ea4be24a0c1b51281273e227929a8f7f1ddc97d46d385660e120bec6a302961efc40188c702fa511c369811125e5174e00e86870eb2174c58449c78c4e241a4dfc0a1244d26e661e8aff0a7230d24dbd655242926ae01e89aa93671ab42df49aba7a60f924cec3971625264e1368384930b00dc858497987262dd24b7ceff20c6070479b49578432085c50d4941846208bc3868384926b086410b88fc924300ac00d894b132626cc4bd89b9261a2592483c7792789234e31f82331193170412b44bf891212fa400c4af09851fe61298b068af718a42bd47f38eb61cda3c1c5df160d15ee119828e8ad70ecc0cf87f28a471ac419544ff806e50321ecc26f25b10f5e3ac873687ab1e0c03b43d3843a54ea1cfc3ad062b09f40ef42df873a) (ReplayFast.packedGroup 6 0xa3c03680532bea169412b889b11462274861879b02a71e1411d830502a317349958076822f274c08b81b900460ebc0a9897713462654185854d0ee21bdc10b893d019618a41dc825d122a0d4c464815110261f2c3a6831125f109762a6893d019618a41dc825d12be23cc0a589a10f960d54464425d8a9a24f406583b9046208b4a2b8349132e23240a687ca82a7008c0dc83af13a60e1c49e80cb0c5208941168adb0ef2561c91295850b82160c05880b3104220643d8914d101a21fc8b4828f00da014c2f485a504ae0d541a4835302a60974476897d12ce4be414d829d22b1097649e80cb0c521de401183872b0a20648a6828f10421ec443f805322d2213c91280b30162561c10b82250a9a47a461583cf04ba06740cd922f15a5097649e80cb00460e1cac28819229a0a3c41083b903e6174448983131221054e10b893d019608944c589c111e244ac4f18975124e06742a686f911e5045e08b91af13b5045e011811702a60e7447b4153822e1c440dc8023073a18ac4a6411793a61dc44a0835d127a18a40118387077224d408b88ff120623f42a680d3033e1bd429c9247078a213430488211032205c427914d1112476c91992550b4e097208bc9410372054c1ae811713350976324825c822f24f406587710c52008c1c382252b0e4894ac28607016202cc41088190f861ec4427914d022e21fc8b4828f00a646243f0878b079a30ac476431386264c422e8c14d02961742315c93d0c561534494821712b6008c1c383b9075e251c1ae89410ee648344a888211032206c37a8539248e205c427914d111222fc39285890a4a48cc92a85a70c8609728c8d2f3120945be3148906a2bf267c0c74e1980ce38628a4c4db09dd44ce6ee81d89a47348c23485fd0e7143fe110919f03ad435e7d882d11ee542f606b802e93974a744e5497b835625ea85dc4d529264b2a85cc593008e11d421283f48d67142c95986b3057d40a62ba85b30b62409e035802ea03b0d241a69414a01703ac07480550066024c03b93c9016d3c2e1d681de8ba3507450945cf8ba215542e745e3806a178a71dc5b52b1938e687d93a69c6f137c32c810e8d0b0cfca8e9312803b00743424c89803a3222508c01d142103b600e80ec9c670074b0d47c1803a1f02465c01d119538c600e95f69c57007499a4e13803a57ea6f8c01d1be137f600e95ee90a700744294de7803a57926eec01d24dd365e00e95a49b0b007491a4d55803a435a683c01d2a45334e00e93e0995f00749ef4ca9803a49c25bac01d29092cb600e94cc96270074a6e4af9803a52ba4f0c01d19a5277e00e8e3293bb007497849d9803a473a092c01d0249275e00e92cc93a3007478549cd803a44ca4e5c01d23d5272600e916e8e7b007439e49c5803a457a4e1c01d229126c600e90fe934b007485d499f803a42e24ccc01d217900be00e802e8aff00742bf49919b6e2e3a4c4d5951de1261e3228983991a46b468f4151846208b40a8895e930309ec011497f875a24ca4b9c3a1028525c688283ae92db00ec1ef496980763baa3c6c2030f1923ae2b488ea92cb087c1e3495d8ee648da4acc3991659253e31489a4929701a4ad043698eee0da215bc57d056d0c2635583088da706b436945098b7214224a2c0a124d9250e0af960e835f11cc94c407b835e01ea49cc62f2c6d1076211841c926f0404b03493183de341a497c1ef1bcd24b60f78ca8925707bc71c492383de38da490c1ef1b0924360f78d96921707bc6aa490983de38ea480c1ef1c2523ee0f78e2a91f307bc6fe48f583de38c2479c3b7284523ae2b894a68d9714e4a2e456d866a509a1b4c3430d950ade35a82b6861315c4a3b425d8452464212dc38915f1039606b9508804726d407289d90045071e8a688de829f087c3d487af229a207c46f8741078d03960e380e5125e08c411780231d1625dc1c78947029e55ca0e3c231045e008c74592ab01c9054673a8914829f187c4c840e5861225b412e893d046208bc0118e8b1306096c4998369033a23bc49e83b9044a266c482895713a647d40659225104207bc3e187b103e6071c072814b02a2053c01a83d486d3008c11780af0502187c4da4309933624cc4da8231045a515c4e2854b043208bc0118e8b1306067449e861f120a032c18488212b0a0efc3bb832f06be275a184c023127a0ee4118822d03e60514184430b92ee06744974309a4c20cb212ec25d133624cc49e890513a645a48a791f484bb08c411780231d16260a0f1c4ed090505561f3959c82a724cc29c89cc8047276c011899b02a6086410f821d11ea23cc4ee834d06a60d6447d88f911ee1ffc4854153846208bc0a986f10dee0dfc4c1415393361dcc011832f078e2064128893d077215f42b681e3069a0d4c1ac89370d320974184815311ee05544854309927a08b4117862913be25643359027050a402a0a9c8190ee624f41dc815313be25640aac6a30cd63774444415390321dcc49e83b902a607bc44481550625097640d88bf10321dcc49e830b12e225cc4a1862902a619ac391863920ed078e4cd877300460cbc1e38819127a078c184830b04ba18a41978369078d0976491825d12e10da649e80cb103220841dc8231045a054c0f7888903e61a6c0a2832d12d90c2e49e8231045a242447c862928ae532c589890111f6))))) (q (q (q (ReplayFast.packedGroup 6 0x36d24adc96712b6151c67a864109d64f944a083d9040a0f9c2418977086a25b401d88310f3a25d24b3c3d9040a0f9c6a2495b8a8e33d42bb86410ec600943aa84eb0dd2082c9f2832907ee25041ec820507ce4fb44ad89671b4e364c6fd86c9130637e42378439049a36041838bba92cf151c9f284eb19ea19042bb895b1b4225044bb896d12ce20c24bbcce719a20b2c364858d23c619ca4b3c79d0a8e13ac67a857712b636844a083d9040a0f9c01d8967091610d44bad5d1192d259e1fb83d9040a0f9c237917692bf0b2c6bd495b9b424fb41ec820507ce37bc72e8d9b19be34746eb803b1cb220c43d393d904f637622a3c2051282151c1248d248a8f0f641f385471ac6251c6ae454789de13c46b18833104e20e443080250ec6082c119832b215e0fdc4ad85471b4e36bc1ee83df0ab242fa4adc83d0f220c1c509494da15e13ba4a0c0251a6d1d762d88420840b00941028d36891f13f44a38be3263d08161248d63040a123c012876312824bf43ae4941928204d454c475d841615440fe92e904a60652247c0250ec6082c19587550aa205ac97486e90d1e2de41998ba6840b358c102817702f2094c64842058ec600943aa85511ac607f4105819125d21ba434792fd0eba0f64102854f27ba299c0ec8d4b19da0b2469893bb09e211ec23a848e8f9f1a3c37447c786662e7a107c20f041607f410287c68dc701040a144f793260eba247c48f1aad110e9f7846a804b091469280250dc637846a584f703fa08146b184431a8a1f3c6b7858707ba209c41989471aba13ac4a68687128225469f381da929b37846a5858707ba209c41989471aba455c07784eb19da1e545b989ab1c4e09e472147cf84aa1b8a221c0250dc637846a584f709ce110c6ae46e39a4a009427b820b0aa207f42a78c9700a6358c3718d4509da139c676818f1aba03d401a817525d21a1c9ee81b900ee1edc08d46e39ac6325c692802509ee082c2a881fd006e0f7c41388330f9e35bc371875d25d2352c0c789471b191f3e6868d2125ce4c023aec5510aa61282012c0250d7e09446b78d0d07b20f9c6a281518b0e1f3a012c3d909ee054417b80250eb9240e01e91c88ebb253412784f70d2a153c17b93cd27ba1d7410282eb070233b4a78890282a309446928d6f07b20f9c1278d0d1a8a161c1ee8951106220a464b83050f3a1e1401b805302a125361288d6f1a4a0f641f384f704161d8c17a894d049e0d6c182832d0cb245c4aa48d4512a30f7441394e5192d2536128820b03fa09e4127818f022208e466640d1807a0344090494789fa1e524a0c54f137124f60709288926b09f4241448f8aa635442478c28922756dc00892ae91a3191432389131ab913de1288d6f11a224a427b8ced11ee34346bd8935127a35141e5826f04fa34ac8cb8d74927b19043228cf51ab924d638f82791a7d13de6a28d7b022213dc9e593e5106234c43de88b304f2389a494c3d90aa60f9c23d892891a307f410288d1199a08e40e0811103b2382c1ec4929a616355a468cd7b1a8a333411c811111a213dc489d3e51a61240e64e81751bb123264648b0491031ef445247c79b8632cc0b98d10883735bc20d937b27691bee02883d48617087418545479b5e13f46d541a383461f1a1ecc75d03fa08142a38bd50df6240c1d083d903b91bee3ae8755040a0e8c97b82710e71151e5a08a2f06ba151c4948b810a9e315c2a98c4704161d8c62c84c1096638b42908e1524b2118c23282330aee009c16089131b59151e5fe93e5127a2f544948b810aa2313c1d989350712220462d86a10eee151c40c83c08a8f153c62b86fb0aa6311c2a388890c4e3162440d3e5126a24f45ea892917021d744a08c5d110224a45c093e5127a2f5449a894118ba1d743aa86871e6d25062a78c570346154c6238551189e4a9c5d591b11546053410e92dd10424d6c5a0493d8eba08141c083a30742240a494c92907520e9c4814935841607f43b1832f126a0ca462d8bab06620cdc5c09317154524d61058763065e0ce41948baa925307f4102892927b6240a494c75d0eaa4f8a493c3371755244e19694f4920b2a9c6008a8906822db2481c54f11ff317462b8539161923f6a9084f88bdf01542f748f78b0a35ea478c687235523be06281de8dab0d0436a48ed8ec21d4c318862f0d1a1ba2464d4ed15d9228e9d88a49071a292a30cc6130c32365a346c68d0cfa15fa44ec3e7187917be27e817501ea1464434883310b639aa1e4c5ef079250222adc6470b121c742f48675117243a43f7855a909b035406b89d690270404b2247258b1a1c6c3c491648d670b0c15f82e72765190e35981610a1918ae36283dd0ba320b441488a90f0a2d722d3c1e11c350c5e314952e862708c4116834d1ce90c463cf932c86170534528429d833e0c5a14dc4bd02a9045e08b89a8844b088490081351c01045e0118117136a12f4902411793a6464449e89d30c52008c1c383b9044a045c48280cb053626f4477899b13b615343bc9587244a087cac28607104220643d8884f229a21fc8f48c2b22d20a3c805803300a6024c2e880b703e606843cf429b822e25fc0114117822e241212ec5150d420d04a124117927a032c4e9862900460e1c11681170e220ea44cd8adb0ef2561c91295850b82160c059882110321ec48a6887f22d2) (q (ReplayFast.packedGroup 6 0x50b28d7c997259140e600f90388f8b04643e2519f88a612aa8cbcbf716d619ac5fa510b97a22e9c8858b78a32346d4787d63522293c3678686c71e1d45de012841ea2e31d641b8832c9d6f05d475b516da1ae1daa8adc75906e20ca28accf9d1ee20b4478c464383c2190a8abc10f005d45565b787c71519449e2f987070afd447692d86b70afd36e66dc8c10a2373c9ca328ff2a223102c2df4e6d973e39b4608510b8ffe30ea884cb9917ea4bac54350fd8e1615fa77dcef70d8a3bea5d6cbad06762e6a86bc6b90d6a15fa865ccc313d943066f890bf9bce14d2539c6a314e542863e09454a12f17f43b550778eea30e2838c6dd0dc21daa81cc02702d138ee7e086c51f7925f64be81d3039e38ea80ec6610e1d402e5cc833517e939b619d8a8c9cd739b40bc8e6a9e73028c06c4f379e6e3ce483b86c920dd3ce636386cd20e13cde81e90390d8a40d2758c5bf13853a1e16a8b8e9cdb3a1c0bb8eb89cd705cc79c4e659d6254c481a4e63846609cc32e832113a615fa72ec20103f2076a72cc7590e9e1b9a4d5c1752ad226ac418800d0f3a178a5dfcbbf1e45390e156802e9c7705a41084e2d8b2e11e499d42b9857215fa2e8c6c50ba251f2713c58727e938662c393ad2781385623d910e8a03014c2d285009c2346344ef4e0b85ae3ec26fdcddd042137e6080802e9bdf0164a264de19dde160c7764dd9a7d20af40af8d9a9baf1dec4e187329bab267c8934a0d941a289c19c8a169b8f37740ed4dc389ce1432134c2b304d200ba6dcc335173d36d605482109b63379c2994daf815a00ba6d6c2650c0536ae6f8852e9b4f216c6784da1820a05a25dfc2d71fc507965df933303c9366e291832b0b5e17826c9c7210e3e425a6c6c75f0a69361e5f88339174d36064cc850c9afb21bc28b4d7b8d5e51d2409c7c1102535d605480a5131535be89f846a9ad30dbc1ba82809ac7197415f452b8a561e326aec52d0e1d355e7f08fdd0e423e926a8cdf10a690dee1bd826a922737c4412412181ea070401c82a10f6a0482443d0df23f64eea2b1c5890bce0f3c2908645110e158c42188611225352e6f38457015935163b5873307760eba69fcfdd03823b9269bcedb1f2e070478c4d31836234ae0d6802e99bf01140c081851336337c06381cd12d934960548468975b0cdc1a18bac9a2307e491c4d0d804e06cc88b85369a0b03542614cffa1ae3c6a67ac8530e7d33b626a930499cf135497f4cdf822e266c0228125018d0816165820499a301940308210999b04343318b68927b00dc49e4cc58b0a4302659c7ef100d132616884c8916722cc8b69396993b07341084c978082276a648c0a70421314e1ac819296270d245894b5d842237744ed4aa7954e2d745b9c17916c305d478c4b5d9d2605dc7424aa7aa823a82012c0251c312946012901c9493009471d49e3804a56a24edc0252829274e012964e938b009496d49c1804a51124d8c0252b4d268e0128dc693430094ac5499b804a52e232fc0250cbd265e0129514932b00948504993804a56c24c5c025223525fe01293368cbb009432e497d804a4b4a083c025020d25de012925692db00948ad45bb804a16ea39ec0250e79259e01289c492bf0094888495b804a44724a0c025221524a601289b091fb009488448f7804a43f23b5c0250ed50846012821091a308847268190904b009432f94109027365c3744673804a0734a0a42758b0a09d433947ed80723c62012c0251ad11d8e36284fd18a51d56128843c8bdb16344ad45538022582a2a8c3cf2a21153e6ea89468a3743ac1ecc71d216108e600a92a283fb01040448c86823f251caed851a804b009469b811f0eaa13b40fe8d6302f2325c4128d44823f153c0fe816b07b2154408f84ef07ce154a08fc11f0eaa17b44a0895f058a044411c81fd02d600949f281032146591466845ed804a34dc012811f1ade1fb447b8d0d0bda23f432085cd023e35bc47b8897112a20bc45483dd26be37ea2f6c54f0bd91d564a08ced03fa05dc6b1441ba77613ba105c2ed102507f620d811f1ade009469b8d4503fa35ec49488d1199a08e40e095e905ae432c46041fd87b20f9c08f802504161d542a881fd0ec613b437681910aa5106e20d8c97104b047c6b78587104a0f724adc2d1237920960128d3710521e1408f8d6f1cca4eac6b1441b87b220941f38d45006e047c6b7895b1a1a106c9da8d21260220c4363896692b70f6441283e7023e35bc0128db9276a00dc980883112b635f24b3ccff12b71e749b648258a9e01b4012820b0aa207f40ca8553a5d2358a2a7c11f004a1d543b186ec8a8f08cc12b42a1a1ea216c7084205860e0a8208fc547040a154c9cd811f12820f641f38d631a8a34146c38c968a8f352c08fc3d9040a0f9c6a2854727ca34c44ad8941023e0b24676411f823e15441ec820507ce153c4ad90ef01de25046768177041f00f45b08824823f15441ec820507ce153c4ad90ef01de00942a393e5128237bc6d88d11059200f41ef88310f7a047c129820e92b7151c9f2894107b208141f384eb19ea19044ad8def1b623974165858d07ba20b445486750e3e1c6c731495b84a6256c4b3854719ea190427593e507ee25041ec820507ce10e423e896d198a39b44bac179006e45948aa936c92db1b242c683dd105a22a468f86730596) (ReplayFast.packedGroup 6 0xe5c5ec4bcdab162f341c98c18ab07560c5fb839b15d9563637089972b19560e1cb839516094c3e8e4826d24f50e465e4839118252df6987958316f92f5e5eb8bff071a3182a9ec2e70501312ea8c92fa98870ea4a9e4c0193a658aa5fccc7d148a12cc6364a8997f22a2428a8c0097bf18cc32f4b159896310c28a8aa0959b2f145748acd19ee145458a4acd87322f7a4cec99d16da2b341cc8b84aa3b17e471584072a3956363879070a7630c6c1b7821091d70ba44754f3b8c2a4ec267fd65919fd26764ce8c0307362bba4cec39513393c0e31c8fa49d9f3cec78181c31d9d562e5748af69e7707140df8f3aab131cb43948f3eaafb4f3cab4c77d13a5550620384510afd50160ff9404aa7b187cab955358eca1d5c3724b43968631aa8edc76123b5471e2b291c6aa670b048c689a2aa6300bc6c7c1051b1d54be3908ff8aa5b44444e1552b9e26070c7a85433a8663dbaa93d4770f81548e7908fd705a23de2a90c9d32a1d54762fc8462aa2b2f2c32c93138212041498982bcaa2307046574c51954a314428a8c5eaa1f1a1c9e75097a31a265a2fcc5f9212d42862fc86312141542634381aea9eb2f3c9e754f3971a56cc50454ed859e3deaa4dc343293518ee314863aa9bf0404a9347678952129c0fc82070ecd51de2ff85fb20e14dde2b29376a3ef1b84a3b49b1a3ee26c2a5dc1f9095d45b621591a89e7f0ef48b64f07a0c63c1c0df8f3ea763186c9d84465a976119c232870920e10dd61ba9385a70a0b0aa6ec6b90d76435c2288420a66700ec99954db945e311c2598c58a99b1d643a786e4a96b52d464d54cba6b249ec64d4f3d9e7a3c140df9060a95f1d84a5754c1895a52e63b0875b0cca2782a5ad27b27d5136e26d8daa97830e645e05149a29232229d8c77b276152be3ad8664972b2e541c58ad6a71f4e3c8d28c88a957278425654a78b2e11cc99d5499a1ae3612a4ac9a506492c466318c0107322c42a49cb0f18c20e645ff54858aee589a516c9eb1466145451653499eea3c741668f9ea19f3c9c01c8ee8919f233c8679348a8ef1b744e987c0a8cb0a9c1bf540583ee075a134c22f04d1156e167855a8ad708642b55175843a45d28e7c209239d22ce01e88b2995f00eca024ae58d7632ba475c57711d51c1e3838ae499db1c24676515d8cb245728f4c4b323d14d7e330935e9b9710b46e54e2d886238b20b0c16129bd1426033850880f71c1403d545d810e0204a26c117005d16ee11985ba9293085c4a4449189661242944c037251115ae2a4856aa2eb18a48ba41a184520682a22c7612b2550b6b2692b2a84f0884ac44ca9846232a24eed48b13b92d0e28a8c64966b2d0c56083931669509615582fa857306b415c5423a68250769d993baa82b4d041329470a7cf028c053898a86970d2c90a4bbf977e3e423e2c2150f892c8e59193e7072e0e645675411859e3e029fac32929162692961d2c3045a0c921e1d3dd07854fbe543811915d94fb6a6d8af6a7cf2dbc1cd8af296472c8c609839517214f96192832b0462435a6c2d48b1b094f8e1d190df09e1402e19e8a9c9cdb402c19894c0866b0cfc19a8b9a91c7238c7365155a2aa29d69f18a67066229d29f1c337067a2d62924d31b06620cf45374927924e2a8a00ec01d0dd10ae601182b90705442e69282109b1f04241084ae5855e0dfa55bcab715ca2dbc1c78bc895cb363c1ca8b64956f2bcc6c78ae494ff0ab41be43c3956e2a3453f86f70ee60f0a611cc3d15fe2fc4611910a9bd737ac7d4510b95fe49245e84ba1969e2ccc5a68b310ffe2ce25afd10b18790ae613282b9070125e64bc8b5e84b7096c5d053e1993652048d053df9332143a5e9c38b17a54f6e5e18aef0726300a270c02b09c14f4e278810721dd4f365658b6b07322df288ed11d0ed5235e1cb88d6a773365cab142a39ef63f647e68f6505463e929d8cd9723d61ca43b54d6f9ade15fa91bc219078d448e3ad873882ff05340bf43c18eee0f0209bc759246d049e09b8127005d182e2c591230c1516ee13985baa75b161428053a7804607740ef80411bb94e1e6f385309b1b080c6c6537b83fe02b44d2535f86f20424161535b870606b46b1837ea6a306cc0d8870e9a4b379c6925337887a535299ac01f084126c64d895ad0afd386670c8edaa66700f476542758c8e09d2995c6b70b7d4a6e0b0929aa63f15fc888c6b722214c5e2cb933aa6270eec10853058d0e565a3e8c5a50fa22e9297cc2ef1c914bce0548de708d54bc624383f4a5d711d497652e787ce4d8294cd29925fd4b76206802ea5b73f6c0ba8f22a5a7267c01788f703214b3624391369c0716bc35e4cf7914629625d4cba9153a29bc19c8a8697534e1c19b83431751072e54f8a87149a072c54b4bad9c062eb4a9a8a88975b2eb467b52c3a1ae0ca2957d0d724554aae2f9870ea54f435c19652a38c0615fa950c4510c054a6e26c850ca53307848e4528187ce13d28b8d1710da549c652e950f169949be2c6953d1ffd49b62c8872b134143f61c2870721f9244e489876aa4b71d843a986e8a4af1c1c3858e32a48f16c4ad652398eca082428852378c06214a91ac12f005d48963838384a3b71d648ed52058a1a1af28f5cd970dc9478e3b282092a6e357a090cf33208a3bd482081212091476e30190d6a39f04146b151c98e1a))) (q (ReplayFast.packedGroup 6 0x31f2068d48526ee1df4011843b093a1254204840511fa0b141a486bd0a560bdcabe8d411992034469d452b880a126c27784f90206139429581411b5d23f601192c909de13e408184e5110e3634b52936112f6061c4eb8139036623f2b52c2cf170142f606a90bcad473eb47cf8fb11d2a1b1469056a193a647843b5438f84a209ec01186150c364ee41c7569fa6163f6ab4ec1351e152b7e1c48adead373a2c97b81ad22b95a66127968eacd3278499555658c3e307aaa7c39516195296aa783dd104e20c486187a724a23bb47388ba51da92f265e4969697cb53b45c0438f849e187c1c7968f183d2b8697494d508225292315d41f173a53b21c7c6150c3e093c13d8023071e0944b13966909890e3e12884ef17ca185430f861b0e22093c13d8271098a130421d9669080a51c47458b8109f20b3c5fe9361026a0e3c7cf8fb11f5a553c315438f871e0e2457047f38ea61fca5f2c25104f609c427c82e91d1609f44f995650c3e093c26284c1087610149b0940d1f512f56a0e90de871f0e3c5ea4bc987122f920d1ca1b1676302c5e48a8d181a0ee4065814d03452f9659c967917c95a5e5c6967916615396a72882693ff28c450c922113fd5a563a985be87af1d441eb569387122f529dbc1bf1e5527964f2936aa37346e49db532b88224caab41c5bb14212dee5978b7b140a5a0c5b541238c52048ab48d5590a1d01ee03d82baa9db53b47d2568f84a210fab0fce9510ce3d147d6961f1f3d5a360568998ad1747fc017568995222af41cc8a56ad0f13046d7c409093a12546d7568581c2324aa20c77d28815a0e10f9678ad03008c30d89c30e6d59fe95a90b30cc3198496c566f96de2d645988a6722ea2e32758c0230c363ac2888c61b00462fdc39b87510ea619948888a1086f308441bc95a4aa5b26941964eb18e6e1d6c7585117acde304a5fbc75b2a592f9e3ba864e90cf3b740708fa48a07219c2814bd397a62fda51ec9f114792d9688b91de87232d941c8839707122f9ab3ec15d0a1e59ee3a8966c96cb2d945b756798c524daab39c1ab0a6159be9b58c7c900311bc4005669887e59a421d566d8eb21d8488e5669880e1302aaed0b3057e055c0c754418c2e102ca20865d19115046a088faaa8cb042caae4c69877231a287dc6c51dd938be7d18e2f1eb93f2e7ab93fd1f95154e87d8a1287bf19fc3948a491421034699983df10621e9ca3281bf0aa60342a32cf1527b23ca2943d66d26920f7c41887a7250e3b74a899020a50f59b49a483df10621e9cb3482cd250e070c7c05021a65a02dc04990209daf0f7c413883121ea1e9c7b18ee31dce3bacb398ed69ec74cb405b80931ec53b3e767933307be20c43d394652cd33c84b348ecaacdb4ccc9a45287859a4d2476c92871eb159a6a048f28aa431b74a90561789ea078467f54eda9da3f8a943d28726595046a088ff8859f3ea47f982cf1efd579658f89f909662c5aaacc7590ec21d9488e5313a6260afa769cfa91da63fb2885c5f50932442aa89cfab1e36070476e5465837e070c775541f9f4a3f8c16c8f22a81b2ff4aac8b0ca7171c2ca3250ff826a39b673690fe8a6f37c429b5335806e014ca064d879b0e30ea8c9cc3b067e2fc2788c0530b4a464a5ddc6c90d9a3c4219ccbbb171e2dbc19c8b5892ef25dc81393349b7307049c54bbb9b720cc419f8bbaa79b267c035537ba1ae4852814c86306fa08048144d11909a34428cdd41f0c1939b605f80b9133e466a5aace6d16a932460518c9096ab2e3c5aa833916d54cd64bb95e4a63704044d15249883e45dc00f81b6a0af24e499a46af804203646c746ad8d5a1aba199d31b24922a1c1998b98a0ab12acacb80d7083d249e4938bfca0a711c44df500ba0aa415c38f90529c730ddcb0b4a6382ca38e2450c2072aaa4dea337c66f114127be4f78a6320162e3a71cc0d72a252fd671c93fc95ef560c9e64ad5a98a2fc2523ca4715aa292c19d8af693df27bc5fa56678076598e2f49390acc3081c9bd564f814a0842b26d64f06830d04b268a8c86830d0419e8c10acb32ff48f28c5aac9f2e3c5b7834314cd593619f8ab4ac9704b40e68025005d591606291f098f314e463c5637806e3a4a721d55b1c860dfab1ad55b06fe0ab41c1802f03fe08040355193a326172ab14ce532919589e33f86910afd589605f80b91b0958864cd80c6ac3727c451a55799eea0b2c7e053e19d520b2c748510d84ca2872813c2650afd3cce17e910d060504ae095873c99ef55e42504bcd84da4f82574c0ad1a0e409a451c8a319ee2a4c1c58a84954b2ba45e64aa19d6605d479949eb954a27ac2598aa0ac2f17fc387424b82ba44744d8876104963022ad3d5a71f29583e2d884aeac0f07ec1048194a3af07e48eb55fb881a01aaafbc5b122ed57be3b5897f0c6557a686b832a8d5f1abc20f55e5a49e15faaefd2cd0909576e9a084f2ab671dac52486bcab63435c193420f81e6083a91ac47b098917ee2fd85ff12bd35f66c782c28cef20b43628d7c8ce319dc2ac86708f6f1edc08e4efd828248d277dcefb1df928fe29c8a3eab5304241c155a79f520b547f955a59b1e0b02ad0c2bf03c2592aacecd6303c20404279559793c2129aacaceef037e3cb2ac9ced5037e3c4aac5d53b078e547ea708c7a9833547c6014b6596ca0e345c84bd98712) (q (ReplayFast.packedGroup 6 0x3b3c26056c3909a12aa209c8c51af6104c8cf56c1909a12b2b5fc35b222a4ba2b51c423235129461de83d7022e0cb4b5f81ff03ee081cb5181dd14a15afe3f996bca6c707149b156bd87ae16fc7b156bb822e521499f959729b55ae60e981cf12d95ade0c4823907f301041fc56b59aca070467456b38b4a0542b58c6c519895abe18e83710ed55ab685e84acad5742f426056a987760aea70ec05f085638728cfc02f217a467ab51c1172c5202e4b25566d84c60ab4a2e55d38ea259b42dc8872a2eb3e940e28ee4a22f16d49a54b0fa17a232c25443df8e5a0f7a56bd11703d9293e56b8aef149e2c3c8ba8ac0959b13bca2f84e4947b104464444b791462b9c5528acd0a2a12cc51e407980f2574c25b568b85d23d8a59bc38b166d214e42992b0ac970744b25566f960234ea5efc4bd17be13bab0fc65f09dd169e2d382bcaa8f4294853806a8ecf326c3b3497b92f653caa92c06301b15436a788fa49da3070c0e28ed0a94b1ca439689a0a8bf543427c54498cba197c9e6d4ed054531fe86b82b52892466263cd3cd005d1ede3db80769707059c76b911496ff31e463f4a378c4e28da283c5071dad2dc60868b70940f2dfc5c18a0712c62db24ffc9ff13ed4fb6174927aa54f00dc01e8e84925324a46e944b5a90a4ddc2ca84b5287212ba8a4c0b9017e00ba092c0b9017e0492340c7290e5a1a04b41412b846609cc0954125844204948af5117808a523464380ff06f92b86a42937715c13ede9038fb3a22a374a7b1ca11138619921e1d4c307853b5e8d284d7191114ae204852a9d732f3c953835a9b5f10fc24e843a9b4f1b646444bd397a610fa61fc84d08121254a7e89d697e7437c6ca84ee97a75a8421d4bc1a2f24b225b3c31b063a0de43c6821095c347dc96448c991922f4c5708bc096030eec0f64ae186ba0e4c4644ac797e630fc1cc8b00950b2d9c9f6438f9f5a3ea43628fb081a3093c068825115c210fc1a78355071e09c413d827d150a2bdc5be84492cfe077a542c24f01a20944570843f04f609141aa8b79158e307a53dca7b07120e5c5424ae1896203441a7835504a209141c7824f04e209ec302832f15c22dec2628ac715ee2df44778449215e369a563c6bf004634ec75c859d23ee32248a484ef158e135c9dd4ae181a20d541c7827b04fa2b8410181fb077634ec0ee81ec95c303446d786dd0dc20944127843b09620d641a783550d7e0e3c13d802304e209f430291f72a425a842ce846f16be3ae4b37928709d63d8c224837d044608044ed80311f6e3b5c7dd8edf15c23eca7dbc3950736304a7b1c1ed2ce645aa75ccfad1f3e348474a4daf84a2093c068834f06aa09141c7827b04e236bc6d383909b5f1afc7d88da709f24ad45638e951b5e191c7b94ac7859e3eb47a285a52d4525e61668f2284b70394b4541ed92f22b1c0f6825a9b5f551c7cf4da7a99a13bc0f0837e92f307b44bc8ac696bf42bc0f084f095c33d8c76b879f1eea369c7db4929a8be46d2295c13d025a37746d740d1871e093c13d827d01a22d7c128852b13e60914ab5961e8a5709ec88b80d104a214ac1ad968f16be0e3c13e8af71f4a4c2c241844f294914ae13d8023222e185c30e90d7077a2d7c068838f049e09c413e8245069a1df429591c71c9224a419681ff03ee058c8ff89d115c114ae1c7834d048a445c5af80d1049e09ec138827d0046185c30e90d7060a2b840dc90a703be04b4277832d0cc6437c9d99525261614aa570caf7144a3b747d280e126162b8475c552599125494272567997e230e4b3c8b3ea22f034460f4ecfa17a12ba5afc0d109862d7c13e827b222e27cc237861d071e008c138824504a20d4cb548c8913c24cac9748fa92d560bdc7678afead5713e4277812f028242f42578415082200bc6a584e4ad531c1c34184ef09ae5a9e97496a4aa4b10449594b5f871e445c23786170c3a034413d802304e209f42618b5f06b6435c12282512a4a15c48e386310b7e104497494ad09de040c44384e5065a4ecc85396a8aa4b008c30b861d21ae32246e294a5214e0cb4a92866309dd2d7e068838f222e09ec138834d2d1e52949d98b5ead1f04d447754a595ee44b64dc8faaa22f03442625029896630125fcc9ed155212cc55949e586fa07fc814488d8c522232068c24f01a25a3a4bdcbf925ae2c8c3358fb08a573b947b28fb501225292068c0d10c2e0944258838f049e09c413d827d065e10ec8f0897b06920d4c4f994c30a56199c17b84f113ca3b4c579912d164114ae4f994c30c0a13bc4f28ff31f523fb438f852a93cb1df40118605222e322420594eb219654e493889e50ef2480c142864ea22f197c38394f11a7525ee068861704a2093c21d91e1071e1df488b91af077a25ec0b5835aa22f034423786170c3a0914127827b004609f4277911713b2429c1ad90d7285a221c1965117871e034430e94ad09de040c30b8251049e10ec8f0877d048a09c413d96a706b608e41118143077a50b48c296570b3a445c41256a9956e3ea2b53c38f01a21874a5684ef0206185c128824f087647843be827b004609c40b5963f12f6197c64484e50b3a445e9d991172d4b53c47d4511796465a8a4bdc2731a824c0464940d189820e3c128824f04f609c413e80d091fb316447e8629168123f65fe89e518b114ae88b8b4f0c52) (ReplayFast.packedGroup 6 0x12c43278f949d63045c21884271d613c0608b842f084a3ac628596ad29b64b9c823464fa4e253ac32790ca95cb186c30a80b505fa045ca588eb129fe435c5728cd3063e28442eb8b950fe616fc203842b29b64d847ed4eb1816a0c0c0a082710c36185417e8101022e46cc277934128e2463c72181ff04020204207824100d5313686b8cd297872f0c5524c4585724404606c1ed1f110ae615f82b905792feeb30832497cb092495d4bc99e66090c9279529236d2f0e451834327b52e6e11f832a972b175c5bdc23f04ad2d767d494671e4d287ea5e8c5c942b102c28549fda26e077a4f8ca1f13e228541c589fc950b2a145c74afbaae20d6a55dcabb14aa0e645474ac99e02038475d496f95ce228c552950712de54ec5ca881d13ab200ca23496f97362bbc60189d5178515ce5fd8aee8347313457d8539188902d6138827b04fa034405a96d5034627cc16781af0ae6307c985968f11de429427484ab04a21d6ca2a92d92d7e2df47d4457384fa068c13d81df01a209f405a81a3059e06bc13d827113e65b5427481350ae64f341a7967e8ae75afc7ed42cf8b2e187c89b8f0a8347034405a96d504f6045c2cb81a3059e25bc60f930b16f211cc1f9857319fd29461068769095525be16781a301a202d4b6a827b04fa2944591896e94a3034405a96d5034609eca0f82cf0c3e2dda167c1a301a202d4b6a827b022e165c18082cf183e4c2c23983f30ae75b5c27942cf816a18141978353298659e20d1c0d1016a5b54138827b022e165c02484e9226e11cc30f8617034615cc9858af716f209445289411059e365c372929d137129462468101190e5b441a6857109b64ad41ae89b920ba238481242cf859e5afc09496c3295e5b422b9c0b5034603442cb91370c3e11cc27480492daa09c413d857314a20d646434a5181a202d413d96d503461814a76832f16f515ceb5b93cd190e061c49b877d069a557495a959d06ba46342468b232046238482d41a381a2165c05a913708e613a402496d504e209ec08b82c502760ba4097822303464c2c15141a3ada242f42b8870709b612ac254876928f6492205ac27b04fa02d40ef80d10b2e068c1f386210be609c413d80b525b252141f78b5d159206bc08b812d173a5b44a6d8be4816b03441f38ac90ae609ec05a84f314a20d3c0f040b581a209ec0d1857315920f9c1f794850b2e188427495ff1792040405a8c86979309441a783592a6a088c0a188f702c203245c0941127ba315c62e8bfd2aae15ac5864b5d959215cc06881a3035e09c413d81170b2e0cbc2588479084654a44a0943926ee52142578201249e0d3c1ac82bd07de35447678a510c0a04b4a6181ed1f5631dc5a0862926d62ff2564c3550ae5250623c84c08ae703441f3857291fb101c31884a68c57069c056457383461df4138827b01a2165ca1c8621290a18ac47e8b5d14a215cc15e48fd83461df406885970c4209ec31583010ae64ddc1289485287206bc13888fd2bb60eec4e986bd09e61414127843c91fb17cc21196a30402081c106838313a64d04902462b83460944a4280d10b2e1884a1c877d035e09c413d8117065e01245648b5d11fa04b476796d129b618ac5c048fda90a2e742cb9439035e045c30288fd0962536cb5d8b812d86101497382ce91fb23f44a04b5d8be60eec880857326b525060f6862b128123f608b84c12d46213447e4ac98092045c174813f025e440476796d129b653c4b698c5a92835b4c5c74573877a0c744e941a3822e03442cb861504a2068c3bd91ea8347094412786150c3e09ec0688597222215cc2588b8129b610f420381a32d7a33fa0d1c27b049e09442b984b1087a187ca6d84072d021d5c204840522222e043f983d704fa045c0688597065e044402484e91ec6040485e802f095602a4854845d1282077409a821325ce3ea4b4981a28ae7444413d861f0ae62b241a696cb14a12b2613d827d0ae6077c88887f307ae094412286150c3e03442cb8605065e0d6ca61942d16ba507c4c896971e7a2b225aec4f3084616fca388a5199fe2e022b9d11104f61fcc1288245049e185430f871104e203440248a51069a061c0c1813502522d745e4835d07761c0c9d9935b215211a460696d320b6419483490230ae623a2606cb812a9e2ff25e4c2bb17c92d763f983d70c3e045c26084231d9e039475887572215294630f80d10b2e13a4024911104f60944122824f0c2a09c413e860506b60ef4a168a51190e0c6c852926b25ce012408b832f1fb613040728b5d04262ff45e48fa88347068c2a48c0ca22309ec1eb8251049e187c08b80d10692444425894db087a101cb4596df06015a2e2cb84e92d1544461a4827b0fe60f5c1288245049e185408b80d10b2e444418096dd087a5b7e279861504e209ec2cb9471021a4d0420791b307de390ab6ec4230b7e5af6a3884f2a2230d4c13d87f304a2091430f8271022e03442cb84e905d204fc74596bd2222108cb6dd2e7281a4182b6cc4ab095218c420f56d78cc60434b6856d588f21312565cdef011525bea0f896f15955b4e83090650d8a41a2b51d6a309891376013810f09ba11a2b68d0bd2d9f278425556cd894e12a403094b2ad97078427956c9a15200bab63d0df09e51ede0ba87b6aad355a431056c59e4600e47724ed19da225ba767c1170846)))) (q (q (ReplayFast.packedGroup 6 0x7b44edcfa91ee63d147d0848f1f4d25eeb3085228a57096c34785df04ae10ec2de825b022e14ac30b87c08a57177c8c1964904ae10ec6e986b1236e10fc98e81171e76096c13e8271098214ac8d889a7187e3652295c43f098210ec2028595267e4f3c08b852b009613c485f93bb16d914ae6d7848d087e10ec08b84eb0a5657fc11189db006226747d58a1f1dba40843cf90f51c5d096e88685070262022430f949f04fa4434283808922e604c430b9607032609c408b910b04ae175c2c78bdf087204e490081290efa096c8a3961e84b71df409881171a0e096c708897b28912f7e3be8bdea21b177c375510b822e08cc124824704e646dc375843f0876141c09885bd1ba6185c30e95d3230a510491551099e620de48dc50c58cfe1ca43969682a12b2f040f6508b9f6a05447ef4673840619ca82ec1a728fd412e9688ae48d0308b43404375814e0dd2824c0bb25a9285635b8a149bf318c4995444b8e164432003c033006e3b7c036909b1dda3b9421784ed1de213a47738645000a00c486283f508da3b8c775852109a6218400180072b763bbc2b1855d108a112a6ecc2311bf11d163a293fa876b0ed4986433b8cb237620bec33b02f9411e5d49108913b227460f504187524f8a09bc761026d4096397926ca047177c9854e638462398a339c1f50ce5348e0508d229c63008c7184f07a5ce4ba2312c07f1b8d188e311862511050ac6acb84a9056242f215bc2b7047e322264bc4bd192d3bd626b931e96ff517421c450782620f9c283463384ae374c21e45078c665a645bf82fd060604c408084ef126a045c283458f8b1e3b5e2eb857e992f3bd48cf45078cc632242eb843f086e5174283845727752dfe138827d026218ccb4c8117292213bc64b8b7f1e0d325e76b850703ee081c10490a7192e10e25bfc9912146198ca0e8b9c96432dfc5904913885201aa319c13108f203443198303028204c423c80d10c660bf4138861d0c2e11f4237811709de51c4191934127664eec77991a48647435c19146338262187c3be827108f2034425e81171e0e408c0438bd3296e04f4111966f09de18cc52f8b231f1118ce30e861721ae2e0c5ca86331225408e23e847908de5244a2f84ef02864294853862b271e264444390a29ec72b9464390a29e7b2b94a0b90a29e635984af44f07ac9a3e52780d12725b13bd620496ac9de707fc103968c9d9b382c0e281c31d992986048932d14c2097a768c0c513e533ee00b8cfa9d6304f4096802e9d130afcad482bc9cdb3b447834e0b9e6240dc0e08ef297ab04045ea4c01825a51725ead4170cc20aea5e9c0c300952e168198ef5208241249b1904496db59841944a1182ee05e474449c5857e0af4084918e831b0d340c6473d973a505c0ad89c4826302d40984323acc2334a098c73d026204fc191473d860604c605a8130862b08cc139873c82632e040989485062a428c5ce9377022e0c8c13892d9224e165c0d4924f2c561d6413e941721460404853832b048e04f45084315862a0c8a5b1cb8516da0e345b14ae595ca2f4c7058f1a97a70b541698f2e95cb3e247ce82d91e3104c605a81308d7702141cfc07f005d069e3a8955882630c8c5c081172146069c0448e6d04e209f49358130834f0c8c5c090a3073e569c138926b21be4b4488a9360826304c41108b9d256a0adc0d381dc873f0e7c191461b9f223f8c16a8fa48a4f130422ec429095d106e845904b0d921b3484a43d7810208f40b180e486f3435c2bf89e10bae08fc20385be8647149c05a83d70646428c1bc845d2abe09c45ea84f286f3149c05a90a315ca088c1eb83bd0646321c0fe8049083615a42ee861b04ae10fc21d877d063e0c8426096a1093a0de220dc3d7016a0c8c29390a303fa2e545728c8700920ef45e994852ad22e7413886bb2766106a5e9c61529512b9662d83d70112427429380b52146040413e827122e604e457285dd0b2e2842572c3d70112427429380b521462e5413891730646045c5728615231e4dec1248ab71e6d2b96a42877d287225dc5ce464fa24e0e0a1ebc0b50a4e0c8c13883d72d96428a1ebd0a307ae0784643804909dd18869b08f9487af02240c9917307ad149e1918b8088bb1304a6d8bbe87af505c95a918f29090c8e05a830305fa040408b83d726ee52149ba82710646165c02481af09d21884a1c9569027617cc76796d129b6117415391152db5117616186bd2ab6390c2068d8086470f5c3be827d04e202d4a42937506060bf408081170c9e52c4111814115ca0204123945d257613bc9dd8de7179211743ac83232c9e14d222ec32b2cc2149c22e4bc9a6ee4cfc860445d88ba52fc3b54ae585fa0a9c0a0948526ea1df49bb811715ca4aec12b85dd18024cfc19184ef2776430407284c129b65432572c141290a040408b8249236e0c845088efd13a64d445e94a11822e10ecb43843e8c9f0f5c3be8271016a52149ba937706060bf4080811705864ecc327814109de2eb49dd87f31422094c7ca963918b528469bb82570bba300489385052c691fce12491b70485193ea429377011245cc927962b087e2f2412b43d7816a0c0c17e8101022e185430d8ae5009213a41eb87f30276193ca7f8cd3063e28442eb8b95084e16fa327c7f307ae18148d987370eda2eb47808eb104ae08cc6e9843d0a16) (q (ReplayFast.packedGroup 6 0x1d5c93f4c19ad3645e434c4be78b124e72478c8f125f92f7eb208fac8f1323c4ab145298b1a1e22085c10b015214a42214bd9933e275c0c84bbd91fe38d24b8d2ff12e12ede903825695b32b64198956c95b32ef456c8539176d2cd62c28b3497af2f5c7fd85891ff92f5e2c285831ffd2f260198caa97872cc492c8b86970b1c1c2bf4b839d223a7c2478e98966b1b143364aef8422363c1ba438583fe0ebc1c2822f04c6267a4bccf7b12f23e92570c635287529ceb028a730436286a560c207021e42f253bd139063a49ea53acbd91831156e2ad8f6694e758145464a518d4229ca527c13f244d281e01384d927bd190e959864280f3038403c49ffa9be25ba4fbd0fb1de127ae50d9029181d25beb548d629283073c0a1492987423652493d0fd075d22865718e228fe709ec07146818a6623fa31dc07f22bd18ae2dd82428c2b1b34941458f8ea25a522b9cddd22ad14ae47f8dda8a4f4454a3144dda68208fca3844b786fa218c69544b58ed616fc6f843df8836186c5c74315825a0c521e4d3e713ad068e3ae843882633e5c7d582d51ff1038e07180d107ce038c068824f016a094413e827102620d541a482eb0d2a0b140d784e7034610f415183c9080a536a1e4d48526ee1af4abe8a5129b5068e2738117035e4ddca4283ef0846068c1e1cef30a19068e35e8597287206bcabe820d2d4504c607180d1016a13b42cb824f04a209f408b81df026218549dc81a3087a0f7c1de962306b5068e07180b501a2045c276827d03be04c413881a32d362adc161d5131619068e07180d1016a045c276827d03be04c430a867f0b2e0de44a04131acde2b82071c0e307ce038c2cb827d04e2045c0d18081084e10c4021825301120f0c1628b07026213b427386950d060bec0ef81af279e0a4415885f31c860f245d682c302424a6c25a84b71f1112d64b79034879310c42138597222a12d21e1c0e30346109c2cb84310112010c040824704fa09c408b83c3026253d427684e703be1854394867f2212271452f83c92b2e14bca6d8b84879346e469289e12d5a52ac10384dc8787038c0d1842704a6165c2188043048e09f41388605022e592488689b32a1225ec8c186870cf6543c25384ed0572077c88081ed2d7642b450341a381c6045c0d18783026213b417d865907861854340858f04ad0f0e13e80e304e2068c3c1813109da0bec32c81df2136064c1628597022e06bc9e783ef09ce17cc1e4852704ae1094881963505620b0c94d8bad0786048425b8e6513d5149e07181a307920fbc2cb943926ee06bc12482430c66008476743c98f0604c427383ef09da0bec0c98597222a0f242129103096b5aec9738fda87930ef40988257064255f21e1d03520a23bdc80f90430792413a0d1c117034604c4a7a86152c4e43142eb82568347038c2cb827d04e2181408b85df263a592488691831e7613b40d784e726ee4f3ca4283ef03be36ac0d18c4503be064c8c196490d62264c6f98b6d04b607b473283c28347038c2ef931d022e592479d81af0b2e443427393771b5609f427681df07de064ca4293cf04ae460c13886050a4e374c12182b90c6629dc0309101096212d40f68fab034658744b189fe8a4f077c8c19649022e1ac44c98df316da096c231c1ed11fe3eaa12dc2b32d91038e13e8271022e096c2ca846301c6187c30b8527048e020412980870d0627cc2bf852b1f2e3e2476d81c529e2390c3ac875b0b7e10ac20395e51f2114ae08b825b08c6038c29586170a4e091c04080870112238c30b859504fa09c4ad88b8312863134a4c82f121de081c6a545278b2a045c341858f124d038e231825b0d2a118c295825b04fa1814a5885730b8227cc2938bad1f123e5c76d9493038a293c5778ac113ee038c31d452784fa165499f824904a64f3c2f994b1287209c408b92bb1142250c19282f1009643bc29a8bc904020394a6d93610a4e3f6a2b9c25b279e17cc231852b2962165499f937704fa09c408b862b048e02040438e4313e643043f98bad1f123e5c76d8573038a53ba3f9d2bb12862fec17890ee8c5752c49e793770c0a095c21f82330fe612c49c589f30c563e245528bd72c362f9c59a462b97863eb474a90ab1f51118e295825b0b2a09c408b84630c3e185c724862b124e0924ad88929032604d484a8a1f86723e22494c11704b6165429584630c3e392430b862b124e0924ad882711782297c1c88f888c57187c2ca8e492592185c13e8271048e0204ad8862b0112297c84a8f888c57429447793a71d6207ec3be862b08a6425a493c257087e10ec25e892888c714ac12d811729ea185423187c78bae589a231c25b0a5653d430a859504fa09c408b90c504ae022404389051f2a2e04b13867f08c63cc45af928726c213ac50a44638c2a4d840d396692176118a295c25b0d1e14ac04380890102091c2ef931d022e592479d825b04fa09c449386170f8226cc21584070906045c3e0859d23064bcc1c187c709d6077c0f68fa52a2657923e3c6bf09e236541af8a1f215a0e447c48a750f8e2fe250fd4f32115249e29580870112091c2ef931d022e592479d918304b6165413e827126ee521499f897b05724f3c8808595267e4ddc49384eb250e2e02493c11712f6592450f89271de658c2493ca03095642940f689271f11287e8b6842b214a) (ReplayFast.packedGroup 6 0x5a8a39bc209077a04fc89a835a8dcb368c295820b206e357c104875f0ed21d5c101876509d2143c399853325d20d4c09a8b011a8a26e46ed452b841640dc3ab876504a21b92105d0372632082c81b82090ebe0eec3b48757077a1d94274850f0a56022409d81351b464ad46a290a316f114ae7838d5e841709cc11982570b2608240fd8195108e357c81b875f0ed20834101876509d2143c29992e9123a175c1f38425095a45441058665207615fa105d0370ebe0eec3ab83bd02020aec105813f0e6e53c4295503b8ebe1da413e913ca06f02bc27680f8a017402c81e90370e3640ea265c55f0ab2132a37cd09f17490a7e37c829f25154cae2bf9323847e4dea1cfc5952949049608b8124834b088408b81db03be45ec04e81a5007e0e7a8e2c221026a0d640c88221022e0e848e291a7017e267a990c13523ba05641108117024a47125bbcc2517da0e5c5bb41a983522f541be494181fe25024fbc9f71dd12d9eac98f448cbb19745b3531f9f3218e47c84ca1846232840559530a6270c0c986cae5171d25ce08082ed12e64ad26dac2fb09da0bf2116c22d1b1e0c7c6da802ea5e734c48c752e385da0c9a5a8cb5121ad4b763a8831d12dd498e0579262a5ab13bc89b84f2a5a359ec28552c983f2081c0c852a3acc2476c195529d9296481a943c1c3023949fe02f8427011549be13d90a2a4db5954193525981c2458c9e495b4a4574dfc00592888a03038428046738472016400a867303a225b290ec475221d1f7e04887df0f46227c56980b7072657d28d2c5830b9648f4894510ba23a2b7a64bc9c51f2a442c64b80b9017e03143d683ad0046498439f93df09b200bc2068c1ea2171eb41d69261221544f61378602a217325c06280e3164e4d8264bd10b0f5a038c1d6802324c2440485381df164e04f409684eb216e143c9b092e9265e325c9f58280a2171eb489e4db381264ef492f9250948710ec24a843e938b27145218a5f1a470eb45f9c7ad2ae9290e4e287ad075a008c39d869124c21a1c6f98a41047e270c39c8a43018a2412521c3ad0f5a49844e282cf00463c2c853813d0652096c5f94a41ac4a429c1954a1b8d6258948538522938b4c8c3d6c61f0c4b1fcc60f42cf8c4a1fcc1674625875a008c89e8599138a469406280bf221e59743d682210c4a44d23d6c3ad138a44f48d2859909ce5974930850f0d0e1a54062910f0cce038c3d6842314363f6cb268c5b188a31cc607948f1481286e89e8687075a139c4e2965d24c2143c78347ad875a271489e91a51cba166427390b724c219fc88080c5221e038c01187ad087a12b48a8826f048e16fc4e192a28f5b44f48d284e7216e0eb44e2965d24c2143c06286870d2a199c258921d1a461db40578f0714e659343d68db3148627b451d910b143536ce53980e901962cec52e8db322162d1a3d6c7ad0f5e231c40f958b18224b8c605521da34a03141d689c51cba4404b51520184de49aa8d2cf0b138b13b489e462193da2a3452e92031565038e1d680e30c421cea22ec45d0955188607183ad234a271414091011e16429427590b70c424d649f584bd091610942564621875a008c8d285d701c627148538f0b24c20a0434a85df04a20924195969d2c4e04f452f8267243a499431049c584a20eb40719261049258949008023234a03142ef89c524561a5452f8620a4a729cc074522b817202fc90ec4eb27bd27161d680e324c20924b1289c52402008c8d280b9017e03142ef82fb14be1884902c73f140e4b724e2c24901c60eb4930865904de0944b128695138948061d68023234a02e405f8089133e44d28d6d605078d469634385910bc216c42d985af2c260eb48d290a70d2a5a74a9b802304a257a452f8f94a34b031460f46798cf238ca071c61f075a038c60f518d8ea259c2167cda3059d45b63bb86d0a2c31c0ca1a4e59965a0d6a37ec7331cb21bfc37e8e329cb339643995147a65a497cafa5123a17a448c6c25139ac721b343648ffca24f0ef4a9a835aa2471d84b2a84ae96cf2d9c9895111819659aa885c21d0a2a1a841a191608347068c21f51098bf257ba130c5e904c12c6601d8b188fe31fc49065107a8d6253a00ec77b0c32184c00e510397fa2a8c19e8b8096af0cdc19e8b56a2031d4c8914bb7a6422eda87dc76b063a278a862c2d127fd41f692988fea01f0bcc9f64e2f9c5e13121fcc05f07f138d671a900f20f943061008ac0a17f0edc1d98b98a177104482e50ab809256ea069cc2901a62cfa84bc71b0ce246b4883509587de012a845d233243a49525f4c75117d1414642d84cea09f012481450438b2e10f489b432da3b60cb281aca4d07322a1a814c59307e940863149550a03f11fc39d501b88fe1cca79dcea502ea3caa2dac5b5228d3bde03381688a0318e42804dfd87de37f257ecb0315fa14545264ef382ea3cb271cc65d1c721daa721d3eb06f938d62d185ab203508ee2d2823a8cb714142dc865b0d791cd63a9875b0e6931167f786391fe12b7e524841e8f1b31141ca8ade8bff0b141d7452d892e02a4296878c86f7029c3c685ff06f538be06886170c3e54a25f3c5e917cd384644f95f49ac7538c7ff4197a4de065a6a5c22d00d200ba695d47928362782327c0230c9d119e05484668a5b14b42344d258cb22712622d50315d92e168808b84987f))) (q (ReplayFast.packedGroup 6 0x3e62958d32802703e46a0817326f208dc6b5806d076209cc2d28053006e0f2c11383bd04da09ec6b88d27293a02449da8d2109fe2c6441886bf02d6004c089835b05e633a211bc2370a8e0344699454782e635ac295c17326f2350407c82730076357c1eccc3327550ec60b9838d8a8e09ca14bc1dd13e1097e2c393c0846f05cc6b5825f02e609cc11982571a8208dc12f80f9015e0eec1408c9b0b0e09cc1de8297071a0bdc1ad816b266a324a1c6cc93276a20c469d8ce91a9a1e9c049960a852f35049c482730b4a1afc941425f9a8205cc07c83bb015e0a0464d803b04e6093c12f8dcd1cce169430a8d5e84bf34ec01d8d4d0bce42c43908d64846f03e41dd9473193635c46a0803b1a9a34ec6bb85e707b105ce1288d4104e60ef46998253192605cc11b8d5f2c0e44cc3c98ba91066430c2148d471426251c1839380846f05cc13982531926014c1288d3301f235041de86c3293a28343f98d7082e7094469983bd0bbe08dc19982370bbe094c64982511a6605cc69d8d4101f200ec12f83bb0d12357c0bc8a7d150e0e3454f425f858a1afc6bb93750b1a19048e1423784a60944b03417384a61f240b987b71a5a35042958cc90076320c1c385c1079609cc64986d700a6038406f826d04f6349c6b882510122162c2f48d330b520c1c3fa8d652cce0a5c11b825e852f09cc142822707760ec41de910717260d9414b90f90efe1c6486947f5877a2cac5a9910716b51f260b982f91aee35042958cc904da09ec6938d711a3a35923dbc3bb077a0bb495a46d784da00ec1398c931a4e32d412887a11a661bbc8998d5e82e7094c1288d4104e633a46498d3300a605cc13d86e51ae11b0eb428d528cdf0314245462d806a1eda2f2cd09264d167e3bc9236899313041f384c287c74c2c1f394da876f42f4254436b834e4f7a143c0530bc61b1487b8cc4842b476408d40cf8b1a1fd204ac71b18c1013e2c48647006a14a488c953f0e2e1c4c413883110521ef445985ed042a1fbc862819d0992191c079822b007a0f2c47380cf06d617a4441804f0f92167c479404f809e02543bf40cf8d460edc0a580f3045600f41e58811102a203c40188c703e6229c1f186d7019e167c31a85e5050e18b2306c5850c6e1b0c337860c802702c40378012a12f162484b47c98f92233436b51bf8916122425e93eaa263086472549e5835a2792294c529272d19d62c48675237e0f82039c0e100661e743d38073001644c296ec40b08754a46314828ea4ff04641ca82e4a4bf0b94171832f252148e61aa86eaa45b0bbc9f442378fa608da8fed2c126aa04fc339516780464bca339c20b0ce544ce01b934e940f0064503473d82661cf226dc57109b5337e1058cde92b7082c4ad4eb98ec24b7253fc42b24bd2716021927e86eb0cbc4e241ad835a29fa030c0611e7104260848374993b07441058c9c876b392475c436386c60ed256bc38715ad4156162961698ff278482a433b8b220cea158c23105612db6a458b6c8afb15f463f4b0f807e2c3a83bc0452c9525de0118976936348e44d849fda21e27f226dc56909b533de11896d696c716c467b4a1d8b2a5622386ca7516c5154e2a993fc836b06d43868a1c9e6b1b2c5f742df86920b7a77cc3590dd53b5e87b85e29d9b51942444e0b8bba3b5a669c7750ee23102593d1fd137123f67668e0b1df206fc79a4317843e0c5a470c2212265176634585d90dd5219631884ab10ca2c9c49a80d5094e16e420a85b111fa15d4246835516f207e4103818f1532307cab18c3d19a62bfc08c839b1e363c8413683af06ba238478a4cd383f2080406289d0980705d454c486591fa21944a8d0771875219631884ab03f208044a889350c6212ac0fc8207031e2c9c19788fd094e0fdc20892e9185e16e42b7856517e246b440e88651806334c57f8c3b15320da45bc4c03a45a2e9a593c9350c62129c2d885bd04ad24d631884ab01aa081c0fc84a7082a23f42ba8935008600bc045824f22cd24d69c78c0301a22c9c49a9376964f18c425385b90b622c9a978cfdf0b0e3ed2601c6310956035410381f9094e105447e824f18064bc4a014c038c62129c20a84ab03f2093c10380d518064bc60c8857513ad300e47e8631094e1054255824f25e24e3c20892c125be159499d85b12306080429a90ee97ff2ffc3bc877318c12ffe5ff877118054e761a99402a5e315949788484a71f18c425580d5040e07e4253841111fa093c2de856f0aca15d4af489c926d74ba49b1c8e31f294bc602192f0a6b70c0c09392c0a68b1c6c8a3533fa3065924301531980720f9441887bd1632004408d47e580a600dc2c593b50b4a209cb1e937f09fe3484861863704361f945d2528b8bd2068292fc495280148ae2c3922aa27f3354985513da27e384a894c6cd02f2465284fd25f2251386e14b80128b4f11b4981407b83c2169c70d807aa07b01549a29328a0770384a094b35912a22a459a503781c24eb2731c20103f207626edd11f1cc64aea5dec9b91fb92c06a5c84ae923b521cb0785e082c7058c1924737a77e19b20a9c827106220a4861879d02a51b962c584fe8417082c295c0af01f1082e105824f123a1b94295820b206e1d7c10184e907ce1cdc299875f0ed208343ab894509561fcca6d873317792476295820b0ed2083423d873720a6) (q (ReplayFast.packedGroup 6 0x39542a595d51a31362669e91649afb35ac6bc803b1a5235f486c8e0e9afb00ec8b28827105a20cc43c8d77a69a35d6af38e089ae320146604d6b9af200ec6948429272e35ac4168e6910f2579c72f4d6b9af200ec69493970cee20b49b78e569acb4d344028e45086a32b26afc4d52c0135661fe80551979354e2a6854b108243d441a88271c0e0ff233bc54b0ced22462c69397228620a42af88909a9b069c9704d3da25e4d3233bc677272d34a613e8d790c4a242c13d827108f2332c6a18d291a7a359c2c680911a8f071458c48058a9a152cae04295852a1bcc4024d458fe609941404d4184f6077a69dd217095918ee00a801f0c7534ce95494a1185534b61108117234e457a0d2c1350349349e10f95808daf045c041807d0dad348609a94269a2f404403b41d7826647740ac917b04420e9c09281d69a1338cc8c1459fa522453c2cf4ce99c460154a284cd18eee36248984cc984da476a65fc24f213532ee57e8f94996b3bc40e08ff8994b187cab74c99848e4ebc0454c939dda4edc7d64013802635f2116c01304590e7e009839e9923004c6ba4c8d80265ae2641c01319213186009910a987f004c9684c33802644225c9c01321f52b7e0098ade8cbb004c32e4b5b80264ec25abc0131c712d4e0099526966f004cb574aef80262bba1e4c013079112d600984b49657004cb104ac3802641da557c0132cf929c6009952094cb004c924424b8026092a524c0132b652866009958c9423004cad24a0d802657da2fdc0130bf5278e0098d8e93a7004ca3b49c1802654722fcc0130bf1119600984649347004c9e949a1802647da4cdc0132239265e00992d2932b004c812498b802645da4bfc013235d25f6009897c92db004c838496780263342412c01310490096009802492bf004c52449378026278a489c01313a523de00989c091e7004c4d148e780262682459c0131335197e009865e914f004c4cb48a58026265244ec0131315226e009897e820f004c0834899802625b2449c01312cd2236009895e9023004c47b476b80261daa108c0130421203e3f982808feb015427f46af802654cc01386ae8f93004c648826a8f6f2844760476981aa3ac23b2d4fb18b11d7e10b821914311d5e532833114e11cce5ab961c8e331bb42ed88128df3004c64892d28daf004c1108dfa8d870e9c4f9468985be540409342b380320acc9fa4575883e15d401745e58d8a2aba2e5c0cd01962b0c59b8bc48b535504b674585897a122a2a3c1c1263114ae00987510eb21d841c1931a8a2b374c88a91b4877b19ec71943bba40e05846a543b18d8a3cba1c6c0050bc90b1e994936d0a2a2e5a14bc049190d09d616382d31e2d09ce02480450915082e1dc888c841344e4b238f9483f7169437c417380fa020c69840f9886a244a03acde51425004e03a820b02e603e400982090ebe0eec3b4875703f60ef43b2819109da04ec09a8dc9171e412c13d8d4480eb082c07c817300ea004c139823323c6271412b420b82e603e498e417382e6093c105420d8126179c94a420b9926004c03a84ed19d208240fd8d5f031e300a101d2791b8105ce1278c9302e6082c67480f91ad609cc6bb82871abd05ce6648d7701f235ac2c282730b4a05cc00982270ebe1d5c649820d1ae2080c6a987331aca1c6c13a846d1a9a0f3c2f385631ab24d0c6968647225509d603a8c24840700cc101420d999201d400995bb0d862892101c639206d05ce009807507e6307a07cc075002605cc07c8d532daa35c207cc4b102e6094c07c8075077607ec1018cc91ae21b0c13d8d3b2aca0a5a0b9c25302e603e42e08075002633246a98c93000e1314261846d091a35946a68093219a179c42490f50f4e226c05b88e52d6a13b46bb4173841a1da425883b1095603e41dd8c9b1992324c69391630f4e22946648075002607ec1018d65191a35dc27681d92d6a2bfa07cc01300ea1d7c3ab8da325da4bac6c68d711aca353461a85211ab2139c6bb901b0e36227203ac0f904a2004c03a81731aa6082c0fd82031ad614ac6b8827904ea076c4a240f980ea082c00982090eae07ec3b280f9084e10cc3768d5f0322144497340f980ea082c0098273071a10946af8aa71926351c0298d1700ee1e4c41990c3128e284c6ac934301f114ae13e8075999214ac139805300661fcc2d482510a8e038403a879d113235ac13985a517ba35c22d4c52b00da05cc00982090eca16a421285df0a22357cb0386c3219516a6295806d071914ae295854782e6354a295c01304e60eec2958425084e32ec2d287f3197e160c31c85cb234a224c64c889f19364704652452b841a1da40b984ad07630f8c009427584e616945ee8893113e47046a6423780a649620eec4fd0bc905ce3f981730026108c217843104e608cc12b8d5f04e60ef46b58d711926351c2c1805303ba33a468b81750bc64e0c8ca87990d7e1ee49fb835a83bb35ac13985a51abe004c49b84ed1a5a449c6bb8237058a09d20b9c013041210c40fd9607031e0d4c10587f302e60eec0fd820303ba30fc0f68d3a82e707ec00984310412063c27687f3002610c4b0381fb0412063c49b8353085e1d7c10183b102e613da1d8c75f0eae1cca11bc6c51aed05ce1049135224d044e03e8083005d03e61398d2d060e34ca009c1731ad603e412780131925) (ReplayFast.packedGroup 6 0x15242058c350a921294205c53d0816242c6658411007607bc3a5854b0a62131426087f3189e2c3462c8bfd080a17d48b2882d10f218f46898d010a8214fa31ecccb03de1d2c0e081bf1c1214fe29f8ada8beb102c31e8cca8a6317d422785308c7b346c0e08e608beb14f420883db0832199c3a38743091247ec302861f29e217d431e8c7d181e236c391463d83de1d2c90f84190cce07bc3a587470e86304c45687228beb07bc3a589f9163e561c579453d88163504485853d0bea12f420883db0a9212242278c348beb14f4205841107b607bc3a581e703e21d0c2a581df070e313c5178bfd078a208440f87b11162307c2028c590c7a4c1c31f453d8a9215346338531ac02102c20883db09aa13c2205c5f5081610640f7874b0a9613ac8fd87010a5e14c4b39875903fe4b2c6278b1b18ea2f849328393147631cc302853c8beb17d42a48c348beb1524252c54d18ce242c25e8c568817242c20c854909d625ac20584950a1614343ac81ff0a66315c25e8c34881717d420c84eb12d644542a68549188e2ebc63389bd25fe33b45ed84a5081630fa252c4190b2224ca205c54d083213ac4b5854918ce4bfc5ed8c4708ae33b44de9115175e1294206840b1dfa1f04b1387fe92d715242a59601189e113c637493388321534a1f868b0d221ffe5c38c6b0ffe31b22fac933083213ac20c890b08de17d472d859508220f6c2a4854b279e0344398872923721fcc0118497143a266c61684190e621a542a592ff17122ec45f0896b18151cb639684189267106442acd95215e1cb62a4854b09d64bfc88a8c6e8bef017c960453f9996104401d8d888a77165439686130e523182208cd4310aa309c20c854d0a92152c2cc853b0a7e17dc61a8c29185e26a4a1481ab1c2627840ec8411297517de72684190846370cb0084bd2c0514fe29d841d08da393420c8dc32c0514f6ac38c0a8a77332c29f846d0a7a17dc23684791a26346c68195cf108a218443788790a823c6c20c85990a92152c273853b1a16343c3888b17099a145c67986410d7e38822fbc46d083216642a4854b1266323c6898d030862139cae78aff1a1e342c42281c510c221bc43c8f1b0bee133428b853b19e6190435f87111c4124ce236853d8832139c1f38aff0382390470f853d2b9514fe20c859919964fcc58e8423085e24cc273853f191e328c65695dd10ed14fe29f8cb71c0a331eaf08dfe996f201460e88392bc638f229fc033083216642a4854b1a1e340468c8d131a1620149cc8b17107215643208cf310de21e489485170a7e33e435f871105d61a62499cccb163a10642cc93f31996108c20c854d0a92152c2738933191e344c6858d0f1a02071458b8da91e3633cc07782ef245a190c97f8c6e963b10642cc93f30a92152c1fa84e700322bfc4998c8f1a26342c68781c51e362c5c67982ef0cb248b415f92ff222a30b258bc54d0a9203ec2fb8da910be3404421841d2b9e340a499c1c11c9e32dcaf08e4090ab309c665892f1262215449181c115fe332c49181c1083216642a685490a962c5c4998b1d163610146fe485590aa248a65eccbd125921560dc8931198e21d442a4cc78832216cae588fa997b578447dc4e711f515062a481c50e421502645c677100a35fc1268c9e984f350c276841890ef4d344028cbc8ca313ac20c45f38ca203ec9b945a79a7a4f2a2c6c5f31119106620c8c2710ee331c6948ce50b1a242c6bc8cdd19c2572466c841d19ae57cc60e8ce30b4e322a43bc4191a52309c6728d7910ee336c6de8ce0984f35846138d791b2221a487a858d121634a46ac841d1a9e575c6b94d599af257cc6a44c27921616344238d6c983b152c0ba9365100926ee0638183030e22ca43bc4e90b1b350c6b38d291ae635e42c695e710f220b41ee483f806e00f46474419921620fc6bc8419007616241f28c1d105920fe41f8d4310ee11b46a7487790da20fc20c8d791376385caf5885f10ee579c70f49bb9a86152c236841d1376313c286850b03fe4ab2505c5930b6617824ddc46d2b8520fe6bc883f083121b62a495fc907f15348668c1d108919de2a6854b141510666948e571a5210646fb8d7910da383c33b8cc12be639a42d3883e8cef34a420c8df710da383c6bc854d0a96015433b83fd1c4a20e4236886f0a2e146436281751cd24d5c68d486d9a5210646fb841d107f389433bc0931a5210646fb8d790a9a1524223884510c221e4af589bb1c8d10664368d291af2163401d8e570cee20fc7348e25184e383c20c8d9f1c8d309e6948d790cee39a42a59397104e20b4419886f100a145c66086c911cb09546e744198a9a15242d8849508321354613486d9a5221b44728df7007635ac7078e571a5235e433b93971cd2209c21a88331ae123966948d79084610bc7078e692be6395a436cd790a962394211842f086235846ac8d750d8a145c434886d106621dc6bb4d758a9a152c7068cbd00aa0ff441c886f09d236326acc54d0a9635d441c8d7d1ab238326bec54b0d8a4d3428b95f91bfd35d62a5886110de57ac28b86c51c8923966a18d7d085235e401d9165105a21e46ba803b22ca20ac44f8827106635e46be84350a9a152c1fd88050aba239465b4d7d9af215342a58d7d1bea00ec6b591651c1a209c4158833113e0fec2ae88e51cbd35f66be8d429b1b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15e621396548aab0e1ca5581f917b249c4a7590cb2a72530c43f91ed23e5034e397865905de0e8c15e872b0316264c5c98d950aaa0f8c0c9806d01122de45128c3b01a62fc48c987be8aab0bbc1d1872f0266088c357418b84f2166432c82ef07460b0400c823113c2596c0138e3f0aaa1cbc35782bd21be445401094e70ec2153408281330af210f49ea818b044515e62cc865904622784264455587ea1324243454d8cb20bbc1d182bd1b2a16643978133046215344f082530d5e4274111454d8cb20bbc1d182bd0e561cbc6ca8993172626541f3960d21be44547838415920a3e52134c459090d096ea7992d7067e27aa099c3ad026505ee11890d708a20fd427841338d221a1c32c8133214a077c17890af1b2a1cf427584ed216e445464b81df027a49ac8b0825b003e429439e910124c206e41188711048a093c128826904ca15fc8ea840f082a12241d5817a84b708c412d4269846239642df82690afd04ce9008d950266437c16784f0826719641758133192d0eae09a92e882f7536c260908d1e0a41fc6d99078826704cc11083ab24c2597472e817b233a22cc009803f13ba01741954295a33a597472e86d681df03bc14a420b81de082a027c0ef009d152e0778ae08a9303bc634436381de0d8a2a0c0ef22a514f607794888a6303bc988451981de222a266c0ef0f9507ce07781f2894b03bc3c7449d81de1d3223bc0ef11111136397872b0ed51126057932e888b0eac57c44199bb24fd2208c77b0df9102e7268221031e076410086d682a7014c2d281528807016c96043fd89d245cc29943fb96fa112457b41f181722b0a0f7c591114e15fa0f3c5b11af61282077cd6103de03bc01e81e70a9605d428c886f105a0f942c5840b04fa35ca0f3cc951216094c20581e704fe05ac6b680ef03de00f42a593d111b9079e0f38d4883df03bc0f3840b083207bc6ef88f90b3211ec9f98ca309ce331a0f7cd4301de102c20c859903e207bc2138cbc83df106420589230b3215346d1921d0822242448095cd27f103be0f3840b083203bc0f7893119fa34042cc81f1884638520f7cc2701df106407784eb03de079c68095ed01de357c0f38d011262152c25e8405189d07be2a4854b185e30d426a80ef83ce102c2a4854b03de24c46858d0101de09fc0b581f10a320014828886881df07bc685883f191e03bc68c81f102f2094467c40ef83de323c41f8d0b03e203bc0bc8cf884ff10ac02f940281df10642a4854b276a209c861885b099e17cc0778cf322ba0c1418c853c84ef16442d8935c849b045c4eb41f18a9609dc28c41ef921607c40f3854b1ada35246ad84290b62093464a803704ee146428b81790d7e07bc9b888611ae620b48b242778a92152c434886f10b620b425284cc849b079c6a4842908160114126825500be4e6c4ad8117030a12744cb41f1881601140f381f11a92242c215805f049a0fe44ad8117030a2f62126c1e71a9210ac2fb41f1992a161c2a5803707ca209c416885b10de14640bc81ef883215242a58d5b1a6a133c2f980ef1a5e3654396915c83cf09dc6ad81e7083213ac67541e783de079c2d38d6c83df100c6a141e78806079c0f781f1089a210441a853083e3102c0f381ef08e207c41268833104e09fc41b88430a9a152445d8557088909feb1d8e24849b102c0f381ef08e215342a4854b100a19dc1fe83fb001600042aa83e5104e43d42238ca7049a360a0f7c1e703e2100c49789090b1607bc1ee8827106619dc126892083e3100c205854d0a92152c23e8477125e24040f885570aaa111487183fa83e315342a4854b1176354c1fe800b088d079e20c81e703e2195c13f89090fe614fe2a087310a7e008c4ef45418af24ddc2ac453f873e1ca4446427f883207c432b840b0a8214fc13f802313be15642b785af26ee396c394876a8ab3277c2c893710b1a15fa29fc1e71cae07c42a5853f198209346c58677107221bc3288d1b0a3205dc472453f83ce395c29f81f08a8307c40f384350fe6395c660853f8ca2307468d41f183ce09dc29f41e784a6170420182770832079c6f48ded193e13ac60e8cfc83cf07bc13b858b03ce0f74413883310da35920f7c403125e24b42c595bf1009079e20580af03de1d2c0f381f10e86308451087b30c7d14fe205827d1c8d1136205847d08e237dcaeb8de2880709dc2018411883216642058e1511f5100e20c8277080610c447d4403883209dc27684e71a1638f460e8cac84ef102c20c84c704ee100c2cc88f509da11ec68793f3196e32c2201c277082237b213bc4110816152c201885d106a21ac33b853f04ee24bc67e8d7f183a327c28c934d007e01740b58df5086a022a13bc40310ba20d420584190b3209dc423847b27e621da13bc4030a7e217441a885f1086102c4988c1d125a09dc23a9303269a24aa13bc40b12461534480844d27f2243413b89088a7f217441a8411083213b4298d34d191637d2201c4110a9a15242a595cb0be6133c266800d01de157c3208403107a20e43c8886f081610642a585170a6233f44988cf30b32211c23d8d1927e61b346478cf922ba0bac5b483050a7b2e946774531883213b442a8da4882315342a4854b0a62133c2668005082114c62a6854b10ba218441a882d07f60ff42aa8e06894b15641f24411801a15649be83fc8817) (q (ReplayFast.packedGroup 6 0x10c41f38043004613b427482ad075611d485e96ad295618bc1578143286e4d648a0880e855f05ec21884270046010c23a84ed07da13a485e94c129560eac1f3813f055e56f43b3880e88eb008c021817b0862109c1f684ed09d20eac1f3812d0202394ca65880e8757129c1db810129710ab603f8129115a0eda0bdc2ad098a05ea156c475125605ec23682ad0bee010c04583ab1f5d11d60bd847b1db90eae23d846d091a3e8c889892b00460a041e48f1b2a261f2a156c92b00460ab44f094c702f6125c26d8e150c5e126c3a9876108ea13b4274944523d6142c2f2907320de0eac4dc45e589d213b42f289b907563ea22f2d07520b241b42f2906a88eb077c89642ad82f60fc4262417b80460ab44c9847502f60fc4490417b808648744f08def02f613cc26f84d7217a5b620bdd21d1bde1d8427494b902f6040488b8b0e88eb0ab44c9802308ea24862aa892e88eb010c23a8def1242129c8cf84f309b224d49a54993855a24ac021802309da139c2cc9309243a37bc32b8935269605ec3b084ab1326022c9ce880882f745fc0bd4993804657648cf93df06d605844b5d261179d0ab615683f1183d24ce38d8c5c890f2b941818b78855b010c1fa848708a6008c499807d005e25ac276899f08a2139c0ef844f1256091c127925d29321abc08782ad13262d547c449938d0e2de47c48ad91f5524ce011804307ea121c229845112d6139c1b5808b138a0164a55867b126525ae011848700860fd4497893108a61144274836b04a6093c37589339e0e3ea2498c07d1159121e02183f51256121a497c253049e2422495c0430046165c71687f31b46529c4958def04e2093c045892d9012341c25596d9292e2782495ce2d1f4a1fcc98549239e36418c77f905b1cda417c2a6c0390a9924866f784ab109a4b02486d1db16d9195eacb84a90cae1964860490986062422485cc830501242679b86eb26192406b2489b291f71144acb48f9858a0cca47ac5910bc123ce78d8f8905923dca2fbc05f0bed23a626184c508a612ba32fd0bd0cbd239631480cb216a48ec1464809909a4b22106c0330b0608323ecc1790d920c1c1a2880710121fbc3cd87d9269d23863758e8691bb53949da44cd899a1fa414647b79d821edc55048db900212b245dc1df1cde2c32456cc9113ad021603f80851a61222e124860e9113255c57948778ea21d643b092d911e51e963dd87a48a0300cc2c185008edf16945ee923d238119a634e86f30cd21dbc23b93f090db11b4a51486b8982068a434c1cf03a6084242fc03d28312176431940c8eef09b430145e3a2d6226a2a7c7770ee6320202bc0570a9e178a330c2bb0cc20afa42dc76b06e223ca16cc2d91e5921560e28b0c90a706fc586484383822c3241fc227252920de021805f11c2271241ac2ed282d1f3e44d895f08751e1e32d84ee8a2f26bc28b4507811245ca04fc7cf2962027a158cc51162a12cc516409f84f2045c3e78847058a177c28382b107ce1e1c527813f0142027c04e8251100a3f6ca06905b20d2419c83190330d92425a402d481249e382a158c2b107c51ffe8ed83268fb704dc28542b184f2164c42387cf084a0944023830305fa0ac423a80a1149d1f3e3e7884725d61e941aa8047022e1eec3b08753264a4ce23e7c2792616368c39d88471aae30f23ddc4a709562d8c0b090bc8f4b164ca68920b0bc11e1e12893388eff430c3f787db258d08563d287bb0382085208ac1151db6094c218847b26121bac1048279262504567168f9b0f9e1e1c2738f9d1f2e1c6c2368f8f012602bc69b825308621e1c2738f9d1e3200e43758209022a0894581411584a60824375846d1f1e0f3c21882471e86089c7cc8e2d0086022c0268a9d11d23104581877f2b5e04545bc47cf8862307a3c3cf19015e1f3c2798d370b324fcc2368043086200e412387ff011601347c783cf0bce024c7c98f971e8603d460382270f0d1ffe0b58f8f00723e4c7cb80f50542333a2a6c0f50a991f3e7168f9a8f9700e49a347bf807207042a6453f8a7e19fca4247b3a71a388a3c7c1170aca15bc991474d84f62b923a5d44f21e22e5a3a3c6db0bf207ba3a1c03b006e39c239ec64705a254fa398ce931ca23a12396d2bb047e376a394d0910e3a424a391c0c525d91bf63d6926082c708f40b146d7a4ae460a357c1f51c0119de08b905d0b62214a0eec5a303b9197e23684ae8ca31d4c3b087ce8c7b13bc32f8acc8b73113456e44178b72105c503802e8bef01642574511895a081c28845f5ad8234ea205c135081517ce71b86988b4f005c00f8c91011516360bb8eb68af301144dd96288aab337c8fe454d85421e7c9a3441593f228fc522418b808a08f40b3911f116637620bdd42f2805034e00c8017003e009c641916727d10066398801907463654820401981a6196417783a3057a062c22683210b321cbc395899304622e4c86f91150a9a0b0401080270032105425882570af252ac0fc8bd91e0e05ea20ac65905de0e8c15e818b089a0c84397872b1726153412b855502f7034c32c82ef07460af40c5844d0b321cbc395899304623cfc5c982c10032437c6ca826d23b611440bd960d0829155632c82ef07460af40c5844d0af201b406985990e5e1cac4c982311e7e2e4c86f9115058200840138019026615549f984511991) (ReplayFast.packedGroup 6 0x440c31286eb09da3e5478c858d02ea3ad431c8c588af715ec2768c1f134e440c7c845c78bbe307a2bdd10d183d157e3968dd28a2f12c4a6d83e309010f662c383d889b7032c10f87792b0a441c40c85c1229a15ec12b44d38c521ea43d8914d116a234c94844d1982a526c534833f1571118e73a86b51739111e140880f26e10ff6592834314a90dce1e291f32a3d09560a081392205079eb0e87330ead077622884c48037006c00b80151d61023e04781f2836745ac3e740eda27a43ba038c26506fd00c61aa8b06803b10940f34003800203b408184ed000500264288008800700c47788031003a01c40d98ee70c8a12c4003848d000a3ba40ee8ee1092a3b8c0018eea83670004076837280e303b4000848d003a06cc0188e81000a39f41b98e7b00e239dc86e8be304a901c6246849500e10dce27481028063000424680ed003a06cc081800500663aa4752803108463a8474c90dd1072218412a84e91d3d095632284fd09a100c60768001091a00740d9810300663aa475190ab1d4e1c6c27494cd1d3e4c140188e9b08da30920d9c4b102061704436800709d23aa474d8ea300623a7a038ce831cf201c473f40958306061c10840719cf600c63228003800a000c29084d321aa111a00ec09501da040c00084e9003a3a7474f8ea300625154a668ea5183e273c61a85211d3611cc4c98ea6806303b404a801d1d46040c01890291d5239c451280b315fe55dc61e871b0e3e4ea4753401d944a00cc000810309d23b9c7748ef10c8a1afc002851709fa3b840d985b1006240a44d48eeb00e22a6412889d92cea0ff44dc801d11e106ce77c8a2500e22a6204ac0ed0206000427480050d7e0f9c0d980331dca3b9c7788ee91dd6191428b84fd1dc21094a668eed0fe64c1404a8eee836703b408183e7000213a400280310d7e3aa474f8ea11d46191428b89b509fa3a642128409299a36c462b85211d364d6474789830fe63a9a04ac6390129040e3a18e9700663b7a076c24f01da00040d980ff02060dcc96f8431097a10d48c1812d278a1a0412a4373800204a40d9c463022e06cc12780ed000200c485e84db0abe06140c083732cea496c37585c700be12546e586f90c06176c33b45c781da093c1b9925b0062118c00084db022e42f42af8931095d0dce01884630002136c08b90bd01da093c2af889d039e06cc343867b09d61a2c27689e12c6609542e3888d1b960dcc25785fd1ab9171e08b84ed09d6460c2e3455f822e42f40a18c8d011600bc21584350dd651bc2ec84af09d619ec22f88c506f225f226dc25309b600c408b81b3049e00048c186eb0d0e157c27584ed04aa171e03e89311b62122447f455f826a000226dc031022e42f423181b3049e03b4000814304a6091c8c186eb2c9213ac345867b23be136c21584bd28ba12bc480845f1c55136e375867b0d165924045805f0bee2404267d1a10501118e12787f8824f324409341b38fe606cc12780ed0062118c045811711da17dc23784c488c706cc09d800084ab25a47dd41b381da00040d9825502524b7a201c77b0c321daa12ac4bd04a906ce12780ed000200c40d9825487f3060420142558fe613120d9c117217a11bc25e8255095e17dc1299651011600bcab18135113a06cc0d883af079307b48964255822e1d843a9862f0c621f0412986e6846342f401784db095503b60768117000200c42ef8081049e2c1c8869183278a13ac2768db1086e101c3e0893928ba3ac46ec80ff0fe613dcb17848b08c503b60008031022e03b406b884d011503b608b823100be0fe404580ed079222b4345892c8463045c256849b0ec21d4c317863104aa1c62076c6eb022e095492d84ab095a169c02f96511b9603b48bf808a81cf1fb476d4001a19e039c3f993330bca32fc84d80e708661bac21384312d8a1afc273800081cf32fc99985e5213601b4002800300621afc2e391830dd61c9c2cc84e70d0e0fd43e5892f00723bac4cf8de11186266c258846d0a5e3b8c29095b710922114420879110c21e146788c31099e3b642af86490c9a13ec27e82310cd2091c41b805f15be3b543b690f30b921054073820a9337267c46185c713361c9a4cfd3330bca32fc2e386eb125e00e477584e70f9600c42cc83f5230611cc297899f1dc524be99985e5197e171c37584e70f9600c42cc83f523063ca449784730a5e3c844cfc521186924be2e38727118624bc4cdd6c5132718e461c492f8b8e1c9c2c193330bca426c65f86eb1e523b2c78c80310b320fd427387cb000a11b479082a1111e091cb168f128b8f094c84d400180021c9c3e588c30cd213f42c186390b46171c200492ba8aa18bc31887c08cbf045c261865f09892486213934a91873bbc01c8f2c8f973c9401c8ee68e4f3cac01c8eec8cd33b8401c8f1e8bcb3b7c01c8f1c8aab168c94144db8152084226cc6b11b09129e33d89e111190f3e9748f9485a319a4441404f85a2013a106c3cf041911d63b9912511850ab69c991d282f71554600922680b301640bd8431098505ee02c83e31f4901660bd8089055a05ec1f6842708620f9c2198043004611d424d8207040201644978247049e139c32b867b0d1e460c2918db115824d64744449b89524284256447582f63ea401180430862109c1f68f07055f1c9c5ba84d92d590ab60bd83ed084e))) (q (ReplayFast.packedGroup 6 0x39d42838135027619541288a1e958f0bc472446558d3207b432a838095831f042fc9264957f0944b0645a9897a16a228fd16d0a3e392a550c6a119a129f655489a1156929c69748c1f1a9a12046ce848a94d353742388438949f077cb2e8e5d09e210940358023008e371a51fd5b114bd27ee10f821913f5268631389a094770334510c6272296482242fc85f1e39287631489a18eea18fa3dfc0f50f7d1ba635894f68807496c3749675080646aa491c0c51e15219659b81e08ed3035c3b48e628eab3d3c7508fef206e3fca05ac7f3016903461278754816b55941278865016a0344276835906a645ec6d1840b09ce16547178117035e392434c91c71aa2195413d838103da248c4dc8ac91449219605a80d109da368c717811714421b8434389a114e206bc432930b04f623bc50e4a21944202d406884e72d7e13b42ca8c1f16f2187c724827b1bd5288605a80d109da368c7178117182e0bd434a8683035e28749858c1f10ca322250ece6d15fd281e0f680588caf010c2ca931709da045c6f789351302195c6d3841e93bf3f6c74e8f231fc63f7c1438f4c93bb34c41c149d9950e1fc453e49bb8b4a4a0a340c6811371267e2c984252afd23d6259912083df07bc36f88f4821f055c087498ba726234cacb498180862b2a489d34b22e6262a33ec9e1100252aa2accf191d0a3c4c8998f268a7f1fcc48982510b2214fc4c085590ade16bc2d885d50b66276413e86c30cfa11cc27684e707e6142c13d82711e62267c5d488fc933f291c65d467d84fa14fc48989810ab217544cf89bb09061b0c4ec85b30b6215bc12885910b822774013845708a609ec33e90ef05e256c44318ba911923e2233ed4c325664c2c33e49dd84fa244c4c08559137616c42d785ad0ade14fc2c889dd187e1354288958e93bb244c4c08559137627644ee84f104a609f448989810ab216cc2b782510b2209ec025827105f65264a1149dd8baa16c42d68141025e5ab4974969e93b3244c12889cf827626f612981929377244c4c085590b6615bc29f82510b2211e423e846f04a609c44de9553137526f6ad88f3105e2012a4ddc53f133e244c4c0855908fa1754361827b298612c412885c10cfb2ea47c48f971db62b1c0e28abf22de2bb22acd3710cfa1562489c27b122526d609a8c52852b04d414a49138fe6267c15686df0db6244c01185d504a2164440949af866626a61fd8f88933f187c29f499b83c2437c95d941c93272b8c4a3477f860e1dfc8704137826e476c70145c98fe61722281c21d0a06392a4bbc4d3249525be0658217241a0e644b4c82109b61ec494f492fa29a498c14646ab803e117c22c886a8ccb1aac332426b8aee0ad41354709830e088a382c7050e12342237bc19d0dee1502476d2df258232343714011a39a20c43d381bf2c1600448e545f78b4a168c809408b811617dc26143fd87fa2bd2470ce6b1cc90af679982bc91a716c49b846138c264982461c1b7004922d633386c911c122763758b8e8b5316a4a554899a5360f9c5bf487184a22f92152c2a505c50b5ea108f908593456416b82c88a4b4834438852483e3237c942828c83ab0e9c57c41d1826a269a0d4c39d054e0b7ca808163008a34c4b0c89dc82f715bc82b40bb848a02e40ea80231586031405d84b103aa04d4057832f02f60d3c1aa84c1098a12342ef81f104de06a43868a2f1e8a2ff453983bf10421ec49258bf51f4105ee06280b90176075401181d1026a011409f92671d6205ec1ad96ab165907c637e9562839b1304261847b087502ee05d825103aa008c09a81cd069e093c05c8ac3266e3f6a0e6c1d503a2499c01181cd03e222648a441f1826a04fc1ad80bb04a2075401180b9158610f47d2826f04fa06a4aba8b7c8177093c0ea8251004602ec0f8843c817701140e881cd03aa0944933813f004604d444e8eb10176307a44ec023004a4c2cb5690bd12563962430d30b07c610e231dc1170c75216e068828080271964009418f826a08840c78d2d017e5012231d2bd24290cae231832a90a3125424448498aee380c2fc484188a612f42424839932a0ab2387c70f0ed51d5eb298e428d6b15a435a439b8e1636b214ec39b053905960b295fa86270c4c3ab457d8aee15f22f2d3330bc901c638580708a9f1de42a7483780324be23fcc7ad02650ace01382b2805700ac503478f869a1e3a3f6cecf09890f7e37583de8f970f3481e454b8c6e152a3c8c02316a11d5e1a6932a8a5b17e4296474380462e12399c0231e0112de01184b68e5b0b1479e457d8ad215f2393c22f16a51b9e4b7832110b50b5e16582d71e2d0b267978f870592456235ac5770cb24aba340c11709624c2c227868107e218742404681889e571c6e296d107e6030c2414677a63e3e6a334c1f7040e2842326c977010b02148b94649874e3b4230cc5a3110917f605986092329176e1d487ad2ae5174e3d6873a8b93174c982458d896210f408b84b10192010c60f94db084e022424d857bacb23e5224dd36107da0aba064c0c92946307c37584ed0862064c0eccaa71545032660f85df160e171c2bd8c1f0c4a1bac8c184ed0b1a109c08b930529b62e0424d80c9040207e49648aa3220601b42768f19023228bc58681db03b20e1c0578bff241e2ff22c6c5c70dd613b40c98aa30b8e1bac27681930af6) (q (ReplayFast.packedGroup 6 0x8c03f8e9502f22a8c061802f08122fe2216c26f06750ef67248bcf147d086619d826f066a031c1de833b04a610e415685910bc201fc12886671f1223249d98219013a011456389e4877b0cec13783350b6216442f0842d004601fc1288f891f2253c48bc91d30e8620145638201154e2a8c2d48bf8818f0cec00f83350b22139c4cf8023008e0ef4063872309da597472e825300fe09441248a4f00d607d401785f308c3250c47140c7808e008c00f833500fe09442c880c707ce584c1248460877b09447ca8335133e007c27380230676011c6c0807f1e0d0cee19d83bd09da094c03f825103be2a8c45d8b0d11fa05e476943bd877a0cec19a807f04a24d842bd43bd866a0cec1298023003e16441de856f0b62471caaa8cf4877b094c19a807f04a216442f08439080a21c4a6d88e31f210cee19a807f04a2164419d8ac703be171c7ca8f1904a63a4c0ba83bd07ce23f452645c78b220cd4011801f00fe094412483bd07ce0fccb098461a9322ea219dc3bd07ce13b419d43bd8a7e122a19dc33504a20bec15641db8fe647c200fc01f00fe094c0ed843907ce0ef419a9658805315bc01484611b55076e19a833b0efa0cd419d82ad005216449c982492c260ef403f825111ce4d442e392e9175257a4ad882a703ee20dc1788fa903b623222e3c3bd00fe007c19a92b317510cee01380290b220cd49c982492c260ef403f82510d2a0cec4738703058228fa19dc07f077a1a5419a89950b220924b09802904a2297cad890a9067508665268a9b152e2a1c54f82190b8e334c81a86ca8b8f072c54b8a87153e06fc0e08474877b0ef41288f95003e00a419a807f0b8e17ec78383e70b22584c2738c3e8bf701fc129801f00520cd42c884392c2614fc53845c7803e094c2e38439183d171e12882531d26126e7ca807f09da3c640ba8aa2877b09447ca801f0052009c00b833500fe5ab499e94d304a6126c21c401f866a01fc12885910b62267c2f0853f003e10141de8f9526c2129e05e8840877b0cd42c885b1003e01fc1288029127209242bf86592b620ef222ec6a319a1007e19a801f0eba21c41fb807f04a2199c2e088e31f224b5c4f58a732b16147c41086a3109e2ee45d78c2b141d0ef63418a5e866b08bc34781170bbe0cd422e8c1e866b1a3c2ef8253066a027403f83bd06661b7c36d85f90aee045c25384b10baa177c2c8887118fe4c2a1dec1170779129e34784a6897f0e9c14044a7845e045c19a85d50492094c2ef853f0db61b7c03f82510b221c642fc84a70b8e11743db84bf09e20fcc9518333013b094404e44bf908e13c222ec6df04a21b6c2ea87190d0e09242ef853f00fe2b0413c80bd018a011422e82391bb226ba253c6df0db6045c12885d50e3217e4343822f066a092412985df0a7e139c27587b7098a122413c80c511c2266c03881ec845f175436d86df04a208bc2fd871888bb17ec12885911b360d7c0ff924f06750f2606589651a4e24bc40c43358bbe01fc54c42a38c5e117204ece9316c23e5203fc251137a094c03f859104920cd430790af0db604d404e826f022e09448b985d521fa0a8c44688930e0a09e434783c885470a8c03f8335094e13ac59444a78eb6045c2c884a6854712fc3ad83350b2201fc04e82490c1e42bc08b826f04f20a8c25384c285471d6c08b8591094e13ac36d86df04a230cc98590ad054512fe19a859100fe027412485d50c1e42bc1289173022e04d413790fd23ae1b6c36f8747112612bc13c84c309434c2c1cfc8c91f490cd603f8591049204d404e811704a2584c2f0939304a61be44ca937b0b62475c85783350986414c48e4335822e52ac98590ad0d2a2de204ec2510b22027403f85b10bc2094c0c986db0dbe045c29f87c10cf613ac56085f92c66131463f84a0813b09444de807f04a2027419a876125fa534a19ac39f00fe027412483351e9a045c12885910cf24dec85784be8cf3584c37f888c897f0274129853f04a2475c8b9807f022e19e44ca889a813b094c1289173026a01fc08b82490df2183c4eb888d097e02721cfc07f04a208cc4248253032645cc09a839f0df2183c25f89d78eb642bc08b89270baa14fc14085fb0f81249e17c84f6897f094412981930df2175429f86df09da475c08b8747095e12fa1cfc251073e1b6c97e439f80fe094442482530326475c8b98233022e1644b099487073e26549bd90af11374664474925c909301fc1288253032613b429f875f8916307a37cc13b055902762ea853f0dbe16443ad874701390cd612984b104a216440c991d7183e4c2c66a85910baa14fc08b833508a21f0219ac4b1013b577c60f407f957e13b403f8695124d01fe08b8591124e175c4e1825104a6475c124853f00fe177c55f84eb066a04d4930867f2c4e44048829215215e466404e8603050226fc2388451156e3e9412d8f88813b09bc8d091bf08ba145ca0684c11f4901fe19a8abf022e09440fa81ff040245cc03f804113ae1be404e880e866b0944283826d0bbe164441b8abf05f204d413c8251049239d412991d7124e13ac397872b1136045c33385c1025204e4b1383350852597c4248ae8866b479c5c08c5b161a0cd43af8bab17fa287e351851e924f177c55f8135022e09442c885d70a0e2b1c50f82f904da249a50fc2510b222afc2ef8ac70492) (ReplayFast.packedGroup 6 0x1c445141c3823a0cd404e801f00c610bc1298277049209440e1433b823a027400f8063085e00ac011807f04a60cd413b85910492094419d41c389d6070a071c11d013a007c031842f0056008c03f8253066a09dc2c8824904a2038c09f833b89d60ef40e1ce931f163d0c7c68f93006e264a08ec251003e094c08e8e931e3200d4031842f0fe600ac7c58f9b1f12162c1f2882d10f23e5c39081c30a89047604e801f00c610bc3f9802b04a60cd413b824904a20ab408e8e971e3a5534169862d03863eea08ecaa7023a3a1475382d30b16240c0e18ea2823b4a9c553811d10620f942c58d171e5a1e6416987b9250e3fda08ed2a7154e1ef43ce934f0ab20b4ca95811c855b3e7c7d08faf12ea3a5204ec02b1f5209447ca807f066a027434a964c834718a45fa409d84a23e5400f8063085e1fcc015802300fe164419a8249077a02742eb81a3036f04fca7841a3958e3e5401183bd123649ec3a1826f018746fc5d6409d80fe09442c8833504923e540158023077a018c04e86831236382c0618a471e4e070c7f640c38e16099496c409d8b22094403f83351f2a00ac0118249077a007c031842f04a60bec278810d26824aec9dd809d2cba39740d595e901f215bc90980ed10d5027655388a280c709440318f95066a01fc5d4809d04a2018c7ca83350b2200ac03f82491b3659744f78695123623247d4409d84a2018c7ca833500fe027434a89ee813b09440318f95066a1644b09802b004601fc1248ac72b622ea2035c9d9153d018e19a85910bc216bcb09802b004601fc00f825304ee199c2e08bf129aa4ba4a9b8c3f09d65974a618063013a01ac54e4063a9aa2ea2015c335003e09dc2c8824900fe094441b80632c2a584c2f08995005656c43be936325d235341ce85e280c7094419a824900c64aec00f84b100fe199c2e08a7311c606dc25e80c3181e2ee450f8c7a818729cc06181a3146e241a0dbcbfd18b6287c5d541a38186241c9e387490a3e31aa061cc05151a30445cf94e11342502c97740c1a20e49c2031c063003e0cd403f80c1097a5962060c5c100fe0cd400f838700c6030412984b104a20e1c33380c31566134417c8aa6818729cc06188af116e231c41183731816304435094e10d9d030e0618627134218fc3bc8c1081873014635834314f90306258953929d64d843bc84bd14e647cc40f88b10c7e189c554834318d5018e1c3801f09620cd403f82510b823e54a9c94eb2786207c458894f24e100ae19a8838803f00ac00f807f04a614fc03180c10902030c21c82ad08a257c434a833b06ea06dc11181a32a4a08e44d1433b80c614fc0608481055a114412980c308720fdc00f833500fe094433385c11f2a3a4c7c88bf925ae27ac19d8cc329d2140c9e38c6486773e54539811717f24b5c4f581750a3e3c6434d827324090ab606185d70056076e08b96268187045c12980c1066a16442f085b12c2600ac29f807f04a21a544f78f9525d2144453840c180fe00ac0318a73022e094c00f8591066a0924128869507ce13b41f996132932297c061406384a60cd403f80632cb203020dbc335049201fc12892bb11c5030619a961300fe09442c88f951d26030421c9361085a536c7c840c184a2126a031c02b022e1f1c60f402b84a6045c01582ad01820cd42c88837003e092403f8251077a0be413c9095292a0cd4060802b00fe09e415681db175900ae19a80630b220cec060857305f20ab400f845d03fe141401592cb073a06da282c251066a092495d850509ce196c21c4505866a07fc286899f09e111762e0866700fe0cd403182510b22092419d92bb1f2a3a4c060857305f23c640ba845d055a20dc00f8279212a2664902857b081a14148ab457b9b8610e222ec90f122a249422e89108ae720dc34c826d075e525c0ff9224867709447498f9501820cd403f8279067605d478c84ed23ce3e4476d80e114590cee19a807f156a030413c82511f2a0ab403183350b2220dc1c3824900fe199c2e0833b0eea15cc36888cd10460f040ed8a888ae71a6c1938a50867729545568aa1151d0ab60608335055a0be42c882512c2a092441b96132b62018c03f94c31752030e19a807f0cce170404e8a9d150e01ae50f8a6e80c7030419a8063074e0ab2031c253066a16440608837003e092403180c3133e139c1f784ed1c9a398c0358219822e15ca061c2790181018e0608279022e10e4060801f00c6030c063c86900ce3ac2061c3350b22305c56e406380c63ac473140c1818e030c129833b003e0cd41288591043203042bd82ad19aa04fc72e457b804610e45618aa68183086406180c7067601fc060843915310306011801f066a01fc2c885b11586178420480c11545144619a8591085a10e4b099487034e1442216c5b1080a1782060c02301824ae46ee802f2cba38dc2d442198186031c03f853f043219bc55142198186094c19a825104320ab4985813f0f6d086606380c304a614fc19d8023003e094421c8ac30f6e19bca6d40c384320cec011801f066a01fc128859104920ef4341842d1c162ea4a4c80c3152910b603f833b018e10b42c88251066a008c10c8249077a094c29f801f0b82584c21c88e32716250c2bd88a313e22a9457383430eea5034061802f1b0a10248ed8bc50b9611042598a208af710e400f8fa51f52)))) (q (q (ReplayFast.packedGroup 6 0x845ec4157885a045c37596490b3213b41fa81910326016c0ab919f26163f72216c117278a1bac8c184e70b3213b41fa81910d5e2734299809c86af0d641ab8101009213b427486eb24b658cc2c9842d25aa056432f84338b62244a0acc04907b6045c032825307c606540ac919e885b0d641ab84ed24b61bac09d804907b6045c219842f084a06546aa96c102b6473c1f1800721524ad21abc42d24ee117423383572d95119eacd819288bb49dc3479514885b0d64964441b87e24172209c14702921e2a208cbf1144a30ec5bc9517185d100e7f18fdf1f223f0c363855487873ed47f08fa50a363f8a1c6c03b19710dd695d953d28ad0dce36e86e129b217e450c436d9ad2084219dc5710b664f5a19ac3af03da3c6a183c34f17350b5618d9514859727bc1e742c1a7de2daa15bc52d08cd09fe8c88dd2819f0b340674269816a0ada102c3e111aa39ca0e2cd050159047e8dd8ffe81f72a8c08c8b0c80eb3edc28591150a1a1adc0ff88a480cb001c7da8005a18e00147d2871f1fb90016276804900ea165c6d183f509d211cc032906921263c248439081038a14842a1887510fa0a843d380052811019603a80490b2e0fd423984e91b46019407d90611f2a4224782908320fe0b540e285210a8621d443d90f51182301c2ab954481f701d4024859707ea11cc2748da300ca3e947c882d50d9219c4460887b1fb23f747e691751c5101d6276873b187901960328f4d09da02d403284e901f601d4276825109d23f6c7f18fdf1fb25ac43228b3481f702d48349067200e418c82f85890e36191412890692da6419439b8cc480eb364c3944065848a13b4032861b00ea2e3c09f8a0b048e13a47db8fdd1f4a03ec821873b162103ee09f84e9194a2a9497f8b2080cb1afc07d40079f6a001c0328fda81f7282c20d406589da09140328249083501d6276807481c7164c2f0407584921baa032c24500ca13a427680750dd6177c7db407580ca13a47d980751e0d03066f88db080cb01d427484ed048e0924375843d266e4ba4285850d0ea21d64032862a813b23fc1f389b880eb091c27484ed049201d40609115013903062de806909da1bac2f5841e80eb1bac21e8c3a805313b437540079f6a3f6c7a6800704f613a486386c51fb23f843228cc5112a22a468f8fdc800f001c7ef401f8b063f82003c01f058a0bcc17c82ed013e3f6c12980071d3a3e447a687d91ef5001e12985c1209a3b1c80c8f87000e0c1c01486bf133e41ec03a95d0805305e407d877e803f01242748251003e045c276812904a60814014899f084a007435f860f24b640a43dd82bb106a11cc1b686411fc63f747f089831ec900a67ed801f04a213b412991d7022e04a40248c7909d204d4102816b0b26170408f937b0c1e1e3c0ad80290bc2118c1f3836d0fe60e8c06088ff04d2038c3229092823f007c12884ed04a60124274820502d620d432082691d663b1c7558ebf1d7a1b2408f42699fb23f0c7a684fd0b560e344c9420582d639d413f82c104d2081480c9001201a40543648aea840b081475f9087205e0b2c3ec4205866a1b24102811f20590cd67c3848f20f50b0608b899f084a0074b3a925b20521eec22886651c65081618386c905960814659834484ff405c7ca908f20620b2c1838b5884d340147ca90452056123c81f401f84a23f6c13c801e81833acc7628ec71d863afc75786c9130d007e02484e90b260e1c00f827b022e29cc060925b0bbe17542089029259a11041348bf116f20b5c0808117128217040a181d3141a5ab461e8773144a30e451d8c2884d3058420940c1803e164c2e0899f0182190c6c08c3f05ae09a45c040c1a9d60304a9c40fb81f613a4843426b84d6409c16042778fae4b1a0e1c091245e4e7a0d1c42b00be4b0427c81a3038610ac08b8683147a130a0d1c1c31c3a10ac02f81170a76068c96f92c104fe09c413d90ef0d8606d4b5241c384fe214421584c2834710ac0d1868325d2045c12382530386130c6fc8c88838710ac974940700be4b0413f84f10912135453f856f23a9068e215805f258213e208ec3af140d038e84c94a32109027636c81930252527c15f86eb08360b5c5c7407f8ef6100a031c0bb291900aeb658cfe804741b40bc8eba802f03cc1ea401580fe047419a801f04ee13aca308015013a01fc03187f30056164450a84ce802b047427580e3002e005400f80630fe604742c8833500fe00ac0118277187e142c4b580231df9038e04e811d0b220cd403f802b0046007c13b84eb078636041338c3e813b01fc0d1811d00c61fcc0158023066a007c13b859104de414c27587da80ff01fc19a801f00c602742e0825104a61fcc21780e3038602bc258953929d6432c93882ad8ef2032c4bb41c3896254e4a75877926c212f424490cb088228ec5a141a38b82094403f83350492007c13b809d023a038c25881a309f64aec0e1813f14bd070e00f8063085e1fcc129833504ee09241288e931f163d0c7cd8f8d006e1e548979164834729cc865953929d604fca4d8f431f1a241c9e381a281c7018c08e809d003e1fcc015807f04a60cd413b84b104a2038c0e184eb0d2a498428590cb132254e4a75927114a60e5426d41c381c6018c2eb811d013a007c21787f30056008c03f8253066a09dc2c88ac70676070c34182ad0afe) (q (ReplayFast.packedGroup 6 0x452086c117021a198c85e867c87b300f41ec41dd822e15bc2bb841f29560774257445d987a2fc423a8c3486632fc41988ba6888714f485842c3848e01667d680591f5e3e7c7a280b50b4a3e24366815084e73eb474a80591e360b0c1398f88858702d47d742739f3e00f41ec8272854b070429e400f87c2209c01d8587079608a4b318be70b860b0a006ce9502d60f84416886f0b0613fc029800d20064024366851c801b064c0b5803b07c220c43ce936d1f12160c27f804d001a003ca1588290f0a202c41387ef079604447d48d391f42132c36686152b7216f412186230aba168431b8305068e0d14ac290b1103a20643fd85310a960a921e0c3c1077e087c51343198c0a2bfc61c8b3f2ad648845f842d1816a095a161c63505850836113820c8587181c168406b80d62932150c6392c7909ce1238f44805f120424580a109f2517c2778273005e1024221411b82363ebc26780591d2a3ea408d8faf016a3e240bc859708f21fcc89b910f032627f4a898a4c8237137c7d38319097613b478d80f51f52016474a8175006a16647d5845d1c2a3b74a8982c3023611b43da82a11f45117618c84bb002a3eb42c184ed1e36137c7d38fa900b23a547d286390bde3e847db80591d2a00d47d68fa908ba3d1225dcfb1063218147d5873b0975137e26f84e91e35137e18c811109ce3ec47d584df09ca3b7226fc4df0a051396302871b03821cec0ef8b0489bf0c6400a8fb125da407c7d584bb8e3630f218cc3191dba137c7d685831f52016474a84e51f4a219c31c85011e8a12ec42b88972b7209147c444e586323b747d584df0c0a3ea42118fa107ce0b0c27684e91f620e3c39d8fa70e3613f463188c518a90c6626f850508463e847d685831f52016474a831909da13a41c7874b1f4d0c667d480591d2a3c6c18c8fb109ce17bc7d343199f5a3ea42c180591d2a3c6c01a91291f123eac33386c50e360a1c8dd84f31e8a3dcc08686630632333413786b3058a139433884fb2b8a22e2282c4df1f5a3e9431c83e718b1140e7d88fad1f52016474a8f1b12120a1c1228f4489bf3eac30283e7002a3ec439d8932858702bc0ef82c2899f06447d244cd8aba4e42254c3e71545126e0bc86e488ff05d478d447d85fa3cdc44e403f822e00fc13789dc88cf5894a02445d82ea3c42222c599106d10ce98580648823104461e442d843e032c4b483c4876f0ee426641ef9b0e53141978c3b067e2de40f782a702c60eda0f7d4c518760cfc5bc8d87065e51a49858c1f0f1e045c4a884b1144a2f4461c8b3f0c5210cc40c914d11be08cc9d7842d0d361d443ac87612c2607bc2988c3d075238c2219ca2523ea257457f8445187910b608b93af1286095cb2a933d0225106e8e48c36876f045c34443ab88ae24c49628112870b045c9749407133226c21abc1010dcd09a605a8b0683231eb4312861707e61fcc98581af022e12c42cb80b504d2195c4c08def126a064420d8cf712425b641d592c8859b00840b0841e84d3165c0d787f3059a18941ab83f32616045c25880b504f609a41c29597076e19ec26f83ab090d0e162cb81af0fe60b3431283f306ae09a408b83850c4a06bc05a82570a7e496c13a4385816a16f46e99207253a322415582b51e1d09a613d84b12616189408b80b51316095c3be8269240e4a742af930b022e27846e982ab0cb23d8c5bc4269a67a09a4b6643578c4a185c9858117096202d468884ab09521d4c31889e12176481c409939304ad0b363f98da3035e045c2588597016a189498586170ed20d5c25487530c620b3409a84e91302204c7db898b04ad0b3608b85970fe64c2c25881af1b460d5c4f0825f0cb20b321abc76909550b3625881af07c6045c2cb80b50ed212ac25487530eb617c4a1c863107ce0fcc361819119ee2de43a683e707c6045c25881351302204c7db88e704ad09d608b84b107ce0fcc3d283e2845f252c8da419183222de405a822e84bf1fcc0c880b504f60bec5bc422f84f636d20c8c191016a078c13d88f2832313b40c841f991e6078e13a8f19059a3dc20c8c0b524dd05663f981590f5a02d4138827b1ee60bf41fd415982b200547c14159816a05642e0827b1f0e3dc47b982fd116a3dfa0acc191045e056478b80af03f2078c312422f83f218942398f751f0200ec12f88310f4e09c48f38f5927b23dca0acc1591eea097c41887a71f020704a8d82711eb10566312847302b2139c7c08f790a9a3df20fcc62508f23dd423e8ed908de3de404985871f0209ec6a38f72832309f476c415988fe3b640e08f8082af016c11081f50426045c0888049030e055c27686eb2cea1704814813b09d201fc2998159096202745918191144a2fc461c8779220e25240cf8b4883232bcc58f91071589056602d818702ae13b4b3a81f50dd613a42998117009240a403f925b044207e41ed806526161a04b6084ab217211040c282211dd63a8c07089f5142e28a42928a2282af13b402d81872219016e1ac805b134e016c014c5df0051016e1ab8157098a130c236805b09da045c375859309d22134b1984331601016e0ab84c508da11ec1ab81170322064c96488d100b6010c23389971a0e1a1c347822f230604741c2886282af055c02480430325055e0ab9029085a05643b08753264a094c629415982b226f2216c117004e) (ReplayFast.packedGroup 6 0x16409381e10fde13ca093c7f3024d09a611f857282bb13bc14b84f2824f049c31280b50c2e18742e5815d0492366c95d921503fe07dc1038a0d04d2496c46d8801261620145bc4269816a0b2a0aec6250c3e09ec09380b50dd6057411f8573056a2df479b8c3a844b02d40c8847907bd057605a805904ad049e02c8625016a005432c8b7b0ae5016611280b504f6189402c8127002a460c14a861f04e201b4302815d0d5e0e0c13481ed04e63ea20aec0b5024e005402c8b07044a02d413d808304e201f4093815d215e12dc31282950c3e07b400a860505863ea20aec059044a091c3074059816a0894312861d0c2e0164123863e80b302d402c8d871f29016611286250c3e1df430e861700b24c2c1c2815d0dbe17ea1c2d30b032212c4112808300fa02d413d8295024e0054312861f0c3a09f4138806d0c0a1dfc3a483ab21de09cc56e81ad119101661128247016a09ec14a8127002a189430f8605070a2c8c02c4385844a020c03e80b504f60a5409386250c3e0e1423c847309ce1acc5de4385816a089409d86af2592049c3418083070a01f413d86250c3e1df430e827d04e2105c33e91ff15be15d496281ad2555105e05a84c3077b361c7c8438584f60894312861f0efa049c00a861d0c2e09f40ae86790bf6139c275853b0dbe105c261808d1dca3ed49788e6d1631089609380150c4a187c13e827b00da18141128385077a27cc24385432ad609ca2c8caff073230f22a1c0b517523e52243c22504f609f4312861f016a0ef44f982472576246cb5343bd824e02d41128015160d0e161128247024e00543128617016a4b0402f8385120216421c2c2250c4a187430b83f90d6e049c30f80b50efa13ac338936a844b091c09380150c4a187c30e8617016a0894960805f060e1df41c243079202157a112c12725be1894138827b04fa187430f8247044a005405a9183060e4fa441c43078c3a185c2a1917906fe0e0c2b982bf03fe0c1a112c0b517820ef40ef8c0c824f189430f861d0c2e09ec05a812704a6091c375877d044a0e144778af712110e161fc804125824f9402f8a5f070a3e52112c1270c4a187c05a82530dd61df4a03861d0c2e09ec181871907f2017c35b85fb26d5049e05a827d044a09ec312861f0c3a09c412982471df201f40938487098638b42378841295a13bc3a9824d133653f485181ed08f9210605a827b281d121ea0783de824f02d413e82250c4a187c13d84b103224c2c2438483089e049c4dc813116f120e605a81f916f120de77d8bbb1e1920d65be8fa490474b5c1a18bf89027088cab08210901312c489f4805816a09ec30d47ff82363e7a3f7c01504ad1f6e39186408fb30fac5e9444ba902112c28147c78326055c21d4063a9da507c08080628b1f057490b91f88973101c2c7407381c201cc42c84b88463204411847c1843e27e23dec62907911eee28885032202180a337d2a710bd15ee34a813289cb12c460f959929b504ce13c813309ca1fe47298659057e093c9a9826f22ce011c1288c1f25661014260843e89cb1c0c27241338d0e1a440998e5327d2094413c80b524c209bc122945706b649042bd91512526307a2bdd2612562440460f866f0c0615ea099c68702661eec1ad4133816a04cc12294568f7702ec127923088cb02842328bcf22890abe87590b0822f045c15746bb822e1aea017c117005d0eae08b83aa8ed3045c3b440c7822e031a060c117018109ae08b826a8f73045c53443bd822e0ef23dac11724090c8e08b83228227045c0894137822e04da042c117010919f608b867c8b93045c2e4407f822e01fa35ac1170d691c1608b87048f4b045c63c41a9822e06a23ccc1171219049e08b812681db045c076478b822e23ea118c11704611dfe08b892c8ef7045c495475d822e34aa3a9c11710111d3608b89ca8c9b045c32646d7822e1b5a3a4c11711591d1e08b87fe8e87045c4024417822e105a39fc117229117d608b85f48e6f045c87f4173822e05ca394c1171c150dae08b836a8e47045c6984719822e4d6a385c1172a591bfe08b91228df3045c95146e7822e30fa36fc11721750cb608b832c8db7045ca5c46d9822e375a368c1171d611b3e08b897a86f3045c1bc46cb822e3bd2364c1172b611b1e08b8bfa8d6f045c62646b3822e4e1a350c1171b6112d608b84b48d37045cb56468d822e467a344c1172da11a0608b90bc876b045c1da4679822e2aba338c1172d2119be08b8bf6834f045c0d34657822e3bf2322c1172a81190608b90fc8c7f045c9bd4537822e14da125c117049518c608b95968c5b045c574462b822e52aa311c1171b01185608b94988bf7045c4d845f3822e4f7a2f8c1171add17be08b91da8bc7045cb3045e1822e4aba2e5c11721ad171e08b8daa8b57045c6ea45a9822e204a2cbc11719e9164608b868c8aff045c426457b822e58fa2b9c117191115be08b8e328abf045c3e04559822e232a2abc1171be1153608b8de68a8b045c6ee4543822e365a29fc117181114ee08b905c8a67045c39f452d822e2c4a28fc11713c1147608b89d08a37045c9524513822e2722288c1171385143608b89a48a0b045c4cc4503822e15fa27ec1751ce11396137837e89bf0e1c28988c8899f0bd45e744cb87e62f4a25dc2eb1c910abe20282ae88eb2044031441f89da))) (q (ReplayFast.packedGroup 6 0x15a6281856788be11642608a0288ab115422d84c08acb316c41b88551e6d1566162890488c311844824497892e38fa15bc2b70bf212f4b294557a68213ba2a1cfb502a216941238f4c8a774a4446f946c8a6b229c35e453387ce28c2290c82313d5147610f91ef077d145e40c880d10421ec443f924b053e48821a8c349257506562458489089e130a02ec3510c1e056c358819524ee01740208c988a23147422984888a0b00dc270c60b0aba389a26ecc451871135e3b78fce899b3a9431c8ea6896f2bec64b44a18bce1484603884510f2468a06fc3e11056227c41887a7104e43a42c48d1d071a2b4c99695f501be4a5a243c5a500a63b5c2e64483859e160223ec8c3289911e6a63851e88e71444301850288df1c8c911924f0a050c962868324846315fc09c823088d70c745ab4463814a0362184ca8b2466296a0b0c3a10445033e84f9162802f05d400b40a18142005498584b107c610fa050c0a1261612c427696988143010400a930b29b612c402c84ed09d610dc067848b010202842ac865701fa03fc23181611406590c2b891050d421c1434c416189624c2c00a84ed019e0164a6d848b014202042ac80fd01fe118c21b80410cae13ac0b09497061217cc34c91e70c25118e2b2856714064934235403b9f3600ec2668e1888970afc9218a72888f0294a92403b80763b6a20fc2c50471105e16286e288070b14a4643fb83823e2a1efc1a70a65070674981151f22070412980590cee30e20e0c3e7084e094c2c641159d26094c218841f022a010c7ca86eb038211b420e85a709d2188c7cc8f9d1f1a1d8c7c941c19d26094c20f8247022a07047cc8f9d1f2e3d0c7c782270b4a158c8e843bd858a2f2a0e0c0591f3500e60e0803926590c46317860283e3177c1ac87c6833b09e4690419b83420c44065819d033607c214fc5e9012200cc03b83d50f261e5c87488830fbe0a7c13043ab818a4cba1c0c4f707010e7e7768ef11d9639c41438ed485330a64895438587522fca191c7790f790c660ad8462819f016428b404f819e013a18bc13512f90c260d384e085a30e7422542b78bf20ada165c0191a490b0e93d8756857b02d414041a9869206a2067c03d019d0ad63f9964484fb04d42d541218ace048213dc0bb0af105660ac8f8484e30b14093426980b241f2077c6a701dd085601c821484bf1c5c3064241858a3d8a0d7d3e11d25062e0c592ba83230cf493f41218aee1e2a086c4bd0e99035e68288e881ab055c0714059824e0354312827104fa1fcc30b861d00b2069c16180d70ae6135ca4b825f28e9035e3f9805904fa049c08682d10c4a0b0c06a86170c3a069c13881210f5a16f4ad692e104be035a086c625024e1fcc02c82c30c3a185c13d827d04e2035405a801504920ad495d81910ae216b42d89247057a1b9c2cb810d03fe081c1c188e9261659d41de41918fe615cc223949704be0c22090c12704fa09ec4f940d5824e09ec05a80d5002a0c0c15a81010c4a185c3f9827d04e209a44f9940f0446048446985b114ca1c1c2b7412184f602d406a801506060ad408086250fe60164161827d13e60484340861d0cfa236c328939282431fcc3d6930b063103563f980590c4a187430b827b04fa09c416287ad04d202d412b920713e60b0c06a930b098609041ed81af0322019419193bb060604843478d8684831fcc261827d26163b9413d82c51f6a4bc47d2839f0022090479142c38282132a06bd30b09862ef206ac0b50fe6016412b86250c3a185c13d82710f5a09a4161820701aa035c34086b70cae06b4121830305f64074347877d0b750b0e3f980b500b2095c90386250c3a09ec33e88db0d0651e415a940f25d20aac2a14241816a1fcc02c825704f609c431287070ae616dc120827b04e206b43f9805904fa040c31280b5096e1a34178930b08063ed215fc957057d09a631280b504e209f43f9827b0c2e187430f812700b24ecc13482c304ae481c165831703fe1adc1c2852f09ba1a3c15a4385840218943ad935f1002064424143178e0a14d2165c12727661894227846f261627cc1cf42c38c4a185c30e82690c3e1fcc138827b276600542ea82b528e2155c2e391df089e11bc25042698c4a1fcc093827104f64ecc30e861704fa02d413488d3002a09242239393290e3ccc3c793e525d2081c40488011fb509a63f98059016a095c31281270c3a185c16192e90a861adc642826885871fcc0938059293d0afe3e08888856b02d413d82fd024d097e0ff91ff0a09089625b81ec83230f6c0c8825f08f20192093c225056a1fcc09380b504f6428c13885c10c0a30e45b58b2f140a0afc18b42b58fe609ec15a8271024e089405a847d057f1eb41fd42b5816a0894093926e844b1eb411282710fe609ec09380b507f62de41988f88844b189409380b5223e16543f986170d924b0c2f0920703fe081c15a822513de1fcc09380b504e209ec4d442258fe602d400a827b044a592446d8801261620d215ac595024e02d430b82690d9108962b485710569049e0938225057e15c42b4827105762f2c13d8733058607840ae42c3824e089415f82bb0fe615a42b880b500b245cc15ac27b04e2193a139ca5f079d089605a812704e61894010824326d252cc2b885b304e2187c13d8e890e9e1b5c4bf822513fd09ce08080b50fe6) (q (ReplayFast.packedGroup 6 0xe74032406b80460074129825103260cac1648f9505222a9c2db838500cf4e541ce806a80470074129825103260cac164829100464e541ce83a900cb2a9c035402384a6094400e832b05924e4c0718023074600bc3988193187a27bc7ca8f1902ea2a743358f9c804716bc334833a803b09242c984e9003a008cb0986e704a2521c02480650cbe04040978129257e09ca032c59309d2007401196130dce0944a43904f0092094c1ed806504ea218422985f50c2a4daa011c25109da0074827925b00fe008c276904f00b20074024825307b6019c436865f07360404097812d075e0bf2033c06502422182011c5d509da496c2c984e900920f6c2d4856f17d204042dd865f2046019200ec4ed0b2613a44cf801d00461b6c827805904a20bf4b3a86650ade11443bb40238b6203544cf82cd209e13b401180c5013e5232011c5b101aa09444cf8067009225cc2c984ed00b21b6414882810212008c61e83332015008e2c984e9133e0074827921100b20a0412c84ed0b621b6406a8253027e0b4403588c9013a008c61145c7a3fe031a2ddc65f0d3515e62bc861a8b6f177c0178bf1067a2a62033c5df0492094c438852300ce2eda2a7c54f0e361c847d8454f9f561c747fc43c3aa0a153c60842898512495414580cb0c5228e2101cfb51d3a00dc1e1414d95462ff45ff833d0406053462745b390ee2902185cbfd154631643bc830b189d13ee7df84fb1ff516b67af8fbb1f7e4d1476f45ab8502198443b96248b4f0de4260452f88aa14ba2cbd54704711656aa684fe8b1b04a43d24589993a15aa25dc4bb0ca904ee09d802e8af3001c5df4217842e06ac0fb924c892f43bc01384970e1d15ae02c84130915158e094824d0d76552a0cac0590329149625e82b48a370e7401744c78dea2fac8c084c70cce4a0225bc6272191128e1d3802e81e3192401740db81b612940b680f10df5124e1d4802e809f0bd417982e71ffa3cac0278f82884300942104147828e1f2a231c22b1fe23f942b18fce81eb03d41ea444f86a600ba224d5791f15111e347802e8827131442884c285fb0bf4851802e880304fc01743eb8cae00ba1e2c80b068d0bee17d81f9005d0e9699f855e85930bfc164802e80d301a425184628723307c227930a8687128c2234337806e0f9498088271e963d5487a8bc686572b94159c303005d0a7e3fc83a484ef0bcc971421b988600ba10bc1ab247e146a066c0cd0c4e1de410f83b31042206440f87b1109e22c447a84932b4601bc2d186090c0e22142e686f3111e11dc41986a50801071e1d685d30ff21bf4b4e90a7096d06968c180152ce9066e1d681a4810b1104224402f9702066c1978b8d005e28245b7808514ce59348aa8b79042e0d0c19b86b10bbe01b46f98b3102fe0e1c5f986ed16460e4485482b3289a006c3ec417f8c52087c3bc83c52042441c40c858303f6071a042cb79033605fc19c815b065e49a45c6802f166218a45c78a0916de087c044960d23ae086c119823d11be453440c88ab23e628741c38ab716461704366808504ee12f47ed427796de28245988b8d005e18a446f87eb0f62492c057884f170e2f0c2208c2b07ee53f421d83eb1bb1086eb06808902b61e3c19593af0ea21d8412b85c10bba441c1c3864c82ff28245b7821f171a00bc10d817f1df217048838b3082ff2dbc504821f171a1de410d83c510421ec4017827700da05fa13bc68717222dbc0cd832f171a00bc5049243159e25bc598421b870e2fcc59191c50721066e0cd8b3083874aa4410884f23d2179c01993c71a66168c02a8583019a206440681c314c2233c14f81470ad612420cdc21b14122e345b792a9103e22c440c880d229a20843d8821f076600bc4a989550c52032c43f9203129e237c9258033012217a42c185a500a60a7c0cd84a50296104c13b419b91be014c04880330335086e5048b8d16de4aa440f88b10ef200bc98a8b30842f2dbc5c68a09043605ac0aa964d22aa085c3d487af229a207c8f9838717e62c8c598862911be08cc50d421796de28245c6802f02ff21fc5984155807a3a4a06ec2170ded00be5bc8b8109620ad4258805917022de4a798155171600bc5c785c917222dbc567852508821202017ca09096201645c08b7929e60554a798b79170212c40178405267a2262017cb6f043e0ecc5c48b8b29e62de45c087750d7e12c415a8acf033e12040178a671b6e5934a67814d02fe208406e81f289030f9c02c8480805f0f9c5c58059088211442928b91011210fc21c85d703b600ba042c085233115d60cf854889f723747aa44db9d1e3d047b588dd1ebd0ede22881da85ab081c16a41bd815e06f44078259076d10d626d8a9083cf0f9c5d640a1808212c4375803d0fe619ec2ec84ed086e028402f8407080a157c044817b289a376407e86e903ce191424043dd89f2082437585ea82a3094c7cc403d80da0fec0a88f19007a3e543f98f9b0b160f94413882910661e14044824704a63d0c7cc85a5054258248c58f910c6e1afc2158f8d27fa1e5427d90cb25ea54e20a8c06d07f615d42c58f950af210ac21a8f8d1f32168c1ee8151104e44e441984eb1f26251c1238f428af301b41fd85750b161fcc1ee88290f0a091c1298f431f3219dcb0445758fe63e6a082c523195204145ce94f88ae753cc5fc833d13d5) (ReplayFast.packedGroup 6 0x4d44938173075d017e960867300be049c37596490d1619ec4d991a124ca307a098c95b121504665fe811917fe28cc62f8b11085904668f28bfc821b432ca75953929e210b207bc5ef0a59022e02184c325be501c04586ff0eba238a075c47d0d35038e6da802e81b70efc9e189fa81ab43ac87240cd8c0e182411a8884805b032c31483b90ee20e4c01680eb0f521eac8a6880d0a62129445f828f02920332016c393019618a41dc877100de00b43f5881511b2082c14780cda1b61d12016c7c303e605b40164029805210fa059c4b1087e10f4783840507c502c634a802e810b032c3bc91072b0a1b342c185c32406167c97d80530a2d00c6018802e80d72cec058806b29622cfa035ca5d016201ac2ed8b4e80d703345a58b4d299e208440d8b3f0f86205c42788bf168202cc5628399010a01ac5a44085940201640428b4a81672d0432480b18162033406a949b16960f4c41087b1043a00bc5628b3f168203dc0598389072e2ce45a7829f2aed02ce06a816b167e2084427881d01b6038c05940f7940223d407b40e3819a28045a592712abe038c95940b3819a031405980cd01aa2d2c5a68a01167e24ec49f88c729360874017825d0d0a1b5446b869d0d3e171430387cd10764ca469980f78a4a2d1206dc0cd01aa05ac5a58b4d167e1feca4d821d005e1de41ad8b3302aa325c2b68b4f02ea19ac17240b3838e2d3a058cb41019a03540178b3f1402016408c949b16960f4c410884f0ef202c45a4819f24e602bc1f3932f0b0a11048f48b44816303340598b4f01aa05ac0178b4d167e0da449d8a0129362d2c1e98821109e1ec410e8779021a04c4a8c8b451896271c9298491016230aa059c0cd01aa00bc5a68369168e1c443e28b4919ce135488a8ba0816302c4059814681ab035452e40d98ef2561440f88b11042213c3d8821f0966258cabd8c2b224217f425b40d5819a2d3401780d5067e0afc5a587790766280449f893b167e2b149548395103a206440d87fb117e2d0406c8b4f0cd625645a4813101ee06345a28c4b2af602c405980db05c9063602c829a8263280402c8b4b09660a6c5a240f783d619ac19f92a9103a1fec1ca87791a4e06ec17240d98e220354562802f167e280419f8b4b01b207a40cf8491169204345a240d9805e03545628395167e022406c8b3907463a54388833f1696280449d893f057e016407b8b45097a4914240873b0bae0eda07bd2a9103a1fec40c8395076655ec24880b10166036c02882db01ee0f5206cc711005e0cfc5a58a01255220644068821109e1ec406a8ac5072a2cfc49d893f057e2d0406c8b450966258cabd91e9185644849e381c30bce168c2e2829906cd0366562802f072a022402c84bd021a2d2495b913b16660a44922848107ce47c41eb815b069a0ca42ee87b881ab297406a8b4f026a248c59e80d503362d3a06ac135044203343888b3f011206349908ba0819b2cfc5a085df006200bc5a58a01043e03645f987f30d7e1de45a7893f12760e5c7d691f31042206c40f80d50f861ec440b884f117e22c4562806b16920a6c5a284b32b46448461580cd0bfa55ea090c50724fa0c4a08bd239005d038e1fb8c2b168903661c385c90fe62d2c3bc8b41169e2804ac2882110361f0c40b884f117e0354562806b1692021614d8b452af602148f440d5903e22c449d893f14021afc5a581d10a4a0ad452e8b450962033425b406b8a720724088806a814f016493a409f8a16108c277407f83aa00ba03ccb07005d01ae29c84c680cf008c445930b091a00bc0b582790662019a011c02304f205ac9858bf1091a07bc03340238bba008a033ce9300f23b6a011c27900ce008c124863f06723a4c76d80e1145d019e258801d00ce049c0c984a70ac5019e258801d00cd008e00e84b10326475c0118067a3ce536a011c01d0546117c2b1401d87b6094c2c9801d085e109412880230bbe092403591d72c1a001c03f802f00ce096c19c862b0aee18fa03fc251139e01ae2c9801d0bbe0924011827904da0944217825300d601fc04f87b70951027e0358251002a094c2c9801d085e109401185df04da09e412483a700fe0bfc1d4809f11c60d441558729014e3c1c2908aa70c62116c9ee8ec8814f2a9c4f640a39522295c55e87f11505027e7ca8e9316e627b40708eda80ff1fcc1ed800700fe238c7ca80491e0e045c1f1407f85da0f6c00380490df20c94364845f07c501ae00e85df005e5934033c3db002a0074217802304a215e4124826d084a094c74980671eb6553492c4067804609e41288eda8047094400e87f3084a164c12983db0046005412485d705020cac17e80490202019c10091d701461a0406c859705a21ffc19582fd020201243f993851b0a09ac8c681b680cf094c2c9801d084a008c12485d70fe60a04128801506560bf403380ab085e099c3949471014e14dc03582630c7e503c95a406b84ce1b9c131876705fa01ac155903905fa0cac09f881280d70f6c01783e30af1019e08080490f4a51345968109270a0b442cb40238046005404f402384a200743f9802f002a092413790a30656266c1f381310e76008c91389451a1a23fa011c1010b662f5200ec01504a20074129819300d6008c5b98a9880cb0b2414880670655008e00e82c905220cac129819300461cc40178385272a))))) (q (q (q (ReplayFast.packedGroup 6 0x754674883d0a921f8c04b836104c1013e007802f0022305c06280dd009e021206ec00f005e004460b80c503ae0d5412280b30666130405c80bf018a075c9b08a63080a188c39f843b09ce2dc2042c4c506650046017800f03ae305c0628aa2801f00bc197844f298609141a4800f0022021413c826f01ba07240798ea11e4e00d408f84dd0665047e23d8471067d03ce13c81c900d6013c0798c43015e30f426f8399142e2e645f7814b0ae9037606c8c43015e23240da81ca81b30c047a240858022003c227802f048a0cbc042828104b2036462180dc81e730e44fa832315d903760e4806b15fe30e45f883992406291206cc28104b20362042c02f21360044007844f00d60d241aa824529860cbc17382f5075209b41ce8bd704e6021406e8f4f1fde3fc47508f271ece3dfc7f980f3012217a4323820d107e3f3c1e58fb908da0cc206ecbd71e76037414d8175051e047c7898f171e5e08a42f489ad0b4a2ed206ecea71d0a3aa47478e8d1d2203cc3238dbb05064e9412f824a810b09cc03589ed01ba0b3404280e113bd03764f680cb0772295c0518ab914f22af45488a830b3e18a43b8830f061a0372042c273070e0b340428f4f1fde3fc47938f7f1fe603cc2f686471f7208342368fce810b12c40358c39149a2a1c91089ed298630e448c8a4d122e0214543404f9e7630e431c8ef30999004660f800f889e00bc1aa8245001e013c008826f04460cec0e481ad087e0ccc4a280b31e9e3fbc26b8ff0835b02f43ec847b097a0734a928c4303590cfe7f88fed1f721c8415741ada9e206d40d6944d02ca268a19dc35529860cbc922830980d627b406580af096212f40e680e907ee1ea43d7884b103e562c1844011805e013c621802f089e0914007804f101e0964197835501b20bac19981c9101e096484d806b096212f40088f4f1fde3fc47508f271dd2014c0df83e708763ee41fb949d2c7a422c9018af0802312f425881c9101e096484d87d91e7653c46a28263064210ec1fb908b067655247428e7100223a5a19dc1751e5a3c4c0298f1d293a58f49018c0486430fa421183df1e0d0366035834906aa0cbc19c8b670602310c06c43018ffe4c0474a4169864205d476540d9877227b419c96891576324caca86370c52480c8b48a9314da1fa438a86a30939013e007844f00d600bc1a482450446036413793531ca62a8c027843f0666011c27281691655013e729802f0692130402786950602463439a91b30ed612e4189859b148623ac23943139ca6011c4a287ec809f12c455181c9065e013a06cc44f005e0d5412280d915460ccc175c0b31e9e3fbc7f88ea10a023ba206cc44f15460364774829989fa3b2a06cc02f001e113c4078aa303921304122829901b21c441898f3b091a05d47968f130b0622f47908a43083a532c78f82eb27fa0a6c7978833111e331206cc32f09622a8c06c806a867327b4525920314a90cce96d8e9c839307247d4433186423d3c7f78ff10a023f6a190cf3b02ea3cb478985011e450c4e4298e8485333ea44298f2681b30724027cbfd29262c3419183991469003e227806b005e0d54122838705ce0bd41d4826d04f2426c139832113be0c4c25e800f01b2013c7428ea91d220f9c39e8e96809f00bc84d82f505ce0ca4211804f053205d47a789bb1f710a6679788911e3903664f68a5715722af454880d91555003e01782f506aa426c17382730642277c03583b9059a003c01782e705323d3c7938f7f1ece089c02980f30122247c1ea4299805e0bd45eb82e707ce013c362829886270bd41aa909b05ce09cc19089df07720c4c62d432985a20bfa190c0b306210c4e17a82e71546003e14f8423001d0c466228754801f0bd416682f505ce0cbc027829b023e0a3c7938ff3001e3ee2139c2731ce10bfe5eb8f4f1fde3fc471a8fc51efe3fcc7b38227079a191c2f4888485a32f5c79d8175023e0a3c78b8f2f1e3e08a42f48647079a186214fc29f059b3a9475086c51d510a7e5eb829b1e9e3fbc7f88f271f8a3dfc7f98f67079a191c07985e9012220fa14dcf3b02ea0ec214ccf871e5e46f47e0428f9ece3dbc78a91bb1eb1013e7fd804f1f79047e7f88159023e3cb213acfed1ff246ec79442739d963bc476c8eed23763ba212ecd63289618e4a29425baaa600ba0abc1570325090e1d18ecc81ef090c05e80f684970a141b142359ba610ec6c340b78e561cbc22683110496257c29a408f94e60ee45fe8bff145e46b491480cb1042023c05b41c58ed20c5a063c46d025a0f9c26481c503761da4063423187b6001c024812d07c61a042e3869a81fb2504128814309ee03f43ac94cd15f508b605a83ad0f1246ac67d870b06b5087e054858c843b0f6c00383e301ca08c2105c3f107ce01241ed8007259a0f8c229839108f907ae1d792ff013907a66a585b529f907569fe83ff00aa3ab20e8d4eb064654e20e4c47f1d29070eaa9813f044506ee02483db0cbe16ec21941b78c5214ea0cfd3610299066e6c394c32a76411a0c6c2670cad06260f0894c82c31bac1d284eb222a4342034c43b0b7a46dc244918500d256847878161045905ce190852c8293032c074877509a501961d48064828f365465490ae824f24a40fe405d84a606140c483f9024e4f148c1805d0dd642bc0a38131826206140c48512828f) (q (ReplayFast.packedGroup 6 0x5492139c36d1421057e162815f1bd5041e84e80570042097c0138245001e0b1415e8b5f22f605ac8cc80d919361224a06402184be015c013843b2d32003c1628273057a041c1118283069e00841bb933085070b545e7835b0efa47843e48a7708d5041e02b8027001e4d246f5827304be5a6412282c50446041a0afc32f06b6515c86594eb240654e2083c06b057a12c421d9549034e057c1a789d30dba1b848f0837b04221a2c27886cb020e3bda0afc32f179e0d6ca2b81d102bd09ce12f8057004e091400782c5213a314c15e8b5f058a2f3c0b5843b2a924d240afc02b02be49ec131826882bf0cd40f685471db9015e13c802708765a64122800f058a097c0af86870e561cbc00c87cf00ae088c1ad826d0096069c13942759fe23fb47938ee91f7254447b34273a8ae1a440ed89a308aa178c1964057858a5a64395872f0f9e4274397868709e21a440ed865b0b7217e4317805682bf003c16283af04be009cb4c84b108760914139815f06e200841a784cf09e247843be8864804319641ad8bcb2b4225b4010918682bf003c12280272d3212c412f8273058a0ebc136930f04ea0d6ca2b90ef02be45c213ac02700965a640d3822308761a2c4d192dd081a1f6a139c2c500d60ebc1ae826d070e19bc197816b213a314c5af930f057e0f0c015956d18ee105481080cb240605b43c08d2682db05b478e4261ab56358ca6b943284bf009c27c41a7887636bc1a1805789121302015cea31ea24c047dd4027801e0b14013802b00ae09bc13c81a7008e003c16286872202088c0be824b05aa0f9c595424b9bd602cc4bc41a7823616640f691790d320d3c1f393531ca62f2c0d3405780ae00ac0138245001e0b1415e825900d61664197824b0d0e0d6c175825f084639b4199833884bf4404930811b0b7e2adc6a2857d0a05092e591811a80af00ac0138245001e09b402b82c509ce03ec34383a306b60bac8738f071fb503ee1d781eb06ba3a8c7fb8eeb1ed229ac7ee405788460b14273805704961a1c1d1835b0992439c25e936101f5092e16284e703d5015e7518f511fda3ca47f380571f8d08961da81ff044d00ae007802b02360b1439d8b2283a3074466141d7873e3ba20e5cbd7039608920ead09b2746262414f8328805709e484d826d004e091400782c50056088c0ea89df05d6075c1a785c9073e07841d781eb06ba3a8c7fb8a6b1ed107560ea834f2d9507560ea83a32d8d07561ad831d075e1df41b88b5b0ed6127c26440fb81f63c9a0e5c175053607ec78940399e763fba015d09b17ae0b146b1911b27462624a1981cb06ba0ebc38881d502d20a6c21182d0804f003c015917b242e314c84e8039049609bc1628599023612ec27391052202097c5e59331004e49f41f3846903b65a8c947823787c608da12fc11b058a466455b424b858a166408d8c19156d00e600782c50056139c2cc917b18a642740b5824504f209b422280f5044e1cac397803901a2166433f83e7046e0f8c2c7851f149108de7ee8ee510863c8a01cd09b09ce108c264848d00723a845c18e8c8073553403b87930f2e20cc3d18e231f8e3c7c7b080391dc1089e8be83ae841b0f9c16284230992190c246820d1d4208967548e990ec63a7a106d54d00ee1e4c4198e231f963f147a482871e3d075e1888ee881eb426c7528f2b1ea63dac7768fe9044e014c04883d101e9072e04893a32236512c535826113be1f843ee842310761e6c3c282c71eed00ae84e8245001e0b14015816b058a09e413681cb0e225b2c0ead09b17ae512c6b1911b27462624a1981d513be18e406741d59312108c7bb8cab228e32d479741cd884613047bb848d1141072e16296cb03930b141d7944b2746472404e82751f0106d66d7945a835b3db47ae80d51ed1069e0238225023505f623d831282e338ec7dc416d9dbe3eec6dc8f5e827f00dc392871b0ac22612079cf031f5903767768ea51ea63f7c11b8f6a812f1c74a9740859e5e1c6c79440718c721412008ceef1d4e3d547f0903b1f7d003e127802f001e0bdc179801100e23fc47d48ff30e3a55bc61e4071805e003c17b80111fe60bcc7d482e91efe3fc40428ff11f523fcc38e8f7f0c8e08ac7508fef17ae0a04774824500660c447a78fdb0b4a01c4a658c9b0c0212f4161408584de156a038c5511f9d0046017800f05ee0bcc008808500e22fc409f8aff0732307c6218c3c80e301c405d809701ba310ca7840dd817a011413782f705e60ba4807837f0e0e1d641f387b51599025e17982e9012d01c609f82f3050209641aa816b016601ac174832f028204bca21807118860f9ca7896990876218c25e83f7289a422c2068c0529d6480c865407180e2029cb4c843b098210149b04071a9e24d844318071034e1ed204bc0bb10ba489a042cfad0ffe3a541c78fb1006e2242027c11b1f5a1ffc7a2838f020626ea008c01106a62a62008c01101760d4c19d8aa280230bcc197828104b20d4c310400f805e0cbc00783a7048a0d541a4806b0022305c13780c50172013c60f8ea11e4e05c47b38f4f050a3fc4aa18fef015e07241dc80350962311462d84e5087e1f445d994e102fa120c28c871518b900d67508f2702da05c401a8f671e9e0a147f785a51fe2550c0e48333098212340428fc5084612547dc8bfd28260abc3b983c8810b) (ReplayFast.packedGroup 6 0x13a41c383ef07ce06e419784b10982108c246876910d2051408386bf069e000c4b980d314e62ff40478a2f0eca1e7c3d080cb103220cc3c286ef0a3a45347e58cc5036e173a083c35b060a4454783814c81a73fbc7a98f831fd2123c7e440c18042034c7318e4d09ce03ec12283ef07da0f9c00782c507420b3c1da86dd0cf61b8408380d115460ccc1f1877b080e102425580c11381041e37086dd07da0f9c26084230ef612bc25a837281a703ec12283e70042003c162826d01a60d3cb658106807300e407a4107a236512c9d1810702d22a8a069c3a121360f9c162835b05d60c1487389df0982108c24680d3020e437c10681cb029b3d3c092c5531f89041e211909b274607540e640fb804204d4110863b024a348401040d39ea6154c7e440a99f5a034c3ff409faa92426c7428f131e5a3cac7658f1d02a60f82027c2d91ffd009e16289892b56358ca19826107c21c4441383af21d24e82010c00f058a0084013804504f6013c64383e7069a0622027c021001e0b14013827b017a09bc0228279009e3a2c38483e72d3210ec82984bd0e76549427588110e0211f204acc451fb5013e010800f058a009c13d80bd04f20f9cb4c843b097a1c24a92847502d609340268b230ffe3ebc3728e94804f025401380210222091400782c5065e027c14881011d72013c5f9873b057e1c2433390af27d20b541708305069a1c0c3fd8739103a13ac3b683c70152143ca9c8fef1e9e3a843f28fb8809f003c162809f0042040475c809508765a64013824501f6321c15e9657009e42bc9f484eb06364bfc409404f857a10ec027859b02ba07b40f0866306ee35141a7853f0efa1daa07dc09f00420254b4c80270306061c1a682bd034e2bba04fc095004e0084088800f058a03ec04f8bf30e76498457d835b09d607fc0b39199220a0af48df940d0265027e010800f01f6025421d83f72d3212c40138111048a0cbc08382bd00d60964845809f0b0a1014203814d0e4e4d82083c2c5009e07b44ce82bd24f646fa07dc021030e060c04a843b07ee5a642588027065e0af403582591906422c04f84090499027e03594b509122ff4515832318910256013811b001e0b1401084ed0e760f9c4ce40278042091400782c5004e1c2404a809f0032003c16281011d722c24136871101fa0d6c18280fa81fb0d341d192b4813f006414b8b0b0306027c10e4095804e00840888245001e0b1407e809504725a6421d8711070e003c16285c906b60c14a2b81070e561cbc3e7887302674d84185410784da03ee081954901f60f94415889f015257d426d40a989f63a9a04ac0fd08765a6401080270e120e1c088800f065e04e40948095020e199c275872b0e5e19fc34882e50f9e1fec28183a3103a036c297847d015249945fe41078042009c07e9699012a09140b5812902720d6421d95490e1213bc08383a3048611f4a3284c118b6023424682cd066e05c204ac1a70129041e01380fd09de008409c843b2d32069c04a854d0486102426040fd804e0084122800f058a012407e84ed045903f601084ed004203f40c180270e120914585821c81fb00842768245004e0084585809e81b33fdc45e8fd0813f108c024812907ce13243f6857f043e0252013c021001e0b141d78027047203640808297190e0dbc75c96990876595c384821116b6368416a81e1013d03ee74b8fb91f7a3d1c71d81fa81b30cbc007802102220e1c1628027075e09b48e4805706ba036433382e50ff6207406d956d1f763fdc77587811ed10366197800f00420e1c162806b004e0ebc13691c900ae5a6425895490472530c1dc824501b21afca6684f7033203b49ee956d18ee10549548629220e032c4108dd10a3a07cc0a581fa81db3fd47dd96b31ea103661ad877d28ae461c31e4057809213b407e4027801e0b141d78387004204441978187069a009c1488101216607841b782db1d7215c404a87fb22fe207406d8057087636bc210405787ce2ff2013c00f058a0d641d7802104da0e1c12291c9004e5a643be8056813b39c476a93011dbd015e21d834d02d6044416281a7012a06c402b8bcf04d200aa02bc1990876015c2448787056d015e1e188ff17fa2c344a48a2e804f003c162826d004213a407d800f058a008427683af04da47240b58423013a3fd47758ff91d463fb45e48fc68043091400782c5065e009cb4c84b100ae0084057810717e603641ad80ed04460b145f9835b063622cc18e826f0e76542c27893b3277604cc3ec87b481db37aca2b90cb29d654e43bc8d27019601aa06cc1070042015c00782c5213a036413782cb0e750366083802100ae009cb4c800f048a09bc9a48cff22f605ac388866f087655241f28827105643a444f80ed08e20abc06c81ad02b2366487640ed8d22394c2bd84c1080e03b2083c02100ae009caa49699048a003c162826f020e057c111825f069e4154a8a81b51795097e111843b058a0d6c3be831b116613e45e791e1050619720afd4c32a920b146f58bdf2692057c35f81d18cde26ec7468f451e2654ac4d5415f80d612c4197835b28ae07441849360820f0b1484e917b020e2d7c82a41078cde0b145ef934906fa07b4069ce951e8a054c1f2402180ae009c122825f0042041c1118bf30876003c16282bd00d609640af865905aa034c13982839b5e))) (q (ReplayFast.packedGroup 6 0x18e0e784ed183e515406382308073007c1d082790006015c6918c3d004e003c726807b00721b74370867b0ebe13142098489032a138c2fc84968073015c13c801f04da000c6918c3d18721afc0138039010a091403180dc810b3a9c7f88c031e59018e30486391fb63a7479184871e9900e613c801f1c9a003c1978003004e015c6918c3d04da0e8403d84e70dba143c3338e6318721afc1c384c50986132c23690490ef6018c25790eb12da18241dd806b0de20ee4314834f00722fc461c8c3d0ee246b440e8819185e1fec23b82dd0c961aa42d0822b12c2221203dc2c509e6437c6b193a32236300c04240639e5a3fdc7f58eef0f7e3f5202bc027001e0b14122835b003e000c1d683a1058a439c9748410804f009c0c7801e804f067400fc027003e2fcc001800f058a018a00fc027003e000c0078245058a0d6c18280971f5a3a543ff88dd1e89009e03d8789003e009c03d800f058a04441c394c300060cbc1228057014a0b6c148809e814b1fec40e83bf17e1027e162826d075e1afc8e489b901d9015e14b805680f7003c162801f06b60c14122800300f61c4413683a321ce4ba47508fef1fe23d9c7a78ba50b0638443ea407b800630e400782c5003e0d6c1828245004e09e4088838729860cbc1d7826d187a334c1ae809f00f60b9427684eb0ff65524081911525fe207400383c11e6a2bf204fcc3d058a465c33580db16062a7440e88210ff61f0c16d829d0522106a03dcffd1d523ffc7ab8ef11ede2e942f487d32311009e0138789004e1afc0018c39070e007c007832f187a1dc4122834f217e01ac03d91ad103a20643fd809d1d0a3cb47958f1305ca0b6c2c181fb061e152a04ec2c5183501ee61c8629217e1dc416282c1150e26345cc898f1e5a3cac789814b01de0332013c00f058a007c122800304f209b40138c1b013d009e162835b004e0e8c16290e725d2306c793402792a20b141978c3d004e01ec8d6881d15fe2a6461d87fb0cd6064203dc2c1232e3cba013c5990449001e7dc800707c9007e013801f0006003c03d95490006003c1628245011e025e57f839517e1023e3ff8e95006e02a203dc11b014e560a031caf7009f046c3ff8e952a9200dc0314027803e013caa4866f22f6000c00782c5065e01ec1228027015101ee001800f058a2bdc031c2450151013e00f917b0236000c007832f2b06009e3c6918f04b201ac61c8bf12406289200fc003048a007c13c8027183e00d609c848b0ad61224261849908a61632015c3af253226e2013c01f000613b45eb8c1f001e0b1427482790252061c1ac802b0e222c2c8d581bb22fe0e8c10584c308da12343808a650b3a00d461d89f7009e03f4013404f9fae22f47ff4027809e1b14013404f9ff622f47e9403581b23baa015c1eb1fda3fd47fc86c51875009e2318f7e803f0d3400782c5003e009c5af8279003e09140b5800f058a027c136802a804f007c337834d001e0b1427a81e104f209b4013401f869a0d6400782c5003e1114b65401fa2f60d341ac82450006003c162803509ce09e4087826d21361664273921722f605ac11387110cfe1cbc395804f183e0fcc07a83f5003e0f8c8ff862b0a3e4a841b58a48803f3c8c00f8f651fc23b9469f9146809f19fc2cc84c509860fcc236851f016e18b201ac2450006003c5eb8d631872097426284c308da1234a91826d04f2075c97281c88007093c00140218b5a3f02003cfef1d42054c7a740038042000c062800f004203ec00180bb048a001c01a843b087e130452184052a920b14278888717be37ac9a4936703a100d613c8002800f00841f68003008e001c21183e704f2046c1378245017603ec00782c52cba00d45f9804f09ce1b8405c834f00c6101c204877b289a0864237893680c709e416294db08ca25e47ee8fd91aae3f34199807b1561013e027809718b900d605d82c5049600d43fc83b4806b0b145ae80b300c5001e010800307ce011c137843d001e0b1407d84c901720b3c122806b096209e408d83ed017602bc197965d01ca513494d80070ef626cc237870c800f2a8c9b080348007023c010809d000612242c280fb0876001c122813d025a003c162885b237e02ac30081ab289a103c2f8859b09d6157c8ef8b6506b61d64293409d811e0084001843f0876001c122813d001e0b142608a431b5e101c20486d10a8a02b4aa48103015253f41338a7503b6174a047c02101f6000c21d8007048a003c1628387039e074c01286d1011e1614244845708b2029443485b5075a0e8404e834f14320c5ca1e86cb24350276284835b0efa0c6ca2b88250366149a047c43b004a044421f800f098236bc20288f7069e04ca003c2450006008400381df2922003c162809f037209b41d0950b04ea00ac0ba82991d4e3a5c6578e8e8057040caa4802b013a151c74b8fbd1f7e05b47ba8f47042a0a4c02987d70475001e00782c5048a000c04f843f096203ec01081df17fa29cc1978387077e20843d88aa304da09d40358175216a28ba001c0fb0042003c1f383ef048a000c0ef80a7025a13b485382c509d2046c1408007289a165c072842329b618447728fe31fba3f647f084a11f99001e1318a7480070304276802103a6073c07d824507b6003c162800301a2001c01282eb07c6520c1a7959f0389000e03582cf09da) (q (ReplayFast.packedGroup 6 0x559c08d88a305be079a007c0210006095c0058007101e003c21f843b046a46dc2de8017025602fc05c817305f5005e0d484b1015e000c12b823300d6530c00b8aa7008a414c02180570d2653fc07b847308f2130202bcaa515ce05244f840439d2a05e47d44017a98627b406580e90f52453446f92910e820ff45478a81071648a2007c007101e000c12b800b0086001c407811b0006095c005800f087a18cc2de81a90092029c00b8aa4809306a44a2811b154e0c0ca1288a30b321eea007c11b00d612c423d8e53009213b40074049a98602bc55389ed0196559c07496891576541426940218006002c003802104de1b0c0018007001600841378edb04b23e6c7cc8f891d26095c0358051009210fc21d8f8b236e12c41fb85bd00760f84915908b2406209c5fe90f5230a12f48668223129601847c781411941012676d80491f2219dc07085328093029c0248f951f1253c46a28263064213b42b28f9680a32a9c78c81bf0671008612b880f0042010e062812b03b100867cd8f5b0bd2203c7c48e9304ae0104010843b1f16374c0d489850e2253c2010c80f1f32160c4a28039004101067ca80b31f2100e621184ed041213a402740219f120b145538f191f2e03544409286801b39d429593ae801700840038003052a002c0b595490112141c12b843f087601ac11a84b1060a52c400680af04de00e459192f704fe12f4a0640399f5a3a543ff8faf1f523d7401b86cd2cee598c418942b055a0f12006c08904ae10ec2de91b72c1a0a54407800d00721cec126826703b500e60f68263049900367d687ff1f5e003476e4021800e000c14a960d296213b400cc11b0412029c542400f8092095c08d8209001e10f46a580bd18b5003e23d817d0b024d4c39a94b32a022a92005c003000e003c01e843f096201ac749816b1f123e647cd95491f1658dca1593b509c213fc06588310c5218dc00580510896134c3d380e9037a4942007c003007a45cc8eb8193001e001c39b816b09d2000c01e8e93000e3e247cc8f9b04ae160c00c843d0cee1454568848d004209bc4a28c71070500867c880731db5006601e8423009e005e2768208801f000c01e9552800f001c001803d001e005c375824701120064093835f22a900660018007007a003c00b80870112091c375826d04f2000400c915506be136495d86cf0cb2008421b817b01121bac35f803d0bb2157c1bc859d0ae63f7c9418fb480431bac95d9649085626cc2b38306803302244e28431259e032200bc00f000e000c01e80892c99003e1368279000e000c01e800f002e010412382ed05f248e400c859b11c60d4413b83250d8e1b2435c85668033000c003803d05da091c17c92390412271417f88e306a23c1a00bc0030f06001c00183dd05de003c1368279097e00f400b8247010e238c1a883250d8e0c9c32986b90d2e15a200bc03d008610c42cc824711c60c9436386c91272116411b400f8112001e003800304da09e41d493c5001e59343888e931f363d6c76d807b045217a4048803321623e2c211801709da13a41048062802f3a4c7c68055079a3b6c0198f95154e3c6401c801700323dc2007c003000e0ea41d1826d04f2064c8eb917304ae003c21f843b236e09fc24a80ad0499003e0c993c500ad001e007826d0006008421d8257236e16f46e9816100de000c007800704f2008412b843b087e1bac1628aa700962a8c25e822f0cb201a2037c003001e09b401082570876374c2de91b702c2064a010c003001e1bac27681570041018e7cc8f9b00f6160c211804e801f09b413c8007058a000c007843f0876095c0358dd300c60214088806f09d6145488a84bd033d01be162844b0786082455a964d04120ee408195491d263e647cd8f5b1f2a3b6c7c58f9d012217a40b783cb007608142e8928925061c4c314882700de032c2d081a10a8102161e18aa7156a59341048667154e55247498f991f363d6c7ca8edb1f163c6436080910bd200ec58c87810a8e261431a853c80c7000c003827904da003c12b843b1ba61df4162819323ae490c8b983af02b6456c27b86d306ae04e40f4400f84da09e400382c50006003c21180632c9a01ee7498f991f363d6c76d931f1f22160c06740638006064c02bc4ed041217aa007c279000e0b14001800f004213b42748bd704125934027ce931f323e547c6874b1f25003e162816b0326490c27684e917ae08240f5800e80733a4c7cc8f951db63e745e48f8c800f00bc0018783005e001c17c8003154e58341778257007210fc21d91b7129616f44398aa2807300bc00382f900065834010caa70951007e7498f8d0fea3e2a003c02f074e000c104802f073a09e4136800705da510c0a0801f02c6447c5ca87990bd6434200fc2571ba617ac21d400f9d463bac7fa8d151f8d001eb068aa705920a440514003849e001c0018021003e003c162804f004f348c01c4007801e0b1401382450042000c00f80572a92023c1ad80630176071c08190a5214e2ddc003858929a9018e4778c1e80af046c1678039987a0e5c5f8402184da09e402b801f000600e4031875f000609e400f805704da00e403181032a92074c0e783a1004e29cc6918c3d18721afc1c381b9065e12c426284c3082612240ca85110ef611444b38a19004201ac5f880ed220e048c38d85f72505) (ReplayFast.packedGroup 6 0x12c37540078012002c3f98003000e004c007803d010e091c010802914360502014c6eb09d606945f980630152028407f90ad024610ac06089da8043004c3f980030012003c123808701021bac0d2800705f6008401486eb0cb2592421385991366286c0674021801e1fcc0018013007a001c0048247005e0b4c7958f2d0b063c4c793962d112e20bc04081a517e600840608f1d007e0f84765402f9f523c6c7d687ff07b23d12014c659018e148c08281ff03ee081c1c180b68043004c3f980030012003c12380812c921bac0d2800717e6109c08c89b3007e35142af401380121fcc003800304ae004c01086eb0fe613b418a813d087646dc14090a7028e58446e9402180121fcc0018013001e1bac12b800717e6002c20f80d1005213b421d84eb0b7a374c28a855f0d62058425e82650832030412a8f8880333e647cd8583009d004e00787f3000e000c12b806b00122fcc00586bf034a2a9c4f68019002629ec96c826f03bd00665538f891d2a3eb43ff8faf023601c49da843b106220a46e9880b0f0a0c141a3817f0b9d004ea648397072a2962007c7f3000601e4004400b8012002c3f980030dd6001c04481f10fde374c8d886b51b2a1a2c090400b8fe6000cb0640098026002400c87f30016003c15a8558801f002400c87f30016000c0078081048e008406284610e7d004e00c87f300160d04004802f0172006403587f30006002c003800f00da091ca2e80a7002500be00c87f300160d04010c7f3000e029400440198fe6000c00c8f91007a002c01740198fe6001c0018f89007a008400580091f2a00e4062801880731fcc001803d08963e540038f890042002c004828104b201ac12b8233003212f4144914d1032562ca9c821727d60eaa00cc4c126c21014069843b214613b40f140098fe60024005800300320d0401e401980321fcc004800b000601049228558805f02cc7ca40198fe6002400594c3000e000c258801900da10c401e8ba313d203dc0358247019642d431487a9229a0a3412c802f082e02ac95f402f83f2041c27840198fe6002400583410fe6000c003800b0012095c119806b0962530c7c4802f047a0064057826f00722a9c02280d1019a498420c403993da032c07487a9029e45349488a8e80331fcc003800b0012000c12b802f047a2e54035828104b23a4c76d80331f323e6c2c184b100320fdc211908b1f160f9401d922b104e480c87a8bfd219a461425e8f8f251a4faa017c7f300063e647cd8583000e002c00482571ba600bc21d847b008e00e47298241077a07e2017c7f30006001c005800904ae01ac6e98edb0502096400ccf8908760144276801880130024017400f801e00ba024c049005d0086010802e801b0b140064019858a00620a0c2c522a900ae162802a8267070c017406580ca00ba02ec2c500b9008e162802280cf0b14033412f858a16da096c2c50b55022e045802e80bf0b1402f40a1858a0282095c351005d04161628104824f09dc0174123858a0e0208ec375005d0466162811c821f0b14135410d834600ba083c2c5133503f616288ec81f70b1418c40f7858a134207ac743005d03cea2c802e81df1b0c01740e1aace00ba06ed665005d036e162867281b30b1427b40d5858a25c2069c2c50c8503461628cfa819f0b1415c40cd858a2b5a064c12b005d031e1628b5e81830b140f640bf858a27ba05dcbcd005d02de1628a10815b0d2c01740ab858a07f2054c2c5190d029e4a1802e814b27cc01740a3858a392204fc52d005d025e16281e0811f0aac017408d855200ba042c2a7005d01ee177802e80e70bb4017406f825e00ba034c2f3005d018e162814280c305040174057858a0aea025c2f9005d004e00980c51759004e258880f04b229cc0314009801e091c001803d0016001c00988e306a2246c4a1945d001202f4a068faf1f5203cc6284009801e091c0018007001600f400988e312865174407826700121e44193956705e2029c245820918b5002600782470006001c005806b007a004c471894328ba203c133891b19360d4404380092886486436482f10556046402b868905623ea2004c007001e091c001800b007a004c471891b101e326c17d829100961484a78848d1f5a1ffc7d78f451f460024150404b9fb63f7c0258f228027003c1238003007a01ac0058007096210ac009806104de414c034894328ba510c04d80bd0e8e0bc408c8735235101a6471803c80c310c425894c3007a01b4035880f04b201843498063128653fca2e8c4304ce169a031c1e511ca279a030c4b100d6238c1a8891b19360464932801700ae3ea2009c00f08625524123800300d6002c00383dd05f6004cab384b1007a238c154945d017a0462025c1770d9a028a009c2fb101e59b4ab382fb086212c4040803d00d6046425e8f390446278c009945d06a2023400b8fa91f723c9c77481bf1631005e1e1810c801f003c00b826f0d85005e001800f04de008412b806b0016001c00b843f0876040c11a91b7096216f4025806100c61a4ca7f818d0a05018e0018257087616f421f84b1236e08d4035800700ae0bc44a59185023101867d68e950ffe3ebc7d48edd008648ac27086cd0869012e12b8017046a09bc17d804b063e05cc1118c82802f005c05380170236238c2768057841259945524017954e)))) (q (q (ReplayFast.packedGroup 6 0x4ac1e792e91e9e31147ed84c509860044086848d0249003600080070016091c12992df00b2000c5f986eb001a003c17d8021077a560c35884670a45003e00392c100be036c1404001848e001c005825300da0164035800304f209b40008493001e0f0c61c8c3d187618a41048667009601ec00f8ba91f360fec76d8f5b1f323e5478c8781195e1b04152401f800e30e402c8305023a49b49748fc51e9e31147ed80990aa50046262846d0115003e000800d84a600c2000c00b000e03f413c800300d601b4123838700020d0407380591f36094c7cc83fb1e860a8476d858704da3d6c5f88c3912a210b41c640018016001c07e8279048e000c35f8001001e004400688f88023091c03683fb02a226ec7a1400f8016001c07e8279048e094c001800f11f2027478c400f8d6237cca188523040e4aec37596490d7e1a2c01581dd00220c1a006c27900063934291400b801e001c61c806b0c520034005827102d6000c4da8c530222007c5f98c3d2b063a547d787ff0c1250ac27f933511be013402a8f450fce3e841248fb71ba61fec2de86ad0dd65644333925e803f000c006800b04e223c41c3800f001a314c0888003089645cc4da81a500d6002c00380d90522005c77c85c100ce00ba00bcc390c52199c3f782e304661fdc3fd914d103a237c8f98a16801f003c1298247001a002c0018007278a005c14a95830041005e003800b04f2000c00682470c1e094c9e286eb001e1abc13680172592592404186bf003e00d413e80d7183e4cf4015403584a6091c2ff802b095a131459380ec8057130c98585431fbd007e003800b04f2000c00682470c1e094c9e286eb001e1abc1368011002f0e1c333805b09ce102c01580d504261172007c00d0016001c02e400d800e0034129800b000601f400b801f00520a54ac1878d0e06464c01f800e803f005c0038c3900d618a44a8800d04a601b4005827102d6000c13c826d1876082433391931f363e647ca83fb1eb64c7c36081151f3617a478c95490bca3b6c2a38caf08861e0200bc00d000e002c1388185030204c409a82bf001a0444003806b1872094c036800b04e2000c1c3827904da30ec104866709da55248c98f9b1f320fec76d82e51eb618e41c691110ff9003600f8007049200549c9801d0006002c00b917304e200e43968c1f001a09bc01a4039802e04d4003801f057e01ac61c8249003a1704005827100060e1c13c8067220e00d45f6401f800e000c12b800b002e09c40b58c3b041213b4aa484eb1f6e464c00f402f9872441c5f8400b8276002a016cd87004500a67d68f891b7e3ea2012cf9b1f3a1c6c7cb400b8006002c15980b1002e091c001800b0566005403f8021000e55aa010c02f1f11005e0018192801f000c0038f191db606fc57f400b8006002c223800e802315ac60f400f8326094c08b400b800e000c28d819304a6091c007807b1cea01b40b5800a801f001c10484f90592064c041806d02d60704aed8305014e02b44db834502261d8440385bb01ae430c9858f4d14263f0a005cd871e323dc410783fa800702d41288002800f002c12980068017003c01080110016001c3f98015002e0bf41248101004a09bc0968402804b003c01080070016177c3f9801d0022005400b824900d600945d182fd020217742eb8281021e099ca38921b0ab1009617e8291032e05547cd8f891f163d0c7ce80292c6e504c38e947d0196466c4c28827105a18a42ae85610bd2430c454828d0cda4b1c4ea87e6802f001c00a801100160caa007c01704de002c0038011002a00b400e82fd0072023c394812b004a1004099800f244e26fc9a9886b01360a8a007c401008a023c00385dd0bbe00743f980bd013e37640078136802f002c00385df0022008400a802d0fe6007401182fd0072023c394806b004a0a0413380dd0256100403083eb013e143407292610a42005cb524039807209bc01280450016001c2ef80110042005401687f3003a008c17e84010aae03d439181f503fe0804072816501f24d4c290800f040500e600580070bbe004401080150fe6007401185dd0bae0bf414081090176505429b80c2805b092400340239f1658dc0114025800e0054008800b056500860058011000e00848b98193002a0bf408085dd0492009407d927d0c7d009600582fd000e007401c40239f123e6c7ce871d216215842944011800e00540128111000e002c2ef801d0fe609b413c802d049200441a08103032e05547cd8f8b1f3a3b6c7ad82051e860f2c114878101be024441880531c35004601680070492009400e87f3032e002c2ef802300220e8c094816b003a03ec02b81af08920b5c214859480231fcc003800b04f200b401285df004645cc92185dd0bae09b42ff8641003a065c124816b0052475c2ee81390072056c31f86f910e21aac126804d01f200442bc8fdb09363a7201cc09709dd00b63f98007003a002c2ef802504da09e4251802100d609242ee94c300e600b447181630d921d1c1f5911f0d5500b6081819702aa3e6c7c58f9d1db63d6c7b88029040a3d0c1e59663027e191c81d8675195e1e041c685e906ca209c02981a1005900a60aa8f8b266a3d0a012c007002a001c00e84f88043002c12d40138a9e3ffc7d7871f1fed003e829843924361024085802480170944003400980d2) (q (ReplayFast.packedGroup 4 0x2a6461d8011003a2a9c02582088023002c2518223000e000c0358009070e30ec0008a990a3609e461c8a7300b2307c553804b032e08242e08249002e1d840938d871d263e2c76d8f4300322fc2007c4e901c10026000800b0006001c0048bf3001a003c003800917e630f4018801500b2004a006cf8900862a62004c001001629cc02c806b0006001c1c3827904da004400488f915323a4c76d8f5b154e00cc048800d0b82007400a81971f1624f4017400d8d7e095c3758dd309da0032004c279070e00040058a7300d6000c003851b0946088c54c8aa70096002492d85c1003a307c00bc05900de01840ca802f09624c2c242845301d5004613c83870002002c539805900d6000c00380111872005c2e0801d002a09240978bf1032e3a4c7c58edb1e86006681d9106802f00040018007001601ac1c3801115322a9c08886b11be609b413c81a50d7e29cc02c8257278a1bac11f801705224a74b0881ff09d6036400c801b067a10645b68bed08b2157a008c6b10002002c0018007006200541248127154e0192007c0272b05003647c8f8b1f3215547c640018016000c0038001001a003c1a08f8917e20e5c1ca8c3d192e2bfa007c00d0002091c003800b04a601640018c390052003c5f88d870cee1314078821b0b21003e61c8059060a) (ReplayFast.packedGroup 3 0x2c0098bf125d20004001800d003a095c11980110236038c0358c390c5229cc02c828104b20a2c8a688192a76361c042911501de003c4644013800e000c0058009002d00360088009000201640058003000e003400a801725d221c4016400d800e000c00580010022003461c800900b2095c009801904de0324111801b25d2062c03a8d8709d6008a00dc059000e3a847dc8095006e047c26240198026000400182570466001c005806b0022003461c862900120164140825905161f9c8a688031032005c9748c1f04361004a7880f30335005e56a8f948027001c000800b00062a9c54c40118012001c000800b0006))) (q (ReplayFast.packedGroup 2 0x2c0038005017e000474980591f3630e4539806b07723e2c1e5858b2c6e235441388310f3a3e545f8953b104220648a681b700a601dc9bf816f0196480c94581f2800b001c61c80090002016400580030022003400e80e304ae2fc4007826f246a19dc6c381ef047a08fc04680050e7e0122007c009000e) (q (ReplayFast.packedGroup 1 0x2461c8005017e3e6c749800d003a095c7cc86770b061314261846d246a0fc42468f8f1db6179c04988bd0f661c440128f8d01464a72006c0030012) (ReplayFast.packedGroup 0 0x16000c00380590002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39167 : (runProg 6 (evenMask 217) (s39167,get4 s39167 0) p39167).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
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
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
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
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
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
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  intro h18 h36 h38 h48 h82 h84 h86 h88 h106 h108 h110 h112
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39167 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,Z7325,(R u1 Z3 1)⟩,⟨(R u79 Z748 79),(R (R (R (R Z4809 u48 48) u72 72) u87 87) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1789 u36 36),(R (R Z5723 u38 38) u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2745 113),Z6580,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3763,Z7802,(R u84 Z177 84)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4999 u120 120),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R Z1971 u110 110),(R Z5872 u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2998,Z6728,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z440 65),(R Z4026 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1339 u82 82),(R (R Z5154 u36 36) u120 120),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2212,Z6135,Z2212,Z2212⟩,⟨(R u127 Z3153 127),(R Z6988 u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z593,Z4494,Z593,Z593⟩,⟨Z1496,(R (R (R Z5555 u38 38) u48 48) u112 112),Z1496,Z1496⟩,⟨Z2541,Z6256,Z2541,Z2541⟩,⟨Z3318,(R (R (R Z7223 u18 18) u82 82) u110 110),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3618,Z7436,(R u65 Z25 65)⟩,⟨(R u79 Z785 79),(R (R (R Z4859 u36 36) u38 38) u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1817,(R (R (R Z5758 u36 36) u38 38) u120 120),Z1817,Z1817⟩,⟨(R Z2800 u120 120),(R Z6616 u110 110),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3814,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1259,(R Z5021 u38 38),Z1259,Z1259⟩,⟨Z2015,Z5994,Z2015,Z2015⟩,⟨(R u63 Z3024 63),(R (R (R Z6759 u18 18) u82 82) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4108 u48 48) u112 112),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1382,(R (R Z5188 u48 48) u112 112),Z1382,Z1382⟩,⟨Z2300,Z6168,Z2300,Z2300⟩,⟨Z3197,(R (R Z7045 u18 18) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z630 15),(R Z4546 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u86 Z1534 86),(R (R Z5605 u96 96) u120 120),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2596 49),Z6344,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3373,(R (R Z7239 u18 18) u82 82),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3663,Z7660,(R u65 Z63 65)⟩,⟨(R u84 Z953 84),(R (R (R (R Z4898 u48 48) u72 72) u112 112) u120 120),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1871,(R Z5788 u36 36),Z1871,Z1871⟩,⟨Z2912,(R Z6659 u110 110),Z2912,Z2912⟩⟩,⟨⟨Z291,Z3848,Z291,Z291⟩,⟨Z1286,(R (R Z5093 u38 38) u87 87),Z1286,Z1286⟩,⟨(R (R (R Z2080 u72 72) u112 112) u120 120),Z6023,(R (R (R Z2080 u72 72) u112 112) u120 120),(R (R (R Z2080 u72 72) u112 112) u120 120)⟩,⟨Z3079,(R Z6864 u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u106 Z505 106),(R (R (R Z4356 u48 48) u87 87) u112 112),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1410,(R (R (R (R Z5477 u38 38) u48 48) u87 87) u112 112),Z1410,Z1410⟩,⟨(R (R Z2372 u38 38) u48 48),(R (R Z6194 u18 18) u82 82),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u63 Z3234 63),(R (R Z7173 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z689,Z4646,Z689,Z689⟩,⟨(R Z1628 u24 24),(R (R Z5653 u36 36) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2647,Z6472,Z2647,Z2647⟩,⟨Z3437,(R (R Z7256 u18 18) u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3703,(R Z7713 u108 108),(R u65 Z126 65)⟩,⟨(R Z1048 u22 22),(R Z4968 u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1917,(R (R Z5815 u38 38) u120 120),Z1917,Z1917⟩,⟨(R u113 Z2956 113),(R Z6695 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z366,Z3882,Z366,Z366⟩,⟨(R Z1312 u18 18),(R Z5129 u38 38),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2125,(R Z6087 u110 110),Z2125,Z2125⟩,⟨Z3110,(R (R Z6908 u18 18) u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z551 79),(R Z4431 u36 36),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1455,(R Z5522 u36 36),Z1455,Z1455⟩,⟨(R u49 Z2518 49),(R (R (R Z6215 u18 18) u82 82) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3257 127),(R (R Z7193 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z723 u110 110),(R Z4726 u120 120),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5694 u48 48) u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2694 u120 120),Z6536,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3524,(R (R Z7276 u18 18) u82 82),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3586,(R Z7348 u108 108),(R u1 Z7 1)⟩,⟨(R u79 Z752 79),(R (R (R Z4822 u48 48) u72 72) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1798,(R Z5731 u96 96),Z1798,Z1798⟩,⟨Z2764,(R Z6587 u110 110),Z2764,Z2764⟩⟩,⟨⟨(R u84 Z187 84),Z3771,(R (R Z7823 u108 108) u110 110),(R u84 Z187 84)⟩,⟨(R Z1150 u24 24),(R (R Z5003 u38 38) u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z1975 u110 110),Z5954,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3004,Z6741,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4038 u72 72) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1349,(R Z5159 u38 38),Z1349,Z1349⟩,⟨Z2235,Z6146,Z2235,Z2235⟩,⟨(R u127 Z3164 127),Z7021,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z605,Z4506,Z605,Z605⟩,⟨Z1501,(R (R Z5573 u48 48) u112 112),Z1501,Z1501⟩,⟨(R u49 Z2546 49),Z6283,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,(R (R Z7227 u18 18) u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,Z7567,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4867 u36 36) u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1850,(R (R (R Z5764 u36 36) u48 48) u112 112),Z1850,Z1850⟩,⟨(R u63 Z2815 63),Z6628,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3823,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1264,(R (R Z5032 u48 48) u112 112),Z1264,Z1264⟩,⟨Z2025,Z6003,Z2025,Z2025⟩,⟨(R u63 Z3037 63),(R (R Z6763 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 Z489 106),Z4134,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1390,Z5192,Z1390,Z1390⟩,⟨Z2339,(R (R Z6175 u18 18) u82 82),Z2339,Z2339⟩,⟨Z3208,(R (R (R Z7049 u18 18) u82 82) u110 110),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4574 u36 36) u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u86 Z1544 86),(R Z5615 u36 36),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u49 Z2609 49),Z6415,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3392,(R (R (R Z7243 u18 18) u82 82) u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,(R Z7669 u110 110),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4909,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z1894 u38 38),(R (R Z5793 u38 38) u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2926 49),Z6668,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z300,Z3861,Z300,Z300⟩,⟨Z1291,(R Z5104 u96 96),Z1291,Z1291⟩,⟨Z2096,(R (R Z6034 u18 18) u82 82),Z2096,Z2096⟩,⟨Z3087,(R (R Z6874 u108 108) u110 110),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z517 15),(R Z4384 u36 36),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u84 Z1422 84),(R (R (R Z5499 u48 48) u87 87) u112 112),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6199 u18 18) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),(R (R Z7179 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z694,(R Z4682 u120 120),Z694,Z694⟩,⟨Z1659,(R (R (R Z5659 u48 48) u96 96) u112 112),Z1659,Z1659⟩,⟨(R Z2669 u20 20),Z6482,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3463,(R (R Z7262 u18 18) u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3725,Z7717,(R u65 Z130 65)⟩,⟨Z1069,(R Z4976 u120 120),Z1069,Z1069⟩,⟨Z1922,(R (R (R Z5832 u48 48) u112 112) u120 120),Z1922,Z1922⟩,⟨Z2966,Z6703,Z2966,Z2966⟩⟩,⟨⟨(R Z377 u24 24),Z3886,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1317,Z5136,Z1317,Z1317⟩,⟨(R u106 Z2171 106),(R (R Z6102 u18 18) u82 82),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3120 u108 108),(R (R (R Z6912 u18 18) u82 82) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z562,Z4446,Z562,Z562⟩,⟨Z1470,Z5531,Z1470,Z1470⟩,⟨(R u113 Z2527 113),(R (R (R Z6220 u18 18) u82 82) u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3261 127),(R (R (R Z7198 u18 18) u82 82) u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4740 u72 72) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1750,(R Z5706 u120 120),Z1750,Z1750⟩,⟨(R u49 Z2707 49),Z6547,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3540,(R (R Z7280 u18 18) u82 82),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3593,Z7368,(R u1 Z12 1)⟩,⟨(R u79 Z757 79),(R Z4836 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1808,(R (R (R Z5748 u48 48) u96 96) u112 112),Z1808,Z1808⟩,⟨(R (R Z2779 u22 22) u38 38),Z6600,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3794,(R Z7828 u110 110),(R u1 Z200 1)⟩,⟨Z1235,(R Z5010 u96 96),Z1235,Z1235⟩,⟨Z2001,Z5960,Z2001,Z2001⟩,⟨(R u106 Z3008 106),(R (R Z6751 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z459,Z4070,Z459,Z459⟩,⟨Z1357,(R Z5163 u38 38),Z1357,Z1357⟩,⟨(R Z2240 u108 108),(R Z6152 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3177,Z7035,Z3177,Z3177⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4518 u38 38) u96 96),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1507,(R (R Z5583 u48 48) u112 112),Z1507,Z1507⟩,⟨(R u113 Z2569 113),Z6311,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3328,(R (R Z7231 u18 18) u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3641,(R Z7613 u108 108),Z35⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4873 u38 38) u72 72) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1857,(R (R Z5776 u36 36) u120 120),Z1857,Z1857⟩,⟨(R u127 Z2849 127),(R Z6635 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z249,Z3829,Z249,Z249⟩,⟨Z1271,Z5050,Z1271,Z1271⟩,⟨Z2030,(R Z6011 u108 108),Z2030,Z2030⟩,⟨(R u127 Z3051 127),Z6818,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z496,Z4166,Z496,Z496⟩,⟨Z1395,(R (R (R Z5427 u48 48) u87 87) u112 112),Z1395,Z1395⟩,⟨(R Z2343 u110 110),(R (R Z6184 u18 18) u82 82),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3221,Z7107,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z658 79),(R Z4586 u36 36),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1553,(R (R Z5639 u48 48) u112 112),Z1553,Z1553⟩,⟨(R u113 Z2623 113),(R Z6432 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3397,(R (R Z7247 u18 18) u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3690,(R (R Z7678 u108 108) u110 110),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4915,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1900,(R (R Z5804 u38 38) u120 120),Z1900,Z1900⟩,⟨(R u49 Z2932 49),(R (R Z6676 u108 108) u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3868,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1298,(R Z5112 u120 120),Z1298,Z1298⟩,⟨(R Z2107 u42 42),Z6052,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3093,Z6894,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z529 15),Z4402,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1430,Z5509,Z1430,Z1430⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6204 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),(R (R (R Z7184 u18 18) u82 82) u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z708,Z4706,Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5668 u36 36) u48 48) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6488,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3498,(R (R (R Z7268 u18 18) u82 82) u110 110),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z152,Z3735,(R Z7726 u108 108),Z152⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4982 u38 38),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z1954,Z5855,Z1954,Z1954⟩,⟨(R Z2988 u42 42),(R (R Z6714 u18 18) u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u1 Z408 1),Z3971,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1324,(R Z5140 u96 96),Z1324,Z1324⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z6112,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨Z3124,(R (R Z6916 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨Z576,(R Z4458 u120 120),Z576,Z576⟩,⟨Z1480,(R (R Z5539 u96 96) u120 120),Z1480,Z1480⟩,⟨(R u113 Z2531 113),(R (R Z6226 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3266 63),(R (R Z7215 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4756 u72 72),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u106 Z1755 106),(R (R (R (R Z5713 u36 36) u48 48) u96 96) u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2727 113),(R Z6555 u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3557,(R (R (R Z7285 u18 18) u82 82) u108 108),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,Z7382,(R u65 Z21 65)⟩,⟨(R u15 Z761 15),(R (R (R Z4850 u38 38) u72 72) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1812,(R Z5752 u96 96),Z1812,Z1812⟩,⟨Z2796,Z6608,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z213 1),Z3800,(R Z7837 u110 110),(R u1 Z213 1)⟩,⟨Z1242,(R (R (R Z5017 u36 36) u48 48) u112 112),Z1242,Z1242⟩,⟨Z2007,Z5970,Z2007,Z2007⟩,⟨Z3013,(R (R Z6755 u18 18) u82 82),Z3013,Z3013⟩⟩,⟨⟨Z471,(R Z4083 u36 36),Z471,Z471⟩,⟨Z1369,(R Z5169 u120 120),Z1369,Z1369⟩,⟨(R (R (R Z2264 u36 36) u42 42) u48 48),Z6159,(R (R (R Z2264 u36 36) u42 42) u48 48),(R (R (R Z2264 u36 36) u42 42) u48 48)⟩,⟨Z3191,(R (R Z7041 u18 18) u82 82),Z3191,Z3191⟩⟩,⟨⟨Z618,(R Z4534 u96 96),Z618,Z618⟩,⟨Z1516,(R (R Z5598 u36 36) u96 96),Z1516,Z1516⟩,⟨(R u113 Z2575 113),Z6328,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3355,(R (R Z7235 u18 18) u82 82),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,Z7640,(R u1 Z40 1)⟩,⟨(R Z940 u20 20),(R (R Z4880 u72 72) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1866 u108 108),(R (R (R (R Z5783 u36 36) u48 48) u112 112) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2871,Z6643,Z2871,Z2871⟩⟩,⟨⟨(R u86 Z281 86),Z3842,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1280,(R Z5054 u120 120),Z1280,Z1280⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6016 u110 110),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3062 127),(R Z6834 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 Z500 106),Z4186,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1401,(R (R (R Z5450 u48 48) u87 87) u112 112),Z1401,Z1401⟩,⟨Z2358,(R (R Z6189 u18 18) u82 82),Z2358,Z2358⟩,⟨(R Z3227 u110 110),(R Z7123 u108 108),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z671,(R Z4618 u38 38),Z671,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5647 u48 48) u112 112) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),Z6456,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,(R (R (R Z7252 u18 18) u82 82) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3696,(R Z7701 u110 110),(R u65 Z115 65)⟩,⟨Z1023,Z4920,Z1023,Z1023⟩,⟨Z1907,(R (R (R (R Z5811 u38 38) u48 48) u112 112) u120 120),Z1907,Z1907⟩,⟨(R u113 Z2947 113),(R Z6684 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3878,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1307,(R (R Z5123 u48 48) u112 112),Z1307,Z1307⟩,⟨(R u106 Z2113 106),Z6071,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3097,(R (R Z6904 u18 18) u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z543 79),(R Z4410 u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u84 Z1440 84),(R (R Z5517 u48 48) u112 112),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2511 49),(R (R Z6210 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3253 127),(R (R Z7189 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z4716 u48 48) u112 112),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5679 u38 38),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2687,(R Z6516 u108 108),Z2687,Z2687⟩,⟨Z3506,(R (R Z7272 u18 18) u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3746,(R Z7749 u108 108),(R (R Z166 u20 20) u36 36)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4989,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z1962,(R (R Z5864 u48 48) u112 112),Z1962,Z1962⟩,⟨Z2992,Z6723,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z423 1),(R Z3998 u72 72),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1333,(R Z5147 u96 96),Z1333,Z1333⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z6123,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u63 Z3137 63),(R Z6978 u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z585,(R Z4476 u36 36),Z585,Z585⟩,⟨Z1492,(R (R (R Z5547 u36 36) u48 48) u112 112),Z1492,Z1492⟩,⟨(R u113 Z2536 113),(R (R Z6231 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3273 63),(R (R Z7219 u18 18) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4764 u48 48) u72 72) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1783,(R (R Z5719 u38 38) u96 96),Z1783,Z1783⟩,⟨(R u113 Z2738 113),Z6564,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3564,(R (R (R Z7289 u18 18) u82 82) u110 110),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,Z7332,(R u1 Z4 1)⟩,⟨(R u79 Z749 79),(R Z4814 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1791,(R (R Z5724 u38 38) u96 96),Z1791,Z1791⟩,⟨Z2750,(R Z6582 u108 108),Z2750,Z2750⟩⟩,⟨⟨(R u84 Z181 84),Z3765,(R Z7818 u108 108),(R u84 Z181 84)⟩,⟨Z1141,Z5000,Z1141,Z1141⟩,⟨(R Z1972 u110 110),(R (R Z5887 u18 18) u82 82),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u106 Z3001 106),Z6730,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4030 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1340 u82 82),(R Z5155 u36 36),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2214,Z6139,Z2214,Z2214⟩,⟨(R u127 Z3154 127),(R Z6997 u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z594,(R (R Z4498 u48 48) u112 112),Z594,Z594⟩,⟨Z1497,(R (R Z5556 u38 38) u120 120),Z1497,Z1497⟩,⟨(R u49 Z2542 49),Z6263,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3319,(R (R Z7224 u18 18) u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3619,Z7437,(R u65 Z26 65)⟩,⟨(R (R (R Z810 u72 72) u96 96) u112 112),(R (R Z4863 u36 36) u72 72),(R (R (R Z810 u72 72) u96 96) u112 112),(R (R (R Z810 u72 72) u96 96) u112 112)⟩,⟨Z1845,(R (R Z5759 u36 36) u38 38),Z1845,Z1845⟩,⟨(R u63 Z2808 63),Z6622,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3816,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1260,(R (R (R Z5025 u38 38) u48 48) u112 112),Z1260,Z1260⟩,⟨Z2016,Z5995,Z2016,Z2016⟩,⟨(R u63 Z3025 63),(R (R (R Z6760 u18 18) u82 82) u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4110 u120 120),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1383,(R (R Z5189 u48 48) u112 112),Z1383,Z1383⟩,⟨Z2318,(R (R Z6170 u18 18) u82 82),Z2318,Z2318⟩,⟨Z3199,(R (R Z7046 u18 18) u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z634 15),(R Z4550 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u86 Z1535 86),(R Z5606 u96 96),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2597 49),Z6348,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3375,(R (R Z7240 u18 18) u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R Z7662 u108 108),(R u65 Z65 65)⟩,⟨(R Z969 u87 87),(R (R (R Z4899 u48 48) u72 72) u112 112),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1885,(R Z5790 u38 38),Z1885,Z1885⟩,⟨(R u49 Z2914 49),(R Z6660 u110 110),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u86 Z292 86),Z3854,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1287,(R Z5094 u87 87),Z1287,Z1287⟩,⟨(R (R (R Z2081 u72 72) u112 112) u120 120),Z6026,(R (R (R Z2081 u72 72) u112 112) u120 120),(R (R (R Z2081 u72 72) u112 112) u120 120)⟩,⟨Z3082,(R Z6865 u110 110),Z3082,Z3082⟩⟩,⟨⟨Z506,Z4370,Z506,Z506⟩,⟨Z1413,(R (R Z5480 u38 38) u87 87),Z1413,Z1413⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z6195 u18 18) u82 82),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3235 63),(R (R Z7176 u18 18) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z690,Z4674,Z690,Z690⟩,⟨Z1629,(R (R Z5654 u38 38) u96 96),Z1629,Z1629⟩,⟨Z2652,(R Z6474 u108 108),Z2652,Z2652⟩,⟨Z3456,(R (R Z7258 u18 18) u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3704,(R Z7714 u110 110),(R u65 Z127 65)⟩,⟨(R u86 Z1057 86),(R Z4969 u36 36),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1918,(R Z5816 u38 38),Z1918,Z1918⟩,⟨(R u113 Z2958 113),(R Z6696 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z368,Z3883,Z368,Z368⟩,⟨(R Z1313 u18 18),Z5133,(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2128,Z6091,Z2128,Z2128⟩,⟨Z3112,(R (R Z6909 u18 18) u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z555 79),(R Z4432 u36 36),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1464,(R Z5523 u38 38),Z1464,Z1464⟩,⟨(R u49 Z2524 49),(R (R (R Z6216 u18 18) u82 82) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3258 127),(R (R Z7194 u18 18) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4730,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5696,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2700,Z6539,Z2700,Z2700⟩,⟨Z3525,(R (R Z7277 u18 18) u82 82),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3587,Z7352,(R u1 Z8 1)⟩,⟨(R u79 Z753 79),(R (R Z4827 u72 72) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1799,(R (R (R Z5739 u48 48) u96 96) u112 112),Z1799,Z1799⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6588 u110 110),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R Z189 u72 72),Z3773,(R Z7824 u108 108),(R Z189 u72 72)⟩,⟨(R Z1151 u24 24),(R Z5004 u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z1976 u110 110),Z5955,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u106 Z3005 106),(R Z6744 u110 110),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4042 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1350,(R Z5160 u38 38),Z1350,Z1350⟩,⟨(R Z2236 u108 108),Z6147,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3165 127),(R (R Z7027 u108 108) u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z608,Z4510,Z608,Z608⟩,⟨Z1503,(R (R Z5577 u48 48) u112 112),Z1503,Z1503⟩,⟨(R u49 Z2547 49),Z6287,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,(R (R Z7228 u18 18) u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,Z7571,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4868 u38 38) u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1851,(R (R Z5765 u36 36) u120 120),Z1851,Z1851⟩,⟨(R u63 Z2826 63),Z6631,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3826,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1265,Z5034,Z1265,Z1265⟩,⟨Z2027,Z6006,Z2027,Z2027⟩,⟨(R u127 Z3045 127),Z6772,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z491,Z4138,Z491,Z491⟩,⟨Z1392,(R Z5418 u87 87),Z1392,Z1392⟩,⟨Z2340,(R (R Z6176 u18 18) u82 82),Z2340,Z2340⟩,⟨Z3210,(R (R Z7050 u18 18) u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4576 u36 36) u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1545,(R (R (R Z5621 u38 38) u48 48) u112 112),Z1545,Z1545⟩,⟨(R u49 Z2610 49),Z6416,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3393,(R (R (R Z7244 u18 18) u82 82) u110 110),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3680,Z7670,(R Z87 u82 82)⟩,⟨(R u84 Z1004 84),(R Z4910 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1896 u38 38),(R Z5794 u38 38),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2927 49),Z6670,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3863,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1292,(R Z5105 u36 36),Z1292,Z1292⟩,⟨Z2099,(R (R Z6035 u18 18) u82 82),Z2099,Z2099⟩,⟨Z3088,(R (R Z6884 u18 18) u82 82),Z3088,Z3088⟩⟩,⟨⟨(R u15 Z518 15),(R Z4386 u38 38),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1423,(R (R (R (R Z5503 u48 48) u87 87) u112 112) u120 120),Z1423,Z1423⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6200 u18 18) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3244 63),(R (R Z7180 u18 18) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z695,Z4690,Z695,Z695⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5660 u96 96) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6483,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3464,(R (R Z7264 u18 18) u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z139,Z3726,(R Z7719 u110 110),Z139⟩,⟨(R Z1075 u87 87),Z4977,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z1923,(R (R Z5833 u48 48) u112 112),Z1923,Z1923⟩,⟨Z2978,Z6706,Z2978,Z2978⟩⟩,⟨⟨(R Z378 u24 24),Z3923,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1318,Z5137,Z1318,Z1318⟩,⟨(R u106 Z2172 106),(R (R Z6103 u18 18) u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3121 u108 108),(R (R (R Z6913 u18 18) u82 82) u110 110),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z565,Z4450,Z565,Z565⟩,⟨Z1471,(R (R Z5532 u36 36) u96 96),Z1471,Z1471⟩,⟨(R u113 Z2528 113),(R (R Z6222 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3263 127),(R (R Z7199 u18 18) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4742 u38 38) u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1751,Z5707,Z1751,Z1751⟩,⟨(R u49 Z2712 49),Z6548,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3542,(R (R Z7281 u18 18) u82 82),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3594,Z7369,(R u1 Z18 1)⟩,⟨Z758,(R (R Z4838 u72 72) u96 96),Z758,Z758⟩,⟨Z1809,(R (R (R Z5749 u48 48) u96 96) u112 112),Z1809,Z1809⟩,⟨Z2787,Z6603,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z201 1),Z3795,(R Z7829 u110 110),(R u1 Z201 1)⟩,⟨Z1236,(R Z5011 u96 96),Z1236,Z1236⟩,⟨Z2002,(R (R Z5962 u18 18) u82 82),Z2002,Z2002⟩,⟨Z3009,(R (R Z6752 u18 18) u82 82),Z3009,Z3009⟩⟩,⟨⟨Z460,Z4074,Z460,Z460⟩,⟨Z1361,(R Z5164 u38 38),Z1361,Z1361⟩,⟨Z2241,(R Z6155 u110 110),Z2241,Z2241⟩,⟨Z3182,(R (R Z7037 u18 18) u82 82),Z3182,Z3182⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4520 u38 38) u96 96),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1510,(R Z5587 u96 96),Z1510,Z1510⟩,⟨(R u113 Z2570 113),Z6312,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3351,(R (R Z7232 u18 18) u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,Z7636,(R u1 Z36 1)⟩,⟨Z917,(R (R Z4874 u38 38) u72 72),Z917,Z917⟩,⟨Z1860,(R Z5777 u36 36),Z1860,Z1860⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6636 u108 108),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨Z258,Z3830,Z258,Z258⟩,⟨Z1273,(R (R (R Z5051 u48 48) u112 112) u120 120),Z1273,Z1273⟩,⟨Z2040,(R Z6012 u108 108),Z2040,Z2040⟩,⟨(R u127 Z3056 127),Z6822,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z497,(R (R Z4174 u48 48) u112 112),Z497,Z497⟩,⟨Z1397,(R (R (R Z5439 u48 48) u87 87) u112 112),Z1397,Z1397⟩,⟨(R Z2344 u110 110),(R (R Z6186 u18 18) u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3224 u110 110),Z7111,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4598 u38 38),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5640 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2624 113),(R Z6436 u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3399,(R (R Z7249 u18 18) u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3691,(R Z7683 u110 110),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z4917 u48 48) u112 112),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1901,(R Z5805 u38 38),Z1901,Z1901⟩,⟨(R u113 Z2940 113),(R Z6678 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3873,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1300,Z5114,Z1300,Z1300⟩,⟨(R Z2108 u42 42),Z6056,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3094,(R Z6896 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4405 u48 48) u112 112),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u84 Z1434 84),(R Z5510 u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6206 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),(R (R Z7185 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z709,(R (R (R Z4710 u48 48) u112 112) u120 120),Z709,Z709⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5671 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2681,Z6490,Z2681,Z2681⟩,⟨Z3500,(R (R Z7269 u18 18) u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3739,(R Z7727 u110 110),(R Z163 u36 36)⟩,⟨(R u86 Z1110 86),Z4985,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1956,(R (R (R Z5857 u48 48) u112 112) u120 120),Z1956,Z1956⟩,⟨(R Z2989 u42 42),Z6719,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3974 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1326,(R (R (R Z5144 u48 48) u96 96) u112 112),Z1326,Z1326⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z6119,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u63 Z3125 63),Z6971,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z579,Z4462,Z579,Z579⟩,⟨Z1483,(R Z5540 u96 96),Z1483,Z1483⟩,⟨(R u113 Z2532 113),(R (R Z6227 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3268 63),(R (R Z7216 u18 18) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4757 u72 72) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u106 Z1756 106),(R (R (R Z5714 u36 36) u96 96) u120 120),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2731 113),(R Z6556 u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3560,(R (R (R Z7286 u18 18) u82 82) u108 108),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R Z7389 u108 108),(R u65 Z22 65)⟩,⟨(R u15 Z763 15),(R (R (R (R Z4855 u48 48) u72 72) u96 96) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1813,(R (R Z5755 u36 36) u38 38),Z1813,Z1813⟩,⟨(R u86 Z2797 86),(R Z6611 u108 108),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z221 65),Z3810,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1247,(R (R Z5018 u36 36) u120 120),Z1247,Z1247⟩,⟨Z2009,Z5982,Z2009,Z2009⟩,⟨Z3018,(R (R Z6756 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z481 u42 42),(R Z4084 u36 36),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1370,(R (R Z5179 u48 48) u112 112),Z1370,Z1370⟩,⟨(R (R Z2266 u36 36) u42 42),Z6163,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3194,(R (R Z7042 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z4538 u48 48) u96 96) u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1519,(R (R Z5599 u38 38) u96 96),Z1519,Z1519⟩,⟨(R Z2593 u82 82),(R Z6332 u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3357,(R (R Z7236 u18 18) u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,Z7641,(R u1 Z42 1)⟩,⟨(R Z941 u20 20),(R (R (R Z4890 u48 48) u72 72) u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1868 u108 108),(R (R (R Z5784 u36 36) u48 48) u112 112),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2881 u24 24),Z6647,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z282,Z3843,Z282,Z282⟩,⟨Z1282,(R Z5055 u120 120),Z1282,Z1282⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),Z6018,(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨(R u127 Z3063 127),(R Z6835 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u106 Z501 106),(R (R (R Z4353 u48 48) u87 87) u112 112),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1404,(R (R (R (R Z5460 u48 48) u87 87) u96 96) u112 112),Z1404,Z1404⟩,⟨(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R Z6190 u18 18) u82 82),(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R (R Z2369 u38 38) u42 42) u48 48)⟩,⟨(R Z3228 u110 110),(R Z7133 u110 110),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z676,Z4630,Z676,Z676⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5648 u48 48) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),Z6460,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3418,(R (R (R Z7253 u18 18) u82 82) u110 110),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3697,Z7705,(R u65 Z116 65)⟩,⟨Z1037,(R (R Z4955 u87 87) u96 96),Z1037,Z1037⟩,⟨Z1911,(R (R (R Z5812 u38 38) u48 48) u112 112),Z1911,Z1911⟩,⟨(R u113 Z2952 113),(R Z6686 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z354,Z3879,Z354,Z354⟩,⟨(R Z1309 u18 18),Z5125,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u106 Z2115 106),Z6079,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3099,(R (R Z6905 u18 18) u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z544 79),Z4418,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1443 u96 96),(R Z5518 u120 120),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2512 49),(R (R Z6211 u18 18) u82 82),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3254 127),(R (R Z7190 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z4718 u48 48) u112 112),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1712,(R (R Z5683 u48 48) u112 112),Z1712,Z1712⟩,⟨(R u84 Z2688 84),(R Z6518 u110 110),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3517,(R (R (R Z7273 u18 18) u82 82) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3747,Z7781,(R (R Z167 u20 20) u36 36)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4991 u96 96),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z1963,(R (R (R Z5869 u48 48) u112 112) u120 120),Z1963,Z1963⟩,⟨(R u106 Z2994 106),Z6725,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4002 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1335 u82 82),(R Z5149 u36 36),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2189,Z6128,Z2189,Z2189⟩,⟨(R u63 Z3140 63),Z6979,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z586,(R Z4478 u38 38),Z586,Z586⟩,⟨Z1493,(R (R Z5548 u36 36) u120 120),Z1493,Z1493⟩,⟨(R u113 Z2537 113),(R (R Z6232 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3291 127),(R (R Z7220 u18 18) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4765 u72 72) u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1786 u36 36),(R (R Z5720 u38 38) u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2739 113),Z6568,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3566,(R (R Z7290 u18 18) u82 82),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,Z7336,(R u1 Z5 1)⟩,⟨(R u79 Z750 79),(R (R Z4816 u36 36) u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1796,(R (R (R Z5728 u48 48) u96 96) u112 112),Z1796,Z1796⟩,⟨Z2753,(R Z6583 u108 108),Z2753,Z2753⟩⟩,⟨⟨Z182,Z3767,(R Z7819 u110 110),Z182⟩,⟨Z1142,Z5001,Z1142,Z1142⟩,⟨Z1973,Z5907,Z1973,Z1973⟩,⟨Z3002,(R (R Z6731 u18 18) u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4034 u48 48) u72 72) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,(R Z5156 u36 36),Z1341,Z1341⟩,⟨Z2229,Z6140,Z2229,Z2229⟩,⟨(R u127 Z3162 127),(R Z7017 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z602,(R (R Z4500 u48 48) u112 112),Z602,Z602⟩,⟨Z1499,(R Z5558 u38 38),Z1499,Z1499⟩,⟨(R u49 Z2543 49),Z6267,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,(R (R Z7225 u18 18) u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,(R Z7440 u110 110),(R u65 Z27 65)⟩,⟨Z811,(R (R (R (R Z4864 u36 36) u48 48) u72 72) u112 112),Z811,Z811⟩,⟨Z1847,(R (R Z5760 u36 36) u38 38),Z1847,Z1847⟩,⟨(R u63 Z2811 63),Z6623,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3817,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1261,(R (R Z5026 u38 38) u120 120),Z1261,Z1261⟩,⟨Z2019,Z5998,Z2019,Z2019⟩,⟨(R u63 Z3030 63),(R (R Z6761 u18 18) u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z486,Z4114,Z486,Z486⟩,⟨Z1388,(R Z5190 u120 120),Z1388,Z1388⟩,⟨Z2319,(R (R Z6172 u18 18) u82 82),Z2319,Z2319⟩,⟨Z3200,(R (R Z7047 u18 18) u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z645 79),(R Z4568 u36 36),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1536,(R Z5607 u96 96),Z1536,Z1536⟩,⟨(R u49 Z2598 49),Z6411,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3378,(R (R Z7241 u18 18) u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3666,Z7667,(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R (R Z4900 u48 48) u72 72) u112 112),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z1892 u38 38),(R Z5791 u38 38),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2920 49),Z6663,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u86 Z293 86),Z3858,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1288,(R (R (R Z5098 u48 48) u87 87) u112 112),Z1288,Z1288⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),Z6028,(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,⟨Z3085,Z6867,Z3085,Z3085⟩⟩,⟨⟨Z512,Z4374,Z512,Z512⟩,⟨(R Z1418 u20 20),(R (R (R Z5484 u48 48) u87 87) u112 112),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R (R (R Z2374 u38 38) u42 42) u48 48),(R (R Z6196 u18 18) u82 82),(R (R (R Z2374 u38 38) u42 42) u48 48),(R (R (R Z2374 u38 38) u42 42) u48 48)⟩,⟨(R u63 Z3237 63),(R (R Z7177 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z691,(R (R Z4678 u48 48) u112 112),Z691,Z691⟩,⟨(R Z1630 u24 24),(R Z5655 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2658,(R Z6476 u108 108),Z2658,Z2658⟩,⟨Z3458,(R (R (R Z7260 u18 18) u82 82) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,Z7715,(R u65 Z128 65)⟩,⟨(R u86 Z1058 86),(R Z4970 u38 38),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1919,(R (R Z5824 u48 48) u112 112),Z1919,Z1919⟩,⟨Z2961,(R Z6700 u110 110),Z2961,Z2961⟩⟩,⟨⟨(R Z374 u24 24),Z3884,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1314 u18 18),(R (R Z5134 u48 48) u112 112),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2135,Z6095,Z2135,Z2135⟩,⟨(R Z3118 u108 108),(R (R Z6910 u18 18) u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4434 u38 38),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1465,(R (R Z5528 u48 48) u112 112),Z1465,Z1465⟩,⟨(R u113 Z2525 113),(R (R (R Z6218 u18 18) u82 82) u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3259 127),(R (R Z7195 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4733 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R (R Z5702 u48 48) u112 112) u120 120),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2701 49),Z6540,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3536,(R (R (R Z7278 u18 18) u82 82) u108 108),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3589,Z7363,(R u1 Z9 1)⟩,⟨(R u79 Z754 79),(R (R Z4828 u36 36) u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1800,(R (R (R Z5743 u48 48) u96 96) u112 112),Z1800,Z1800⟩,⟨(R (R Z2777 u22 22) u38 38),Z6591,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z194,Z3774,(R Z7825 u108 108),Z194⟩,⟨(R Z1153 u24 24),(R (R (R Z5008 u48 48) u96 96) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1977,Z5958,Z1977,Z1977⟩,⟨Z3006,(R (R Z6748 u18 18) u82 82),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z452 65),(R Z4046 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1355,(R (R (R Z5161 u38 38) u48 48) u112 112),Z1355,Z1355⟩,⟨(R Z2237 u108 108),Z6148,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3166 127),(R Z7028 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z612,(R (R Z4513 u36 36) u96 96),Z612,Z612⟩,⟨Z1504,(R (R (R Z5581 u48 48) u112 112) u120 120),Z1504,Z1504⟩,⟨(R u49 Z2549 49),Z6292,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3326,(R (R Z7229 u18 18) u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,Z7598,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4870 u38 38) u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1854,(R Z5774 u36 36),Z1854,Z1854⟩,⟨Z2829,Z6632,Z2829,Z2829⟩⟩,⟨⟨Z244,Z3827,Z244,Z244⟩,⟨Z1267,(R Z5044 u120 120),Z1267,Z1267⟩,⟨Z2028,Z6007,Z2028,Z2028⟩,⟨(R u127 Z3049 127),(R Z6774 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4142,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1393,(R Z5419 u87 87),Z1393,Z1393⟩,⟨Z2341,(R (R Z6182 u18 18) u82 82),Z2341,Z2341⟩,⟨Z3214,(R (R Z7051 u18 18) u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z656 79),(R Z4583 u36 36),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u86 Z1546 86),(R Z5623 u38 38),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2621 113),Z6424,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3394,(R (R Z7245 u18 18) u82 82),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z88,Z3682,Z7672,Z88⟩,⟨(R u84 Z1006 84),(R Z4911 u36 36),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1897,(R Z5795 u38 38),Z1897,Z1897⟩,⟨(R u49 Z2929 49),Z6672,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3864,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1294,(R Z5106 u38 38),Z1294,Z1294⟩,⟨(R Z2104 u42 42),(R (R Z6036 u18 18) u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3091,Z6889,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z519 15),Z4390,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u84 Z1428 84),(R (R (R Z5504 u48 48) u87 87) u112 112),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6202 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),(R (R Z7181 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z702,(R (R Z4694 u48 48) u112 112),Z702,Z702⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5661 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6486,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3465,(R (R Z7265 u18 18) u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z141,Z3727,(R (R Z7723 u108 108) u110 110),Z141⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4980 u96 96),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z1951,(R (R Z5834 u48 48) u112 112),Z1951,Z1951⟩,⟨(R Z2986 u42 42),Z6712,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z379 u24 24),Z3943,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1320,(R (R Z5138 u36 36) u96 96),Z1320,Z1320⟩,⟨(R u106 Z2182 106),(R (R Z6104 u18 18) u82 82),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3122 u108 108),(R (R Z6914 u18 18) u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z567,(R (R Z4454 u48 48) u112 112),Z567,Z567⟩,⟨Z1478,(R (R Z5533 u38 38) u96 96),Z1478,Z1478⟩,⟨(R u113 Z2529 113),(R (R Z6223 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3264,(R (R Z7200 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4747 u48 48) u72 72) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u106 Z1752 106),(R (R (R Z5708 u36 36) u38 38) u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2717 49),(R Z6551 u108 108),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3543,(R (R (R (R Z7283 u18 18) u82 82) u108 108) u110 110),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,Z7377,(R u65 Z19 65)⟩,⟨(R u15 Z759 15),(R Z4848 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1810,(R (R Z5750 u96 96) u120 120),Z1810,Z1810⟩,⟨(R u86 Z2788 86),Z6604,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u1 Z206 1),Z3797,Z7831,(R u1 Z206 1)⟩,⟨Z1239,(R (R Z5012 u36 36) u38 38),Z1239,Z1239⟩,⟨Z2004,(R (R Z5963 u18 18) u82 82),Z2004,Z2004⟩,⟨(R u106 Z3010 106),(R (R Z6753 u18 18) u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z462,(R Z4078 u96 96),Z462,Z462⟩,⟨Z1364,Z5166,Z1364,Z1364⟩,⟨Z2252,(R Z6156 u110 110),Z2252,Z2252⟩,⟨Z3186,(R (R Z7038 u18 18) u82 82),Z3186,Z3186⟩⟩,⟨⟨(R Z616 u108 108),(R Z4522 u96 96),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1512,(R Z5589 u38 38),Z1512,Z1512⟩,⟨(R u113 Z2572 113),Z6320,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3352,(R (R (R Z7233 u18 18) u82 82) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,(R Z7638 u108 108),(R u1 Z37 1)⟩,⟨Z935,(R (R Z4875 u38 38) u72 72),Z935,Z935⟩,⟨Z1863,(R (R (R Z5779 u36 36) u48 48) u112 112),Z1863,Z1863⟩,⟨Z2860,(R Z6638 u110 110),Z2860,Z2860⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3831,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1274,(R (R Z5052 u48 48) u112 112),Z1274,Z1274⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R Z6014 u110 110),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨(R u127 Z3057 127),Z6826,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4176 u48 48) u112 112),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1398,(R (R Z5445 u38 38) u87 87),Z1398,Z1398⟩,⟨(R Z2345 u110 110),(R (R Z6187 u18 18) u82 82),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3225,(R Z7114 u110 110),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4606 u38 38) u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5641,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),Z6444,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3412,(R (R Z7250 u18 18) u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3692,(R Z7684 u110 110),(R u1 Z92 1)⟩,⟨(R u84 Z1016 84),(R Z4918 u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1905,(R Z5806 u38 38),Z1905,Z1905⟩,⟨(R u113 Z2943 113),(R Z6679 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3874,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1301,(R Z5116 u96 96),Z1301,Z1301⟩,⟨(R u106 Z2110 106),Z6063,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3095,(R (R Z6901 u18 18) u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4407 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u84 Z1435 84),(R Z5511 u36 36),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u49 Z2509 49),(R (R Z6207 u18 18) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3251 127),(R (R Z7186 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z714,(R (R (R Z4712 u48 48) u112 112) u120 120),Z714,Z714⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5676 u38 38) u48 48) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u84 Z2682 84),Z6492,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3501,(R (R Z7270 u18 18) u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3742,(R Z7729 u110 110),(R (R Z164 u20 20) u36 36)⟩,⟨(R u86 Z1111 86),(R (R Z4987 u48 48) u112 112),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z1957,(R (R Z5859 u48 48) u112 112),Z1957,Z1957⟩,⟨(R Z2990 u42 42),Z6720,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3978 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1327,(R (R Z5145 u96 96) u120 120),Z1327,Z1327⟩,⟨(R (R u106 Z2186 106) u108 108),Z6120,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3127 63),Z6975,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z580,Z4466,Z580,Z580⟩,⟨Z1490,(R Z5541 u96 96),Z1490,Z1490⟩,⟨(R u113 Z2533 113),(R (R Z6228 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3269 63),(R (R Z7217 u18 18) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4758 u36 36) u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1761,(R (R Z5715 u36 36) u96 96),Z1761,Z1761⟩,⟨(R u113 Z2732 113),Z6559,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3561,(R (R (R Z7287 u18 18) u82 82) u110 110),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,Z7423,(R u65 Z23 65)⟩,⟨(R u15 Z764 15),(R (R Z4857 u72 72) u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1814,(R (R Z5756 u36 36) u38 38),Z1814,Z1814⟩,⟨(R u86 Z2798 86),(R Z6612 u108 108),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u65 Z225 65),Z3811,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1248,(R Z5019 u36 36),Z1248,Z1248⟩,⟨Z2010,Z5988,Z2010,Z2010⟩,⟨(R u63 Z3019 63),(R (R Z6757 u18 18) u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4106 u48 48) u112 112),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1371,(R (R Z5183 u48 48) u112 112),Z1371,Z1371⟩,⟨(R (R (R Z2268 u36 36) u42 42) u48 48),Z6164,(R (R (R Z2268 u36 36) u42 42) u48 48),(R (R (R Z2268 u36 36) u42 42) u48 48)⟩,⟨Z3195,(R (R Z7043 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4540 u48 48) u96 96) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u86 Z1531 86),(R Z5603 u96 96),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2594,(R Z6336 u110 110),Z2594,Z2594⟩,⟨Z3359,(R (R Z7237 u18 18) u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,Z7642,(R u1 Z44 1)⟩,⟨(R u84 Z951 84),(R Z4893 u72 72),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z1869 u108 108),(R (R (R Z5785 u36 36) u48 48) u112 112),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2883 u24 24),(R Z6655 u108 108),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u86 Z283 86),Z3845,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1283,Z5056,Z1283,Z1283⟩,⟨Z2057,Z6019,Z2057,Z2057⟩,⟨Z3068,Z6849,Z3068,Z3068⟩⟩,⟨⟨(R u106 Z503 106),(R (R (R Z4354 u48 48) u87 87) u112 112),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1406,(R (R (R Z5464 u36 36) u38 38) u87 87),Z1406,Z1406⟩,⟨(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R Z6191 u18 18) u82 82),(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R (R Z2370 u38 38) u42 42) u48 48)⟩,⟨(R Z3229 u110 110),(R Z7153 u108 108),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z679,(R (R Z4634 u48 48) u112 112),Z679,Z679⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5649 u48 48) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),Z6464,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3420,(R (R Z7254 u18 18) u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3699,(R Z7708 u110 110),(R u65 Z117 65)⟩,⟨Z1038,(R (R (R Z4962 u48 48) u87 87) u112 112),Z1038,Z1038⟩,⟨Z1912,(R (R (R Z5813 u38 38) u48 48) u112 112),Z1912,Z1912⟩,⟨(R u113 Z2953 113),(R Z6688 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z360,Z3880,Z360,Z360⟩,⟨(R Z1310 u18 18),(R Z5127 u96 96),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u106 Z2116 106),(R Z6083 u108 108),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3101,(R (R Z6906 u18 18) u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z545 79),Z4422,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1447,Z5519,Z1447,Z1447⟩,⟨(R u49 Z2514 49),(R (R Z6212 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3255 127),(R (R Z7191 u18 18) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4720 u48 48) u112 112),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5684 u120 120),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u84 Z2689 84),Z6531,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3519,(R (R (R Z7274 u18 18) u82 82) u110 110),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3749,(R Z7788 u108 108),(R u84 Z175 84)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4992 u36 36),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z1966,(R (R (R Z5870 u48 48) u112 112) u120 120),Z1966,Z1966⟩,⟨Z2995,(R Z6726 u108 108),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4006 u72 72) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1336 u82 82),(R Z5151 u36 36),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2191,Z6131,Z2191,Z2191⟩,⟨(R u127 Z3151 127),Z6981,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z588,Z4482,Z588,Z588⟩,⟨Z1494,(R Z5550 u36 36),Z1494,Z1494⟩,⟨(R u113 Z2538 113),Z6248,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R Z7221 u18 18) u82 82),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4767 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1787 u36 36),(R (R (R (R Z5721 u38 38) u48 48) u96 96) u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2743 113),Z6575,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3569,(R (R Z7291 u18 18) u82 82),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3581,Z7346,(R u1 Z6 1)⟩,⟨(R u79 Z751 79),(R (R Z4817 u38 38) u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1797,(R (R Z5729 u96 96) u120 120),Z1797,Z1797⟩,⟨Z2755,(R Z6584 u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u84 Z183 84),Z3769,Z7822,(R u84 Z183 84)⟩,⟨Z1148,(R (R Z5002 u36 36) u96 96),Z1148,Z1148⟩,⟨(R Z1974 u110 110),Z5950,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u106 Z3003 106),Z6737,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4036 u48 48) u72 72) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,(R Z5157 u38 38),Z1343,Z1343⟩,⟨Z2230,Z6143,Z2230,Z2230⟩,⟨(R u127 Z3163 127),(R Z7018 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z603,(R Z4502 u120 120),Z603,Z603⟩,⟨Z1500,(R (R Z5562 u48 48) u112 112),Z1500,Z1500⟩,⟨(R u49 Z2544 49),(R Z6280 u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3321,(R (R Z7226 u18 18) u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,Z7443,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4866 u36 36) u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1848,(R Z5763 u36 36),Z1848,Z1848⟩,⟨(R u63 Z2814 63),Z6624,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3820,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1262,(R Z5027 u38 38),Z1262,Z1262⟩,⟨Z2024,Z5999,Z2024,Z2024⟩,⟨(R u63 Z3031 63),(R (R Z6762 u18 18) u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z488,Z4118,Z488,Z488⟩,⟨Z1389,(R Z5191 u120 120),Z1389,Z1389⟩,⟨Z2338,(R (R Z6174 u18 18) u82 82),Z2338,Z2338⟩,⟨Z3201,(R (R (R Z7048 u18 18) u82 82) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z646 79),(R Z4572 u36 36),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u86 Z1543 86),(R (R (R Z5613 u36 36) u48 48) u112 112),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u49 Z2608 49),Z6412,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3380,(R (R Z7242 u18 18) u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,(R Z7668 u108 108),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4908,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z1893 u38 38),(R (R (R Z5792 u38 38) u48 48) u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2921 49),Z6667,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3860,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1289,Z5103,Z1289,Z1289⟩,⟨Z2083,Z6031,Z2083,Z2083⟩,⟨Z3086,Z6868,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z513 15),(R Z4378 u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1419 u20 20),(R (R (R Z5495 u48 48) u87 87) u112 112),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2401,(R (R Z6198 u18 18) u82 82),Z2401,Z2401⟩,⟨(R u63 Z3239 63),(R (R Z7178 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z692,(R (R Z4680 u48 48) u112 112),Z692,Z692⟩,⟨(R Z1631 u24 24),(R Z5658 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2668 u36 36),(R Z6480 u110 110),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3460,(R (R (R Z7261 u18 18) u82 82) u110 110),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,Z7716,(R u65 Z129 65)⟩,⟨(R u86 Z1059 86),(R (R Z4975 u48 48) u112 112),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z1920,(R (R Z5828 u48 48) u112 112),Z1920,Z1920⟩,⟨Z2965,Z6702,Z2965,Z2965⟩⟩,⟨⟨(R Z376 u24 24),Z3885,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1315,(R Z5135 u120 120),Z1315,Z1315⟩,⟨(R u106 Z2170 106),Z6100,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3119,(R (R Z6911 u18 18) u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z557 79),Z4438,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1468,(R Z5529 u120 120),Z1468,Z1468⟩,⟨(R u113 Z2526 113),(R (R (R Z6219 u18 18) u82 82) u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3260 127),(R (R (R Z7197 u18 18) u82 82) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4738 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u106 Z1749 106),(R (R Z5704 u48 48) u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2706 49),Z6543,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3539,(R (R (R Z7279 u18 18) u82 82) u110 110),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3591,(R Z7365 u108 108),(R u1 Z10 1)⟩,⟨(R u79 Z755 79),(R (R (R Z4834 u48 48) u72 72) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1801,(R (R (R (R Z5747 u48 48) u96 96) u112 112) u120 120),Z1801,Z1801⟩,⟨(R (R Z2778 u22 22) u38 38),Z6595,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z199 1),Z3793,(R Z7826 u108 108),(R u1 Z199 1)⟩,⟨(R Z1154 u24 24),(R (R Z5009 u96 96) u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1978,Z5959,Z1978,Z1978⟩,⟨(R u106 Z3007 106),(R (R Z6749 u18 18) u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z455,Z4050,Z455,Z455⟩,⟨Z1356,(R (R Z5162 u38 38) u120 120),Z1356,Z1356⟩,⟨(R Z2238 u108 108),(R Z6151 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3175,(R Z7030 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4515 u36 36) u96 96),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1506,(R (R Z5582 u48 48) u112 112),Z1506,Z1506⟩,⟨(R u113 Z2568 113),Z6300,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3327,(R (R Z7230 u18 18) u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,Z7612,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R (R Z4872 u38 38) u48 48) u72 72) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1856,(R (R (R Z5775 u36 36) u48 48) u112 112),Z1856,Z1856⟩,⟨(R u127 Z2846 127),(R Z6634 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z247,Z3828,Z247,Z247⟩,⟨Z1268,(R (R Z5047 u48 48) u112 112),Z1268,Z1268⟩,⟨Z2029,(R Z6010 u108 108),Z2029,Z2029⟩,⟨(R u127 Z3050 127),Z6786,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4146 u96 96),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1394,(R (R Z5421 u36 36) u87 87),Z1394,Z1394⟩,⟨(R Z2342 u110 110),(R (R Z6183 u18 18) u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3216,(R (R Z7052 u18 18) u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z657 79),(R Z4584 u36 36),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1549 u96 96),(R (R Z5628 u48 48) u112 112),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2622 113),Z6428,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3395,(R (R Z7246 u18 18) u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3686,(R Z7673 u108 108),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4912 u38 38),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1899,(R (R (R Z5803 u38 38) u48 48) u112 112),Z1899,Z1899⟩,⟨(R u49 Z2930 49),(R (R Z6675 u108 108) u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3866,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1295,(R (R Z5111 u48 48) u112 112),Z1295,Z1295⟩,⟨(R Z2105 u42 42),Z6043,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3092,Z6891,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z524 15),Z4398,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u84 Z1429 84),(R (R (R Z5505 u48 48) u87 87) u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6203 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),(R (R (R Z7183 u18 18) u82 82) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z703,(R (R Z4696 u48 48) u112 112),Z703,Z703⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5662 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6487,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3467,(R (R (R Z7267 u18 18) u82 82) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z146,Z3729,(R Z7724 u108 108),Z146⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4981 u36 36),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1953,(R (R Z5853 u48 48) u112 112),Z1953,Z1953⟩,⟨Z2987,Z6713,Z2987,Z2987⟩⟩,⟨⟨Z406,(R (R Z3959 u48 48) u112 112),Z406,Z406⟩,⟨Z1321,(R (R Z5139 u38 38) u96 96),Z1321,Z1321⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z6107,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R Z3123 u108 108),(R (R Z6915 u18 18) u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z574,(R (R Z4456 u48 48) u112 112),Z574,Z574⟩,⟨Z1479,(R (R (R Z5538 u48 48) u96 96) u112 112),Z1479,Z1479⟩,⟨(R u113 Z2530 113),(R (R Z6224 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3265 63),(R (R Z7201 u18 18) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4749 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u106 Z1753 106),(R (R Z5712 u36 36) u96 96),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2719 49),(R Z6552 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3553,(R (R (R Z7284 u18 18) u82 82) u108 108),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R Z7378 u108 108),(R u65 Z20 65)⟩,⟨(R u15 Z760 15),(R (R (R Z4849 u36 36) u72 72) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1811,(R (R Z5751 u96 96) u120 120),Z1811,Z1811⟩,⟨(R u86 Z2789 86),Z6607,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u1 Z211 1),Z3799,Z7832,(R u1 Z211 1)⟩,⟨Z1241,(R Z5016 u36 36),Z1241,Z1241⟩,⟨Z2006,(R (R Z5964 u18 18) u82 82),Z2006,Z2006⟩,⟨(R u106 Z3011 106),(R (R Z6754 u18 18) u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z465,(R Z4081 u36 36),Z465,Z465⟩,⟨Z1366,(R (R Z5168 u48 48) u112 112),Z1366,Z1366⟩,⟨(R (R (R Z2263 u36 36) u42 42) u48 48),Z6158,(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R (R Z2263 u36 36) u42 42) u48 48)⟩,⟨Z3188,(R (R Z7040 u18 18) u82 82),Z3188,Z3188⟩⟩,⟨⟨(R Z617 u108 108),(R Z4530 u96 96),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1513,Z5596,Z1513,Z1513⟩,⟨(R u113 Z2573 113),Z6323,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3353,(R (R (R Z7234 u18 18) u82 82) u110 110),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R Z7639 u110 110),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),(R (R (R Z4879 u48 48) u72 72) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1865 u108 108),(R Z5781 u36 36),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2870,(R Z6639 u110 110),Z2870,Z2870⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3832,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1277,(R (R Z5053 u48 48) u112 112),Z1277,Z1277⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),(R Z6015 u110 110),(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨(R u127 Z3061 127),Z6827,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z499,(R Z4178 u120 120),Z499,Z499⟩,⟨Z1400,(R Z5446 u87 87),Z1400,Z1400⟩,⟨Z2347,(R (R Z6188 u18 18) u82 82),Z2347,Z2347⟩,⟨(R Z3226 u110 110),Z7121,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z669,(R (R (R Z4608 u38 38) u48 48) u112 112),Z669,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5643 u48 48) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),Z6448,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3413,(R (R Z7251 u18 18) u82 82),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3694,Z7687,(R u1 Z104 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4919,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1906,(R (R (R Z5807 u38 38) u48 48) u112 112),Z1906,Z1906⟩,⟨(R u113 Z2946 113),(R Z6683 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3875,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1304,(R Z5118 u38 38),Z1304,Z1304⟩,⟨(R u106 Z2112 106),Z6067,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3096,(R (R Z6902 u18 18) u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4408 u48 48) u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1436,(R Z5512 u38 38),Z1436,Z1436⟩,⟨(R u49 Z2510 49),(R (R Z6208 u18 18) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3252 127),(R (R Z7187 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z718,(R (R Z4714 u48 48) u112 112),Z718,Z718⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5677 u38 38) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u84 Z2683 84),Z6495,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3505,(R (R Z7271 u18 18) u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3745,Z7731,(R (R Z165 u20 20) u36 36)⟩,⟨(R u86 Z1112 86),(R Z4988 u120 120),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z1960,(R (R (R Z5863 u48 48) u112 112) u120 120),Z1960,Z1960⟩,⟨(R Z2991 u42 42),Z6722,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z420 1),(R Z3994 u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1330,(R Z5146 u96 96),Z1330,Z1330⟩,⟨(R (R u106 Z2187 106) u110 110),Z6122,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u63 Z3128 63),(R Z6977 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z581,(R Z4470 u96 96),Z581,Z581⟩,⟨Z1491,(R (R Z5542 u36 36) u38 38),Z1491,Z1491⟩,⟨(R u113 Z2534 113),(R (R Z6230 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3271 63),(R (R Z7218 u18 18) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4759 u38 38) u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,(R (R Z5716 u36 36) u96 96),Z1765,Z1765⟩,⟨(R u113 Z2733 113),Z6563,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3563,(R (R (R Z7288 u18 18) u82 82) u110 110),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R Z7429 u108 108),(R u65 Z24 65)⟩,⟨(R u15 Z766 15),(R (R Z4858 u72 72) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1815,(R (R (R (R Z5757 u36 36) u38 38) u48 48) u112 112),Z1815,Z1815⟩,⟨(R u86 Z2799 86),(R Z6615 u110 110),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u65 Z226 65),Z3813,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,(R Z5020 u36 36),Z1254,Z1254⟩,⟨Z2013,Z5991,Z2013,Z2013⟩,⟨(R u63 Z3023 63),(R (R Z6758 u18 18) u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4107 u48 48) u112 112),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1381,(R (R (R Z5187 u48 48) u112 112) u120 120),Z1381,Z1381⟩,⟨Z2295,Z6166,Z2295,Z2295⟩,⟨Z3196,(R (R Z7044 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4542 u96 96) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1532,(R (R (R Z5604 u48 48) u96 96) u112 112),Z1532,Z1532⟩,⟨(R u49 Z2595 49),Z6343,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3372,(R (R Z7238 u18 18) u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3661,Z7653,(R u65 Z62 65)⟩,⟨(R u84 Z952 84),(R (R (R Z4894 u48 48) u72 72) u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1870 u108 108),(R (R Z5787 u36 36) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2884 u24 24),(R Z6656 u108 108),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u86 Z290 86),Z3847,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1285,(R (R Z5092 u36 36) u87 87),Z1285,Z1285⟩,⟨(R (R Z2079 u72 72) u120 120),Z6022,(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨Z3071,Z6863,Z3071,Z3071⟩⟩,⟨⟨(R u106 Z504 106),(R (R (R Z4355 u48 48) u87 87) u112 112),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1407,(R (R (R (R Z5469 u36 36) u48 48) u87 87) u112 112),Z1407,Z1407⟩,⟨(R (R Z2371 u42 42) u48 48),(R (R Z6192 u18 18) u82 82),(R (R Z2371 u42 42) u48 48),(R (R Z2371 u42 42) u48 48)⟩,⟨(R u63 Z3233 63),(R Z7154 u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z688,(R (R Z4636 u48 48) u112 112),Z688,Z688⟩,⟨(R Z1627 u24 24),(R Z5650 u120 120),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2645,Z6468,Z2645,Z2645⟩,⟨Z3434,(R (R Z7255 u18 18) u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3701,Z7712,(R u65 Z118 65)⟩,⟨(R Z1046 u22 22),Z4966,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1913,(R (R Z5814 u38 38) u120 120),Z1913,Z1913⟩,⟨(R u113 Z2955 113),(R Z6691 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z364,Z3881,Z364,Z364⟩,⟨Z1311,(R Z5128 u36 36),Z1311,Z1311⟩,⟨(R u106 Z2119 106),(R Z6084 u108 108),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3108,(R (R Z6907 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z550 79),(R Z4426 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1452,(R Z5521 u96 96),Z1452,Z1452⟩,⟨(R u49 Z2515 49),(R (R (R Z6214 u18 18) u82 82) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3256 127),(R (R Z7192 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z722 u110 110),(R Z4722 u120 120),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5686,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u84 Z2693 84),Z6535,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3521,(R (R Z7275 u18 18) u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z176,Z3756,(R Z7798 u108 108),Z176⟩,⟨(R u86 Z1122 86),(R (R Z4998 u48 48) u112 112),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1969,(R (R Z5871 u48 48) u112 112),Z1969,Z1969⟩,⟨(R u106 Z2997 106),(R Z6727 u110 110),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4018 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1338 u82 82),(R (R (R Z5153 u36 36) u48 48) u112 112),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2192,Z6132,Z2192,Z2192⟩,⟨(R u127 Z3152 127),Z6985,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z590,Z4490,Z590,Z590⟩,⟨Z1495,(R Z5551 u38 38),Z1495,Z1495⟩,⟨(R u113 Z2540 113),Z6255,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3317,(R (R (R Z7222 u18 18) u82 82) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4804 u38 38) u72 72) u87 87),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1788 u36 36),(R (R (R Z5722 u38 38) u96 96) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2744 113),Z6579,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3572,(R (R Z7292 u18 18) u82 82),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39167 ok39167)
