import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s25618 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927837191689322542) (lf 57349) (lf 57349)) (node (lf 24741897609229) (lf 1008908583192444980) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327672045651) (lf 1062960569982378058) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846266557) (lf 1098993765584617508) (lf 16846266557) (lf 16846266557))) (node (node (lf 85771571798154) (lf 1117002671837872200) (lf 85771571798154) (lf 85771571798154)) (node (lf 64325524299813) (lf 1080987068757049408) (lf 64325524299813) (lf 64325524299813)) (node (lf 6241820701) (lf 108857020432392) (lf 6241820701) (lf 6241820701)) (node (lf 3408145) (lf 9003001997752602951730) (lf 3408145) (lf 3408145))) (node (node (lf 5838921751) (lf 8855337954478412857360) (lf 5838921751) (lf 5838921751)) (node (lf 106115557187765) (lf 111063492804616) (lf 106115557187765) (lf 106115557187765)) (node (lf 16712081637) (lf 8707709956493916209164) (lf 16712081637) (lf 16712081637)) (node (lf 3260741) (lf 8707854110164899299410) (lf 3260741) (lf 3260741))) (node (node (lf 221207) (lf 900818886352863276) (lf 221207) (lf 221207)) (node (lf 1663051) (lf 122608163455012) (lf 1663051) (lf 1663051)) (node (lf 16846315699) (lf 9002902902068126203924) (lf 16846315699) (lf 16846315699)) (lf 927831143100301328))) (node (node (node (lf 1335443) (lf 123157383241780) (lf 1335443) (lf 1335443)) (node (lf 11142328850567594819598) (lf 1117015864970772532) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103367511432038939215151126) (lf 1098993770618060882) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1126034063100707004) (lf 1062960569982205990) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 13892706443) (lf 123159664943190) (lf 13892706443) (lf 13892706443)) (node (lf 31339772796951) (lf 1080987069293920328) (lf 31339772796951) (lf 31339772796951)) (node (lf 1153045214564942040) (lf 7453151215494289850380) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440927) (lf 972892974139195448) (lf 3440927) (lf 3440927))) (node (node (lf 14496825494) (lf 810733698323677212) (lf 14496825494) (lf 14496825494)) (node (lf 1581247) (lf 105012756004876) (lf 1581247) (lf 1581247)) (node (lf 15906726059) (lf 7969939272735994298380) (lf 15906726059) (lf 15906726059)) (lf 3490135)) (node (node (lf 1826967) (lf 900825483422728236) (lf 1826967) (lf 1826967)) (node (lf 614413) (lf 122609640030246) (lf 614413) (lf 614413)) (node (lf 136905641205941) (lf 9003074038853966594068) (lf 136905641205941) (lf 136905641205941)) (lf 878297595318222876))) (node (node (node (lf 4765048839) (lf 927848738104918074) (lf 4765048839) (lf 4765048839)) (node (lf 32439284441139) (lf 1008923976489680950) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526426882133) (lf 76971182751752) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056431) (lf 1098971775351849002) (lf 2056431) (lf 2056431))) (node (node (lf 1812111379) (lf 7379400270195359711248) (lf 1812111379) (lf 1812111379)) (node (lf 1405189058732695604) (lf 1117024657037197396) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1892547) (lf 1098955282677268492) (lf 1892547) (lf 1892547)) (node (lf 3359023) (lf 9002956967253887303740) (lf 3359023) (lf 3359023))) (node (node (lf 1286173) (lf 7084360458003596869660) (lf 1286173) (lf 1286173)) (node (lf 696393) (lf 1098955282677751820) (lf 696393) (lf 696393)) (node (lf 7449731119) (lf 972858889278357524) (lf 7449731119) (lf 7449731119)) (lf 3441009)) (node (node (lf 15101075617) (lf 136347495596076) (lf 15101075617) (lf 15101075617)) (node (lf 113813078204559) (lf 105015306485810) (lf 113813078204559) (lf 113813078204559)) (node (lf 9150697582724241866934) (lf 909824986230177828) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1080953531236483100))) (node (node (node (lf 11476885643) (lf 123158188548160) (lf 11476885643) (lf 11476885643)) (node (lf 31339638579237) (lf 7600959383852160712768) (lf 31339638579237) (lf 31339638579237)) (node (lf 104576584825608357357961242) (lf 134148203511816) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018097) (lf 97861904039986) (lf 17249018097) (lf 17249018097))) (node (node (lf 46731190509573) (lf 7084369458605781860368) (lf 46731190509573) (lf 46731190509573)) (node (lf 9224227824150620029098) (lf 12818571320) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2007269) (lf 9002776796880513089548) (lf 2007269) (lf 2007269)) (node (lf 3326265) (lf 990902974870585418) (lf 3326265) (lf 3326265))) (node (node (lf 103914654638221) (lf 8855337961075482624028) (lf 103914654638221) (lf 103914654638221)) (node (lf 8486466157489772093634) (lf 945860935041040404) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175194349) (lf 7969795161945964691476) (lf 16175194349) (lf 16175194349)) (lf 3219847)) (node (node (lf 10847144907794593103878) (lf 9150485876150976970798) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7583965201) (lf 945860937725395004) (lf 7583965201) (lf 7583965201)) (node (lf 1153058410315284696) (lf 1062952873400696868) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 10939433004)))) (node (node (node (node (lf 9518673074317735018500) (lf 123156980588590) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 59926403964941) (lf 7600959377255090946100) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135158293) (lf 118753631862864) (lf 64327135158293) (lf 64327135158293)) (node (lf 17248985277) (lf 1099008059235991588) (lf 17248985277) (lf 17248985277))) (node (node (lf 1140973579) (lf 123159127375907) (lf 1140973579) (lf 1140973579)) (node (lf 103915996995733) (lf 8855365006862502707272) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101304989) (lf 972888576092618760) (lf 15101304989) (lf 15101304989)) (node (lf 3178773) (lf 1098981670956531768) (lf 3178773) (lf 3178773))) (node (node (lf 1761431) (lf 8855364976076177129488) (lf 1761431) (lf 1761431)) (node (lf 12685107381) (lf 14965932040) (lf 12685107381) (lf 12685107381)) (node (lf 2040037) (lf 9002902897670079692812) (lf 2040037) (lf 2040037)) (node (lf 3342663) (lf 9003074076237361938520) (lf 3342663) (lf 3342663))) (node (node (lf 778255) (lf 123157382332460) (lf 778255) (lf 778255)) (node (lf 120410416439435) (lf 14965932068) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528306044981) (lf 9002920916466635718676) (lf 66528306044981) (lf 66528306044981)) (lf 981874338628845584))) (node (node (node (lf 2483101701) (lf 864791194952532022) (lf 2483101701) (lf 2483101701)) (node (lf 131403384971407) (lf 7379562420672666271798) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804250415303) (lf 1062968266563772504) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056879) (lf 1062964968028782630) (lf 1056879) (lf 1056879))) (node (node (lf 7600842263877932630150) (lf 123159933378650) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407757334) (lf 8043744299713359953998) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 843877) (lf 8707529812508821061644) (lf 843877) (lf 843877)) (node (lf 3195173) (lf 1062968266563715128) (lf 3195173) (lf 3195173))) (node (node (lf 3959660571) (lf 900805692213264412) (lf 3959660571) (lf 3959660571)) (node (lf 1581121) (lf 122604942196748) (lf 1581121) (lf 1581121)) (node (lf 16846250155) (lf 8117540246923703418892) (lf 16846250155) (lf 16846250155)) (lf 3359067)) (node (node (lf 2214830097) (lf 123158187737132) (lf 2214830097) (lf 2214830097)) (node (lf 663565) (lf 860285396771553322) (lf 663565) (lf 663565)) (node (lf 8121147479) (lf 801734195516096548) (lf 8121147479) (lf 8121147479)) (lf 837759151358033948))) (node (node (node (lf 1188959098322862084) (lf 981891933633462330) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 92487031319405306755432466) (lf 7379562422871689527354) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123709622509769) (lf 801722100888010760) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023615) (lf 8117414162626811232298) (lf 2023615) (lf 2023615))) (node (node (lf 5570453523) (lf 864770297587662864) (lf 5570453523) (lf 5570453523)) (node (lf 67623924949035) (lf 1080987070233444438) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925283) (lf 891789696731234316) (lf 1925283) (lf 1925283)) (node (lf 3162419) (lf 7748542346939895201862) (lf 3162419) (lf 3162419))) (node (node (lf 85837127663781805736280084) (lf 7084369465202851627036) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 860280997248581652) (lf 1630279) (lf 1630279)) (node (lf 16040943823) (lf 81369229475860) (lf 16040943823) (lf 16040943823)) (lf 3539313)) (node (node (lf 352291) (lf 810743596075876398) (lf 352291) (lf 352291)) (node (lf 999912930287337614) (lf 1098983324385181746) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528305946681) (lf 1062947375842476068) (lf 66528305946681) (lf 66528305946681)) (lf 95668450738220))) (node (node (node (lf 1155085) (lf 1116998271643877440) (lf 1155085) (lf 1155085)) (node (lf 33538661834773) (lf 1008916280579260480) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733373595) (lf 1062942977795899400) (lf 121510733373595) (lf 121510733373595)) (node (lf 17248821441) (lf 846774591849726002) (lf 17248821441) (lf 17248821441))) (node (node (lf 83418980840616371454885892) (lf 9150404794865009737744) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1548349) (lf 129755190755423) (lf 1548349) (lf 1548349)) (node (lf 6912794663) (lf 8707664920497642422284) (lf 6912794663) (lf 6912794663)) (node (lf 3506491) (lf 8117540281008563880010) (lf 3506491) (lf 3506491))) (node (node (lf 121508719730837) (lf 1080949679992766492) (lf 121508719730837) (lf 121508719730837)) (node (lf 8486466157489704943750) (lf 990873288258060308) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2105585) (lf 909808493555810324) (lf 2105585) (lf 2105585)) (lf 3473791)) (node (node (lf 32438747488267) (lf 123156979941422) (lf 32438747488267) (lf 32438747488267)) (node (lf 47834460741651) (lf 1062952873400983612) (lf 47834460741651) (lf 47834460741651)) (node (lf 2056427) (lf 1098987168514752548) (lf 2056427) (lf 2056427)) (lf 119859854393388)))) (node (node (node (node (lf 1335429) (lf 1116988376039227438) (lf 1335429) (lf 1335429)) (node (lf 59927477723149) (lf 1008919578308886580) (lf 59927477723149) (lf 59927477723149)) (node (lf 5973385237) (lf 129749620613200) (lf 5973385237) (lf 5973385237)) (node (lf 16443613405) (lf 97860293378086) (lf 16443613405) (lf 16443613405))) (node (node (lf 3154239499) (lf 1080977173353726030) (lf 3154239499) (lf 3154239499)) (node (lf 103366241173652) (lf 1080973869248577608) (lf 103366241173652) (lf 103366241173652)) (node (lf 778327) (lf 134148203872264) (lf 778327) (lf 778327)) (node (lf 3326229) (lf 972888576092618808) (lf 3326229) (lf 3326229))) (node (node (lf 14429642887) (lf 1116971880478834704) (lf 14429642887) (lf 14429642887)) (node (lf 12953559197) (lf 118753631862792) (lf 12953559197) (lf 12953559197)) (node (lf 2040009) (lf 8117477196528920117260) (lf 2040009) (lf 2040009)) (lf 3440975)) (node (node (lf 1319055) (lf 900819985864507436) (lf 1319055) (lf 1319055)) (node (lf 1053962173196812426) (lf 129755190755364) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 112434528969722038816768052) (lf 1098959680724140052) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 123158389719056))) (node (node (node (lf 2483200005) (lf 123157517459510) (lf 2483200005) (lf 2483200005)) (node (lf 1974447) (lf 900819986669961270) (lf 1974447) (lf 1974447)) (node (lf 135804116066455) (lf 1062972122370768988) (lf 135804116066455) (lf 135804116066455)) (node (lf 974943) (lf 1099008059235991590) (lf 974943) (lf 974943))) (node (node (lf 10035172900632860393480) (lf 131956428636195) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1107989974220161174) (lf 1080987069696573518) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 13060808272824844976162) (lf 801717702841630732) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3326245) (lf 891816085681651772) (lf 3326245) (lf 3326245))) (node (node (lf 10537361547) (lf 981870486713892892) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705601568) (lf 76972189941772) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584194605) (lf 9003074034455920082956) (lf 7584194605) (lf 7584194605)) (lf 3318163)) (node (node (lf 10805813393) (lf 981894675969933356) (lf 10805813393) (lf 10805813393)) (node (lf 761869) (lf 860290894329774122) (lf 761869) (lf 761869)) (node (lf 16712130791) (lf 93463857414180) (lf 16712130791) (lf 16712130791)) (lf 927831143905607708))) (node (node (node (lf 2885787659) (lf 1080971125435793466) (lf 2885787659) (lf 2885787659)) (node (lf 133603213631667) (lf 1008919578711539770) (lf 133603213631667) (lf 133603213631667)) (node (lf 14564384969) (lf 93461307228168) (lf 14564384969) (lf 14564384969)) (node (lf 9445859000902036996286) (lf 945849385739747370) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14161191059) (lf 123154966347792) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648939) (lf 1117015867520909402) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876069) (lf 6567806579146423091212) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 972886377069412422) (lf 3424565) (lf 3424565))) (node (node (lf 86322065875085) (lf 7084387479601361141788) (lf 86322065875085) (lf 86322065875085)) (node (lf 118211393167559) (lf 860290892853379092) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040714415) (lf 765693304271880212) (lf 16040714415) (lf 16040714415)) (lf 3342709)) (node (node (lf 10773132750418740527108) (lf 1008906383766503470) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5436465225) (lf 115461539381304) (lf 5436465225) (lf 5436465225)) (node (lf 13872496543863466033208) (lf 111055640920100) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 102265520603180))) (node (node (node (lf 3020038157) (lf 109964249694280) (lf 3020038157) (lf 3020038157)) (node (lf 64324987412501) (lf 1008919579114192960) (lf 64324987412501) (lf 64324987412501)) (node (lf 8191345281055680184474) (lf 5369167880) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3318163) (lf 909824986633027634) (lf 3318163) (lf 3318163))) (node (node (lf 99516339626131) (lf 864770298930003984) (lf 99516339626131) (lf 99516339626131)) (node (lf 33539064504365) (lf 12818087944) (lf 33539064504365) (lf 33539064504365)) (node (lf 16040911047) (lf 990868890009927692) (lf 16040911047) (lf 16040911047)) (node (lf 3375425) (lf 1098993765584617552) (lf 3375425) (lf 3375425))) (node (node (lf 8117414157133615939732) (lf 1080987066341130268) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4899528713) (lf 1098959680724262932) (lf 4899528713) (lf 4899528713)) (node (lf 7718199347) (lf 1062930883168108564) (lf 7718199347) (lf 7718199347)) (lf 89619861700624)) (node (node (lf 129205167055019) (lf 1117015864568119342) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605361377491) (lf 1004418178912763974) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315707) (lf 115454224498724) (lf 16846315707) (lf 16846315707)) (lf 136350381572140)))) (node (node (node (node (lf 1335431) (lf 900827139937992756) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 1116991671688134708) (lf 1433647) (lf 1433647)) (node (lf 64327672045589) (lf 990907379560972370) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153058959936815324) (lf 1098981670956531750) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 9731956871) (lf 15033720916) (lf 9731956871) (lf 9731956871)) (node (lf 1098981675319574676) (lf 9150548940839411433544) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1827031) (lf 1099008059235991560) (lf 1827031) (lf 1827031)) (node (lf 3473693) (lf 118753162035256) (lf 3473693) (lf 3473693))) (node (node (lf 10738647188) (lf 9150566924451595370512) (lf 10738647188) (lf 10738647188)) (node (lf 532543) (lf 134155384815624) (lf 532543) (lf 532543)) (node (lf 7181262891) (lf 972854491232206860) (lf 7181262891) (lf 7181262891)) (lf 3375445)) (node (node (lf 1269903) (lf 864793387331960876) (lf 1269903) (lf 1269903)) (node (lf 7315529803) (lf 134155384815652) (lf 7315529803) (lf 7315529803)) (node (lf 136905641320629) (lf 8117540251321749930004) (lf 136905641320629) (lf 136905641320629)) (lf 1116999919636250640))) (node (node (node (lf 9933258885) (lf 864793393975787578) (lf 9933258885) (lf 9933258885)) (node (lf 1974417) (lf 1008919578443104310) (lf 1974417) (lf 1974417)) (node (lf 9076798002144061472918) (lf 76968229961736) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105591) (lf 9002812842170206535722) (lf 2105591) (lf 2105591))) (node (node (lf 9731956877) (lf 136354475827320) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023607) (lf 123159932780628) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876163) (lf 76971182948364) (lf 1876163) (lf 1876163)) (node (lf 3244331) (lf 990895278289190972) (lf 3244331) (lf 3244331))) (node (node (lf 12550627467) (lf 783712102706954268) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231151776) (lf 990868890211549196) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 131957302051044) (lf 846758097832935444) (lf 131957302051044) (lf 131957302051044)) (lf 3244397)) (node (node (lf 1581217) (lf 123159127375916) (lf 1581217) (lf 1581217)) (node (lf 61028331806791) (lf 122607492333618) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577880247) (lf 1098971775351734308) (lf 16577880247) (lf 16577880247)) (lf 981874339434151964))) (node (node (node (lf 11476770955) (lf 927848738507571264) (lf 11476770955) (lf 11476770955)) (node (lf 8929061900174174208146) (lf 1008923976758116410) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16711885001) (lf 108856349065224) (lf 16711885001) (lf 16711885001)) (node (lf 2105593) (lf 8707836073776157229098) (lf 2105593) (lf 2105593))) (node (node (lf 14161240211) (lf 7084360451406527102992) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393259) (lf 105013293342740) (lf 138001394393259) (lf 138001394393259)) (node (lf 958565) (lf 7453250294686092181516) (lf 958565) (lf 958565)) (node (lf 3506487) (lf 8707854103567829532742) (lf 3506487) (lf 3506487))) (node (node (lf 121506572230797) (lf 864776895999770652) (lf 121506572230797) (lf 121506572230797)) (node (lf 118210990497927) (lf 1004411578487455764) (lf 118210990497927) (lf 118210990497927)) (node (lf 1657386792662171728) (lf 801722101290909716) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3449251)) (node (node (lf 88255274414894044026257412) (lf 864786791604420654) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535523123217) (lf 134153237332024) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712130777) (lf 129749620293668) (lf 16712130777) (lf 16712130777)) (lf 109962102112300))) (node (node (node (lf 86321394720901) (lf 123158725681224) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339638464533) (lf 1116998268757901376) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810525) (lf 891816085010481160) (lf 1810525) (lf 1810525)) (node (lf 3260681) (lf 972875381953134642) (lf 3260681) (lf 3260681))) (node (node (lf 99516339626117) (lf 900799095949033488) (lf 99516339626117) (lf 99516339626117)) (node (lf 35738221977629) (lf 103360468844552) (lf 35738221977629) (lf 35738221977629)) (node (lf 1974503) (lf 846753701128798220) (lf 1974503) (lf 1974503)) (node (lf 3506497) (lf 1099008059235991632) (lf 3506497) (lf 3506497))) (node (node (lf 270363) (lf 123156979630124) (lf 270363) (lf 270363)) (node (lf 5973286921) (lf 122607492284452) (lf 5973286921) (lf 5973286921)) (node (lf 16443662515) (lf 7969840197942238478356) (lf 16443662515) (lf 16443662515)) (lf 864780748316999696)) (node (node (lf 1053937981793255562) (lf 819754093865517108) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1089990970752647314) (lf 111057050402890) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846332141) (lf 134148203872292) (lf 16846332141) (lf 16846332141)) (lf 837765199141748782))))) (node (node (node (node (node (lf 90117) (lf 927848737299611694) (lf 90117) (lf 90117)) (node (lf 59926403964965) (lf 7379562419573154644020) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132995624981) (lf 1098989367538212938) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846135485) (lf 990910671452045348) (lf 16846135485) (lf 16846135485))) (node (node (lf 85771370446980) (lf 113262784577614) (lf 85771370446980) (lf 85771370446980)) (node (lf 64325524299797) (lf 1117015865776078912) (lf 64325524299797) (lf 64325524299797)) (node (lf 15101305051) (lf 972886377069330440) (lf 15101305051) (lf 15101305051)) (node (lf 3457297) (lf 103359462211640) (lf 3457297) (lf 3457297))) (node (node (lf 1237139) (lf 9150485859658302554128) (lf 1237139) (lf 1237139)) (node (lf 106115557187741) (lf 122609103093768) (lf 106115557187741) (lf 106115557187741)) (node (lf 16175112393) (lf 9002857861673805905932) (lf 16175112393) (lf 16175112393)) (node (lf 3293509) (lf 9003002015344788996178) (lf 3293509) (lf 3293509))) (node (node (lf 221199) (lf 98961684070444) (lf 221199) (lf 221199)) (node (lf 6107553867) (lf 111063492804644) (lf 6107553867) (lf 6107553867)) (node (lf 16309182643) (lf 909808493958610964) (lf 16309182643) (lf 16309182643)) (lf 89619862028304))) (node (node (node (lf 1597587) (lf 123158390014004) (lf 1597587) (lf 1597587)) (node (lf 11745452175) (lf 7379535399074901999670) (lf 11745452175) (lf 11745452175)) (node (lf 103367511432038939215052822) (lf 1098993765584724050) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153055660864929980) (lf 118753162035238) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 11745222791) (lf 123159665205334) (lf 11745222791) (lf 11745222791)) (node (lf 31339772698647) (lf 1117015866312949832) (lf 31339772698647) (lf 31339772698647)) (node (lf 9445746397716005191840) (lf 666609716033650700) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3473695) (lf 990907372917112888) (lf 3473695) (lf 3473695))) (node (node (lf 14496825492) (lf 819740897712635932) (lf 14496825492) (lf 14496825492)) (node (lf 1564859) (lf 765688908842614796) (lf 1564859) (lf 1564859)) (node (lf 16040943819) (lf 8117513225325939146764) (lf 16040943819) (lf 16040943819)) (lf 3178841)) (node (node (lf 1564815) (lf 927847081589604396) (lf 1564815) (lf 1564815)) (node (lf 7315480589) (lf 120959097602086) (lf 7315480589) (lf 7315480589)) (node (lf 16443547829) (lf 5369020452) (lf 16443547829) (lf 16443547829)) (lf 810737553593761820))) (node (node (node (lf 13355835527) (lf 107214866645050) (lf 13355835527) (lf 13355835527)) (node (lf 32439284424723) (lf 1008926175512969270) (lf 32439284424723) (lf 32439284424723)) (node (lf 66526426882121) (lf 972854491231649800) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056383) (lf 846770193803214890) (lf 2056383) (lf 2056383))) (node (node (lf 3422724115) (lf 702640712344371216) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 1008926177660452950) (lf 1531963) (lf 1531963)) (node (lf 1892515) (lf 765688905285812236) (lf 1892515) (lf 1892515)) (node (lf 3408175) (lf 8707836083671761879100) (lf 3408175) (lf 3408175))) (node (node (lf 33537050976269) (lf 7379508363183486566428) (lf 33537050976269) (lf 33537050976269)) (node (lf 827477) (lf 105013292859412) (lf 827477) (lf 827477)) (node (lf 16175194347) (lf 990873288056274964) (lf 16175194347) (lf 16175194347)) (lf 3457393)) (node (node (lf 1335331) (lf 123159664312364) (lf 1335331) (lf 1335331)) (node (lf 131405532717199) (lf 97862910869554) (lf 131405532717199) (lf 131405532717199)) (node (lf 2039929) (lf 97861903990820) (lf 2039929) (lf 2039929)) (lf 1080971123422527516))) (node (node (node (lf 13624369291) (lf 123158390112320) (lf 13624369291) (lf 13624369291)) (node (lf 31339638579221) (lf 900825484228100160) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357895706) (lf 93462246801416) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018081) (lf 972875381952938034) (lf 17249018081) (lf 17249018081))) (node (node (lf 46732801187861) (lf 7379517363785671557136) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150620029082) (lf 105015977697340) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443613413) (lf 801717703244398604) (lf 16443613413) (lf 16443613413)) (node (lf 3359035) (lf 1062960569982255178) (lf 3359035) (lf 3359035))) (node (node (lf 121506840682637) (lf 9150485866255372320796) (lf 121506840682637) (lf 121506840682637)) (node (lf 7896134315035445444742) (lf 945837291984273428) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1974511) (lf 8707664924895688933396) (lf 1974511) (lf 1974511)) (lf 3416479)) (node (node (lf 10847144912192639614982) (lf 927837186387722286) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 62127843385361) (lf 990896933999181884) (lf 62127843385361) (lf 62127843385361)) (node (lf 2056315) (lf 1098981670956531748) (lf 2056315) (lf 2056315)) (lf 13086916652)))) (node (node (node (node (lf 1106053) (lf 123158389964846) (lf 1106053) (lf 1106053)) (node (lf 33538124849165) (lf 1008916279773954100) (lf 33538124849165) (lf 33538124849165)) (node (lf 6241853525) (lf 120952655151184) (lf 6241853525) (lf 6241853525)) (node (lf 17248919773) (lf 801734195516096550) (lf 17248919773) (lf 17248919773))) (node (node (lf 1140973575) (lf 123159128072270) (lf 1140973575) (lf 1140973575)) (node (lf 134702859460787) (lf 9150512912042392404040) (lf 134702859460787) (lf 134702859460787)) (node (lf 123160135155868) (lf 1062960569982205960) (lf 123160135155868) (lf 123160135155868)) (node (lf 3195157) (lf 108857020432440) (lf 3195157) (lf 3195157))) (node (node (lf 12282159251) (lf 981863889644453904) (lf 12282159251) (lf 12282159251)) (node (lf 12685107357) (lf 115461539381256) (lf 12685107357) (lf 12685107357)) (node (lf 1876169) (lf 909804095912099852) (lf 1876169) (lf 1876169)) (lf 3162443)) (node (node (lf 86441664369572614215221262) (lf 1080962874132037676) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053962173398212802) (lf 115461539381284) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66528305913909) (lf 945837291111841812) (lf 66528305913909) (lf 66528305913909)) (lf 981891930814890000))) (node (node (node (lf 73733) (lf 900819985864507427) (lf 73733) (lf 73733)) (node (lf 1071961176664260750) (lf 864791189650931766) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441649815) (lf 1062972122102333528) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056863) (lf 1098993765584617510) (lf 1056863) (lf 1056863))) (node (node (lf 1187857) (lf 123159933640794) (lf 1187857) (lf 1187857)) (node (lf 135801968418967) (lf 1008923978100293710) (lf 135801968418967) (lf 135801968418967)) (node (lf 942181) (lf 9002677717688710758412) (lf 942181) (lf 942181)) (node (lf 3227941) (lf 1098997064119550008) (lf 3227941) (lf 3227941))) (node (node (lf 6107144219) (lf 927827290380140572) (lf 6107144219) (lf 6107144219)) (node (lf 11806208975238779568160) (lf 860290892316508172) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15772246187) (lf 8707836057283482812428) (lf 15772246187) (lf 15772246187)) (lf 3391835)) (node (node (lf 4362346525) (lf 1116998268757737516) (lf 4362346525) (lf 4362346525)) (node (lf 7315628113) (lf 801734198536060970) (lf 7315628113) (lf 7315628113)) (node (lf 8121147447) (lf 93462246801444) (lf 8121147447) (lf 8121147447)) (lf 864780749122306076))) (node (node (node (lf 9740205138888510980100) (lf 123157785894970) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102816619602099) (lf 1008911882130030650) (lf 102816619602099) (lf 102816619602099)) (node (lf 136904298930391) (lf 81367618715656) (lf 136904298930391) (lf 136904298930391)) (node (lf 1958111) (lf 8707709972986590625834) (lf 1958111) (lf 1958111))) (node (node (lf 10134659219) (lf 900799095143497744) (lf 10134659219) (lf 10134659219)) (node (lf 94902964506261946789871642) (lf 1117015867252473942) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990851) (lf 76971182964748) (lf 1990851) (lf 1990851)) (node (lf 3227955) (lf 7969903275824812474438) (lf 3227955) (lf 3227955))) (node (node (lf 85837127663781805736280076) (lf 7379517370382741323804) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 47834058006599) (lf 860285395295158292) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040943791) (lf 945837291111497748) (lf 16040943791) (lf 16040943791)) (lf 3178869)) (node (node (lf 417827) (lf 1008905284254859310) (lf 417827) (lf 417827)) (node (lf 1071978770998050958) (lf 122608163455032) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13872528070710259515480) (lf 1098976173398310948) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 107214061027372))) (node (node (node (lf 24740957888523) (lf 1116999922857476160) (lf 24740957888523) (lf 24740957888523)) (node (lf 64325524299827) (lf 8855337980866691924032) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003407855819) (lf 97860293378056) (lf 138003407855819) (lf 138003407855819)) (node (lf 3162371) (lf 9002857882564526833714) (lf 3162371) (lf 3162371))) (node (node (lf 10182981059645553156100) (lf 7379535378184181071888) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 35738222026805) (lf 105012755791880) (lf 35738222026805) (lf 35738222026805)) (node (lf 1958119) (lf 9002812825677532119052) (lf 1958119) (lf 1958119)) (node (lf 3522875) (lf 8707854105766852788298) (lf 3522875) (lf 3522875))) (node (node (lf 121508719730829) (lf 1116978477548601372) (lf 121508719730829) (lf 121508719730829)) (node (lf 1646665) (lf 1062954525352886292) (lf 1646665) (lf 1646665)) (node (lf 1990771) (lf 81369229623316) (lf 1990771) (lf 1990771)) (lf 3506559)) (node (node (lf 90068884478223274941366282) (lf 1080959575597416494) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12470512453668972429395) (lf 1099000917242314812) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 2056411) (lf 111056043720740) (lf 2056411) (lf 2056411)) (lf 15033720876)))) (node (node (node (node (lf 1597573) (lf 819754099167117364) (lf 1597573) (lf 1597573)) (node (lf 11068532865973856059428) (lf 981883680853753908) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 64327403610133) (lf 134153237332048) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443613373) (lf 1098976173398310950) (lf 16443613373) (lf 16443613373))) (node (node (lf 3154239495) (lf 1117005970372755534) (lf 3154239495) (lf 3154239495)) (node (lf 134153036538034) (lf 1117002666804412488) (lf 134153036538034) (lf 134153036538034)) (node (lf 778319) (lf 1098993765584617480) (lf 778319) (lf 778319)) (node (lf 3375389) (lf 990902974870536248) (lf 3375389) (lf 3375389))) (node (node (lf 14429905047) (lf 8043744265628499492880) (lf 14429905047) (lf 14429905047)) (node (lf 12685058205) (lf 129749620613128) (lf 12685058205) (lf 12685058205)) (node (lf 1117024664420122824) (lf 8707773006888699510796) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3490127)) (node (node (lf 1564833) (lf 100061195714604) (lf 1564833) (lf 1564833)) (node (lf 8634058124478159274122) (lf 129757338239012) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13724904574675183108148) (lf 7969939277134040809492) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 1080953530431176720))) (node (node (node (lf 172037) (lf 123158390030390) (lf 172037) (lf 172037)) (node (lf 16174669969) (lf 1008916279908171830) (lf 16174669969) (lf 16174669969)) (node (lf 9076798002144061571270) (lf 1098999268176199772) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 909407) (lf 801734195918815274) (lf 909407) (lf 909407))) (node (node (lf 10035389073414974177288) (lf 131956429054064) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 135252682399894) (lf 1117015866715603022) (lf 135252682399894) (lf 135252682399894)) (node (lf 1892581) (lf 76969572335628) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 909830484191166524) (lf 3162407) (lf 3162407))) (node (node (lf 12550643867) (lf 123155771654172) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705568800) (lf 945860934504169484) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13429734148749317144620) (lf 765693303332306964) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3514795)) (node (node (lf 12953329821) (lf 123158724673580) (lf 12953329821) (lf 12953329821)) (node (lf 892941) (lf 93464864358442) (lf 892941) (lf 892941)) (node (lf 16712130775) (lf 945849385739436068) (lf 16712130775) (lf 16712130775)) (lf 927848736091652124))) (node (node (node (lf 5033517067) (lf 1116994973108994106) (lf 5033517067) (lf 5033517067)) (node (lf 6863008549520194945170) (lf 981886979388637242) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16711885015) (lf 97859890610184) (lf 16711885015) (lf 16711885015)) (node (lf 8658034801) (lf 990885382684540970) (lf 8658034801) (lf 8658034801))) (node (node (lf 12013723795) (lf 783705505637187600) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648923) (lf 1117024664016584816) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852630117) (lf 765688906225369100) (lf 7852630117) (lf 7852630117)) (node (lf 3359031) (lf 1062958370958999622) (lf 3359031) (lf 3359031))) (node (node (lf 103914386186389) (lf 7379535384781250838556) (lf 103914386186389) (lf 103914386186389)) (node (lf 127007486189767) (lf 846758100181942292) (lf 127007486189767) (lf 127007486189767)) (node (lf 8855513644349823500462) (lf 6936741465019331723284) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3252619)) (node (node (lf 10773348927599370608674) (lf 837765193840148526) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 7583965263) (lf 120959097602104) (lf 7583965263) (lf 7583965263)) (node (lf 13872528070710259286072) (lf 5369167908) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 107214866432044))) (node (node (node (lf 24740957888517) (lf 963880284506996808) (lf 24740957888517) (lf 24740957888517)) (node (lf 33538930286629) (lf 963875879145603136) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956933029675162) (lf 120952453529608) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3350935) (lf 7969903264829696196658) (lf 3350935) (lf 3350935))) (node (node (lf 10537312389) (lf 1008911879311458320) (lf 10537312389) (lf 10537312389)) (node (lf 33539064504349) (lf 105015306240008) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577781959) (lf 1062926485121597452) (lf 16577781959) (lf 16577781959)) (node (lf 3408193) (lf 1062968266563715152) (lf 3408193) (lf 3408193))) (node (node (lf 8117414157133615939724) (lf 1117015863360159772) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 44535120453641) (lf 1099000914557960212) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577896691) (lf 1098959680723943444) (lf 16577896691) (lf 16577896691)) (lf 810737552788455440)) (node (node (lf 129204361715851) (lf 6863008549512073887796) (lf 129204361715851) (lf 129204361715851)) (node (lf 1089990970954113218) (lf 972886377539240006) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846250203) (lf 118753162035236) (lf 16846250203) (lf 16846250203)) (lf 136352529055788)))) (node (node (node (node (lf 1204363) (lf 927840490224205876) (lf 1204363) (lf 1204363)) (node (lf 25841409253391) (lf 1008923976355463220) (lf 25841409253391) (lf 25841409253391)) (node (lf 7852433429) (lf 990907373118521426) (lf 7852433429) (lf 7852433429)) (node (lf 1153058959936815292) (lf 108857020432422) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 11745239183) (lf 15033983060) (lf 11745239183) (lf 11745239183)) (node (lf 134153036538004) (lf 1008926176720928840) (lf 134153036538004) (lf 134153036538004)) (node (lf 1827023) (lf 666609713080860684) (lf 1827023) (lf 1827023)) (node (lf 3490077) (lf 120952453726264) (lf 3490077) (lf 3490077))) (node (node (lf 118757994446996) (lf 1080987065535823888) (lf 118757994446996) (lf 118757994446996)) (node (lf 516155) (lf 860268902083624972) (lf 516155) (lf 516155)) (node (lf 16040960235) (lf 990868890010124300) (lf 16040960235) (lf 16040960235)) (lf 3539285)) (node (node (lf 1564827) (lf 900822184887795756) (lf 1564827) (lf 1564827)) (node (lf 5436432397) (lf 93464864047142) (lf 5436432397) (lf 5436432397)) (node (lf 16443662517) (lf 8707836061681529323540) (lf 16443662517) (lf 16443662517)) (lf 89620667007004))) (node (node (node (lf 1543577607) (lf 900822190994817082) (lf 1543577607) (lf 1543577607)) (node (lf 16174817425) (lf 123157516812342) (lf 16174817425) (lf 16174817425)) (node (lf 9076798001593970114710) (lf 765688905285599240) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105583) (lf 846770192461004842) (lf 2105583) (lf 2105583))) (node (node (lf 87970662170764) (lf 1117024659922944112) (lf 87970662170764) (lf 87970662170764)) (node (lf 66524816023605) (lf 1080983764853276756) (lf 66524816023605) (lf 66524816023605)) (node (lf 1876131) (lf 945832893064970252) (lf 1876131) (lf 1876131)) (node (lf 3375405) (lf 1062952873400860732) (lf 3375405) (lf 3375405))) (node (node (lf 14698111115) (lf 1008901984511967260) (lf 14698111115) (lf 14698111115)) (node (lf 1630403) (lf 1004423672578670604) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 891794094777729044) (lf 1957999) (lf 1957999)) (lf 3285391)) (node (node (lf 1843361) (lf 119852807913516) (lf 1843361) (lf 1843361)) (node (lf 100949364644900102929465358) (lf 860290894866645042) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577781975) (lf 97860293378084) (lf 16577781975) (lf 16577781975)) (lf 981891931620196380))) (node (node (node (lf 13624254603) (lf 107215269298240) (lf 13624254603) (lf 13624254603)) (node (lf 8929061901273685835922) (lf 1008926175781404730) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1117015867454570696) (lf 5369004040) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2105585) (lf 9003074050948594499626) (lf 2105585) (lf 2105585))) (node (node (lf 14161436819) (lf 7379508356586416799760) (lf 14161436819) (lf 14161436819)) (node (lf 102816351084699) (lf 12818571300) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564517) (lf 765688907835981836) (lf 7852564517) (lf 7852564517)) (node (lf 3178809) (lf 9003074066341757288518) (lf 3178809) (lf 3178809))) (node (node (lf 121508719730843) (lf 1008911880116764700) (lf 121508719730843) (lf 121508719730843)) (node (lf 127008023109831) (lf 909832138022010900) (lf 127008023109831) (lf 127008023109831)) (node (lf 13577380161132323242064) (lf 6936777493816350752788) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3473785)) (node (node (lf 30239724199943) (lf 1008911881324724270) (lf 30239724199943) (lf 30239724199943)) (node (lf 62127843434513) (lf 134155384815672) (lf 62127843434513) (lf 62127843434513)) (node (lf 17249018101) (lf 134148203675684) (lf 17249018101) (lf 17249018101)) (lf 109964249595948))) (node (node (node (lf 702640716170477700) (lf 1080973872671359048) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325255864357) (lf 1008923977160769600) (lf 64325255864357) (lf 64325255864357)) (node (lf 6241869909) (lf 909830483788398600) (lf 6241869909) (lf 6241869909)) (node (lf 3293449) (lf 1062947375842721842) (lf 3293449) (lf 3293449))) (node (node (lf 810733704834072708) (lf 7896107262643771342864) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738221912093) (lf 108864469516296) (lf 35738221912093) (lf 35738221912093)) (node (lf 16711999689) (lf 7748479264659274694668) (lf 16711999689) (lf 16711999689)) (node (lf 3522881) (lf 8117540285406610391122) (lf 3522881) (lf 3522881))) (node (node (lf 270359) (lf 819754091852234796) (lf 270359) (lf 270359)) (node (lf 48933703852041) (lf 12818251812) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577880275) (lf 8707709960891962720276) (lf 16577880275) (lf 16577880275)) (lf 878307490117713936)) (node (node (lf 1053944578863022218) (lf 1008906384169156660) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8929206034056095482002) (lf 122609103142986) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332125) (lf 972892974139195428) (lf 16846332125) (lf 16846332125)) (lf 864786796906020910))))) (node (node (node (node (node (lf 155653) (lf 95668451049518) (lf 155653) (lf 155653)) (node (lf 33538124898317) (lf 864790090139303988) (lf 33538124898317) (lf 33538124898317)) (node (lf 7852433491) (lf 115461539381328) (lf 7852433491) (lf 7852433491)) (node (lf 17248985325) (lf 1062968266563715108) (lf 17248985325) (lf 17248985325))) (node (node (lf 85771571798148) (lf 963883583041880142) (lf 85771571798148) (lf 85771571798148)) (node (lf 64324987297813) (lf 7896134315027861192776) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709890977949) (lf 1098987168514752520) (lf 123709890977949) (lf 123709890977949)) (node (lf 3490065) (lf 972880879511109688) (lf 3490065) (lf 3490065))) (node (node (lf 1237127) (lf 7896134284241535614992) (lf 1237127) (lf 1237127)) (node (lf 12953559227) (lf 12818448392) (lf 12953559227) (lf 12953559227)) (node (lf 1974501) (lf 891789697402585100) (lf 1974501) (lf 1974501)) (node (lf 3342661) (lf 9003074072938827055186) (lf 3342661) (lf 3342661))) (node (node (lf 188431) (lf 963869282075574316) (lf 188431) (lf 188431)) (node (lf 12175328519692063694858) (lf 12818448420) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 9224480056519836713138) (lf 7969903248337021779988) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 107212048072720))) (node (node (node (lf 7158066364012550996100) (lf 1080962877555081268) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452267) (lf 837769591886659638) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748167) (lf 990910678095855704) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056891) (lf 129749620490278) (lf 1056891) (lf 1056891))) (node (node (lf 13892706439) (lf 1080981571400237142) (lf 13892706439) (lf 13892706439)) (node (lf 30239992635415) (lf 9150666034429723279432) (lf 30239992635415) (lf 30239992635415)) (node (lf 1153045214564941984) (lf 7748299120674179547148) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490079) (lf 1098993765584617528) (lf 3490079) (lf 3490079))) (node (node (lf 1269787) (lf 837755296490553372) (lf 1269787) (lf 1269787)) (node (lf 1564855) (lf 860285394758287372) (lf 1564855) (lf 1564855)) (node (lf 16040943787) (lf 8707809035685718540300) (lf 16040943787) (lf 16040943787)) (lf 3211609)) (node (node (lf 8191210140627507527822) (lf 105558753935404) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 761937) (lf 134148203995174) (lf 761937) (lf 761937)) (node (lf 1117027414004498612) (lf 118753161691172) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 819744752848519196))) (node (node (node (lf 13355901063) (lf 963877535123947578) (lf 13355901063) (lf 13355901063)) (node (lf 92487031319406406334308386) (lf 1080987068085960758) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 66526426865737) (lf 1062926485121237000) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023663) (lf 7748479281151949111338) (lf 2023663) (lf 2023663))) (node (node (lf 5570207763) (lf 1008892088101863440) (lf 5570207763) (lf 5570207763)) (node (lf 33539064487979) (lf 8855419057754612645974) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990891) (lf 76969572352012) (lf 1990891) (lf 1990891)) (node (lf 3440943) (lf 9002983988851651575868) (lf 3440943) (lf 3440943))) (node (node (lf 85835946946058649289785356) (lf 810733700471226396) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 696325) (lf 122605478903828) (lf 696325) (lf 696325)) (node (lf 16175194343) (lf 1062930883167944724) (lf 16175194343) (lf 16175194343)) (lf 3482023)) (node (node (lf 303139) (lf 131956428636204) (lf 303139) (lf 303139)) (node (lf 131405532684431) (lf 990896933328093234) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528440393785) (lf 972875381952888868) (lf 66528440393785) (lf 66528440393785)) (lf 1116982328255512604))) (node (node (node (lf 13624500363) (lf 1080969474624847936) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864371) (lf 7896107289032050409536) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733439179) (lf 846770192460890120) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249018049) (lf 1062947375842525234) (lf 17249018049) (lf 17249018049))) (node (node (lf 10182836931262867980292) (lf 819734302656217104) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9224227824150619963546) (lf 115461539487826) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892455) (lf 801717704855011340) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 1098989367538090058) (lf 3391803) (lf 3391803))) (node (node (lf 103914386137229) (lf 1008919576698273820) (lf 103914386137229) (lf 103914386137229)) (node (lf 8486430125394151096454) (lf 972882532805312532) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17248952557) (lf 9002812830075578630164) (lf 17248952557) (lf 17248952557)) (lf 3383707)) (node (node (lf 1400875) (lf 963865983540953134) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 990895278490615868) (lf 1728595) (lf 1728595)) (node (lf 8255135803) (lf 108857020432420) (lf 8255135803) (lf 8255135803)) (lf 117658683621420)))) (node (node (node (node (lf 1138821) (lf 1080959579020197934) (lf 1138821) (lf 1138821)) (node (lf 59927477723173) (lf 8855337974269622157364) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327672078421) (lf 122610311200848) (lf 64327672078421) (lf 64327672078421)) (node (lf 17248919741) (lf 93462246801446) (lf 17248919741) (lf 17248919741))) (node (node (lf 3154255887) (lf 123159128334414) (lf 3154255887) (lf 3154255887)) (node (lf 134702322573461) (lf 981894675970031688) (lf 134702322573461) (lf 134702322573461)) (node (lf 1826911) (lf 118753162035208) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 1098987168514752568) (lf 3277077) (lf 3277077))) (node (node (lf 14429642899) (lf 123154966675472) (lf 14429642899) (lf 14429642899)) (node (lf 106115557138589) (lf 115455096930312) (lf 106115557138589) (lf 106115557138589)) (node (lf 2040049) (lf 7748542315054057996300) (lf 2040049) (lf 2040049)) (lf 3359055)) (node (node (lf 1319067) (lf 837769590141796396) (lf 1319067) (lf 1319067)) (node (lf 981897982089117834) (lf 118760074313764) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13724918087124272316500) (lf 990873288056635412) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 123154966274064))) (node (node (node (lf 2483134469) (lf 900827140072210486) (lf 2483134469) (lf 2483134469)) (node (lf 1581231) (lf 1008911881861595190) (lf 1581231) (lf 1581231)) (node (lf 135804116164807) (lf 1062970471157170268) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007727) (lf 1062968266563715110) (lf 1007727) (lf 1007727))) (node (node (lf 18143082815497) (lf 1080983770423492698) (lf 18143082815497) (lf 18143082815497)) (node (lf 104465887019158) (lf 8855401038958056620110) (lf 104465887019158) (lf 104465887019158)) (node (lf 876647) (lf 76968364376076) (lf 876647) (lf 876647)) (node (lf 3260709) (lf 1062970465587003448) (lf 3260709) (lf 3260709))) (node (node (lf 6107389979) (lf 85767544471580) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705601592) (lf 846753702135431180) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9224444023324234301610) (lf 9002983962463372509196) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490139)) (node (node (lf 4362346513) (lf 927851479636181036) (lf 4362346513) (lf 4362346513)) (node (lf 7315529741) (lf 105014769418282) (lf 7315529741) (lf 7315529741)) (node (lf 7986667575) (lf 846770192460890148) (lf 7986667575) (lf 7986667575)) (lf 878307490923020316))) (node (node (node (lf 9740205138888510980100) (lf 123158390063162) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 100617462112403) (lf 8855337977568157040698) (lf 100617462112403) (lf 100617462112403)) (node (lf 15101272279) (lf 945837291111350280) (lf 15101272279) (lf 15101272279)) (node (lf 1958079) (lf 891806190077001770) (lf 1958079) (lf 1958079))) (node (node (lf 10403094675) (lf 927820693310373904) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 9150666042126304673878) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990819) (lf 972854491231862796) (lf 1990819) (lf 1990819)) (node (lf 3277107) (lf 8707773038774536716358) (lf 3277107) (lf 3277107))) (node (node (lf 85837127663780156267462668) (lf 819740899725983772) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027736550504854519879) (lf 105013293023252) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16040911055) (lf 1098959680723795988) (lf 16040911055) (lf 16040911055)) (lf 3277173)) (node (node (lf 1400995) (lf 6863008546213539004462) (lf 1400995) (lf 1400995)) (node (lf 1071978770998018190) (lf 111063492804664) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13872528070710259515448) (lf 103358120001572) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 98966985670700))) (node (node (node (lf 24740957921293) (lf 927851485340483656) (lf 24740957921293) (lf 24740957921293)) (node (lf 29140480991253) (lf 9150485886046581620800) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410684874907) (lf 1062947375842476040) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195139) (lf 8707755013380910923826) (lf 3195139) (lf 3195139))) (node (node (lf 10537312403) (lf 1008908580776525840) (lf 10537312403) (lf 10537312403)) (node (lf 35738222026797) (lf 122604941836296) (lf 35738222026797) (lf 35738222026797)) (node (lf 2023655) (lf 846753699786588172) (lf 2023655) (lf 2023655)) (node (lf 3277117) (lf 9003074068540780544074) (lf 3277117) (lf 3277117))) (node (node (lf 6936696433977169445004) (lf 1008923974744850460) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5436416071) (lf 1062930883168428052) (lf 5436416071) (lf 5436416071)) (node (lf 7852679251) (lf 945837291111645204) (lf 7852679251) (lf 7852679251)) (lf 734172510832263184)) (node (node (lf 90068884532266470469812234) (lf 1116988373153251374) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12470404365078758055954) (lf 108864469598278) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 2056379) (lf 972888576092618788) (lf 2056379) (lf 2056379)) (lf 15033983020)))) (node (node (node (node (lf 1138823) (lf 837768497676632116) (lf 1138823) (lf 1138823)) (node (lf 11068532865973856059404) (lf 123157382594612) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7852499029) (lf 134148203995216) (lf 7852499029) (lf 7852499029)) (node (lf 16443482301) (lf 134148203675686) (lf 16443482301) (lf 16443482301))) (node (node (lf 5301985295) (lf 117660831105108) (lf 5301985295) (lf 5301985295)) (node (lf 1098981675319574676) (lf 8043744296414825070664) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1843423) (lf 1062968266563715080) (lf 1843423) (lf 1843423)) (node (lf 3391773) (lf 1062960569982206008) (lf 3391773) (lf 3391773))) (node (node (lf 14563860629) (lf 1008923973939544080) (lf 14563860629) (lf 14563860629)) (node (lf 864795044787683484) (lf 134153237331976) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1925227) (lf 9002920912068589207564) (lf 1925227) (lf 1925227)) (lf 3162451)) (node (node (lf 1826977) (lf 123157516566572) (lf 1826977) (lf 1826977)) (node (lf 663627) (lf 134153237332004) (lf 663627) (lf 663627)) (node (lf 13724918087123332661300) (lf 8117513229723985657876) (lf 13724918087123332661300) (lf 13724918087123332661300)) (lf 1080971122617221136))) (node (node (node (lf 303109) (lf 1080963977066709046) (lf 303109) (lf 303109)) (node (lf 1581201) (lf 8855337975369133785142) (lf 1581201) (lf 1581201)) (node (lf 8191327264458147414166) (lf 1098999263142862940) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 115457138689183988937637950) (lf 6936777505910978658346) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10035389081661512728588) (lf 131956429316208) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 35737953558581) (lf 981902372551442516) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925349) (lf 846753699786424332) (lf 1925349) (lf 1925349)) (node (lf 3309863) (lf 8117477222917199183932) (lf 3309863) (lf 3309863))) (node (node (lf 14698127515) (lf 1080949679992438812) (lf 14698127515) (lf 14698127515)) (node (lf 12953559201) (lf 945832893937762316) (lf 12953559201) (lf 12953559201)) (node (lf 16175177963) (lf 801722100888141844) (lf 16175177963) (lf 16175177963)) (lf 3162467)) (node (node (lf 15100813469) (lf 1080973869248479276) (lf 15100813469) (lf 15100813469)) (node (lf 1695823) (lf 990896932791222314) (lf 1695823) (lf 1695823)) (node (lf 16712130743) (lf 972870983906312228) (lf 16712130743) (lf 16712130743)) (lf 107212853379100))) (node (node (node (lf 9597722763) (lf 900827140743299136) (lf 9597722763) (lf 9597722763)) (node (lf 8929061901273753084066) (lf 123157785247802) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 15101272265) (lf 3758391304) (lf 15101272265) (lf 15101272265)) (node (lf 8658034753) (lf 1062942977796210730) (lf 8658034753) (lf 8658034753))) (node (node (lf 14161207443) (lf 1008901983706660880) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393267) (lf 12818571272) (lf 138001394393267) (lf 138001394393267)) (node (lf 893029) (lf 6936741460621285212172) (lf 893029) (lf 893029)) (node (lf 3408183) (lf 1098987168514834502) (lf 3408183) (lf 3408183))) (node (node (lf 121506572230805) (lf 1008908581581832220) (lf 121506572230805) (lf 121506572230805)) (node (lf 113812943986823) (lf 1004406080929234964) (lf 113812943986823) (lf 113812943986823)) (node (lf 1974385) (lf 765693305882492948) (lf 1974385) (lf 1974385)) (lf 3375481)) (node (node (lf 10773348923200854310916) (lf 1008908582789791790) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436465169) (lf 129755190755384) (lf 5436465169) (lf 5436465169)) (node (lf 13872528070710125068344) (lf 118753161838628) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 105564055535660))) (node (node (node (lf 3020136461) (lf 981894683016511560) (lf 3020136461) (lf 3020136461)) (node (lf 33538930286613) (lf 123158187900992) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029609626) (lf 129749620293640) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178761) (lf 8707773027779420438578) (lf 3178761) (lf 3178761))) (node (node (lf 12147990677) (lf 9150449830861283524624) (lf 12147990677) (lf 12147990677)) (node (lf 33539064438813) (lf 12818251784) (lf 33539064438813) (lf 33539064438813)) (node (lf 16712081639) (lf 1098955282677432332) (lf 16712081639) (lf 16712081639)) (node (lf 3440961) (lf 1062970465587003472) (lf 3440961) (lf 3440961))) (node (node (lf 8117414155484147122316) (lf 810743593928343596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5973352521) (lf 105014769303588) (lf 5973352521) (lf 5973352521)) (node (lf 16846332147) (lf 7453331363877431509012) (lf 16846332147) (lf 16846332147)) (lf 819744752043212816)) (node (node (lf 837765199679471754) (lf 7084369478396991160372) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 981902380672499858) (lf 1062958370959122502) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846250171) (lf 120952453726244) (lf 16846250171) (lf 16846250171)) (lf 810743601377476654)))) (node (node (node (node (lf 1335435) (lf 98966985932852) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594852390) (lf 1008926175378751540) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102762974726248130400632852) (lf 1062964973599031378) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153058959936684220) (lf 1062958370958917670) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 13892722831) (lf 131954482479188) (lf 13892722831) (lf 13892722831)) (node (lf 1499191) (lf 8855419050058031251528) (lf 1499191) (lf 1499191)) (node (lf 141302345474265) (lf 6272559594774731063308) (lf 141302345474265) (lf 141302345474265)) (node (lf 3522845) (lf 129749620490296) (lf 3522845) (lf 3522845))) (node (node (lf 118757994446996) (lf 1117015862554853392) (lf 118757994446996) (lf 118757994446996)) (node (lf 516151) (lf 105012755988492) (lf 516151) (lf 516151)) (node (lf 16846266603) (lf 1062926485121794060) (lf 16846266603) (lf 16846266603)) (lf 3408215)) (node (node (lf 1237135) (lf 102260219002924) (lf 1237135) (lf 1237135)) (node (lf 761931) (lf 111063492804646) (lf 761931) (lf 761931)) (node (lf 16712114405) (lf 9002983966861419020308) (lf 16712114405) (lf 16712114405)) (lf 107212853051420))) (node (node (node (lf 2617319431) (lf 900827140340645946) (lf 2617319431) (lf 2617319431)) (node (lf 131954281660560) (lf 1080963973643927606) (lf 131954281660560) (lf 131954281660560)) (node (lf 1777753) (lf 76969572139016) (lf 1777753) (lf 1777753)) (node (lf 2105535) (lf 93463857528874) (lf 2105535) (lf 2105535))) (node (node (lf 1204243) (lf 1117024662070427760) (lf 1204243) (lf 1204243)) (node (lf 1405158271937331252) (lf 131956428636244) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1925351) (lf 972854491231846412) (lf 1925351) (lf 1925351)) (node (lf 3391789) (lf 1098981670956695612) (lf 3391789) (lf 3391789))) (node (node (lf 14698373275) (lf 6715425576528734748700) (lf 14698373275) (lf 14698373275)) (node (lf 1663171) (lf 1062926485121916940) (lf 1663171) (lf 1663171)) (node (lf 7584211023) (lf 81369229459476) (lf 7584211023) (lf 7584211023)) (lf 3375473)) (node (node (lf 12953329809) (lf 15033073708) (lf 12953329809) (lf 12953329809)) (node (lf 100949364644900102929432590) (lf 846774592856358962) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577781943) (lf 846774590507466788) (lf 16577781943) (lf 16577781943)) (lf 123156242333724))) (node (node (node (lf 11476787339) (lf 981890282822516800) (lf 11476787339) (lf 11476787339)) (node (lf 1482805) (lf 1080987068354396218) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 118753161674760) (lf 1794139) (lf 1794139)) (node (lf 2105569) (lf 846774590507515954) (lf 2105569) (lf 2105569))) (node (node (lf 1220629) (lf 1008905282241593360) (lf 1220629) (lf 1220629)) (node (lf 138001260109995) (lf 105014769737770) (lf 138001260109995) (lf 138001260109995)) (node (lf 827429) (lf 7969759128750899150860) (lf 827429) (lf 827429)) (node (lf 3211577) (lf 945866977925791818) (lf 3211577) (lf 3211577))) (node (node (lf 88521223348365) (lf 9150449837458353291292) (lf 88521223348365) (lf 88521223348365)) (node (lf 118211393151111) (lf 105013293219860) (lf 118211393151111) (lf 118211393151111)) (node (lf 1657395039200723024) (lf 7305712375291212873748) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3539321)) (node (node (lf 56628003266567) (lf 900815588623450158) (lf 56628003266567) (lf 56628003266567)) (node (lf 7583965257) (lf 909832140706365500) (lf 7583965257) (lf 7583965257)) (node (lf 16712114393) (lf 103359462211620) (lf 16712114393) (lf 16712114393)) (lf 113260637044780))) (node (node (node (lf 702640716170477700) (lf 1080973874818842696) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325255864341) (lf 9150548936441364922432) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398294557) (lf 103359462211592) (lf 51133398294557) (lf 51133398294557)) (node (lf 3326217) (lf 1098976173398556722) (lf 3326217) (lf 3326217))) (node (node (lf 1237015) (lf 8043681215233716191248) (lf 1237015) (lf 1237015)) (node (lf 33538661785629) (lf 108858027065352) (lf 33538661785629) (lf 33538661785629)) (node (lf 2040039) (lf 7969840193544191967244) (lf 2040039) (lf 2040039)) (node (lf 3547567) (lf 8707836095766389784658) (lf 3547567) (lf 3547567))) (node (node (lf 270351) (lf 837768490630152236) (lf 270351) (lf 270351)) (node (lf 14564270279) (lf 14965735460) (lf 14564270279) (lf 14564270279)) (node (lf 16577880243) (lf 9002857866071852417044) (lf 16577880243) (lf 16577880243)) (lf 900809545336029200)) (node (node (lf 8633913991695749628042) (lf 7084387492795500675124) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5973385299) (lf 990902975072010314) (lf 5973385299) (lf 5973385299)) (node (lf 16846332093) (lf 990907372917112868) (lf 16846332093) (lf 16846332093)) (lf 900815593925050414))))) (node (node (node (node (node (lf 155655) (lf 107214061338670) (lf 155655) (lf 155655)) (node (lf 59927477723179) (lf 1008911881727377460) (lf 59927477723179) (lf 59927477723179)) (node (lf 5704933397) (lf 115455096930384) (lf 5704933397) (lf 5704933397)) (node (lf 17248985309) (lf 1098997064119549988) (lf 17248985309) (lf 17248985309))) (node (node (lf 1171471) (lf 981897981551394894) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 1008919579651063880) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832853149) (lf 111056043720712) (lf 14832853149) (lf 14832853149)) (node (lf 3522833) (lf 1062952873400696888) (lf 3522833) (lf 3522833))) (node (node (lf 1499287) (lf 1008919575892967440) (lf 1499287) (lf 1499287)) (node (lf 103916399665309) (lf 6375997448) (lf 103916399665309) (lf 103916399665309)) (node (lf 16711983305) (lf 8707754992490189996044) (lf 16711983305) (lf 16711983305)) (node (lf 3260743) (lf 9003002018643323879512) (lf 3260743) (lf 3260743))) (node (node (lf 778263) (lf 981883680853491756) (lf 778263) (lf 778263)) (node (lf 129207314800843) (lf 6375997476) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007157) (lf 8707773011286746021908) (lf 2007157) (lf 2007157)) (lf 963859940119330832))) (node (node (node (lf 1409359877) (lf 837769597188259894) (lf 1409359877) (lf 1409359877)) (node (lf 16040452239) (lf 9150422830154240180278) (lf 16040452239) (lf 16040452239)) (node (lf 135804250415315) (lf 990910671653404760) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056887) (lf 134148203872294) (lf 1056887) (lf 1056887))) (node (node (lf 13892968591) (lf 1117010368419266646) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407855638) (lf 123159127425102) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1153045214564909216) (lf 7969660049559096819724) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3178789) (lf 990910671452045368) (lf 3178789) (lf 3178789))) (node (node (lf 1946378251) (lf 864776894657429532) (lf 1946378251) (lf 1946378251)) (node (lf 1564847) (lf 105012756152332) (lf 1564847) (lf 1564847)) (node (lf 16846250187) (lf 9002956940865608237068) (lf 16846250187) (lf 16846250187)) (lf 3277145)) (node (node (lf 1318945) (lf 981890277923356716) (lf 1318945) (lf 1318945)) (node (lf 893009) (lf 134155384815654) (lf 893009) (lf 893009)) (node (lf 2023543) (lf 129749620146212) (lf 2023543) (lf 2023543)) (lf 878301993364799516))) (node (node (node (lf 108861718642823) (lf 981886984287633466) (lf 108861718642823) (lf 108861718642823)) (node (lf 92487031301390908245950482) (lf 1117015865104990262) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1549287205854937160) (lf 81366276538376) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 2023647) (lf 7969840210036866383914) (lf 2023647) (lf 2023647))) (node (node (lf 3422740499) (lf 810727101253910544) (lf 3422740499) (lf 3422740499)) (node (lf 32439015923739) (lf 9150566962934502342742) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925315) (lf 846753699786440716) (lf 1925315) (lf 1925315)) (node (lf 3506479) (lf 9003074060844199149628) (lf 3506479) (lf 3506479))) (node (node (lf 85837127537679366701088780) (lf 1008905283046899740) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1459221260487163908) (lf 105013292875796) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 16175194319) (lf 1098959680723779604) (lf 16175194319) (lf 16175194319)) (lf 3506545)) (node (node (lf 319523) (lf 136354475212844) (lf 319523) (lf 319523)) (node (lf 1071978770998051014) (lf 1062954527366152242) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 70926621122617) (lf 990889780730806308) (lf 70926621122617) (lf 70926621122617)) (lf 1116999920441557020))) (node (node (node (lf 7453250302387237781643) (lf 1080971125838446656) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538661834789) (lf 8043681241621995257920) (lf 33538661834789) (lf 33538661834789)) (node (lf 138003542139083) (lf 93463857414152) (lf 138003542139083) (lf 138003542139083)) (node (lf 17248952545) (lf 1098976173398360114) (lf 17248952545) (lf 17248952545))) (node (node (lf 10182981059645083369476) (lf 1008906381753237520) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9224227823600260169882) (lf 120959097626716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449927719) (lf 7969795157547918180364) (lf 7449927719) (lf 7449927719)) (node (lf 3440955) (lf 8117513259410799607882) (lf 3440955) (lf 3440955))) (node (node (lf 121506572181645) (lf 123155771981852) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466154191170060422) (lf 990896931314827284) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974509) (lf 846758097833099284) (lf 1974509) (lf 1974509)) (lf 3408255)) (node (node (lf 32438747504683) (lf 981880382318870574) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033618231379) (lf 1062954528037240892) (lf 50033618231379) (lf 50033618231379)) (node (lf 2056435) (lf 1062958370958917668) (lf 2056435) (lf 2056435)) (lf 119857706909740)))) (node (node (node (node (lf 1204357) (lf 1080971124630487086) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 9150485879449511854132) (lf 59926403915789) (lf 59926403915789)) (node (lf 7852466261) (lf 129755190755408) (lf 7852466261) (lf 7852466261)) (node (lf 17248788669) (lf 846770192460890150) (lf 17248788669) (lf 17248788669))) (node (node (lf 5301739535) (lf 1080977171206242382) (lf 5301739535) (lf 5301739535)) (node (lf 134702859460757) (lf 123158724771912) (lf 134702859460757) (lf 134702859460757)) (node (lf 778331) (lf 129749620490248) (lf 778331) (lf 778331)) (node (lf 3293461) (lf 111056043720760) (lf 3293461) (lf 3293461))) (node (node (lf 12282159239) (lf 1080943082922999824) (lf 12282159239) (lf 12282159239)) (node (lf 12953559221) (lf 122609640030216) (lf 12953559221) (lf 12953559221)) (node (lf 1974473) (lf 7969903243938975268876) (lf 1974473) (lf 1974473)) (lf 3408207)) (node (node (lf 1319063) (lf 864791188308672556) (lf 1319063) (lf 1319063)) (node (lf 1053955576127045770) (lf 120959097602084) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13724918087124272316468) (lf 1062930883168305172) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 123156242235408))) (node (node (node (lf 106501) (lf 107214598209590) (lf 106501) (lf 106501)) (node (lf 1433745) (lf 9150449851752004452406) (lf 1433745) (lf 1433745)) (node (lf 118211661586583) (lf 1062970465587028060) (lf 118211661586583) (lf 118211661586583)) (node (lf 974959) (lf 1062970465587003430) (lf 974959) (lf 974959))) (node (node (lf 44531361882121) (lf 1117012567442522202) (lf 44531361882121) (lf 44531361882121)) (node (lf 135252682399922) (lf 1008926177123582030) (lf 135252682399922) (lf 135252682399922)) (node (lf 942183) (lf 765688905285795852) (lf 942183) (lf 942183)) (node (lf 3309861) (lf 1099008059235991608) (lf 3309861) (lf 3309861))) (node (node (lf 10537361555) (lf 963856087935975452) (lf 10537361555) (lf 10537361555)) (node (lf 96718788228421268288241696) (lf 105012756348940) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1941613) (lf 8707854071681992327180) (lf 1941613) (lf 1941613)) (lf 3539291)) (node (node (lf 1319069) (lf 109956800512044) (lf 1319069) (lf 1319069)) (node (lf 893021) (lf 93464864161834) (lf 893021) (lf 893021)) (node (lf 16712130803) (lf 891806189405683748) (lf 16712130803) (lf 16712130803)) (lf 900809546141335580))) (node (node (node (lf 1188989884648439812) (lf 1080966176089964602) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 133603213615283) (lf 9150485882748046737466) (lf 133603213615283) (lf 133603213615283)) (node (lf 136903762043081) (lf 1098959680723648520) (lf 136903762043081) (lf 136903762043081)) (node (lf 1827007) (lf 8707755008982864412714) (lf 1827007) (lf 1827007))) (node (node (lf 12013707411) (lf 79170474704912) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 1080987070501879898) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8929278100447367282850) (lf 1062926485121449996) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309875) (lf 945864778902536262) (lf 3309875) (lf 3309875))) (node (node (lf 85837127663781805736230924) (lf 9150404801462079504412) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12027664488512367419398) (lf 122605479067668) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16040911023) (lf 6567806583544469602324) (lf 16040911023) (lf 16040911023)) (lf 3309941)) (node (node (lf 1466531) (lf 819750795330633774) (lf 1466531) (lf 1466531)) (node (lf 8781650092016033906830) (lf 12818448440) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 113643749955258445950812216) (lf 108856349229092) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 100066497314860))) (node (node (node (lf 1946296333) (lf 927851487487967304) (lf 1946296333) (lf 1946296333)) (node (lf 64324987412517) (lf 927847081992372288) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956933029675210) (lf 1098976173398310920) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3285391) (lf 9002902918560800620594) (lf 3285391) (lf 3285391))) (node (node (lf 12147925139) (lf 7379562399781945344016) (lf 12147925139) (lf 12147925139)) (node (lf 35738222026781) (lf 105013292728328) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892551) (lf 76971183112204) (lf 1892551) (lf 1892551)) (node (lf 3350935) (lf 1062964968028782672) (lf 3350935) (lf 3350935))) (node (node (lf 8117288054694580748428) (lf 1008926173768138780) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5973286983) (lf 1098983322371915796) (lf 5973286983) (lf 5973286983)) (node (lf 7852679219) (lf 990873288056438804) (lf 7852679219) (lf 7852679219)) (lf 878287698908119056)) (node (node (lf 102816082649227) (lf 1080987067549089838) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512453668838203410) (lf 108858027147334) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16846315739) (lf 1062960569982205988) (lf 16846315739) (lf 16846315739)) (lf 131952334995500)))) (node (node (node (node (lf 1204359) (lf 864790095440904244) (lf 1204359) (lf 1204359)) (node (lf 11068532865973856010252) (lf 1080962874132299828) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 6241820693) (lf 972892974609006674) (lf 6241820693) (lf 6241820693)) (node (lf 15906611389) (lf 1062952873400696870) (lf 15906611389) (lf 15906611389))) (node (node (lf 9731956875) (lf 119859854393428) (lf 9731956875) (lf 9731956875)) (node (lf 134152566751380) (lf 1008923977697640520) (lf 134152566751380) (lf 134152566751380)) (node (lf 1827035) (lf 1062970465587003400) (lf 1827035) (lf 1827035)) (node (lf 3440925) (lf 115454224498744) (lf 3440925) (lf 3440925))) (node (node (lf 14563942549) (lf 1008926172962832400) (lf 14563942549) (lf 14563942549)) (node (lf 1564735) (lf 134148203995144) (lf 1564735) (lf 1564735)) (node (lf 7315742763) (lf 945832893065330700) (lf 7315742763) (lf 7315742763)) (lf 3277139)) (node (node (lf 1269911) (lf 1116992771199516716) (lf 1269911) (lf 1269911)) (node (lf 6241787979) (lf 134148203995172) (lf 6241787979) (lf 6241787979)) (node (lf 16712114419) (lf 9002956945263654748180) (lf 16712114419) (lf 16712114419)) (lf 1116982327450206224))) (node (node (node (lf 10000375941) (lf 1116992774085738550) (lf 10000375941) (lf 10000375941)) (node (lf 1974465) (lf 9150485880549023481910) (lf 1974465) (lf 1974465)) (node (lf 9076798002144061571222) (lf 1099008059235991647) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105595) (lf 8707664936990316838954) (lf 2105595) (lf 2105595))) (node (node (lf 10035389081661512712200) (lf 136354475565176) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 66524279136309) (lf 123159664312404) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990885) (lf 891789696731217932) (lf 1990885) (lf 1990885)) (node (lf 3162411) (lf 945859281344397372) (lf 3162411) (lf 3162411))) (node (node (lf 14698111123) (lf 1116978477548273692) (lf 14698111123) (lf 14698111123)) (node (lf 17248559293) (lf 1004421473555382284) (lf 17248559293) (lf 17248559293)) (node (lf 16175177957) (lf 81367618846740) (lf 16175177957) (lf 16175177957)) (lf 3260771)) (node (node (lf 1319057) (lf 1117002666804314156) (lf 1319057) (lf 1319057)) (node (lf 44535523139655) (lf 1098983323848310826) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880279) (lf 1062942977795899428) (lf 16577880279) (lf 16577880279)) (lf 963877533110681628))) (node (node (node (lf 10403029131) (lf 927847087293972544) (lf 10403029131) (lf 10403029131)) (node (lf 8929043885775664726162) (lf 1080966172667183162) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711950553) (lf 103358119837704) (lf 16711950553) (lf 16711950553)) (node (lf 8657969217) (lf 1098971775352045610) (lf 8657969217) (lf 8657969217))) (node (node (lf 12013756563) (lf 6715425569931664982032) (lf 12013756563) (lf 12013756563)) (node (lf 103916399583387) (lf 105012756471820) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315693605) (lf 7305676342096147333132) (lf 7315693605) (lf 7315693605)) (node (lf 3424567) (lf 8707809067571555745862) (lf 3424567) (lf 3424567))) (node (node (lf 103914386186381) (lf 7379562406379015110684) (lf 103914386186381) (lf 103914386186381)) (node (lf 127008023060679) (lf 891817739512496148) (lf 127008023060679) (lf 127008023060679)) (node (lf 1657395039200723052) (lf 8707628896098669903892) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3424633)) (node (node (lf 10773348927598900822020) (lf 7379562416274619760686) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 62127843434569) (lf 129757338239032) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712130805) (lf 120952453529636) (lf 16712130805) (lf 16712130805)) (lf 107215269134380))) (node (node (node (lf 86321394720907) (lf 123158725419080) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325524332597) (lf 1080969471202066496) (lf 64325524332597) (lf 64325524332597)) (node (lf 9224371956382669815962) (lf 134148203675656) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211529) (lf 9002920932959310135346) (lf 3211529) (lf 3211529))) (node (node (lf 12147925125) (lf 7600959357463881646096) (lf 12147925125) (lf 12147925125)) (node (lf 35738221977645) (lf 105015977410568) (lf 35738221977645) (lf 35738221977645)) (node (lf 16175128777) (lf 7453331359479384997900) (lf 16175128777) (lf 16175128777)) (node (lf 3473729) (lf 1098999263142838352) (lf 3473729) (lf 3473729))) (node (node (lf 8117414157133615890572) (lf 95663149137964) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5436416009) (lf 105015306240036) (lf 5436416009) (lf 5436416009)) (node (lf 16443662547) (lf 846758099175309332) (lf 16443662547) (lf 16443662547)) (lf 837759150552727568)) (node (node (lf 1053944579064422562) (lf 7379517383576880857140) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1089988771729391762) (lf 1099000917913403462) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846119099) (lf 129749620490276) (lf 16846119099) (lf 16846119099)) (lf 819750800632234030)))) (node (node (node (node (lf 1597579) (lf 981891933230809140) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594852366) (lf 1080987067951743028) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 103367511432038939215151174) (lf 1062964968028889170) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058959399813308) (lf 111056043720742) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 11745222795) (lf 136352529055828) (lf 11745222795) (lf 11745222795)) (node (lf 31339772796967) (lf 9150566955237920948296) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709890961569) (lf 666609714423037964) (lf 123709890961569) (lf 123709890961569)) (node (lf 3359007) (lf 134148203872312) (lf 3359007) (lf 3359007))) (node (node (lf 14496743572) (lf 9150666003643397701648) (lf 14496743572) (lf 14496743572)) (node (lf 516143) (lf 122604942032908) (lf 516143) (lf 516143)) (node (lf 15906726091) (lf 1098955282677628940) (lf 15906726091) (lf 15906726091)) (lf 3424599)) (node (node (lf 1564823) (lf 123157785034796) (lf 1564823) (lf 1564823)) (node (lf 893003) (lf 12818448422) (lf 893003) (lf 893003)) (node (lf 16712114357) (lf 9003001981259928535060) (lf 16712114357) (lf 16712114357)) (lf 783715955829489692))) (node (node (node (lf 4764803079) (lf 927843788759089210) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 1116992771199762486) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 846753699786227720) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056439) (lf 1062942977796014122) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 702640709660016656) (lf 1543675923) (lf 1543675923)) (node (lf 1405189058262908980) (lf 136354475212884) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1990887) (lf 1062926485121433612) (lf 1990887) (lf 1990887)) (node (lf 3457325) (lf 7969939299124273365052) (lf 3457325) (lf 3457325))) (node (node (lf 8043618171440365453450) (lf 6862999529118679597084) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 1062972117002059788) (lf 1728707) (lf 1728707)) (node (lf 7584210991) (lf 945837291111481364) (lf 7584210991) (lf 7584210991)) (lf 3408241)) (node (node (lf 15100813457) (lf 131948912214060) (lf 15100813457) (lf 15100813457)) (node (lf 131405532717255) (lf 1004406082942500914) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577650871) (lf 891810587452260388) (lf 16577650871) (lf 16577650871)) (lf 123158389817372))) (node (node (node (lf 13624270987) (lf 981891934036115520) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286643) (lf 1117015865373425722) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398278219) (lf 129749620129800) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105537) (lf 891810587452309554) (lf 2105537) (lf 2105537))) (node (node (lf 46731190509587) (lf 8855247882485865283600) (lf 46731190509587) (lf 46731190509587)) (node (lf 7010609527555859234970) (lf 105015306608690) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1941733) (lf 8707628891700623392780) (lf 1941733) (lf 1941733)) (node (lf 3277113) (lf 972888576092667978) (lf 3277113) (lf 3277113))) (node (node (lf 121506840682645) (lf 1008916278163341340) (lf 121506840682645) (lf 121506840682645)) (node (lf 127007486173319) (lf 81370236452884) (lf 127007486173319) (lf 127007486173319)) (node (lf 1657395039200706640) (lf 801722102901522452) (lf 1657395039200706640) (lf 1657395039200706640)) (lf 3187075)) (node (node (lf 10846928735012479320070) (lf 8855337970971087274030) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436416017) (lf 105015977574460) (lf 5436416017) (lf 5436416017)) (node (lf 17249018073) (lf 972880879511109668) (lf 17249018073) (lf 17249018073)) (lf 113262784528428))) (node (node (node (lf 79174300680324) (lf 1117002666804314147) (lf 79174300680324) (lf 79174300680324)) (node (lf 33538661720085) (lf 1008926176184057920) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241869853) (lf 1062952873400696840) (lf 6241869853) (lf 6241869853)) (node (lf 3375377) (lf 8707836078174203740210) (lf 3375377) (lf 3375377))) (node (node (lf 5838659603) (lf 1008916277358034960) (lf 5838659603) (lf 5838659603)) (node (lf 11658630518499585720364) (lf 122608834625544) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1892553) (lf 8117414146134136815628) (lf 1892553) (lf 1892553)) (node (lf 3195205) (lf 9002984000946279481426) (lf 3195205) (lf 3195205))) (node (node (lf 778273) (lf 864790088797028396) (lf 778273) (lf 778273)) (node (lf 14497161414) (lf 105015977410596) (lf 14497161414) (lf 14497161414)) (node (lf 16846315731) (lf 891794095449096212) (lf 16846315731) (lf 16846315731)) (lf 900827137522073616)) (node (node (lf 33538124898341) (lf 837768492375031860) (lf 33538124898341) (lf 33538124898341)) (node (lf 6241820755) (lf 1004423676739420234) (lf 6241820755) (lf 6241820755)) (node (lf 16846266589) (lf 1062964968028782628) (lf 16846266589) (lf 16846266589)) (lf 900827139535339566))))))
set_option maxRecDepth 524288 in
private def p25618 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1da431a47358ece18d2352c76b0c6912c639b84b08d471cd4258418b8d4a062a350c6a303151a7e350818a8cdb1a7c0c540098cda0022335c66b00110b2e18d82ca859b0c6c16642cf86360b3a230c48f08c1107e248841e8843124421044238922108a1dec49307793c2e2088f0a9fd307347f44f7986463de279dc4971e75129e24a84a69f7b0c847de4fab89323eaa7e9c1cd1fa537f61918dfc9f8b0cfc7e24f89867a3e227c5c33d1f153dce19e8f729e8b073c7a24f6586363d927bfc33d1efd3c8e2438f2284570c9c11543cf89360f3a0fac1cd03e907e60e681f883ef07340fb446f892e11ba1c9c33d07250e3619e838c87170cf41c543c989360f221e3c49b078d0f3624d83cc855f0c9415742b3864a0aca1f9c33f07e50b9e19182e685c30c8c17042df86460b7a0fdc1cd03f5094e0e7825284af073c12b43fb867e0fea1fac33f07e90d9e19d83668877126421d4439893210e221bc499086d0ab619282ac85630c94158425b839e096a12ac1cf04a909660e7825883fb07340fe436986760da21b2c33b06c90d8619d836086c70cec1b1438f867a0e3a1c8c33d07210fe619f83f8886712642194435893210d219cc3210671128e24a84a288ef125c23b4473892e11ca238c49708e111d624b84748943125425044a5892a12927e1c33f1f853ece0e68fb29ebb073c7ae4f47864a3d1a7f7c18302893fb601983468e431ccc39046d78eb21b5a7f5c3471a9b1c0c3a74d4b9a9635327f4c22300ba07e27f3c68f0e9d3f96051809f00493f8e19285b5020e0ac27f0c40f080a106c6c943f7867e0fda6a5c4050836352a0a4c1ab05de04a40a4469d8dfa1a727efc12d0bca0f9c2304fdd836e04627bcc5ed05c1051e0368f79028d15162208a7a8a8715142a184ce9fb70c9408382ac8eaf1d643ab4fd9873e0ecc68a4fd79b3e101c7814e2b8c7218fc30c46918066039c348834687ef160c1fb4d4d9a9a101c7154fd59afa101c76043f781b60fda7e9c33d0a56133a7e8c0371e713f3e24a84550376197425142e386460b8a7e6c18d032e04627e5c195034204627e4cfc11f8f06bc0cb81709f8b03441fc4fc3892e12641f942478396091a7e0c1af02313efe19f80d107ed37f62f682e29a8737f469f83ff1a8537f620b84071bf93d8632d8f609f7b197c19c4731867e0fda33dc7310cf53eee0db81209a130cec1be84ef06c90ede6848d15076e347a797c32103720c3c19c46c19e5e1b027dcc08d04410b9619182e49f6f0c8c2f682e49f6b04cc0b94fb38a5601940fd4fb18a9e152c26744a78cce129a7d7c91d00da25ca7d6cfad1f5e0e7c6974faf873a3eb668983af1a213eae08484369f530c8c2ba857905cd3e9e0c6819702351c0e39887029f4b06340cb81209f473cfc073468f8e621a3a7d0c5690ac61942348c7050dde1a427cfc0e302910f2e24a809d07953e76190866903820ce27cdc66909491ade32f861e83d71d143a1855c80a314fc18f808d043d00b626b85170392014401681eb0d6e1a9a7ccc0850cb219427cbc33b093612641b44f958cd23e52364c75f0d913e5624a81c1094d3e4e0db8f91813a02ea091c4d509b23be208fc11f031e048a153c31d054d012e0258f8f8cee1bfa7c6c3b31a313e2e02d838c9f1304d4098838c9f0f1d943604f858326068c05d46958ec61a527c1c1b91f03042409040858bd2179c2674081810200340424f7f80b60e3a7becf7d07420e7c68e4f7d9dc60ecc6854f7b8a4e0e3c1c5801d0bde133a643cc8f073e321a7bcc18301693dde2f584870c3d3dd609584628c47126c05386229ee7016c1c84f71991e0ecc6204f6f875e0ec468e4f6d9a360ecc77a4f6b89be147c29c4f69806e032c0124f67820e06e40904f658bca04b41664f63864617d47b0c5430ca13d7e24b83230bee19427aec58301b6095a0bbc573099e16c42d2417582ea06340bb4f5b84e2106c06180e89eb307547abc04d1eab1aa433bc7610ced3d4e01b816501f53d4601f804e9e9f196c30c4f4d872a3a62016c1c5005a083c0ec4f4b835e04723a9c07b02a205740d247398ea61ce27a4c2810b2519c638186710d5e07527a3c5bf02260ac22b2c5650ac219427a2c5810bee09627a1c409018a03a27a0c4db050a076279fc6ad0d1b1cec3464f3d8bae176c3284f3b8bd611ca79cc05900f53cde24a84a69e6b17642ef8650819b0cf42958065071d032e06680cb0349188e2a883ca8c43188431b86229e3f073c1468f1e9e67041c08c4f3189360f2a797c7650e791c2e3af870a8d6f1d7c35b4717803603ea370c109034919ce33986e08cdf19bc38b46cd8cde1b32796c0cf01f51b6e32985ce8d671d7c35946cb8d661d7c36d46b98d961d4c35c4f2b81a203ea341c7450d053ca6086811100493c9e087810b00493c96082810300493c8e2f5813508e50cc618c83309e43102c1ff8ea09e3f033c2bc82569e3b063c0cb81729e3706bc78cc10702413c5e0c8819902e507560e281d49e2b3c5c78c8f149e1f3c3c78d825f04e6370a78dce6904c2377278ccf191bc609847354f179e2e09dc12f82731b953c66132827b1b793c5678a8f179e2e09ac1408dba9e2f376c1338e669e2b373472e826f1d113c4e1ef83d1120d3c461ee83d3150d3c3e7308dd304ce3a0a786c03701f53c2e1fe840b1b29) (q (ReplayFast.packedGroup 6 0x43c48928377225730142028c12a2530c9478f90f116420d1c8929127807a013a892cb0b080a2c52891c0c501cd448619183270a4243f288fc37106ee2fb288ec03500562bc288dc5dd0a2544660628323064a43c412d85791841445e13d81d6809700ac0258346a22b19ec7a851138536443c1495111896612f429c510f86460c94886c0cf04b5442e0158f50a213106c20b8b95220f18445c7510588ca0fca881c03121793d567aa8346a203406c0eb50ff8e060d1a87ec05903f943ee5d181d4a1f30c8c19390f38a5601940fe4f558e0a19f40274f138cd61a9c0eb4ba39eaa013a5cfcf5503a92e767898a8707aa23fa5a3c51f1ee52c865908ba3074a2e7a358c6b103ad2c865cf90f3168e0ea41ca8b21173a43de01b81671edd43d62328f72a1e7037487750f186460c9435cc0db0b06096a0e4c7390a65000e001800503921ae40e550ef833e064c08c50ed86460c9c87050eb81ce3f9c2c850e982ca0c52873c57904a943962bb9056a1c7059c78650e180b207d286fc03121a9437619383210479436e2128fbea1b313bc1b350d7833e064c09050d59f46075a869c5771f89434629f855aa19f195c803c1ad200d43365508a8707b623fa865c3e7070611ec773503b8b0240ea864cd6b1d3e0a146e950c78cce3f7a862c5a90886172a861c19708ed40fe04a903ea183042408d50bf8052136c13d90bd809e42ee7aa81d6a17304f42fb8472a16f025c04c80249ef73dec10f472d83821cb285ac1b5094542ce0df8f36a1631b9439a50af89ba0d1a7b4c059039a3da2856c113087542ae2d485ce81b33eb41d083b31dd5035606c80d5034942a6191813303494176052854720b9429e09982e4a14b138426750a383f608aa834c1f90a9241a2850cad3123a0f6c5594d4d8aa2029c1e6458d9a9a1632813c101204d427e1768fff83ce3ffa84ec623014e15447d9822aa137097483f8f14a1330b3c19890978dca1bca84ac0590d7d424e11e909183660c447de46bf8a4207e235dc53f05da079c10a86bb0d7e3e1c37b81ed02fa3e6a823c30b208d423e1378e40a11b079c17682150d761afc7c386f703da18a4198508b826637f2474c2b511d142262bc85a4a10f06b402886571f0e1bc410f5085825611f47cf50778bca41da350c6a10169420e29481fa9e8b09647a2858308e542061208f64a0ff033c129507d822610e283dc109087141e619f833d08e141de0f3805120de0b3a83ac1e700a1409e2d682a68e23409c38850738c6e18ec23a907183323cc2837c6e50d8541b60958460a05b06d4816503d864640f2835c1bf204141a62958f30a0cf13cc1b350658cce407a831c6671eb5288622a8f94943308bc0fc4a0f9442197450c8f5b0682283a830c65d1eb5417e25a84c50b4941761aa83cca0b7080c721505983ca0b9282bc4e10b49415632e901ea0a70cc40a590518d361be280dd01b068d413e084843aa09b04bc0988024a0970bb481550498aee3efa350c6830d411c3e395870ea08f04cc7db50458c7218fc30f470d8cba17b430f43bb8e1a0eea821c5b70ca141061c1903f8a820eea81ec5f105c640ee2be8650a07315040f64fb583663ed281bc5f505c940d62f584830c3d40ce09482ef029540c604680b4a05f1914115502d8cce1292370c4990dc140ae0d68071200d3ff60798ffca053079c16750278e3e108a812c44d1f01408e39d8558a04319742524ff78cba3fda7a4c6f70e763d2280fc1bb094940760369018a0371ac43825019811a079c05a8051202f3e1c33f5015833a0462809c5e50706118a808c5f708ed403e1a5900d8b5a0404211500b811a401a804c03700f9401e1988f7b0169401629f8fb920071d242ad5001841e336a7ffc12d0bca0b3a66eccdd041e39627fec0ed00493fee08382b29ff33dec1984ff7836a12242524ff5826a11d27f9c53d07753fc60cc80ba9fbf06fc252455f86a20f3432284388ab3157c31485589f7306ac7cdc65706613dee34286f89eeb00540fd4f6f80b6020a7b6c53d06960ef27b0c62506611d2637d87489eb706ec22a8f36842f01d429882169eb305ac2524f498a7a15727a0c66f0e011dae0ce81208d0f02d42ad86870e911da62a383cc8ecf0d4421c47658dc60b323b1c0db0b060962109c6bd04251d86005801701f5051e0d481468ea700dc3a9475f80523d623acc4db1e911d367b78f6c8e8b123c7ef47438bd23d82399c31f1f711cb624a8f9a805b083c01646fd891e3dd2199c0311e810c6619e8f7a855300cc7ad41d1838a074210fc319066507b618f821e839307240f64249863a0aa20f1c1c703c507860e381e083bf071c0ef4221863e088210ec31f0439075e0e281d683a707140e941d9838a07620e5c1cb049109160e58244865f0c64197432d86320cb2195c3190655118e24784628777124c1dd46fb8dfa1bea375c6fd0dd51a1e37e868683171ccc0c5469b8e661a6a389c7330e251bbe399872c8d0b1ccc34246b18dde1ac233ec6ef0cf91cee3a287428d7f1d1435f46d18eb21b4238fc7590e3d1cae3b1872a8dcb1d8c37246bd8ec61af2336c7650cd91ca63b287288e1b1d9438646e38eca1b8a369c7650da51cde39d874c8e4f1cec39346ed8e761bb236fc73b0dbd1c963b087248dbb1d8436e46a38ebe1a8a335c75f0cd51c563af87148c6b) (ReplayFast.packedGroup 6 0x3daa0edc4e716420c8c193899d12ee090c0f481da8b1f0e7c1ce8b6b0c2e2d9a28bc26f04da2dba0edc4dd006a071c0ed8f1289cf0c8c1928327144a273c0f3899285930b243098b6b178e12c626e803504da0c5e0eb80c31f450b2610183af0c2a2c841928bc517a60a7c4c941dd8006039c0ee8b2b05922f9c1d38bde85932d4401a84dd1776030c13681d70d4e1abc3818af722422ec459081c7007a19ac0298bdd0a3e0b241a3837717bd0b26203841717c243d45f141dd8006039c0c9819b03ba2c940b6826705222c84347829f164d091606180e483bb000c07381dc84370a7c15f41dd85220c8c0ee821b1696099c4ff82c50489086e191832104fe27fc50282ed130507760ee8b4b08362f2420b8bc50c222f1c1d38bc083bb2c8419183250642099c10d82450836105c164829f03b90b2618b82c9073e2f5218bd121176e18445da42c9975a43e45e64245a1da2d2210dc267064607fc162897c81d71bec3ae400381ce000c5bd40e98caa087a002c46516160fe2001cb1d000a000c5bb8b21053e0c8c192832101d22dfc10d8291052603ac2cf8b8b144e28bc1ff82ef171e059c4a7421b84be2c8414f8323064a0c840eec9f313ea0bb44bd40eb96fe2ddc191832505220a4c2cf8a270c9e0b148908b7481d303a412e81dd051e167c07541dd84ba000c5bb8b21053e2e5426c856f0b1e1d4433982be81d303a45c58323064207745c7816b0629077620b8b43006e1a22074c40507fe2e5430a8b8e80072ddc074800304be09941318b7f172a2d0c327861517160ffc5c740038b8603ac0748b9109aa2ddc590829f15b6000c5ca856f082a171c2e28b8f02ce2bc488e803d21da2dd428b81dd009e0ddc5c241dd96420a7c0e386750cf21acc36486a30dbe077c12384e7057a031c1228b2104360c5c19282c70592079c35289230356062a001cb910c9e2e2c2b880c907fe091c5c786cf0d9a19ec26a8b21038e0c8c19283270c2a2dfc8768b750a2e0b1410384b1139a000c0ee8341009e2bc2347c323064a0c844f989f505de24f2327c0370c8618f4327861f051e1a260b28f2a8c9f15dc06883f9172211941cf8b8281d72ddc590829f06460c945a184070836105c5c58b95171e15dc30a8b7f052227cc2d282c5096a43f45ba40e981d244245a140e996ee00dc0748b95080a10545c58b8f02ce3cac30b829281d32c8414f80e917160ffc88340e9806e44845ba819f0c860c8c0d1819b064a0cfc068857707f218443098b8f08ea2dfc205805b058a2e3441390db008e0092002cb7716420a7c58e800509aa13645c88b9522422dd407482c50c262dfa074c323064a2892002cb77163a03a45a1800506460c8412e825f21d22dfa002c0eb000a001c5c28af106ee3d52075cb4316420a7c0758b21053e15bc12386c903fb1d2c2c940eb972a0c8c192832113f228ac512828f01ea2dfc177894c81d32ddc590829f0186098c0748691170a0c941ef88e481d31a245c240e786460c9487880eb01ce2c745c581fd01d22e54146857905162d0c12d8407001e006c3278b8500f61a2659080ab22662bc2327c64f0326066c30881708c9f1a245c840e981d643c45c5856d01ce2c740fe825d080a193c8878b4306460c9412d800f017a006c2c98033080a1d3c34780e90282020a327c6891722131425b856b8ace14e20fed0f106460c94193825320fe0954007801b098a15e40fe8b750ad62e2c5a184070c860c8c327863d064e0c8418a816b1e462e3c30c8b471706117c52989e703ce26ea344c3a7170915ae5ca8b8b1686101c019856b16fe0a0c2c9874f01061a3c0a08f4281cf136407590f106460c945ca857904b6095414680bd17162d0c203803309aa12ac59081c706460c942bc825504ba2c745c8912116ea039c344871507de11745a38b8300a619ac01e8af081d713748788c13006a1d7c0758b33163603142038aef18261d7c0758b1b21e22c5459940eb81d61d6258ac03522612bbe57790d481d743c40758407082e106c6108c190c2230741d38c0481d700d458a828503ae1abc3478081028203aa5a6c01500fd2c5601a911915de075c357868f01d205040404b0b801e006c03e4aef86460c9412e827904aa15e45ec4759969a43c45b0803515de2d4413981d70d5a1cdc5858b6f080a15b43ac4b0b86460c942bc825b15eb006c007807e95df44b45b58081075e05ac5b3475f982643c457a8b61226e43c45b08323064a15e412a828b16a244d40558b2107fe2d9c3088b6b041a2bbc01e875f06ee2d7257acb2115ea02ac01a90f104f2075c357868f0cf644bc5e89123162a101c5854b15964200d4055827903ae1abc33d912f0d1e2c5288cc0bd22312c5613c803521e20c8c1928b0b162a03142bc80e904b6050489dc00f2273006c0415123a1e2106c8918b0a97a32c8401a80ab04f2075c357867b225e2baa57acc13015643c45a68b2117a22bd4203803d00960ddc5e75131850a44c289bcb6f080a44d60558b2115de2d74899c03d06ee012a898c1d7081203147d1512f807a0122896c327064244a62b3823ca24b15b42c94c13864a0c8c83f825d006a304c358c6b10ea143f6191832721f9304e192832320fe097401a81d70d5e1c0c33d8289221e15ac78f9129224a304c58a875915ed304e1bb8c130eb22f7a892c3251e3e))) (q (q (ReplayFast.packedGroup 6 0xc1c85390f902d93e7e09482f31f3d43f60cb82e6a1f3149457950f18c8218ec189861a8e6b1cac39a50e989d6144a86ac51b0a712f6604a8bd896cf15345b350cd8026007c04150bd8b16038c0378caaa17704242298fbaa16b10dc219811106c942b619f833b086530ce0e7833f0b06133a3f9c7f10fe6133a3f6c7eb0fda133a313c2b9186516162d681010c82191438f86d70b0911862f2812d08c117564e3844313850ef61ec808f07791616210902707ca08fc2c245d18baa189c2e8507d80ea2d2283dc13502dd414e185861aa08301740fc50398e6211da5f3cbe30e1e2f9a819c477032e10ea1dec101069616b41de5025890e3fd2388c48f0e21404e0378928a017006c00b80a893ff05a425749bb82021082388c31d137512be2578df91a7a09c46e146918d2227fa1dec71107791c2e125870a809b0134004c677001136fe23a846f026e1cc25bfcb7f1b7d4016241847484931b5c1244ff1830a0ef2024d0bb00913f9e7ac8c8e9f8728d453582b915493e8e06b81a49f2f1acc0f0411382260aca7b6c05918cd39462028e50839307243554f5986e23b4a0f0c4e903c123361f183d711993d5663883711d153936726837118cd3d2606a83f89e870dc470e46918d22313c1368c6e829f0b4414b414d829a05e40a741d98c8218ec0ec48e18dae2eda46cc8e1056e236251ecac114ee0ae451e4de998aa0ddc6e94dbf9bd234ec1388dbe9e5f0e9c1d48cbe9e573cac1ba837918b53cae62e83771be53c8e09e82e693ff1a44630432f93fe0cba6e7cdcf18b527fe07585d28857011421583668da31b4434b49ab801627fa4cbcdf904ca370a4c7c98f132e0ad44d54d819b023152789c44d20f539be63083711bd1373e1b88de4809700fc0254d8186e2373a6aec2d703f5263e15b82bb131d320e0678256989305ac0404c338b56174a618c7570e8130b602c807e984b059c1634c219dda0e846984c1d85ca429c09c808296f700a45bd493d87c63d220e3c571038d1b3e49e86ce983309e48814c138cae40120dac1b51eb130160d6900a9793103c5e44b9189d62e425f3c09520812f8e096901297c306b48184bd987ae3db25eac2fb1f710cce0dd9024838b07141994769813a1da25e9c65f1e5d2f4624b8f22979b04cc1734bc989b20de41a34bc788ca0e425e2c0cb01f52efe2df907c977713ac27686508437098410d4bb78b560a9a5cacb9521992ed609a8472976309e413e8c60975b01141b14ba986ee0db46414b9f832e063c0b74b95972a0f641f18ab0972b241c1eb891a9723146c26f84ce971f13c41b24b8d808606925c5c3df07ba246a5c1cb831ac2099c6a04b8384fe09a46e2402d98ce3104647802d18b512be257826d050a39f2257c4af1b212dfe5bf826f04da36025bfcd5d050a39ba5bdcb9f00912dde81d825896eb12445654b6f93e2023448e428784820a1a5b5c52b00ca121c1c84b678a92133a5b2c4a5031a064423a8b618c823cc25aec08f07b614f41de4b5b838219a42514b5780c611a41c84b5180b207ea5a5c63b0c8218620d9c1b306712d260d59032875b1d6461883ad18192d0e0b28fd0966711642d24b2b82ca4022345c6770d152c9e01880c521a92c960b3848a963b10145f84b1b81ba3f2a58ac6b30ce92bde01a910095e701640fc4af195e209841398bbe95e32f2c1338bb895df00a401e90bc95d715b42c84adb8a4207ea529c0cf04b128be2bc80cf051a0962513c4dd03a5289624c849707ea3f0c00b84bf1f2d0fee24c849709360e341c5801b098a0fea4ffc01500f527d6168831493e73f9c2c94725812a40e237fc4470e4a1bfa4f3c6570a7a06b41ed89cd83d6087a4ddc5e5216242024cec657065907ae0f586f6931b126424b875e927b15dc7e1475f81a20fd23acc4970936147c1c547518cba1d3e24490b48e9717dc09e82e48e170c246fe46cf81aa1cc2366c18d1fe1078602081e08d47080463446918d2209bc1388c468d2331241428c528d1f13bc1b24689898a07ea339c2d11f65193e16881fa8b8b17ac237458f8a4214e228cc5bb099d145e28f838e89cf14ac1c844e58bd61942258c6610ca112be1378d5e895b17b430d43b5821210d21c2c63f0c7207662d1861a839716fc85641c78192099c0e581c703b10c5e1469088858f00dc89c80fa848711947e241dd89ba00d40eb41db8caa0cbc07585ce838f1b24353405383ba000c0738b21006a13740298b25163609b40618b27053e075c35386b30d92091c25781e3007a2baa029c1db00a62d2c20b841b178a18545e4405383b6014c20b841516de184c1d78b6a80a7076c12182e916420c8c192832100a6101c208841b038e30cc60c8c2509c215dc2ee85a50626184c5e98c2d053e080c4c6898f1246265c16381ab0caa414a0e3c16b0c2a0c8c19082970629014e5b386150a2e2dbc2078b65080a2d8426e80351642075c0e386a7095a1394274870b16ae0df4212836106ce0ed400b83f508ba11945ad80530709071e26e80351642071c2b7826f080a075c5b086a70d46145428c90f516b50b260d59052848743b45a4841708362ed430a8bb683b743b40ed8b4921da12c45d441db89ba00d416481db16962f2414281d70d5e43fc57983771781076e16481db0a2e137401a831683b7145c2c78b5b03b6080c5b581e98ace) (ReplayFast.packedGroup 6 0x3812379d1810de53d5e3a49188837b06f41878fbc9c033c947ee4a27944e137401a901a9adb0ff47004c8b9ae610146b64c87990e0e541d38c8a9c430e547104c939bee0e7c6f54c4f8836101c7524c4d992631342028c4e9927106c2038c929e0b101c7004efd88822a5a5bdc03d16f5394e827845a8aaf0bbc2ab4e4d87ba22ca70ec5491ee6454261dcc3b040630e2351cc450d46317a70dc03d199133761018cdc999300a47ab81d698c73c940904b4983fe3b0a52dca5b07fa103c7824a5b9e12101477e4a4986ce01140904a35807e00f466449ef807e00f470e40db8b06036a4d1c4d703ad254e1488615052d1bce379895a8ecb318c1018c548c9700fc01e8e1a8a8b15144ab89a105ea2922257c6410c76186c0ec859b16cd085610a822f062645d487881b121fa03d48b2819d020e192a10ac239045e08d48ba86410c76191410a859f0bc2186c30c84eb0a220ba41848479036e115c85d87651f2244048ab84ae8ecb06dc887911d22f20d9c08a8297047e1d944a9899b95020f74534495393520874534476580d214ec3b241eb8cae07ac7dc421d9c9a3f9c1018dce842b08e411782152202455c10e84ae8de7292c17a89a88d7711447c0421d8de608bc11c8215036e269c11a91750c8218ec03490f9043a45e40cb81030212254c30f82e90e6211cc7c586bb2282266c8a4895a93373b846fa8e531dea080c4d146bb93361aec4f78b49212e3ee24cdc9ef0d7606ac7dc905114b5254e8bc81090206065c4d386410e62122c23b85231efd1bce1178239042a18ec7ad913c895f06dc05d917b095d161655282b9146915162a282fb05de266a2a2c92905da254a10ec3090c8243e460e906f01ee3f3210ac239045e45d4320863b042a18642d1859b1f26454c8c78b66842b08bc8ba917f0b0a06dc04e8239046a190431d847922b23e4c8a98069231e122c10e8083003644d402b805b0212041c1e4847706920f94398859b0c360ba437982151506151453a421593522a0429882148de745dc21e811f01ba1aec0a686950de63ee48c651778d76463432b8fb905921bd4094871f14b245dc52f518d95a6297432a855782520b2210ec4790b0a14ec07b8119023e0424083843d0c960ba430a850b052e2d9c11f876512b614ec5258a8313b626a45408a2d14f604a4329853103ce08742ab517d8356458a3b2c6bb03561d940948a5d22fa267a35dc93b12e2255435d8932a2b345fc0db809d1f2644748ac808301ee46128acc54d226a016c0849158a30b046408f810908b516162a48309230a0764898801f0b094616320863b06121d2c245861ea2ff15342a4809d0c7606fc25284831f260ccc7ad8f73223a45623b2c2c90296189432b86930eca29728bec531230941be18482e48c97190431d861b0522166c3254b49a2fa12048bf4a5b9692052c0958a5a93df2b3c52e89c513de4634837909ea1fb43f4146908a9bc3340472582011bc1464e68e8ebb040a39522e8c6550ba2087a8c8c0d507e91aee29886baa31f004400e8082a31b27bc52e8ab1138a079c3924f119e222a826cac4051b29462e32b821ea313195c2ad42159352276c5168a4b14f6079c08085ad0429161618488e12312073c5b3421d8a761d0439e85851f0e1b8c10e829f05954626184824f11c10856211871d0d7a08528c0d18112aa0bb449951878cae155a8c2c6570aae460e3a48f9aa3030bec177899ea2ff26f452a8ab9213e27a28bec95512de24cc84f893a91c33de44708dfca2f7063c0ce80baa2f3046489a80f7010545de2d4841ea2eb08e48b9c51b22e3137c29c4eb5874a0e5475a516f86760dfa325c64b04b545b60dd863b1f5b113479b4067832e06740338f2481b33eb41d880d88ba303ac2e841e38706342a020c04103c53fd62428ff4a2d711ec39a516987aa2ac2855c0eb2155459e226811c9923359c72e826d1b99036e06d83f891eb0dc463b48e99b9e09ec46cced506e2324246bc8d711b223d246bc8e905760ae446b48e991d2283a8b2c0f51f81458e2d582b9065d45860c684a4a2bf06ac17c832ea2bb063c15950338c8219148194fa39d3e35ac1418e828c97193432580d31f45456e1208e66a2b30d9c1e45157898613242a951538676454a8aac57904ad454e19e910122a302741e4514f8caa2a02197c655065d453604c8046a29700a47ab81d097532ea464683711da1452653a847d14fd451e27883609e4f006400a800b1e4e011a8a2cd83073e363a8a1d0270482292a51bc2bb146d44b632a8657154929f653e912d08861104531514195020f4c538513f89be43a289ec64d0c82192c31d8bbb21d212d42a95139911a0f4443c51018982440289bc523071d44d6326864b2267015c02a81a49fe3035c1698252869716a41a58ff1084544c629281f8a25f01840d2512d94da10fc53c4a7d94fa29942228a72a2073c9488180249f9303d47e4512382a2020a88ec00b002a020a88cc01506c9443e29281f68da30f4c1c18ee2850f04a42c580e3050e1b440a2510985f24212883c1071f7512be08c80ef01ee42da1b9c4af0d220dcc5bf510381de04624d3c4bf098a154a39ac49317c6179439a49a393460e0c4d350ffa1fe2484177897ca1ff0be41758924a1fb04cc87f48e1827207e234fc8e10d3d0ac687e82b0a203131c2a950ff8c82)) (q (ReplayFast.packedGroup 6 0x1244247849315520f741ef8ac50796244a542c44d091e12445428a9507ba0f7c56290c712252a160008a8520e62d92542c44d0963124c24884b115092416241916120091da61e38f31084a0d6c0cc85ef08ed19be81983c68bdf17bc2f984ce800319bc22683a5000219bc19e84d107da0e9c1d48c2f1672147c5a38f7f120a000433784d10ed2306a482cae7091a101444c8ba48ed3147c5a38ae7091a109c23585650a7119be000833d09a20fb424784910cde1da456188a1070e0e2455b890508360e942028b6918360e9c1d480d1185e2ce401b802520ba14e2482c76909222adc1a08a968ed3000482a4707837646042528a990cce0f74566466f8002124c2488aab0962115454244b18922124c55583dd07be2ab486389048953196c328434d813a0f32162d181158d0006258850f058a119400083a71ed6307a000c3ed09620df41b5834d00021c1c337840516810d363b48afc8003124c248834d069e12a40008b968ed300ac26c8b96858b12c4162848f0922115456144b1858a124c2478491096229542418aa9152a0f741ef8ac50ed2244a52ac49309222aac54b83dd07be2b243b4891489630b1419e849309222c34232846716262b545558a97077e29542588c3787ba2b22258c49111421344246845b0b6212c252aca5507d92b562348465058a0fb4246849f166a0f04277842b034a295652a802b15a92cd62778360962712f41c38360961b0b14247849115cb2a541ee83df158a08e448942c5889a0b141f6848f08a22a6c55c8377080a2c342478a9b06ee123c54d836d15f92b7632283bf08752b5e2288a9a858b11341624a5589b22b9456a8377172d0b161f68465058a106c2028b6321ee0ea459a42c5874e0ea4589832315ae2ba489080e715ba2b7c52a8617058a2b8a589c33d162639347a083a7186e11445474f4189a222642468ba49c9b0fb4589846509263dfc1d48b35080a120c5534bf59c9a21da589c51f17ea11941d383ed183e136461b8b9700562c4a61bc37716252fd6291851f0a4e0e9c57483ed091e123461b8449093a19442138429183e2fd4589840506e22a3261bc48f1572122c1d4841b167a059c5b64bc7884a11945e384c507e530d628f84ce9847124c247849115860d445574c038cba42ca1e5c54707952e9629c85470cb617ac32885198b6e14625b8c36116222c362128b0c8d3f016c03f44d187da1a7c26f84d08adf059c80444d18ade0e9c268802b172e0e945b84b97880a2e5a5b8c3a9072a2dc25cbc3471e822d025b8c4b509be30bc59e8c0121ea307a5a0c48f092215b41f5469f89be0ddc2b7c3a716250fb634f856f16e2123c248803307520e941d38395168230d461b8c030a3e43d461180c5080e0fb43378701068e13745cb4b1780aa016c798469f86ee2c5a2b8c44d155115be5cb8b17174a15bc05580af16820e940408167186915be26e83771c3609741d483a51682309461a42478ae2091a060c4530add02fe06080bf01861a7a879d10f21e63cc28e4c5970b3a2d9a273c06509cd1406189862089eb140427a84cea38f004400e807ea02701c480951c58b7610e2841c2d9210515fe2bf857b0ca1470e2ba85730ca142ae0d686552156087a8e0c5ed05cd46fe0d682ed0661104e26f8512881b1034209814c8b6316c42d784cea37b0d246a651bb8a422d42186c665061930c661891a0a3733a842028eaaa36f16d47fd4507a13a08f227dc4fb0a0e02128dac3511a9918be317855ca36700741c849f380d2190c029816702ca187a2b7c5b308710aa626c82a90ade27ca8d8c307214d46be1b09147235b13cc32851ab9776144a746cfa702dd23d647a8e8c8697110c1a551a981e603b41938fe5034a04c47fe51a780860d8a8d2c53f2341468e0d68330a343194c2ae434b8a7a194c2ae87410e8e1c7c1a54f7b9ef602d279fc03103ae3cfc072519f898612ec289434b8e260d2a7fcc1ad1ff202c28cad195078d467625f8512a3373fe405b519987b6433a8cbc361232b0d9c0218f30a133149c1c5430d861a06ca281c4f70a0602120bcc2ed03ce195c29f817903da05f40c1909882f31b0c7c386e50de20b3c0bc8f9aa07f1c9481f87130d8d463627c8505010946060dd84572007198c79b432d8cae400c1964b2789ba101c593517f89d6446a8bbc33b22ed41be2f6906ea29f194c8a750058bd6401289fc561227d2f260158bc8a04b17ac81241138b7e044a845c30b21153bf677e8aa2a2f30a443098296a2ef13c426751759efa344e1d38d12a2b345641d383b319dd456674e83a919e53ba61078daa9a5334a41d08ee8a2a70ec41d28cee9bc332d46f04095812a01d48464efd9dfa2a3a85dd001217634741008df69b5b229445683e7113932d66d68cb4a293148c1c54d1387520e546894dad8422081c1068cae996b36b465a820319a936b61078daca27b018416d80d7027d44067f0841107fa365a87ec3dd157943e61ee83d1156143c61ce8d0aa03711fc55c4f058402390a69fcd3f1e0a351a69fc405083634fa2cac4d90066106c7f5859499bb337480d50bba002395284bc1bf1f2129464b282ef14a13d5e7ab918aa003425c1019000a12f32e41048db0a0a3376467982011c7d36b610482111b5930ee8288c3a99bb33746da820919794146104820f18a1406e72c8d2b0402) (ReplayFast.packedGroup 6 0xefe3228353033a0f1421d80010aee0cfc21c83c3013a11342a383f116250d4e25489b106a600042288109152e0efc1e483cd15ba15dc2328aca877f2a5c00084a90bd60d4c19d842508520d7455b83bf074e11dc238813b026e18442e88024956f17ac000848d1e622adc3288611033611ca54bca97068221da565c57b15530e945544ab7891a0e943a7865108ce2aa61d38c2e952f11341a9474f874e2ba22e8cc1f080e0ea45b68037167912a61a984a90ba23cc41e4844d0a92000424788a909c245da2e8c33d09520d4c00085d107f21094010874f079917461a9844d0ba126c62a6835b079917461a98453087a00042c3848f02fe2b444d88321064a29fc52182b90ba126c600084a9091e22a40848add079a0d6c1a98429067a12343288527214912a61a984a9000215dc2bc848f091a11340848add23860c945908adf1486134614f8ae089530d4c79883c90a8e0d4400084b722fd0d4e000835309a2191425485771f5512a632290ad000212a43a7c4e116cd13461a98001091a3cc41e684d106a20d6c2708001152e123c7e98aa9094242cc3a78615162226c40408cb49553123c5888a9a8953123c25488a8952f0cf40008a9709c6147c5a04a97985210441fe8b6d1f8a307a2bdc33d09c630d21a9c001091a0d4c79883cd067a0e1c1a8835b085e0e9c1f684d1099e15ec2b38bf48af7184425044d1a38615dc2b9819f086d10be270800087db30a41fe840b183e119461743538002138400083ed0aee191485685490a9a0d4c26743f18002138c1d3839518010fb63228ba516c90d4e1a9854717ea0d441bf43cb8f0a1e0c1aa83cb0c8a2d9c1f88436879717bc3288f310b6e0e1c2674355897e130c1ad8c1a80032b5c000435389061282000c3cb000213441f68491152e10bc55b8b7115520cfc573835106a63cc42a38ac90a222b2c2c58a1b042a0f8460b4353892210bc54b8ae706a222841a98aa9067e2adc26883ed091a068c1e28b391f7e15ec1aa8a1b0b163e645ba4355967210bc0508491152e2b9c1a888a115520cfc1aa80d101ee009259cca97085e2aa455b8ae706a20fdc1f684910a222b2c14b858b14352b9e000837f152d2aa61f6800107962adc5b8842f16720fb400083cb156e2dc42178ae7152e1344248833b06a20d541a988a10bde2da423b8f31027604dc2a38025159200dc3668aa8956f10bc54b849118462adc21780010922309a55bc42f079600042688491067e2adc2178a970922308a55bcab707e2226460d4c2796ca2ada611c351156d305e248878f122a0d441f88c1a97fb04dc012442f89260f2c00083ed154e10bc5b8c40f080a105460b8465184d10be249888d152e00041bf84ef111613442488aab07962dc41f884cf085a10bc5cbc493091a04847dd8193120e1d0c1f08ab096e3124c1f684d100020f2c54b837f09de12445558359154e222c44685ef15ce11dc0cb813b026e10dc01285b31566162c07b8a10952f00042498a97150e2fcc2778493152e2a1c2488aab00020fb45b890b50b662acc2498a87154e11142028c1696e30f941ba837716e12a5e1e5800109a22e5c19f8a9707e22ff443b8b67183610b41ad84cf070e3cc40d1809d11fe308c61bc3e11541308e246874298372d9c1e383cd070e06748e284ce97e70dd41b68bf2952f00042488b11152d2e5e2488b97152e2ff60008b1186ea0ddc5884b61832e06745b08476972f0f2c0008b65172e19145d2c641077e430c21b4b97821200045b2835b06760f2c26884370c7e16dc5b48f31070e133c43b800116ca0d6c268843707960e1c2d9833b0a2614641ef82390f1d2da60cc83c108ed2d9621a8433033a19141e64b638376129a5a0d1b3099d24661ef891895af000452a4ab986a615341e64a9980de0b221e5c0010796295632e84a983763cda1e5c48f07962a6c1a08ab887970004611837e8003124c247849100020f2c52a8ac3155e12a421283c722a2151c48b8acf07c62b5a254c0010796124c2478a55155e22a42488ac3115613442468ac70852308c1ad8a9b15323cc40d1809d122e0f8c567808509512b9e202841b16c52a6624783cb14aa00042488ac309262abc5638c231536151c56783e3122e2a641f68215143a162c2298ad0958f0f1c1e48645033a10ea52ac001158e2954573837d16730f1c1e48641161b066423b4ae7958e000458683c700022b1c5869151067e0f2c268854715ce0fc4589cb6711660f843c74ae789222b9c5644b0d86fa2952573c49122a22aa61f0891494ab2b1c00083cb15ce2c342a3833f09a22c4c52a8bf515512c4e0008ac707962b9c58685470922109461b8a96961b124479883c7013a109448a83df152d2b9e563800115ce3cc40cc8afd8bd611da573cac700020f2c57384d10a8e114c8744ae789222a5c2f5847703320f74798854715912b5643b878f07c622ca238c46f08e219048384acd827a4042563c493079612445558451150e2e7411c90f8958b044c51c4aad891e2ae254cc3cb091e2ae41e58493154e134400083cb15322ab41e3833b11321da2556c54709a200041e58a99155a43f45474aad8926123c55388991572226c1a8876920662aa61f88b6695330f2c54ac491156d0f2e22a83ca950b0c3c19c49058cba2412489c3a517f90f2e2268001150a120c2478491152a)))) (q (q (ReplayFast.packedGroup 6 0x1bd437b87570e7618bc2e944d1832e0b8a258c08f233112be053857f1e9112a60fa805d225d12360d4901c88e3313c645424788e234c41d38d1e819303241234471875211b61d98ef888d7147c1c8444f89fa14242674439997e07fc66f43ad874e0eb2217c211196510b61d483b31bed0fc61fe840f1a4d0fbe1d38f8c87db12f425a851287970734115424d849a0ab21d6c74d07520e94697435b86b6303424b849b072a3e2c5ff435b96760eb45ff839b18190d5e26d86b122490d56308861319fd0d4e06284090ada0fba153c47d20d90276395871c800312442478493013a0004153857106a600041538455089a0274258435389060002153ca55000104de2418f3a800302740008493091e12445578aab11162234153813706b20df40848353086e15cc2d9905706aa061c07b8fa686ab124c04e8001085e04dc2488aab054e0d5c1be810906a610dc2b9888b111a2a9c2478aaf0bde11dc2bd83a707d90d4e2488493013a2aac000842f026e0a9c1ab837d021222344458577085a2e5c267432f88a23eaa0c3c13b17f904de1538491092602745558a87162210a421e8137085e123c55780010b0e18c40bf81870c5617742778ab30a26172c7fd82370eaa28e453886d30572458c5db82e914a208fc2e842a7892602741a98a8717e6124c04e8001026e0d5421784911556114c2d28bd314e22acc21e848f155e161c318817f030e18ac2e587550da60d6c19782e914a204f46fe870b047e0a9c51c435b813a124c2488aab05722b121aac49309222aac2bb8573209d0d4e04e849309222aac228837e826f0274249848f155e121c09b41b182123d2a09bc001013a124c2478aaf026e04d4217888d11161244555848d06aa2aa41a985bb0c2605cc0c981b1120e0f8455885430cb613921aac001013a124c2478aaf026e04d42178493013a2234445848f155e0004554839506a612f47bf891286a717bc2bd8474843f2e2c235409d813a000410f860515510b1625b919c843f02743038000813b000404e821f058a0d4c25b85750aee15cc1aa8ac706a22ab45b08b69086e3cc42a3917e86ab00041a98577058a087c04e835502122b721aac579091a470c1928b2115be134451d4353858a087c04e835307960d5444c842f16ce1da41c384cf0b760d6c4d843558002138416283530796087c04e848d11320d521e5c33f067a0cec337435596ce0d5460d85ef099e0e1c79881a3087219421a9c21f013a2ab2162c21f013a2a5210fc491013a087c24781771569087e2268f37031e06442af821f203e027424784831519087e1ef809d0002123c246844d1e6e42cc0c781910326242c27083ca82ef120c80f409d813a087c247849102ee120c7ad8ae482ef407c04e41378aea15dc5da409d891e124410f8ac302ee170c000848d0bd60d4c16284870c2211b409b8f31078e068c04e8b6923861cc45859174826f12442478ac307e2121c4b680010c220d4c2f588a111462d9c2578577143611dc0718137089e438c8ba446d800213842478491043e2b0c00081770b860d4c1628469090e25b430885eb08e2113c18b82e314b211b450d82f3074e2fa2236c48f09222b0c1c385eb1142228c236800088e3123c248821f15860e1c00081770b860d4c162848712da18442f588a11146038c50d846d8b36133c246874f1775113e1d38b6c858b123c2488ac30bd62284451848d0c3e0b142718387089e25b42408be508da42e452c82f305de11c450d446d97ca123c2488ac30bd615dc1fb846d0b4a0b8c52c82ef08e32f4c53d444f8bd6187c271813517a215dc82484cf16ce05c40c88193235a0f321a9c0010c2a184c55442c59b7e15dc2384177843e0004247848d09220b1456188a311422dd41a9896d0952286c071844f0bd647242cb859d0c2a16fc6df9049070e2b640bb45bf8bd647242cb859d0c2a3cec6df819b070e05de0bb8650889f0b14248821f06a625b42548a1b01c62dd42478ac3000212342278ae316a641243838fe30b7e033c0db8f0d122a2be40578b2c8e0f123c2488ac314823c7c5de824114b2174609e85f705c516fe2da8fe3020e15e4529813d159a3d7c1e181a4889f0be422744a9858a087c5ba859f0001113e53d83c583720ce21a9c2c5043e12445ba88a11146123c5618001091a06bc1a943bf8df60cc21a9c1350bd647242ce859f204a2f442438387209205dc0b8816f0ca2184c4f942c59eb6087c24882c509061c1a162c21f091e1244162421f891e0d4c0c8819d013a0efc10f83c51e6e11242258919153d0f16247891715a20f1454d83e30a1a2b3a1e2c5b3089e1d9a10fc48f00020d4c1df83c5043e2a6c1a8819108a22d9486990c0843f0efc1a983c50002111427081a3091a0004247809d122e0f8c56785472386170c2c3863102fe18ac2d285cb0eba1bec5e98a7f043e0ae40898a42878b0d4c0c88fac877f0d4c0c88fad06a60efc1ad83c508720f1c23285bb0b6616fc0d1848d0002470c00085870c6205fc31584a9097622dc41885a517a6218415c821f01d61732254cacb00010f161df835306b610e41e38387067a16ec0d1848d0002470c04e8b6508a200041e290a488d730dc47f44398c7e10b45b4435b813a068c0ce848d0ca210e419d835b06a200041e284e10bdd10e621d846b078d0f1643b83df0f1d) (q (ReplayFast.packedGroup 6 0x12e4263833d219a219a153c8a71a2d052617785e5067e1a6c3778149054e03742048fd486ab072c00f8013067a3fdc1aa808322e90d561aa86fb8972131c29c4355912e072c3cc87e910ea221c19d833d1fee1eec09482f5219a120403a917506aa0edc2c5881f0df60c3c30b81e3218e1954416878a8df70cfc2028cfa839722ac0e5877b0f32195444d847b099612e426384c110ea22345f188810e5e150437d880b0fda46fc4f9477b913611ec24281e3101621d44468be70ef62b2a3e3c3e7137518d62d485ab105d072e3e388b50f6e0c6c3cc88ab091e17940e588710f2218d41f0873b23411f1e3eb888d0f6e1f1c455888186361e640e5916b11351f1e29e88b48f3322e43cc889f0682418c4404799913e007c009833d067e22f456f8ff70f8e224c3cc807d07c201bc8ba8d170c22229e2028d1e91271ac4457865d117a227c19d833d067e4544859889307a60e0c76e834107ce220422488a695bf22f444f801f002619743588ff71fbe22bc3e3807d0f3211ec0378ade95d30cf419f90ca95cf0c147de4ae58476078a3bdc8750e1d072e19d833f0b5216ac0e5463786760cfc2d485ab0ef50b8616f82e1031a18dc19c432d876a0cb2565c23b0f21296620783fd1d492256566884c8abb195c2ae43b5876a10f419d889506fe21e244acacb113521c629e853f111a2b5c40543b5887a45bc1da486f860a0f121dac3b510e210fc221886e90e321c4220918111010ed621e83b5112927ce1198790912b228c44a843d22de21cc2229181114d22de1fe8ec090df460444f483d8b6a1782419cddb1c82080467a46a180de1a821dac33b067e0ed2416c06d059120661078dde8fff0a3c437477f8026007c03f445f88be34a23b4ce6304de3aaa22fc39d0762343a196c33b17520cec19e832d04ba1da43bf845f1d960e54768445f89ba007c009833d007e3324055845e8eff0cf46f683951be5134612582af055a18fc2684769867a32241ca8c8c88bf01fc3b4432da2de20642658023067a0cfc1968ded1bf61dfc41682571b8a0904419883d08be380c3ff8ddf10de27cc438486f8046004c45b47ff95ce2e0a3bfd16f065a20646ea8ae522de12140f18237046a2ba43bf47db82ca01ea196d16f10321f6c1968231046e08e43ff81e30efe0bdc57b8a590a8221d44374af7846e078c11c877f035a2b941954a59811a078c37c86f10d0a3e1c0f6820117c221d41ea886e865b45bc40c87db10fa296456b8485045e21bc17b877f15ca12c41ed853d041e0cb252cd16f14b22ba4883877e95d302ac7b3823c94b3132c011825714b20cf473983951cf12966265802304ae20b440c833d067e099c136824110662ba452c8d851af2364c22f86151b312ba64168819048220f4265802304ae2b9e0118013211603ea572c2b5057620b48db888089d318fc31b85e0808313a40204ae39b3a101c77f4ae18c7e186a431c23703c5215600f84c703f2411a0f1c1e310c51f5e19d833d22a1078e0f1865d0fae215422a90b283c712140f1823c95bf0f8468d4add867a0cfc57e41e383c6218a42cc43d2201078e43a81e310b1217e084885e958743348ba487586760cf455a46b189061712242c22f090919be358866e90d70c441e248678a7245d242fc33b067e113421a4833867a0cfc41e8acd10e9072e41981cb1145216e848807a8f6f22e432988b48f5b3bd43d3c39f1dc1121611684848ef71e9c0e587b68b8b0cf419f85c48e1f0f5444646fd9fe61c3c37e41e38ef60f540f14485846212120f1c77b003e004c19e8ff7120a1eb403e885f00de078a242c48510aa1f5e1a0885a890b218c56b885910ce14f43bd83db10d62b0c24287470fae156a242c3db011e1a1438980b51fe601bc1c184850f592b0e0d487ad0ea311543a8448590be1214561486b8ca6144443547d78a621f5a1f4c0ff07d2108256cc33b067e0424228843495af154419d833d014e0f3a568cefb080a3c1a565c33f088a10fc45c875d11452b162ee9056958704d483c4a8d8972131c19e8a8c956f3fdc44d4ab58a8e0f1a557c1af01ea05c2417c82f03962252556c23103f1053e0a7829a955306bc8544a9f835e41ea54dce9f1bf209cc75e4a97952e0a043374a97952e351c1358d34952f09a41418dca952b182c2ff8650951b14e406c4a879b22101c77841bf837e400a28dc51b0a3a1942338c4dd0ce129666ce8d4104de3582528c27b04e63b12521c3a7072a37ba520c39f1d1d27ce6fd84071a8125b62bb83f89233017402f852c9227165c2ce84ce8ce300d43388346895b197c256490b9216366c2078da09217104420d8f0887e30fc469084051a5922de0b480fa8b273fac2c948a19d320e9c75447698ed20e541d08d188ed33b7c1d48d0e8ecf137457b475d821216cc22984368eab0f84868474f88ca036a395c1b91e651c7680988ca88cf149c23383908e17019429581f88e0f119c84c46d388d2055424546b184de0a041428d5a8cdf19bc136827f1cd519be6be82671ac918c622c811e8807100c210462f83763c622e9c1ad05f601b48cd45d18b52110c2e945cb85de3ee21aec54706ba0f321e2c665078916fe0fa80a121e515ee24c90428aeb40ec12d457189023e7a2afc07505910b2e09482ca82fb15b406290ea816f0b4c12d40b3816605f405b44e58ca6) (ReplayFast.packedGroup 6 0xcf235ac48110091ac60e781cd06123de2352c54b04551a8e0098e008c6f154489b463586221ada2e7c4dd06ee386a2e2c37100560a7c02091150d6913d617182df099714a457944c782ce130602d900889733f8442c8ae2890b2ea41bc837506de32021a2c0130be217d427a433f835606a4479433d839e07342fb82e68677195c4e6432d927a462a0fcc4d9068d078e0f382411c65008e3b28c74803f16b43e34013890a004c3c88239003e22d2009c0ab00461434009401f83c602ac2aa80138972007c2638013067a01fc43341e3865a12140f185cf0f21078e24284cb0972131c26087ed03c60cb4011833f0f2221c43ae88a3045e202c0fc852f23121f5c3a3888d0e262f620fcc22f003e131c0fc832d067608720f1c1e3046a17141a284850f211716431848511690d1643181e3090a08d419683e3068912168c08022868b078c24283450b890cb60118635065a115c43c46358a22008a2e7c33b067a0f5c8a8888c8b8b132c25c84c7098221343c8880b0fda22d424690910f7d157e61d86a28a831b74354445f8c821872224c5b505650ede3498144876b0c0c0d943458046078c3328485003e131c2f68305067206340fc82e48477092c156423383722b9a0e5c3050479071e31d8f5a80fb0db41bb8c8480470ed40e3887500460cf419f807d04762134566848b208e072c00f84c7046607e211dc07d038e08ec19e833f068a0ea41db8d131a1a18442028d14876f173c03e4345872a071a03ec345038e0ed400f8013067a0ea41db8ff7218e01f41dfc3951a210ede1da81c710ea44e42e2823b115622345748ad911450d1611d847908f60efc2e288aa838f0edc11d802309720cf419f8edd08920d0c1a2840707fe3b946c18ee1062e1ffc3088e711bd63acc771820d038d112619e833f080a3b721dbc3b70d620edc11d84490912173c22f855f0c220e0c3dd85410fd1173e24490cc8abf0ed443a84890f6608ec22f86110fbe150603a854088bf0cf48ba4449a0ca0ed21dfc3b508f241921dbc023067a0cfc44a83b510ea0eda1dcc5ab0572173a1dbc8ab070622321dac3b9116a3fdc00f801301060ee419f833d0046214456688ad077e22441c188b5076a217c6d683a91db90ed61dc833f067a008c4288acd115a0efc4488383116a08ec19d83b51a1a45d42028611076d0efe1dc833f067a008c4288acd0fae1f0c00f8013067a0cfc03e879500de0efc6d68d0d072a345a1dfc33b067a0cfc56343b5915a11ec1da833d08be0efc1a08dad089221f21dcc3b90972131c19e88668a830cfc15343b9803e004c03f83b90a821844011801f098e0cec19e9151219a40942af833d109221043e985310da1150600f80130106008c11d83b90efe0cec19e9151003e131c81281670a82157e50c90468a832124420833d067e0e0c1e98ee51b06102476e43b98972131c29c83b90bda171419e80d90a82187c32e88ab077217b419e80d90a82187c32e823b08f6157c2988eeb072a3bd22afc4cb0972131c26087ec8a830c2c86643b98b8a08ec011884908f61bec1dc833d067e3b9c1cf8f00877308ec01185c5109211ec1f38845077214c43e943b9867a0ee477543bf867a0cfc77383a11a450ee619d833d067e0e0c563884086ab18fc30e423b956e1e6411d889d0ca60cfc19e802310862b343da83b906aa122c8668a8c87730cfc19e8acd112e0c140f1831b0fc50d5632e823b0046210c2f684b9098e0d5429c861e86ab197411d8023108617b425c84c706aa14e430d4355867a1844561423b8fc61e6411d8655067e0cf40118843159a225c00f84c706361ed45569046863704ac23f82fb0abd08ee0118843067e0cf4566889703c608ec3c2877f06361ed4037887511060e0c1ea8d0a8637121442a41499fb23082026c03f0099008e18d80230292171423c8add024a1ac426584b9098e130411c82350f6e078c17782c900ea1fb218dc149067e2f4435887be8047052419f8bd10d62008c3df40098012013a0e5c70f0f21008e0a486b10f32008c32a88630f6d008e01181e305de05242e2847915ba04943588791099612e426384c1105a1fb2011c1cb003e0524009833f17a201f435887990996008c25c8bd30b4a03ec3c88bd3217a208a0e5c1490d62226a0a4c1cb0cba407c3bd847903960d542f2848f06361e6419d833d067e0efc56b84850caa0524448885f07062f8c4528dad0dde16a47648edd07721a920a4c799077e121432a8ad70c6a11e40e58ff706aa007c009833d046601f48ba86170c2205243d9876f0f3a0f54047904a82931e64242865503560bbc0a486f906610efe3bd847903963fdc1aa83bf101e1e8443a880317c61cbc34e880703c641f43e543bf8ef611e40e58ff706aa0c6c3cc833d077e1f0c31b88750f66150439a86550f16078a1dfc6350ef611e40e583550cba1e6440381e303560bbc40f887510be0efc4428be707a2418c43943bf8caa1d141df872e903f078c1778655025a0c6c19d833d103e42cc8a888910a822f9c39a83d10b5221f422488a4903f078c54c8794900f3fdc19e878ba19a45d430b8f9c8c6b1dec23c81cb1fee0d542f2848f06361e6444e87b50c6a21d44418be30e5e1bbc34e878b100e15045f386a507aa195457287848f17121483e87e28c6b1e6419d833f0c691dee2aa81cb1fee))) (q (q (ReplayFast.packedGroup 6 0x1ffe0098f28804b004c01244cf8026133a3fec1cf1fb620a23fdc79f0f9d1fe618288268fef03ec08f455d8a7e15723fac2e9152d174632985d08147028c02347f189c245fa1aec0a506b918be22a862e816f035c05b47e9820a3eea126c6651509042e085824c8fcb00045af47e380022c1a3efc00118151f5e0008bc28f9300045d947b780022e1a3cec00116611e160008c108edf00045fc46fb8002301a377c00118291b3e0008bee8c4f00046044587802608640da8fe4850f0adc1434489a1f23c42231ce1d0699117615d915e87f315dc36743ab8902406a19cc1ab22110bbe32a862685d706d440a81e70f9905de0da833905de079c1d582eb02ee07347fb82390f1e471c0388cd487570bbc17583f9039a06d419c81e71c9212ec26485391c960eac72143f982ee0ce417581b5099a008425d84c9039a1224243853907f2226422e81e71bc2391420381671aa511760bb84890fd50e6e09690768673073c0e68f7902ee3fdc42542eb82ee073c0e68f791fee0bbc17582ed10950bae17581771fee2182175c23505d50bbe0bb8ff70fd50bae19c839b05da0bac17787cc87370e6c19c87d505e20bbc40b4339839e07347bc839b10720bbc19c439b846e0e6a1d1c3e100e214c4343439b82ee42443e34339902a0bdc3e842ef8b0e05de17781cf039a3de40bb87a9036a1e6c0f387c885df073c0e68f7902ee1f5c3b787aa837b008400880fa82ef05dc0e781cd1ef206d400e801105de06f43b887850eee01ec0f3807519a906f617781bd039e07347bc83390faa1dbc0d581cf039a3de43e88129036a12ec26482390a721fbc3f486571f361f9c37c85e508fe1bbc23182c907360e8c6094339a31e0bbc0e781cd1ef212ec264833910721dbc37d8de08673073465a81b5097613240f382f50df6392a177c329046a05dc0e781cd1ef206d400e80110ee21ddc03d833882ef06f47ce801305de02ac0e781cd1ef2133425d801d0992130c008817708ba01ec3ce87d100da2d0467c839519ed1e763f181770fbe0bbc0de87f10256123c0da81a9011a073c0e68f79063e129c336818b0f6e1bc436386e90f9e468c1958f650c520a7c39944a7839e03f43ce81010fca06ec22684a68fe302ac00e801100f61fd20bbc7df015606f400e801100f619743f887f502ee1f9a3fac1a9036a02340e6806d196a42323f8c65d039e07347bc8177108d1ede0da808d063e073c336818b0de21b1c8d186290caa07b47f187b710a51fa632e90348fc706d405587a08fbf02ac0e781cd1ef220e40da801d002201ec3ea833983ce0ce2177c7d70fbe0bbc17a87d48fbf073c0e68f790fae1dbc41c47d79f3a06f23e9c83902521eaa0dec7eb037a073c0e68f79036a1f2e0f3884a837b06f43f547c7836a1e8610c823c837b073c0e68f79109607340de82f5039e38d47078e3b053e3f6c41841bd8f8e073c0e68f790f920bb43d081bd0f551f260e681cf1c6a383c71d829f1fb61e923e3c01d002201ec3e387bd0673073c0e682f51c6a3354036877906721dd41208bd30ee51f1e008801d00f6073c0e68f790ede335403a87bc8f87143c41d47bf904e214c3ddc1cf1fc51ede0f387f08673073c15782ad0c72063c19c47b58f5201b43bb47b383723ef23d0c7a10f661f4417e87a88f670bc4179879a8f431f3440a82f50f451e7e0e78fda81830424060479d855a1f3a3ccc43d02411e561898aae8f23470418a478b9b86374c1318d3c8f0b1de43bb82ef0ed91d268c3874913391dfe0e781cd179911f645487bd08fa22623bdc12b05910cb60d6865706591dbe3b7879b05de1f423b7c2ed05f61ea239ac1ad23150f2e1ec83e3111d06d60da8231045e0f2c39a47658906036239ac4c9097614e48e3801d0e1f0e3c8ba46fd87a60f843c043cb814e15441e5409d813a1d12350c3830df90b86247812b03521a820dac1b505c1155e3988bb485c30b84387823d1012203439a83d3212e20020dac8090cba155c0da918e8e6b1f2438784c9097614e439a470f8e1e1ff41a088048e6b073485d470fa0c620222abc2e10aae44a42ab84bb09921bee11c85388d6b3c1467c45578aae1c3c0e687c9238e37822abc557047220322abc70f0f9207346f086fb00d21e7c17087fb0cae073c26488e10ff21ad42ab470f8f920b843fd82ed05ee1fe435887f48df73fdc40446dd8bd618722c3c1cf0b0d1b4626684bb1665161e07a829085c3073c1708fdb0fed0b8636e86d1078a0b843fc82410b0e073c00e81cd00221f2411a86fb1b9636a43098dc90412216c65846fb8f92161c0e7801d039a004437d82790e6a1c3c30990911c7201ec1008cea8e6b1f240e7801d039a080c1078d4f19a24244804470f839e00740e68d631c6e08045958ce88df7073c0e68e671c66184c1018e648da31b442c382e10ff2073c0e6881117a61fd412082b71cce39747198dbb0c26399410187c88da31b4436ecbd30fe91b4617087f905e61b422c3c5870da342443cf46b7839e35641378d368b0f161c408814105c21fe40e7801d039a00445e987f51fb61fdc3e482b7048236ec719820119c608d403d45878b0e073c35b87f50da20a14138827d1b751b462c386b70fea050417087f9039e008400880fb236e1fdc1208d3504f6356235bc1cf061e0a4a170c1cf039a0c14170433d827a) (ReplayFast.packedGroup 6 0x13340e784bb0992130c0e68213053a3f8c15782ad117618fc0cb82e70f7e1fcc8e3801e8427072c0e081b5039e0734167838104261fbc1708834870306d426681cf0976132426181cd106e1fcc170c24103ce0e0413d8da8842706d410c823d059e09740bb801d00220c4403d801f02ee0c441098457037a047a109c4cd0976132426187ec803f007c0e0817705d206d40f382e100a20e0429786c304f6084a1ccc837056a21a2167c399036a05dc10c82cf04790e6e2d985e0873306d410c8177047a0c4425d801d0992004403d853905c3073c0e682e104f6099465883939b5208246e442e183820e0417082010707082470442e18382073c1c18cea8397007c0e781cb05760adc3fe87fb072609ec132827d1a6a0b843cf885b196201b43d2439383960adc15d87fd0ff605dc0e081b50702079c3cf87f88707070413182611a8e0b846604381839e073471c82611b710b860bb801d00221f6a0e5c2e10b16072c3f042e18382072c0da8219039e399c11e81cf1fb605dc3e78241059f0c143e841cb838205dc0e7801d039a00440e58e671bb620cc136807b02ca35ca0e5c1b5038205dc10c823d0042079c00e8011025a216c03d8cb3060a1ed2096c1c1004205dc0e7801d00220804137828519c61f6c35b4021839e0734719908f1b55007e0bb82e9036a0c7c0e781cd0f2614fc00f87970ca600843c4848f03961dd415782ad0b4e18fc0cb82e70eee17940968771216240a20e5c0210f121e4c00f87970ca606d429f817705d208642d5871103961dda010c01f0f2e0cf43bb81c1036a073c0e68fdb0eea0adc1208e671c6638446dd858903ce2dec635401f838209740108011003e0b3c274811f01f6047c0bb84cd004206bc0b48f810aad007e3c482e1059e1eec3ba81c102ee0ba4274877f0a221ddc3be90810dce1c7c0d78f810f061e1c21f801e85c3097401080110fee0b3e22b878e838307040bb86130c2a471c3a641c182ee0b3c0da82190382185411e825d02ee008400883110e5a03ec3188ad4859f14340e0c25d099a12ec2d2417987223cc204ac09503820b3c0bc82e1070208dc4304381a0c60f541ef886c85c30f2c43d8865144222ca167c1c102f2025416783d5111d0b3e16781c1012a3fdc1c042cf859e070404a801d002201ec0e681cf065209740bb83152382063400e84c9067a0e4c32d82e107030f5444542e182ee129430b9174859f070404a82cf07aa206a167c2cf036a0704046809502ee007400886b1062601ec17087b110ae20fc3ee81a900da079c846801d099207341c7839919b10b860e083d501290b3e0e08179012a0b3c11b888e859f0f64167823711650b3e11b86691eb621ea0e0c78102f21e4c04a83d10f1e418c3be41798dfa02560da8179012a070410c855522ae05dc17484cd00420b3c1908311060a197c3de87b10f361ea424a839b03ce1ee481f85eb09060e043288b5b08de109c39842cf836a0b3c04a4179838202540bb81b50eda1e043c7831106160e0c3bb877103ce05e481f85e30bca0e047fa8788859f15543d041c1836a086404a855522ae007400c80a905c211f43c0878f0eee1dc40948495036a14fc0bb82e903ce40fc392865d07021b0c7c386e50de21cf416785cb0c4a178c2f287790ab61e2419081c10a5e120c237865116b6186421383f888fb0254170847d003a0504008807b035206d4046806f016a19fc3408f870d2a1af402884a70faa079c41c44a78aaa05dc25d84c9061e0bac29c84a70fa215c43f044a782ee0ba40e781cd0a62085c674826120a111f60da808d02ee0ba403790ce85c302542aa8177036a08640e540958cce129c1708095036a05dc17487eb10961ef4036833d035240c4454868102561a5423e814a894f129c333c0950f1d129e1708095036a222c3f587bd03ce06a40368725202e40c2170c4a7046e0b82253c09502ee06d41c1888b0616212c3f581e7207e1c941c086c3204a1b9484f88a8870705dc17481b510ae0c2c41c87d503ce40fc39283810d8640943728fff10b90b864598095812a1e4c7fb87c10352223c0bb81b504321fbc03690310cfe3e1c39281e70396213a04acff7039a0074008807b012a42ec264838f094d025600e801100f6199c0bb81cf0992073429786010c2e0e3c252872d120a069c0c682e705c206d41c1876d0f021ddc04a8778870705dc17481b5039a01c466d81e7107e20e41c1884685c306d418f87710f361f9c04682e0894f0074008807b036a0c7c3b8879b011a1d943f382e1894e0b8242fc177039e27fc816485b862205da42cc045171920c60369006877720c40b74383811e06b4038902b070602d431483bb0cfd21560d78fcd02d921466f182711b79213605280248b6f01dc03c8800886710cc5df85b704ad212601a8ba303b9211664a83771de5210e26184ef008e0092420c5eb0c3520ee02b91228e87133c3a1851289e313c48d6409d813a007a009c0131225113e009844e8bdf004c2f74519802614620c3c013030d20c6009904c905f004c8c644fb802613ea2d8c0130b61209e00991a88a07004c28148238026318a033c01300cd207e0098f269023004c881480f80262d9a406c0131721202e00990b69013004c7fe480780263da2402c0131f61150e00985429007004c7cc408580260212400c0131e49)) (q (ReplayFast.packedGroup 6 0x46ba1c0c0c317890d6e0618bba86af030c7d0433d818640ea195c0c3100d035606180d485d7030c81e42e181861d4a166c0c310050aa60618f3c8547030c2b241cb81863d8a065c0c30195070e0618650834b030c0d241a1835e3a320cac5b10bc1062e6e2829f1b4905f63119068824b030c42c8364818704940618aed05c22c0c1ca8b0881870494061817d0656070c3b383a105460fec581417d83420654090812502fa062c57f412585520dac09280c3065600a40e184950932116c2e18fcb02fa26340e584db03ae1ab439b82cd0b220dc458e42cd8ada0dc45f842a981860cac16681c306561d9c00f841b03860774357867b09ba00a45778f51174226345128b58800f001c79f401f8ada007a061c0c306b6125424b82a91f960bac245861102ce30ac1d98b3685d7125c24a80c306b63f2c19e848b05d6068424d85dd22ca415c262838b22e90cf6061861106b50cae58d8b4517120ea458f82eb81860d6c24a849716490b8624b849b1f150b3e2208a1a859b070c5d384dd15dd0aa60d081950f310a9627f84ce85472c642028b0e854312fc2d24221805242bc7c7822084830de433842218052449a0e1c1c304822f6c1108bcb05022df2110c1c304422ee41208bdb16fa0a145a780cf04ba030c1ad861721c62f5c1d98b2884bf006c0fd42419f96070c1108bb90342191c1598f1e8443070c110826716f9088611081c316fa09bc061835b0c2a070c5ed422183862f2a0e5cb1906e22fda0e1c0c306b6070c0e5861504422e6413e8b44844309e413d8b728387191c0d082b301860d6c24a84970442070c13d827317d605a424541c38442070c061835b04ba2e645bc8277019e2e048718617163e0ecc5c9422181860d6c78f861515e22de412f8b8083db00a41ab41cb839607b45a7827316a907b613c827f1795072e5be8b4504ea2e02064c29f0191070e1328261173106f6277836883170db41b88b0882fb126424d837d166905e613882a8824b06840ca8120821b131425b85388187030c1ce810c81871d64061410d874a2fea063c00b1699030e24b849b1f160ebc1d88b3e812b0c8c24a865d0bda13c2049c55109360c9c257409189063f7a018cd310402396a011c5a10b32133a010c27d02f9007e26e8035080a164a00ec433021a10d2008c01f02ee0ba40da80210ee60c3c35883130ef21ddc3b68771035604a400886e90df23d848144011836a008c04880930042007c3b9817706261db4358877702521dc40f3830f0ef206ac00e801100f60ba40e781c3039a1a6c018802102ee007c3b98771062601d43b64031995e33440a280dd0062030c8bc866b19be1a9c4d140238042007c3b9817706261db4358877702520c3c3b88179036a079c3bc81ab063e073c0e680230eea031c7058bab0129031e0da831f039a031c0de818a818f07345cd829f175d008e010801f0ee605dc189876d0d621ddc094830f0ee205e43bc81ab036a0c7c0e78f47055a1e1c07e84910315008600f81b5063e05dc0e7801d039a004404680210f9a008c40b830506220bac40a87a300f604a40d4806d02f23344591818b19a603f415082ad1025008e01186570caa20942868a0e80470ca43e6817705d2073c0e680230f460c548e08125031a20b441084792041008e7fb88208043007c0da808d02ee0ba400e8011061e1ac4189807b0046031c3cd87a903ce072c8d186f11f0e01443e0902b07be00820e5c177062619543e291810f7907060f3808d0d8e1be40e040c7803e05dc18786b106260074008807b0046072c0da808d05d2133425d84c90986031c3e8812903da1b1c37486f923460cac31286290caa0b3411087f3053e1eec3e741ed8d621f440948177061e0c4c0e581b5043208f426684bb0992130c3f6865b00de1a6c0bb82e9029611e480f40c7803e05dc18786b106260074008807b004606d410c806d018e07b437c868517c208f41ef87c283db05dc17491a30caa212c8c08852818f01b400f8177061e1ac4189801d002201ec01181cb036a0234174831f039e07340f38129211a32bc6688b2302f2135c34d818b02960514063841721bd008e0e581b5011a0c7c0e781cd00461f4c3d5883900da079c0bc8b2319a2330c0c582a501fa0ab441441cb835a06a43d541c183da18a48df41bd85420a947064179836a079c0bb82e90d8e1ba4058c1ed0c5a40a204ac18b054638ca011c1770f9a0c3c3ea40218a1e1eba00fc01f039e008411b850d00461ff415d8fdb106d008e14e82b70731008600f8237003e008c0bb82e9036a00843b887d5011a06b419586f50df21d5c34280b50162133425d84c90986143428787f30fb20dec17787fa804302540bb830b036a02547fb87cb03820082011c1bd012a007c0e081cb004605dc0e7902d10be05a40bc402380d207343f590bb015e008a0e5c567003d06f604a8ff70f1d05e60578690812b09740bb801f046e0c54264801d012a0cf40e681cf238206642a38178825b32cc67a826f19c5007e0bb87c7062205dc0e5801f03820074008807b060a09040de87d10f6a04b46594241839e073473388330f9e09043e841bd804209740da81cf03ce1f3c12081bd1cce36ec109c2851ab1072e14e801f039607040da84cd039e12ec26484c3039a1eec3f98021055e0ab40f3863f032e0b9c3df401f8396) (ReplayFast.packedGroup 6 0x3534066494187fe3bfa49fc80f079924f62718605095e14e20b6c18f02d91b0e33086c283db09ec0f6483185f620c2010c40900411dae0c8876a886706bc219487ba1fe0bdc43d491387c646921dcc65507710d2e1eb834a82f3106c0bc45e38a92178a488c10722c9024632e8090863b00d485740a3820a028a05fc31d017d0a1e1798286905b0bec41649059e9a3a42478c27f050235ca1f7c3ef1a560ea477948b5916a0e9c52048b59d2a0e5474e48038816200a456c8b51159200e207880291cb1d0c86448e39d7a106c6bb48e1877e3b841d08d1a877f0e941df48b5874a22d245ec6711ba522ee7df847691730ab415981cf0b791ed63da82b5146d22d674e83af1d3522ce1fd8436915f0e7c74948ad9d5a0e9c74d48ab81ae0692454cd8d08363bda453c37506de3a2a405c1771015229650389fb141e45f44a3478f8f1e29a2451c4c50a52227e41481c28fff1ffc2128046877f0ea41df489d934226dc15d8980913726dc4d082b9132122660848453024115ee2bd81c28c3f196c30f4083806e03d40414897852e0c2412d489580c60e32449c07700f20092448c3cb20ad223e4de89b3088a271a446c5ed103503e6320861e81e303c407c802491173aec1d98cf88a5b18fc2964887937a271c22089c2910b03dc0778024910710f47c085d48bef42e41fb85f6910313c43f3487d85ea25023fbc7f70f4121ee17682fb127d1fde3fb86cc90f3454c74d83a919e121d619181a490c7114c22c91468703218c62f4369806e0e02024c0290091046e439832b02360da2439c04502120da2431c86318d121c671d8dcd04063a1a436c86d18a2081c62b486d8406083463244399bc210e4102820b1b6d21a668e8df704163aea35bccbd0d6e33f2433ccb9041a33e23e6c7cd10450086013802090cb097418a486383fe31fa430ce211c49217e5a48e5890bb39540ff8eba90b736c41038ddc90b30e7c70f48579c7e07fc743485398ce080c62d48518a5207da427c84f0422081c66d484f99f20824721484b8a52070a358cec30d623812423cdf31de6083c68c4845841633ca41fc20d041e33b241dcdd319de083c74e483998ba083c6214837a0a220dc1048ee8906f32cc1018cd2906b04242e04833a2ca1fb2414c4ed0b81209e0db87fd1fb9209600a868e904307dc0fa84bd2231206e32d861a85330f2c19e8298902f1604149478f954628cc8be895e8e871e3c3a1827b1b2120562de82ae90270ddc626481180c23572403c06103f51f3601b811e8be331b41b88e6c89ab136426e84d51c110b9e17385f10f99200e2088d9e86e72dfc348837300951ff607b88108ff70aec15a894e8ff325744a082b71291180626f860d0c0210d23fbc03710751fce322863b0bc117d62f885f5089d1ec63d88c748b7713bc8e241cb8646070c0e585ba8a5b14b428c47f1908a0de41ba8c8e8fdf18fc3f742d785ae126216cc52905b11fbe29685bc8bef17dc79147ed884e020a16cc2d903ed1fae1fd87308fcf030c1b347e18796169425985c08c1f180c30747dd842a0c523edcddb1b7609c469b41b188a206c208dc451023500767ae801c8acb105c2b247d98aca106c7eb45bb8be2133a2bdc57b0b76133a3b2c76515051f5647382b911e51f4e20d8d2c8f9f1f3c47847d1962a013a3e7c911057223923e6c5f5099d1f2e0dc83808f8f10a422d47c5880e106c69340d581aa1cc23e1ccab080a3292307c60f03851f061d08d868f7f32a41cf8ca08f7b13c41b245bd8b7a16e426747bb83f6131412d45278a4e070a16bc2d703491ee6300860d03851df63be837706da31e23daca29056e29b23d8c3771d391ebe0c8819d0be60462218c04508611eae0d7816c8f53179c26747a580ea01c446047a380da255a3d0c115022e06923cdce29080a38c23ccc5c1094d1e5e066917489eb016427a81f48f272bf424541718b3e196430d4163833206440b8415982c605640d2478f8e8634f23c4c6410fe218723c3c27921bd1e0e0d786e08f033a241428d668eff3ad475c839d1d651df6758837118f91de62d882cc8eef18141e5477584fa378a3b9c42700fd14de2f685370b620a8a3b8c0cf004907ae29e81ea8edb238c48182b911dd1d9615b8a2c8eb3263c4bd897f0572283a392c72511a11d4e10a82cc8e8709e413e8df88e4b26cc1ec89b88e2329a415c8a328dfb19bc50746e9867a095a373ca0b14220f5c50f46698cd21b9c68382011c9d1b9e101820f19ad1b1e2f784748d870c8c1a281c28cdf19bc50546b7841a1ac61058d2a8cdf110c50d466b8cd609e41308d5e8cd735ac1368e608cd332dc6f382091b5d17562ea89b28ccf17842d78256886310c4833465180c60e42323c80b017518b60c890148c530c9408381a48be703bc07b85868bcb19bc4288d388bc70e1c2f98b0d079d172e0dd810922cd16862c3822a81930994064459982260fda2c9c3d31371164626c8fec8b130e042bfc151034915d62d984530bc115962b283ff082a365a2b2cd951b3d156e03081a48aaf281c1828a0083a7135c0e940c381862162278c0c309e1146e0618742895f030c28d44a981862aa2253c0c31529126e0618f348933030c2544497818615d224ac0c3232111f60618b76886b030c8d544338186209a213c0c322650fee061857e8797030c8e143998186))))) (q (q (q (ReplayFast.packedGroup 6 0x15ec09285151fce135c299435d8472130210ec0e70326143c11b85670ac608e410e83cd08b6044c1ae8ae3106e0d5e3da835686bb039c1ae43cda1ae3e943b58f81159612141e68efd173a211a1aec8711399087607381930a1e117407a82370a1e064c073845d0ace158c11c821d087a045422d81130b4e0d7419381a306462c8450c85bf10420a245ce8bed17822f3c2e28b048b4f2b8c21c82e90f1d0d7611c80110b4e0d743fe855b80ba156a2d3c239173a219c1188309093111762b485670ac608e400881191f9a3ccc31690ef02122b2c1e68b9d2176228c28284f90462133c56183cb029d08762b1823921ae3e943b58f81159612141e6871d1dfa2e7468c40e78326143c11b85670ac608e404080e7110608742d3918501e6045422d807f02262c5c21387590e4a2f3a14cc50f03260a6210ec11f1e3603d43ac88a081cf08e457a808100d2064c28782370ad2159c2b1801108ba169c2ea80f302ca045422d8c2d00fe044c00a8b17084e2e7434780e7043a16ea2eac1930a1e46122ddc2071e1e0d5e1ab8a0e8b4f08e40c980810a1e0a6222ec11f21ae3e043e68f1b01ea059444886e910be3c54167442982323f34799862d21de04243ac8acb079a1c947458c7106e226ca1c3d0d702423e947c09159020e2b2c242889a853303d48c241cb86ba1ff20d3c7af0455064e28782370ad2159c2b18239002206bc28284f9034e0e1c18a81cb0b4e064c14c843d022e117404083ad0c2a10a41ef88d0885323944c442998326069c0d7850f046e159c11c811f01020a641f741938ad213e42b18505047200440d78237034e0e1c18a81cb0462064428785670326020421490bb173a1f1c1e6452d840635520c9c1af046e069c1c38315046213e42828193031a143c2b485670ac608e4008811f010210a417390bb15c620dc66e871d0a5a033c08986e88a5b1bf421683ad074e09ec30a8d30885308e40408afe870f069c0c985690ace158c11c8011112220bc40d435793ee0ae450142eb85d6289214cc5d5022607263ac84c0834f14140d781930322069c28782370ad2159c2b182390022155412e829915ee2bb41c3843d105e0c241ab845b022615ec2148515079a2e7485d8ae91fce07246e7438795da2bdc14c8505035e064c0c7850f0ad2159c2b182390022047c147882f1e9e0d5c2458af119ba42ec5818b9d0b760e1c2964b038baa2b8c77e4af7853208c438589cd0a370c248704299846213e428281af032606340d3850f046e15a42b385630472004457b81170532133c5768aff087240dc3f3843d09f2141411c801115d2116c28d84290de61df257fc70b13992bb60d78aec95fb0db41bb8c5895f335dc6ee8b271d6d2bde11881af0a1e159c57689cd0e1610e4578c88f07dd2bb611c80808fcf044c22d47a5822a109c804413f86ce1f9c00a813e8e3b1e9438e4ae9932215144db91631341101e1d48eef080e363a573c37918ed2b9611c915910db3fdc04047b18f6237a41078ae488bb268449489b708ba260216ac82905aa0d5a3d1c7a311dd0e06436838095c72b8c85d4817902e230a572c37718791f4e3e98ca6909743b44258b508723017c1c84ae386ee157a52cc05f034922be2f6831490e308c4385474b9f6e1d2c44a4845908a0ebc45748459d5a0e7474a4207908a081c4384897912e0a6a459ca59237116ee2dd84cf0a3222ca0e9cc77050a312a0e4c4d70392074a56fc82906ad2b7648689150882247256dcadb04f609946294adb98de09846304a8d9d8a101475f48c38526443414d44c1898245640b388ac898322d426091588a83122c3f58afc859f283c1678a1485830b042a081d680eb01d403888c294832a347304a37948228da56cc5fd0fc31f840e147cd8ed6047c0e68059036e1f3256bc431079d2b5656583cc85c305940bb85b6839b073401b805921da200417042d9866e0b640e1435986b2011a565c4ef0fcd2b1e6d98cbb041237fa0f9c1f304552b0e45181f6956f0d6c2674aaf82ca0202556c11306c22eb427982b29553163c86a822a950b154455442af855e10c4156485f950a217c10682031c8d2a165428e049553029c1154a25a06e133a4e6c56722e9215e0f889cc870733041c18db8840f081c1068daa8b33166435c484590ae3762217c42f144a21146ec483f81a6096a217ca25107e10ba54cc2811d052a5e1129130952b38f474e82031ba52a3674f826f1ba52a166da82071bbd29462eb82cc948329446ef82771c0d1e063c08dcc946f375474282811d5528a60698258944b33b46e6820f1d0d28664338439173a1c2c79849ff87c223724f9c80f078d20668a78ad28d6f0ecc60743ff9b260ffc6cc46b18d62206435b474d9cd209b46bb43ad875a1d32470c3e122d122ae1df88ab11c127362c386a487570eac4b3499f926604a44cf486987a6284240cc2111031219e4348867041e08446ee4439996a10e23facdf1080a37e22f2c7f50bc910b6797842c9377139c31148ab876243c23f7cadb045505b60cb816c8fb305840ab81a48f8319143f740d381a622aa2b2c5650fb11efe3df83b30f8121d68aa857901af035c069887504a926762918390885b10b465c4527934e0f2a291c5230a4d263623283f492bb0b343dc817692932524385494f9a9a1e5a233c4670385008e01187f29293) (q (ReplayFast.packedGroup 6 0x43486a85c10f7117ce4fd900d143511de23b86e88b8f020401b85c6837b06f41bf411d832206742f9811c8e9709d45298f148dfb2bf46e74525a13609d2181c0cd0e9507ce1818fb4813f027c0f944ad860a12b20b9c52502e50d960e787708237046c1b245ef8bde22ea36ec00b0ffd1ad631d87888b1300dc2c4469f86421f2a29bc3230a6d12de12e869e826b04d425b8fbe8d3f09d46418f148ca3271446883db137115ee03689468a0b0bf443d82f112a112a6159819d04550c9e54b81c2830f033c641857b04a5007e00f818717a61dac1934187803e1154228829b01ea0204086836b0022444c7b584df101a0df4455810d1f7e045c08a80ef01ea4444305848b094e15040c385c10332207a235c06f119d0d562078d6c865f2bd4040904704b5097e12f81c285d726ec542401fa0c20bac00f84df0b1e1aac040820513110bae3d9832f021a3c5452980cf1906137c2c782eb1f6e18e40cb82b2865f1ecc3168327847a137c55442eb8b1e4354888810d0022096417581990f01081610287750d6909de43d89fd10fa25fa114c65d09061b720d8c9451306285c5028a130cae0c6a0b9c22920810276113823c80ff194452c846a803f043400f817302ce00dc1aa869f185a409482387511f8a0cbc0a8815d006e01fc02a862904ee02720b9c01f15ea04343a881af036209d4799825721161cc45e8809d813a1bf450a409d859e28545008a1d143602744fd413191a20f844e2401f90aa03b407981af021a424411e85870952422c00f845f02e604c43f7401f90aa03cc0768587064e1d440d7810d06d6055424385050f0618a413b83cd003d12a65298c83020e12a223dc97d130a260c4c3847b12f51e06554823c8eeb082c0ff8cda840b32e46d882051bb913066d180411bc910d645e828389823a7a13bc1af00223c5413a8a53019e320c07981330c5216343b2875e84eb0a0c21a82750eea34e213ac27704ea351a141c78111e2376c1418d36803f0b3c24a801e8ebf1d7c54d827704f637723bdd06f04b51d7e54d8a991ba510d613c827304f635f21c4c94d12d60ae44ac418781ee00443fe8187086a017c1c481a50eca2c845828b852256088200fcdd51d56007c750474d81a6094a324c1a907c201bc343454d9e620f242a6836683431d3450541358ebe04d4324404783423c5c02343d187ba0f441ef89088e9b287c1f188dc88ef0c8c1294435830e11da17fc487168d09fe13f836d06ee2bea13fd11f160909c62fc8605086907260e4802484cf1d3413f82671abd09a61348d771d7a09c473441a182ee0bfc0d046c7881e22da24ec1912005119e24e8466806700ac0198c468903181429385a4875712041d546499f7e1d7c25f86c684d710941fb426984d2357c1418e7c84d309a41358d90886f3eac32484368a2f017c28b477384d234f23b2c8e1120e0f4c48d458d8142213222fc63b08bd125e069849686ab18e41aa44d99bf6101470341f983f213642c6415f82be05540d24739941a0f8446d472589da129a388c3e111f11606042861c8af71604853447b88f602721fdc3fb1f7d102e38884150816250221bc109086e18e42bd471195a2103c1fe8f02890311ec240896e8af718fc322857a8dfb11ec50e42ff82e604c440442c385860bfa369c02f19711b0e4b888c507b62592328c51f0ca1035e06b82568d6f11ac24588aa8d5727fc50f45d590123f022e3c15d0ee514de29a85368b77259c036890c84bf14a416e825f092d11de2f7847680cf143403345158ac61b0a1aec51506ba0aec15a8a3e8b4f1c4455145338f8a1f0a28ac35d14560adc53c450581da03cc0aa85870f4113e65058aa3057629a2260c4051d2d11764a582b912c510a6468806f12650fd653a8a3b05722afa1e6c299141e281c15c89fa870f237447982bb12390d765078a05057227e2192c9a9138e0ae44ca4319810a186a092c0c3034a0494050802485331d9415a82bb148d0726400804681cf16f47fd40678ad2039c80f847920c60ccc2b38563047207240338c251fee120c3b090d9070e08dc572842d06322b8c14c83251ff6224431f8247103609ec1748a0f118e25fc49089870b8e01bc3bd4319885a227438e84390abe185451a82d5a17e091a033c56901ce407c0dd90630666158c11c801121de046418c835d1fee120c040803900ce42641c584c505a90d762b190ef01ce0ccc0dd90630632159c11c8ff701021e5a0e4c0e70ad2407c0dd90630666159c11c801104ba21b40e480ef17a6120c1fa8387105e0d74214881b05123f6c22e8ae307991176216824709b6226c85d855f074e2bbc3cd876688532f4c147828d08723f6c44d83cd8682072a1c3c0e70ad2407c241823910da159c2739174839315a42b190ef1e66046408181c90bf60f2c16a43199f9a18b456a42d5a1de3ccc56f4299846e1d6210ece511cad072e4c989c1057226920e4c5690ac60a6c14b833d05aa096a0c9c0f510a9039e07381930a1e08dc2b38239043a0e1c0e581c92309072e14c8567046e143c0c9821d01ce0e1c2b18239039610a40e4c7e70391072e2b382370a1e064c10e80e7070e15a42b18239002209742ea845b0226141427c835d113645d421683ad006a074424586d30d561ce418c838903950c668ba82390e4a0c641e686b7165d0f3611c80110aaa) (ReplayFast.packedGroup 6 0x25240db811902063f3487680b9045e425457984d5098a07ac81c819a823704247ee4091812e000c02c8a97017206dc08c837d012102ee30487e080a708e41f6805281230424082810321da01645d6842b086202440be82eb097e3ecc39890b91ebe119c32c845a812343b402c8af320d212f408d4053845e2bca001c091012e02e4001844d08aa115c11a8053006e01a4835833b184a3dbc3fb825d0439024604b80b90006113422a8457046a014c01b820504fe1fda029c23907da0b140db8f33105245c405d81b70232040c799806900a602441ae8f7306ae22d205dc239036e01a40298fcd1596046408182c51e6620a405d835da0d6197444b82150bf6070a05dcf331002035c82b80bb0ef90cee01b8f6f08aa41ac2ff86170fee30742a28bdd072a2f7a14cca6314620ae454942059ede44742a683628363298c5188a93057222d20cdc1b7047202ac24a81b1189a34fc6a5803d0091000e04b819b006e3dbc08a80b900d206dc163825d042a3cc488e87ed1a122c84001827f09ba2bbc58283951601066e0cd84df036e08e408c8f331f9a040c102877322f108160db81190212040c04b819b1f9a3ccc11a806900a6137c05c8239231e3dac086911121aa0214398880101ae3cc424d87510f1e09d43da8af8833706dc04b820503361774163825d09aa045401b80690532066c22c8453040a045404b8037036e44743f690d904fd066e11a8205022a025c03481b703360dac1be833b229a0b1c12e828f02ee1ff402d8427043b2c8400184dd04390cee0cd836b040a045404b803700d206dc26a82c704ba0a663f680831642000c02d821d95de321a0cdc205022a025c01b80b9036e08e422d82c503361384562828f051a144c07784ef1362210c02b8427091209fc3f78bde8337081411c881b233e045404b80b900d206dc26a819b04ba08748a68827084e44d458b8b21000609fc2448aef160908760db80970172081440d819b022a00dc88e87ed010634243268b16833700dc21e83691e5a066c1918791077d081611a820480971a440258b7e840b06dc08c81031f9a3ccc04b821d08b20df410284ff05320cec14885790dcd0cee27081b7023204248778fcd1e660a2c8c782e70fba02142cd8609113d0a6610e8459087a025c1be8205036e046405c81031f9a3ccc82b880922aa3ea437988a505323242102cfcd0472081414d82750c42122c50a8fb7108209dc31d88e3069a1ed2102c1b70232042408190ef1e6602e419d8297040a08544178896840b0fdc2b2820486770ba40db8119021243bc7e68f33047220043c884c50afa0fdc19d860f0a760d741e6847086bb0d7455e84350a6226f221ac74914e90cee79d856508c60e2c1ae8844843b06dc8c285dd0bb2177c0db90ef023204247e68acb230a142427e821d06760a6c13a8a0a867706dc8c290ef067606dc08c81091f9a3ccc11c8a0b0f2223941fb899b14662a3c15a8470843b08740bb8318843b43bc10e833b852e073c3a9421d8dfa06dc08c81091f9a08e4055879107ee0cec4098c4d1a96048c7f387c304390cee4de90fd11ca3f9c2988a1e8177179405d420587ea22b20f5c66b072a0e9c3cd40bb9ef209da04dce57040637e204bc1b70136115422b80bb012e3e447c2823907da1c3c89f84130e4a41aa04dc1b70176026c04b8f9103d61afc3cb41eb84723e140db8f910176026c0f582d50676114404c809722f63f7411a84ff040a08543fe84cd02ee1e7c41487b8840b114426f81b71f2202ec8bd8fdd0136025c7c286cd04721204102861702ee145c08685ef09150efe2928434840b11441028517077d10d613b88a4840b08142fb86b6840b0c54102875f13110b5626f85d90bbe12bc27e855312b907ae11a878b08a211640db8f91017602648bd8fdd0136025c7c2823903d61ff426681770f3e455c414884683d706dc228845906d63e4405d80991a12026c7c2823903d62b142938607075907ae0db917b1fba3e447c286cd04721f3406783f703d60b542c942e5898a294a16ac8370abe19a401f82d5085907ae3e690bb086a1d647fd86390c7e191423e82e505d207aa3c5c2350676177c2ec85dd036e3e4405d809922f63f7404d80971f0a1b3411c881b0f161ff40bb9157108f183c1d6478b8f9a033c3c582568f9b1e4421c8f1513110cee0db80bb0136026404b917b1fba3e44366823908b60b148cf82350ffa206c82b87cd1e8e1e4478a833a905f15f430748218422315a0f5c933135227140f589b89037044c8db845a854312cc15048099e663f3443a879090033ccc7e680d70f211eee2f58dbe8dcf3edc12d468980c2034c16d87ba890308e42718f930901146603082db0d1228a219dc6e7040a0cea21dc51908751f9e3f3892905f226823ffd0d909091fbe6fe85448fcf0bdc17e895686771d6419d47cd858a320a3c5c9a708ed19ae335878a8f97157c1b8866888d311a444a42f393320bcc49347c7940e262417d89468f8b08ac54291468ea304343a845058a0a09da3e1c20316f51ed64348a1e8f373bb46f7826f1ce90cee4c5892112fe25d429f81ab06751e3e2f282e304ed1dce086858f0ef5164e2c989c484cf099c6e187731bb91e261018ce08f03213c8c94771874e1dc23bac3a718891dc61d48d00803b2efc00e4751a222170449e46e9a222))) (q (q (ReplayFast.packedGroup 6 0x19c00190dc84e3059c04041f397a23fdc53f418789c606c4138401d803a0fda0b9c1870646047a02ec05d02e5061e82381af064603cc16f818700b207bc0f980030a1a08f216fc0030022208a0c3c0f501da0c8c0998003002205a41e291b705c6061c17380f3035e000c00881ef1045061e099818705bd0b8e330834505c63c7c333432380060c8c1da80110bea126c1129046876b177c1da8003002208f42ec851487af31dc1378c6a877f0efc107820d198d0efe70b820b199d0ac61b681ef0496191432082b0870b0e142de43bd8ee2222a1bfc66510790dce28e87a886db006c00681ef0b410d8e20d859086bb09e4593435589c2446a19dc4db0052445a193c003064e39f41d2839507523a0473b84c719d50c9e6378e13007a372c6b28e7d09ba0ddc60c8e6686330de489342ef822e0bba179c00301da2c2a177c0030f490b9e001823c85c3138416a42dd82ee196427e850906310b5e31c8ae085ab181c2fd83cb156d09fe32a85cc84ef37441cf8dd8813300f404c421d8c3208562f485e7089d0816322864d08be24f406a4173a10605cc0e141eb90d608f20e3c19d15ad06de398840a8363196c27085f90a6a15843bb8ab6833f06c40338935033e24cc3178929068224b20cfc923125a24cc32e81bb033e0ccc49781b721de046408f8fcd0206115c3f58937026e071c498892707ce2f4c7ce892115b2162c15b8ea4836f24cc199892f036e248c49689330cba067c2e181c7124e0c845e98f9d12422244182858b056e249483f915a838f000c45f8441057206fe2728734836f460449b41b19266000c45f81b1126a418c1ef89288363000c1f088be833f07ac49b81c71252067c2218933066624ba0cfc19f126a151c4958239117e071c494853b0c8a24cc199892f077a06da0cfc19f03d624dc0e389290a7619148d087470e26000c45f81bf06962d7449783491e2624ca0cfc1c71252067c4958547126a0f8c0d8419f87b20f5c0cf41eba30224ca0e3c1c7126506fe49589330a8e24d431d853b0c8a3d6c8b68929125e110c8d087410eae17447fd892305de0adc4938bd3124106de7fd89228363000c45f419f926a08e445f4171a1060c9a0afcc9d1952080c64d4157a306157208dc3af0f4d03e67908ea307fa3a9a06ac63b01f1026601490fa80f3240c036896280ef103c3b3404b90f6141417982768007000c03c80ed01ea012c0cf8239013205dc06a80771126453486b837d012d035604c800300f203b407a804b0c8618f403b90e30c3902660258079000605947c240978bba02ea03cc04b033e3f7203bcf850097000c0db815f00f2012c07a81708097000c0af807700f2047c02581770d45012e001815f02d6055c025807700f206dc11c80ab0c5a3f0435186e1020a13240e784cd233e43648b880d50bba159414b84d50235012e0af8003012e05dc0b2804b023d025e001815f00ee01e40db80968097000c0af807700f206dc0258177012f16dc2ea86a3106602642c4404b8a1611641be815f036e1aec001807700f208e4055816502d63ccc35186e9062613340e7862d08aa1aec1b586d1012e1354025415f800606dc11c822f036203cc076917b1f22191c090815f037e467c16a83ac837f06dc8bd8121000606c407680f30c8e133411c8f91045e455c3cf817702be144422888290f720eb20d8c1b722f604620b8c0ed02e1057e0b4880b02bd066e31d86410c3505c617085891ea6202a041c10d22221e62001c00321ae020a05cc35509b1020e04181eb000606dc11c87e902421dac7d28103020e45ec1958f0d01720a2478f819b0a1213a43b9817083370b143bd40b9800606dc090810322f63c343f48f810ffe1dac19580b9051e167c11c83ed22e2300c0cd40b9800606dc090810322f63c343f48f810ffe0a4c0d881bf0fe6196443b8003036e3e041fd87e9024245ec0818f0d0ffe3e943fe805b0a8202e20d8c003036e048411a810322f63c343f48f810ffe041c3b58239233e0b1430087fd01aa016c0d888b314b6226c2988fc283d7000c08f4083836e000c090917b09fe047c01b876b06d21fa41bf8873010607ac1b24083800613fc0db812106fe21cc3b5917b023e0da428582350fd2020c14781770ffa07ae10a8b16810706dc001812122f61dac08f83690fd20cac7d28293231e020c17387dd162d066e77e885f136505f6278836682370dcc40e40bb858a415a05cc40b151d012e0258a14812f43bc06a8564812332641b88eda80a71bf4029809106ee2b6a048c8f504de0db472f405391d22902001c09700060244229845100a502460db80970172000c876809106d20454117909509960b5c0b88003012e08bc57984bd21da02e404881b7022a0164834832b017611541b0914c8177116c0488097000643b405c81b7022a0cac1be914c8123046c11a8091012e000c02c8a9721da08bc265849a8123025c0018059012225240db8a97069a43b405c80bb02fa0a6c1fc8059052206dc08c8103053615e4799825b05ba2b3412e8a9721da08e4055822f212a2bcc25e85c103860d7430383ab0efe22d43d691410b260bec1c48d43041a325c2e78e2e82fb02ec04b8003036e3f3479980b9045e2bcc27a84c501ad02ee04b8003017608bc28d40bb836e000c04b805921063ccc54b90ed13ea02ec04b80030122) (ReplayFast.packedGroup 6 0x165c2ce8003002203520dac219036a20121f5c225221d03562a1823c817f05dc2cb859d0cb2175c00180bf0bf6070c402854303d502fe0bb84fd01a9000600080be87970004336439f8c1217f40e1416d82da18545cf436f95ea25b21a7c2a909e10d1e189829a82df06bc7e6816e843b196410e431d91a226cc1f189c4859b17b482941c58ace0fb48b841a382ca0b320bfd11109be104c1b9849a81b7200c26384151b3102f600188d0808720c40c1882c800b13841e584ce80030014313804306fa000403dc4e109de177402bc0670a25015605e8786800b1edc3f1800508220de40e2404382fe1b3a002c0db0fca0014001804300ae063c2204043800a000c00880d1006e05fc02a802500861b3a02bc0050006068c0cb805700f5068e00085770a4a3efa06dc0db0f6e00d40d186fa838b124437f831c834712441fe8447091e124439187270e2a1c041f584ab068d05fe3f1834f0e1219f41b8910a82f33fdc3b040db86f21f8a002c79d06de0004308817e8003113437780010f0a109c3ce87b702f21bec1cf876f08ca133487a87c9098a080c7e287e5038a1abc38181a301b60e7c3b790f5098a00120d1c39f0ede11947c584630996189c5e487e282f3123c1cf81a30ede43dc3f240db8282059c3f2817901b61f5a226c0010f0a0ebc3ef444b82ca0bba213c00106df0ecc3c2400183d200043ce83a10edd06261b78a8e82ff1e741d887de80d3112c331839a8003000c2b380690a5e07a404080010c66123c0bf81890c563fdc8128acf0d0e245a1eccff706a50d3e2498491007e0dc41a7424984921cca16cc529093507de0fb82d9093212f4262810710690f061d98dd886bf0d9c1e085248697353411e432d8006031a146c567068904fe0d68f7a80c7018c8c089e880c704fc2878062827f0b9c0318a2113d1018e4f4806313da04fc4ec800311a627744f1808f0caa3fdc49c83d9106225da09fc13f089a279403189e313ba27b41a5823713d504fe031813f13d9085e061868e827f278c4ee80031f2a2d8c4ec832d13d60d2c15c89e5084e273a031c063087a29544f4406393d2018c03389ea80c7277403189d9027e3e74188821713ca0c144bb800311a624e403681a91f3a0ba41f189d3025214c42ac87470d3617040a2421793da3e7418289390006234c4bb806d05d206a44e483e30ca6274c09485310ab21d043a3873f0eae1a6c35e90c5028a0a1410b413f861e3e72031c00311a627741f189ed036a06fc15d82b9037627244e781070666459479980f701de16343148063021e207c1af824b051a0a24114813e80c703dc0da80ef0b1a2214031854c877f0efc65641878c2605dc0c345c78c4222bc30c43b582be08241078d3284db0ed42e342138fb6084c17f826d064d084e13782128b8f236c5018a0d09622822196c9d913d6278c19688d28357067c0d581a91191170606e85ca88d311a41d483b31c4911a666783a719950b8e0cc846916ae131449f41c785c6071a2dec2e3107d035617180d4830f0b8c0c3434585c60d122adc2e30ab50b5617182d485c30b8c17041b185c606c20b8c2e302e105f6171817c81070b8c04145b785c61a2228cc2e30a310da617183688b230b8c3a6407f85c601fa12fc2e304bd0fee17183fa892f0b8c24b413f85c604fa0acc2e302b104961718124880f0b8c203458985c628a22bfc2e3159515f6171899c81a70b8c069456585c61f62291c2e30a45149e17185268abf0b8c440455385c6183a2a5c2e30f41150617187bc8a770b8c3c1452d85c61de2061c2e301850a8e17182a2894f0b8c253449b85c6126a24cc2e309311256171849488fb0b8c23e43cb85c60f2a1ccc2e30731149617186e086b70b8c1ad433d85c60cf2154c2e30551032e17180ca83870b8c0e141a585c6069220bc4390ca1105620b84148a3b09ec17f451b801a1c5a011c54b0045145e41c8c948a2b166c2d184ce8a1b2394873866a8a0b103c20882fe895f0b8c2ed85d709fa12bc009411b82363b8c1ce8ef489e30b8c4484415882a0bfa273c4e71af60e9c6bb44e79aee159c1ca8f6b1ae9136e001871c88d71f9c4c08a0305f6250a108c46b0422378c1078ec68423082c1088e0888d73304698820d1a0501d603a846b033d13661d98ec288ff11fc35044d789ae2bba269c00311ad10962128b348997109426544cd88ca139a265c98d00362f1a263c41b1006105c783448190ba37da233cd8f0a5a34f2124c2490d890b6688782d8888730e44108c5e838f1c2c24c8851221e071c0e1438f807e42fa02fc05f0b1a0e3a06dc48701b50d4e001808083fb000c62441a3850a134c2b6840906a61c540fe4019802a006202ec1a300b90bbe17182ee863300ac18c411b874e046a220c2e30b8d073600181cc86570b8c19541c78c8a071a04fc54b013d01ee01b807b086b0574171857e808f06bc023440789c22942190c3b3080d0b6619082d88033006436e443189de465a1ffcf0b07fd0f561f083d51511109e5568bbe87f30e9c1d283951dd50a9628582a4877706bc1dd409b81363be21dac8db00da250a17fc2ff1b420e9c6c842ff9b22000c1d48395074a32ac6c48d9f05fe0202130c261064d0d1626f913f0e4a144a191ca85234e1f12156cc9706e23b62087c10f05590b360b3862081ab411406a82cc85c7)) (q (ReplayFast.packedGroup 6 0x11c31880671fee29a400188f315020f8c1898a0702e6011c8db850c826b011c7fb813505d20554503817b0e5e1bac0b781731496081453f8487153d08167b29081047e3f8c516416f808e05bc7fb8a83026a18547fb8a7502aa281c2c58205026905ee7fb8155140e29d409a817b1506162c0b48615040b185c123417b9fee04d41858a4b14ea011c0b78ff708f2121c53f874508c229ec1f2875c82d3011c0b74155862604d6023885481f3011c08f40f58e421a14210818502f602d2079c55104bd028e130812d070609941c9406589320aca023c0f51fee019c023851101463c6c848820501e606bc16f8003070a027c35d876b01ea3fdc0088add22e20f344438065040e01642174065879a221c0b4816502aa08940328f31026a03e455e8aa713ce29d2102c3cd088105561e6883681474244051415389022622051c047022a0df4051812180ce0b9a051c0030022028c21940ed91d23d5204bc4d919f9011e0d7809701da03cc033834f0b0e14942a5834d05be011c0b28169013e45c41d64047869e027c86c80f5008e121c6128d4d071645c48ba4047869e011c10284b2812f019c07a81af000600440cb815502a6048404b86b502fe188217bc2f905ee067a25ec2610ed10d66088835887f30fe408d4105820a04621eac3df07a912ce00684b2891f0664247432783320c9a25dc527099d011e78e8046837f0f8c0df44b58a0a1f4a247c18d0b6d0c9e0c6851885ab0b5413a42ff84ca09f469a426385fe0c9c1318212825b04b4130848f198111fe1f0853d011e11fc312864888870f842464419883210040a281810841082e058867e82db05b4221820f041631fa259c01b00b21682240c48110b6083482d42a3817e0a8a255d143140d09e61398278894709f413d8d448943081c2e4885e89333f6c2dc8a5289270dac3ff449186623e6c40c448f84ca32c2154c6630a120aa40ca44638ac6001222dc2611481113601a86d2880f13f420340b19f0e1b8c05844478a3e15aa212c00316850e962128c73074a31c2212c06918ea0e9c638436586fa10920a8c5df06aa176442540cb929210e2012c1771fa201640a8815d06ca009427a822301950c6618c8bc884f3139c648827904c636f218cc7050cfa0c62209c4ef08250fee26484bb0a710fce0378071033d096600d836d04b1015e26f805680d3159c03442298c2e184400fc003003d080619f895a80d3000c034839d0a2201a630886170402182c2ff835b09be015c2e1822907e6159c034800304ea0a6c0d043f383fe3a7c7d185948453182c2ff835b09be015c114849b0ac24352114c60b0bfe0d6c26f8057040218443f9839b07f601a44598a8e8403182c2ff836b0452137c1004229845208e62b0917284530dac30585ff06b6137c30b8177094e126c29685b30882147c21888a680d3111c30b8ff70c2208a403485ff0472159c040810d22e60fcc24d8441116601d41bc8c3c888f185c7ce8ff702ee137c11c80810e3a33b42a2853722e2163c81b819907d908e62ff861702ee08e4086880d0936300a0e3c65f060a071a220c8a10ace3dac482442786f201da209c37d08550f5e1eb8c5488232aec095882c806700d401943b5897a12d402b407d80fa2362100c35b00ad057e1da815f1a8a08046ab43ff80061d921fec2891905098613d82608777159c26f865d2166163c8b883bb16b6128c0c883ed8d4a08f21ddc65d2166159c288839d8c22185c00f438580ce08f21aac5f509350aae5858f390b4107fe6b581ff1aa20ea464f8395074a0d4c6b48b6b1add07fe69b835503fe0aac6b343558752327c1aa83a71ae10d5662583771a6e0e541d28d691ade147c30b90f50c2211c413a8a2681cf000c00884b3097a039a16cc06706a90aae15580671ed6185c6b4839d1add0b561688212855735c41d38d6a805f00bc01580351871074e15580d303a50aae62a8bb1188d0a8e008821c8517196405f839a816304a40f380b0839f06e444c41c387ee044c7ae41b385b2113a0b6cc451872083461f4159835e4612099d01f08b5034e13c851c802f0fac23e801b002e034a097c54b0071007630980030c2a00741d640d58af20a2c2d2401d8516003c06a8b0b1e1a0c1403382d1047a2a144d586150c1217f40998541012e1284242801d025d04ce14585790a22415a097ca8f1416257c07183fe81ab15e4145800f16160962054ceef1bee3a741ae8d8e813b089c054809c801f035418585790626096457a800e802f088c0fa400f81aa0c2c51785790626185412c800f002e073c1dd40d58af203542d1813304b204bc5178af50f5502a62a380a8826704cc82380d50b4612d40d78fe90c5221d206ac06702b2181c06a41599f9202fc84440d583d63ddc06a85fb0386424411e816d0af202fc2d280d5039e07ac57a8159065e096c0f882d482b3073c1c282ab013e056411180a7071a1f020b6c0bf0af2169418b816d22c903562bc863b01aa06d40d9823c83d717e430281eb03860a8c27190d4869f000c84941eb83d618443098fc883d715cc27185a5017f167405f85f90c2605dc0f585350b620a8a0f5c6590b3e02fc2fc834f0b2e16740da81ea81ab08e40088542817f02fc2ce859707da06d406a41eb800607aa1f6c59f017e17f432c834e869b002c00a82de86970d341a540d58622) (ReplayFast.packedGroup 6 0x4c2919174800b028400c80051f4a000c00884e109fe3e0c824876b02ee06e40238bd31f7a197c042861508e6012c2b9869f06d200342be80d8809714440028bd320ad001605080050b36011c00180110032019c152876b00963f441f6404b800a0064001801109c213fc3b5859b054a05dc033838507da06d47e98f310f2d001600285110142011c00180110032138487280c702ee0c5c82f8dfd102a10dc066804b012e41841e6842f110d033602382c6818f00647d2400580323e9400180a1008e0a3c30485fd06b6031c0088385062a08940f88004818f144427080d501420a3c052c0470f2101ee2d5807a8143006408f407b84fe03ac07440198006031c0848019018e0b6427584c30bba0ed4170804702ea02847bf80c705b213b403d85dd1fee40941b78e5281430b6427584c30bba0ed425f82e100f6138449f80a1014a058c0788ac48033031c16c85dd0542061c27584c3076a12fc170807b09c2036c03380191efe033200cc12f0bd611d423787bb033204ec7e68019110904be097821f07561eb2097c70d0cba1294099818f08761664869829081b7031c16c84eb00f6019c3d9834a819b1774063818705b213ac26183b501970b841d640c789c20df4001801108aa031c30880cd1a9a036c17181670c2a122c2fd860708ca178c1ad8005099e14541e1857901020e1421680cb22b204bc34f82791311059e1be8003019a3534848838481b70df40668d4d018e1154001801109c227cc55a83c90aee06641a78792819b000c063861108aa0df41b580cd190e45d430a80670eca036c00781671926099c325884881b7031c06680030c2202048ba40cd8006031c2ee80db010203320aac64b009d046e33a86770d661aa40ee84c0819b177400180c70c221154033876501b61854181860709fe033400884e1077a046c28a84bb045a012a08dc0c70c2a18443c08f7106fa0dac2ee905f04ba11a4325842d22960fcc26b8d1c81b71854243838b1f16064c82f403f807e0022063c003018e00440d88503075a187c27b80810626036c0f540c78006031c00884e102ee13fc1d680850c6a0202063c003070a000c0bb83ad08aa0df46a6876502363dfc02d80cd075a00441f68081018e06742ea40db8bba417a068c1b70816034406d414b8612223209ac1350a2202fa09ac05314ea04ac4868967065e26f2081c1e50595014e8c0886b12ce0f140dc866523022f4c43784fd0282041409a8459142a2a3c22c801102aa46dc1b3810320fe0424029410388b246dc084811902e6040c12941058ec2041209ac01102aa05042888135010201d410f848b0756346a09ac1410bd60d6c524808100ea087c68c81891a0904ae55e9181157a082c560812b14ee195482a814b12d2000c487847909061042095c14b12d204ac09a4155840e1444060414b9fee2af2095c20b157a11e45e98a1705fa000c487806f09062aec095814b07be2884548414b8006243c0d4814b0d321a0c8188154826b082c5e98a1705fa000c487806f03520a8c3d9822d060a018c09a8a568547000c48783df157a3f3c548428b808e3f020b7c35102dd08f622a83ba83d715a4231415b83a6034c737827d06e234ea05fc0bf00ce043405f8011042a040407c40bf808e03e443582a3090e019c21e80bf0cb20b340f5828b0e860d1c22981af047a46dc23d82dd02b6180c0b5855f129e42ea145c06703d63fdc05f834711ca3a7450f8531131107ae7fb8067043d030632c845301821d7414585750aee1674203880f171e1d8408f40c381860d7a0bbc00302ee07ac040417782ee08e427f86110006004428a851f115508e611c8177830e184c0bb84ae847308e4288860509e10d1636582be82ff137c86a817e86870e741a2429982263fec31c85b50265072e0e580671479072e1fa829900061f3c0e58ff707120cbe5ea86f70e7614c41f085588533072c00187cf14f2194c1fa8ff705320e2403181a905ff023429f83a28533000c3e7906105320f8c0e5853100061f3c0e58ff7071201b40d48a2b0ab21d043a3871f0d0a02d4047833314de29cc53e91bd20190be6466820a85e31b1c54642df8706083c3c442d59186095214ac25d0e9509a60bb858084c713bc02b40fb819e011c07d42138eea3dc2105c9c50cba3d6c4df83411369081e32c859f0ae90816520845b132d07ce19a823c82e705cc109417b810222aa0b7c16f078d05ce131827b05fd05be008810d101905561168062826b0234105903082130b6427684eb073d0406406849a800f3fdc4d48ff7026a06bc0238f33000e05541e68a07150628b42d5811f1f8210f4081810914f60404845915505a904065038a4b05e204020aac047000645941898fc70536003c4a941019496281c08084ab0db21b5439086e5084242041f281f2800f3fdc09a81af008e461407c81551fee26a40038a07026a2a0c53a858b087a06bc0238f33079a28b42d58067150214c436d90230eb505567fb800311e60f840a8c0671501001e0238ff7000626a453a8fcd04ba0dac09a88f30282019c540815107c214c454a8467191e37dc1a1800718310546001839d0f2904d60aa804700063fdc479816f14d2019c54083e302e604d44d491b702a246ec086832f017e0a541348a0682a3011c00180110902047c02c8a9702a105be023863082ab)))) (q (q (q (ReplayFast.packedGroup 6 0xa46001833e851f0044227427f800615ba13cc00315e909b600884fa84d300442d842678006141a131c00316dd097e00190a0846b000c3c6423180062372117c00311d9083600188ea840f00442674203800623520fbc003123907be00188f883db000c47741c18006232a0bfc00311f9056600188f68297000c47f413780062452099c00311f50496001891a8237000c46f410b8006239a082c003120503ce001890c81bf000c46240db80062302061c003123d02de00188f28023000c00840b382560f7438840ab80ce01ba04acc7d012a0e9c63f409598fa159c1ca8f6b18f5024e757826f1cc900c61c182df006101be0379181154101be0ac8961012601bc535409382b225840958aa11f3a0ba44da8003120206a45e98a0d045a277c0468233149a02c434985708117422c185800f0c4102261fd817e8107214c6474025806e0092040c1b903ed0156168801680932a1c202841b1b1501066fa88a90ce100e60338cef000a347c65c84dd04f600e40558c41009200f46654039988232e426e844d000a347c13d81d70d5a1b7c39b86af0e0602245e48d051a3200e415f808119960a7c1358ce4807332e426e844d000a347c13d81d70d5e1c0c5e48d19011234141be80390d4e1acc2e182b904c601045e48d1919720224682835d1a2e3df426583ac807300e465c84dd089a001468f827b0582172468c8c41011234141be8cb9000a347c13d84dd089a075c35686df057a0a740448d0519960a7c67282c10b861bb416282631a3a024c67c83fd011500e60028d1f19721374226827b06520b042e48d1903ae1ab436f82bd053a170c00886ed010631040448d0506fa104c13184ef19960b1468e829f19ca024c67c81f307fa02dc6518039024a106c02a409385d20834099408381063464049840f000a347a049cd19197231041bc8221199502261b8838e8107020c04485c3197213746208cef0032104c2ec85df1a3e332c224827b06761ab439b86df0102086c1b28ce501e62a12044c219010631041168cb919de00641be8d1f058a332c19d803d0d4e1acc0ef829d0112022e651841b0395022686d82a70395020e6828cb909ba00646778d1f1882332c13d837115dd01066518ccb00ce347c0208d0506fa0b1486d8d17054e07b2040cd1f1a2e0a9c575406f954201bc17d820a80df02048968003120201bc602900713be023c0418a88810f000c8c0821e80f3012c03c40839a9a188c0dd8a8505d63ecc09e80950185015e090804b876a001c02581071ff61ebc11d86452145012e003822f02260974033829d001a0054158808721b2020c4d9810701ce3fec14580570c8a0aac226804b02360552043c00700f2042c0838ffb03761914043800d0ab61682043cffb0c8a041c11d808b034d01e627c8ff708d62274003811303763fdc08280891fb60fdc7fd86450006019c04980b301b608ac043819901be0aec03c8a8a81bf23bc53589570f46298453181ef07b602d434081370d2a421453340db800e3f6c19382230c5101e615d8903154a01e425840b3814e2a14193862881273fdc00180671a9a09b2045c3b503f502261b384f31ff5020e0018507172902060408ff70cba000c80f89031182120c32a88fd0636232a040cff70cba019c80f848307c244b44b08a9d0636082a003c0030eda001c04083e101050206003808102b21172040c0070282000c06d80891136020417d8cf88113022c00380030eda185444d806d0112052a041c0670b09001e0ac800713ae08c45358083011741542d340838b4e001c4eb80030eda197424181cb01b6268453381bb12ae15540018531010211fc530855101260ccc0418a6507ce3492003c00700ce29aa003c0071342000c3b6808d03de14fc53686530745022615c808911360d5c00182fb05da252c51180470bda46c4845800f029d022615c882b0caa000c3b681ad0662401c37c81830112022c34d8685016600ac00485a71fee252c0e580df0289052e1ab80030eda29b410185670462226c4f0820717c21a140e0814b149d081e001820700f1080e0018203040e01e444d42038406081e7fb85a6840729b48968aa500061db40d6887f12c6226c5ea82fb1062174c37c81830112022c015869b028a002406f81ca83df06a40d6895682b33fdc023815883d7239c1f18a4483d300140b941e5800600140f485671b8607ac0f282931e2a1aaa0f2cdc31b82185c0f241eb83d619740f78617203d07be32e84df04d246041a141eb9b86370427684eb094e07961cb8dc6826b000c09a41dd835e14ec2bf41b78006126c0088214836334fc0698470832700f4325837d1c45048e0028122831f0bdc3e3418983de05c20c3ca5b07e2083c05c405980b204ba029c23500a505de02382ee81e303c4620417580063ce20b3c8110a95058e1798f5282770ff4102413385860b52097c003201104263a783ac81e3316c1078c8e81d726a48c584e5138d01a68ac806910f10186030854a81d30a6c14b83010d71036e3b6806f08ba255a06cc4b900a50356112825e819b14ac35240cb86fa3532063cdc504ca381a050c3c11965025e2408af310cd021645a805b22b1012e6478c5b041e080c7b68c40800b006408f80050027011c1a94005800a000c00884e100ce004c1da90e902ee032a009c5d70bb605dc27e80030022) (ReplayFast.packedGroup 6 0x186a0d1ccf31a6232fc6958c4504f6109a0c6cfdb1ff60074715415394aa19747ad8ff702a6068c199901f0006120c1a980050319068e7fb812b07b207bc1ee81a283df04ac32e827707c23d6c0f7427787b23fdc0d1c075007106361d69175093e05a417e8495098a0e420b4c3210a65054e32e9181058e407a050c0a104ee0ebc87b8dd681174244002808b01a20aa40a984870e0e45241c5838d12320a320a9c08b01a23e248238169057609e47c58f4502a5022e5b5808b1f65054e8458fb303463fdc154818d03fa17940f58152831b3fdc1548621169638ac188818d024212a41e688ac857308f40e2c16f02ca071215ac02701ca1a2c7a842b18af608c209dc4b702762392153c21902410a8643082fb10b101be1f181f680cf019c037420180ce0802053c067014d036603380d88257019c09541f380ce07ca14cc06705c5082e033820a84cf019c170425f80ce1242128c067069d087e03382be8167019c059420780ce0b12098c067026107b6033821e83d7019c15341bb80ce0ffa0bfc067054105f6033859282f3019c87c415780ce12220a3c06704bd04e60338ab08267019c564412580ce25c2088c06714890416033812481b7019c52e40c380ce22c205dc06715a5022606984a31c1101fe088830280fb03e408d406f84160b8c4d683db0381017e14281fe80470ecc01c400380ce295482a805f02f210f48c0833301ba3fdc23c807f0006120c03e802300de0ac41f0858b0209008e01183dd07be162c061407d811202ec03e408980de0ac41f080db026605fc1f3841d0e321c6c394869d0e8a0ce4106823303d901f686c807c80ff0224241817700723fdc26d81bb022a01fc0bb803900be05e41998f71076643647ac408982ee4604163917480bf2954044817708ae03bc07b83b5058e017c8ba408994aa022452a801908ae045407780f705320ed419981bb00ce0b1439681210f5e06940a382931186123c09c83230391051e4088b4b034d04d6036869b01ea10242008146819b055c09a40a7814e188c55c8267019a142c10382510571055e8308a06826b280c1a08a04810f0dac17c845705ce068405f811b004a059417480050cb21764033831b0c06154c04382b50bb2114c09a815b08ae218c2a88ffb13a229140f58156826b0dac3b0817d00fa09ec37e408782ca0be41b5845308ae00940d08067026a0b74071831b0c0602fc32c81ff0ec205f40438f54863702fc00286590b8d0876002821c85f3001432c839b06d602fc08f876109250b9e17383e302a10b9e0d082dd14ea038c2298a7b017e046c12e843d004a059417480050cb2171c4d491b708f201b4516814d0d2e1a6438f8683201a403c818834914e235344ed42dd817e257c1a089668343116405f81b705ba06844a3865905ce009400280bf0b8e11e4021823780ce287a021c231140e195c02141a185ba06dc22c80bf02ca08dc18281a1045a272c4a382311402123450f42e780ce068216ec989036f116413681b7068226ca0dbc16506120c3c22c8025000a087403381b705ba0fac1738551091242ea16ec1fd02c909b60338134831b001432c826d0c310596002816505b901467de8051031a4162029c23700a50bde2288f82847b08f401242c78ace0bda0d1c2a903450aee154850083cb07946e4408b81160aa67fb80248523103420c428d80ce0b1a138c0250f2d02c617a80b084732b6c1eb4229835202f208dc2910235080632a8ad28237046c100417b87ee34fa059c2f9016601ba0b7c6170c1a407c012401f804a415400f828d02cb009422b8100803f08e426f85670a22007c30b8025088e3fdc0bd410d88621212080c025000a159c1dd8f9505ce071427487f30552148424e86a4818f110425e80c6814b3e9405240d1950a0482012c0250ace0344086911102de137c7b582bb020205920b7c56706a64244173801309be18b455440898ace0222068c5670112009626f8567021a001429c851f004a087c1ff8511045205bc068831a804b159c29c851f21aa44440128005007209c432c839b0a2246541b080bf090a136a138c0250ace14e428f81c502cb08a445540258ace0d4c84882e7065a09e4002811f02ca0094138803708be168218dc56702560f8407940118a9e004218bced5083635fa185ce2708363522181c56522390bf68ba910507590bee1d3886080bf2d5c02f854a8487119412184c516ae0e442a5421384260ea47b841599486324a08dc1ad01bd02ce1ea83d302b1008e1ef83dd0235000e00180b280230044011408b8006022a012c0030049036600180d885f3000c1e840c1802203020b7c00302dd0bde0018342842b004410a40bf800602fa176c003070d0406008810082f7000c0bd41f3800607ca175c0030fa9072600881c885c7000c17c42e18006105a16cc003155d07ae00181ea85530044154420180060802166c003201506560088194859700441aa42ab80060aaa163c00307d90276001809c801f000c00741b3802206ca0d5c00303550b0e00185ba8583000c214421d8022087203ac00300e90afe001831c80bf004402f42a580220a92138c00304e10af60088884857700441b942b980222052098c0030261068600181a0843f000c10f42b180061ce2153c0030d550a8e0018fae8543000c361429f80062caa14ec0110a59)) (q (ReplayFast.packedGroup 6 0x334028804f150a054c037401b808a006c00080050022170c1da8207004e088c010804f04720ddc102404f844a0b4412c81fa8043000414a8f15009e014200dc01b02a60082027c2db0a95006e00d804582ba009a00dc0110b860ed411188110a9600442e183b5044a088c0028207004e03340a7867303f6006c12d80f5079e0ae4059803907663f9a013c22d004d00be1878000804f009c0a981ed015600442e18079005e1cd437b873b013a1562017c1530295009e0a98a6880430ae40f68866802300448c08026802f06240f882688023013c0908045004e005c0088001010e030432c8005042a0c5427e8509004205e41cc80ec80432a142a881f10539004602780050022009c8db8121002e0ae426a802f052e047c2ef85d908a6035419183f701a201740bc8371152a026c23380211d9d00be00282b909aa013c12e802702420864022828900aa00bc0d084410a2e01840eb86ad0dbe020c10d8e2d041e3332041c2b91cfe083c67340619b4a062c01e80608023013c0138121002e0ae421e8011023a08ac08f81cd06f20dd40784061868a077a02ec04f002e0ae406881790105015614f844b0fe612ca027c055009e03140ae801680ab00140278045004e199402a85d902e201740304055804e19941cd87f3002e08b4385810c809f001401391b7008a0334013804f061a0c0419a8665002e0ae407480d900aa0674209849707d60d4c3e54055808a0cd408c404f808a009c0008173009e065c2248ff0809f009c02283350cca00040b98055002e46040378a85009e160c056406f82f22392027c045066a009c332800102e6015400b82b909fa01bc06b8589034a0dfc027842b0f9501be147819d08923d7412b825501b20b342a482ca808b03940378027002e00141e28051026a1fcc0908037019e0aac2c385a1008a1212072c0e500df009c00b82b90872219c0b6837b00de1ac2072c00502ee0142037c005078a177c0908135044a0cf40d940598446011402c4027802e0ae4013812102a601bc072810f0446001402881cd10cd043e15c848081cb005c0a9806f004e048415c810f02ce18b4002820701ca08ac3228b4b11ca42ec7fd800102d644ec44b40e5802e009c0a9806f021e059c00280cd040e0ed4090822505a22d440fd8259062603920b3c121008e0bbc1da815d0446059a0aec2b915c5043e00b815300de009c09082b9023e057424287f1021e40020aec11f02a6005c03780f90ed60734072413f8612000209ec2b900a20bbc08b84390446156c0d281fb027a44f409ac2931e2a0002022c15d086a0114195410f884a0a7c542882481ff0ae43d8883a81eb044c19190d9002a193c08740e58072054c15140bf8b7a0332013c22d004d01be03780ba804f054c0fb801702a642444f880bb00de0a8c4b981a9091a40c452f867f060a009a00bc153154602fc00b409384c2024a044c0cd0c5a164200bcaa305720014044822d0cca0f140f980e5049a12b4000801701ea031489d8173236e094a00bc001057212b40f981c7002e055c10240f580020ae404f883705be1d8c13d802f158e15b420281f881cb07cc15c824d095a000402f80c50a3646dc0fa80a3a0fe027e051883681132a8c0b281211546142400280e50572022407a8659036e17841cd81950b5e027c7df827f030e09b207ac1b7023d022655182150112027629880aa81130c5400080050572017c0448dd91b4e317c70482650632079470282d309361d8428d809d0a95022615c800100be0224757826113ea033c7a980308113000415c827b04de39944fa80cf1ea620da02fc0891bb2017c75740e595460ae410e40cd852e05cc00040c5808e0bcc5e98f0c815b06c402940a7800a014613a829b0001013e0a9865f060a17b4012861b06a6003c84540438d8241d2000c1530002013c021804700a20f34043c511017d01460d78f328087262402780cd046206b411b865700a20ba419886f90d3600040f58025128e0ac4021883108f2060c0a280dd023e06840c683cc80a300040278989046e07ac0128165079a3f6c7fd82d7208a003c23c8043128d013e13c82312122251c0d4898905620ca411b81eb2062406433f8a010aae009e7c385ed00a1000611b81eb0462021c4e5853f011a00040668657035a421c7ab813f04122622000c0a7023e06841d280a70372046407e8087046e272c29f82310e5627ec3168fcd0a4a286c2d68249007a023408f843d03fe009c0f58a0f01fe013c33c82a90d1a09140728bb7018a000436c80ad01e903fe61885d0810f08b41188237019a1cd437c86850dea1c7c053811f087a07fc1d281eb1312021c50781bf1416114450d8a150b5242ac20481350842107c07f82b4814f08dc0f582310576033439a86f70e76029c2ae89ca814f08c411b82bb019a1cd437a871f010e283c023818f057e28446a691b5014e0d2416785f2857f08c411b8653128e07ac047883113110aee0238947055308b411b81eb0462272c4c4848d046628020c7c087141e063c1548441008e07ac4c48177056233ba154c43d1f0619ba0c7c231008e251c0d480dd046e07ac06686570e6a1be434d8989031e0ac47f78830810f1444154808701990aa650581cf14360684220843f04d9021e1188a0b0652021a13cc22d139509de194812083d7054c0f541ef902e) (ReplayFast.packedGroup 6 0x22cc120403d85120b4417281fa801700f4089801f051203ec005800301a206f201ec033003e0a24001820714a60b44090876b205e3fea019c01f0512000c06780050fe646dc32c8476803f047c00c811f02de007c01e84d5006600fc0908219008211541be80091a9a0754338817d0d4e0c5c7cb830a808302ac01d8671038210541f081fd008100f600f803d007f42441a9403d86d600f401f88e5000100fe00f812103fa0fe402d86730c6e069a00fc2b9003e0dac024803f00da19c40e980d300be083c1108cc4809313741b580330012075433886af0e0601ac084804880d71efc1b18148803f01ac12e80d3003e07fc02f8285076633d2036c03f0ecd01ae08f81c500da1d9c03583ac80db0eb40368023874e008a036d17504260ddc7f384cb0151012602483a90a6501ae8ba874f02d100fe25a83b312150076038806b007e0484002806d003a2a1431186731f6604b409f401d804a0014038801d001201b40d1851104e2009e0128027028e4002038c14106a501ae002805102820094036801d000a00fc0cd8121001201ac259812e80d7084435883bf063205b201fc01d007308b40314031845a016200ec06d007600c401f87b300760c3c00e800100720314335403f80da00c401d8025004200e432f803f061e000406288e4807f186c2f48096806300ec3d98141004a00ec0ab806b004216fc002830f000200fc038913b019e00c2038c65f08fa094c3228ffa80d700142564067843e03aa007c0bd17a626a41058165001e0c9439a86f90d0a1bd436b8995024206b44e38025047e2edc813818501fa270c145819f0de6093c03381d90369019e1b681a70f5e0b6c033854b057a11041ac888e80cf07fc08f814308a2087c05a400f97a6009408382b31fb6134416b800f0de5018e510802503720bdc28887b317a608cc027808100c6221c03380050111019e000800320fe001406340638002013c004811f018a0014051405982a609dc4ed87b304ee276c182805880c30ae4777405980b2054c4bc405997a606e402c805d820e019408c405982a6017402c820313e2424449d806d03522f4c00089d1050e018a02cc5c300b101760a989d480b3144400840558882000c0ff404f8e5601360018f66808b000451b800300a100f601d8067007a19cc068403d86d600ec09086230531000e01e8003008e05dc0f6803900ea136c15c8001000a0814076826b05061fd413d846c807b002422a81770262011c1608038802b0d041b58003007a0ae43d980050ebe000400a836b057a02140e580e71036044c1b38484802b00f40238015025e00e41a08074807b0dac3d9803b02a6087a01dc0210241006e22280f28013006c01d803d02420ae4002800905ae014409a8ffb022a0b54262813c801300f4090803b213a11541748045001205fc1a980388077115401e8121000a0df46a6801b009a0ba41848045001200040bf803b05de00e2026c2b900a20bbc08a843903e204f2018c2b90062057c13e8836807f0ae406680c5013d00f622a8511007e013409482f5045a42445e98001009e27c4131803d05462afc05880e3076d013e1168bd30f6600141198081007e0134848800106a6013c2c5812b00c6110c079404f857200c2026c233007e08b406d822f14be27540d4865305fd00fe848803f0466255201fd091024a08b449d8531024a037c83a8f870e7a14444b986530ea900f60d4845903ed006e00d803f04a1006e01e801b04a100f6023808b06d60ae48a28c8702b20a84091803d183222d201fc0210116188c0a981ba807700144724009823601140908021087a013c02c803f016e11642288657066207dc09b86f50df21bc42d4871f0d361b8c00482910076076a004c0b706621be434d81f70592053409380e1001100fe02c811b0242008401f84591506194c02a804d14e214f41d14055811e0134538403f80b2011408d804f0242008421e84b10cae0cc437a86f90e3e1a6c026845908a22acc55585a9007e060c0c2882d0806051201fc5a91112046c19886f90d361bd43ab871f05723fe401f847905220ee402a8a3880b3011408d804f0242008421e82b9020a0544061845908a2097c10080bb02661bd437c85a90e3e1d5c34d804d0272023c7fc803f08f20a441dc811100ab3fec0c69044807f0fa4090802106d620b40a68181024e038401f8422809f04ac02680f314ea12c4553404d8242032c01040458242008422a82c302420084022806d08aa11641518451087a04dc08d806d00e601ac004c5a9024200841b58105016e08d47cd86f50de21c7c37183e900120e9401dc2eb1ff619141768fdb047e041c11d81a7020608ba004c009009a00ec211404582420084038845501bd009e01888370b923372010c045004200442e183b5045a006c01382b91e5612143f880ff01ea083c01c81cb088a0ddc28b4045804200442e183b5000a01142128b5105a20332022ca850036009c022822b0332064410b8484808b2a14010801b004e089c242868f00fe0c8a010c01b00220ae400280210d6210bc2e4821080430044013801b0042001402880590909008600282b910be0e04250837b0135006e00d8021008a00140bb829a808b006c1a9801b02c20084183844b0022170c1038005122218b405f4021803605dc00280110b860ed41038001004e))) (q (q (ReplayFast.packedGroup 5 0x9742c8406b90ae0162034c0071b01019e12e87f880c709744fa406184ba134a02fc0071e55016e00386fc80ab353402c405184960002026c22b00b1012e0f8805880930a24000404781de0002022c0f7000101060038da2807f001c6ec403d800e36aa01bc0071b4d00d60038c5e805b001c7024029800e3822011c0071bc900560038c5a8027001c0bd80cc801f00ec4d9400d80760102005c03b00ce082a003c0050016001c09a82d90199002e15c82130572001400780130052002c12e84d503ae1abc381800d002a003c005825d000e00b4011800506fa04d426a80ab089645d41238469075a132c70d83e10ece10140304023805a003c00a800b04ba001c00289ef026a1354664844b004602bc8ac84691da6171473d402d801e0054014800b04ba001c002813509aa112c0eb80690d4e1b240169175048e11a41d684cb06ee39ec0648060805b00a4005825d001e005400284d503ae1a9c3648007026a112c0348023012217c47a183a107620dc40648ecd055a090c76b4023999e33a467985c51a0d005600280150052002c12e89a30d5e1c0c0078007026a0b640064015801e001c00c81350896008a007c007000a0332006c24717920fba005c001001a000c080800f018a002a007c001000e003c0028f14801f000400680030202003c005c0050015003e0018007084a0292006c00703d1002e003812d0766024a004c0090075001e006800700020ae4002800b007e014401b80fa801b001c002800b007a0142003c00b000a0974003800d00420dac004800f01f20d4a007c2b90d6201dc10840078016001414d80cf001a08b402280f7008e06ac0038165002a00b4007824f10ae0a92007c0050016003411680450536001c0b280150d7201240e582f102a6003a016c9b7009626844c889af0882103c03d401580160052003c00d045a002c002829b0f5e011412e821902ee152c01a848f03a20344357867b02ca0134003823d06fa11541338155005901361b5800680931ae44598670808b003400580050536033c12587af1ff646dc07b81070c8a1684022810105ad011607b81170a96156c40381c906fa0ed2020c88f00cd007e21e80190089001e00a800700d10036006800b000a007c0008003020200f409080c5007f084413d842e807b000401a80030202135402281d50d5e00f41398281074a38545738098807b1c0c33d809517920de48938e1880673ef416b915c803f2f4c090400d814e002e00f8033001608b400683fd00c6081a006c01f05120132005c01f051203ec006803d02c6070c00280330006040406e800b007e061c0e58836807f00044c783a500aa) (ReplayFast.packedGroup 4 0x73c029800100060014009400182a600940028007005e197c01984ad0001001e0a9802500160a9c00480f9023e1dac006850b0a22001c007810711720194025828c801f263c030801d0ff6019a006c03b0416003c004807d054e017c03b800c801f00243b580f9000a0a9c00585090fe601340b28659002e2192004c0090016000c00c801508a2003a00ac00b003e000c00c80cd0c5a3f34016806f007e03440ee8062801f004c4de400b82a6009400582a7000a047c0228047001e005428584ff000e008c09a82d71ff6072c0388c3300d61ae2011c00b004a047c09f804501f2008c0ba8fb322e9008e00580f9023e003c0128005000e01247ed8325005203441a98026802b003c005807d054e00ec1da820b001a00dc02b400f8016144402f800e8017054c1538009087a002c1b5837d00aa05f400a80410046064c0f0802b0fa1002e1538009087a00d40d581a1076a00b40058037864a014402d40358516104c02d800e805b00244d94029806e00b401a83190051014608982af21b201cc0288f74807f056c0344007800e00fa00fc25d003d0086010805880bb097402e400384ba000a027c25d009d01de03c8058802f005c02c4007800e0282000c1ef0001019612e806480af015c000407584320202039c32300b101c600380b880db)) (q (ReplayFast.packedGroup 3 0x1ecc1198075000608340f3803c8007002400280110002003400d84408003054c00380050002000c00885c30042002400681b90f6608cc03a805d0c5a01b4085822f000a078c000400d800e0014008800900020adc0dc823300ba042a004c009001700e4003400982a6001c0029091003a08cc0928007003a4244008802112be25540218912800b054c05e80070072001c3d98005111e00240028441000e00044e382b7009e2652004c007066a001401880010006001c046820b0a7e0c7c10f89c723424244182873d033e267c11483cb01fa0462002c007078a002410f8005000e0cdc8db80010bc216bc09d4009800e) (ReplayFast.packedGroup 0 0x5800700023e5400380050022170c0108009001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25618 : (runProg 6 (evenMask 217) (s25618,get4 s25618 0) p25618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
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
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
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
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h34 h38 h48 h76 h84 h86 h88 h104 h106 h116 h126
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u98 := (R u34 Z1712 34)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s25618 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4338,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1082,(R Z5528 u48 48),Z1082,Z1082⟩,⟨Z2142,Z6623,Z2142,Z2142⟩,⟨(R u126 Z3212 126),(R Z7282 u82 82),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4584,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1306,(R Z5747 u48 48),Z1306,Z1306⟩,⟨(R u38 Z2366 38),(R (R Z6849 u68 68) u104 104),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3393,Z7629,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z531 15),Z4865,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1527,(R Z5998 u68 68),Z1527,Z1527⟩,⟨(R u116 Z2684 116),Z6990,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3637,Z7838,Z3637,Z3637⟩⟩,⟨⟨(R u15 Z731 15),(R Z5330 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1871,(R Z6192 u82 82),Z1871,Z1871⟩,⟨(R u113 Z2956 113),Z7144,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4406 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1154 u24 24),(R Z5582 u48 48),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2212,Z6670,Z2212,Z2212⟩,⟨(R u126 Z3228 126),(R Z7375 u83 83),(R u126 Z3228 126),(R u126 Z3228 126)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4678 u48 48),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1344,(R Z5783 u48 48),Z1344,Z1344⟩,⟨(R Z2501 u104 104),Z6893,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3463,(R Z7673 u92 92),Z3463,Z3463⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),(R Z5074 u86 86),(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6038 u83 83),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2733 113),Z7022,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3722⟩,⟨⟨(R u79 Z753 79),(R Z5363 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 (R u34 Z1931 34) 38),(R Z6272 u83 83),(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨Z3006,Z7172,Z3006,Z3006⟩,Z4132⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4484,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1236,(R Z5639 u48 48),Z1236,Z1236⟩,⟨Z2245,(R (R Z6724 u68 68) u104 104),Z2245,Z2245⟩,⟨(R u127 Z3254 127),(R Z7433 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4758,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1420 u12 12) u20 20),(R Z5850 u106 106),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R u113 Z2532 113),(R Z6916 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3536,Z7722,Z3536,Z3536⟩⟩,⟨⟨Z671,Z5104,Z671,Z671⟩,⟨(R u38 (R u34 Z1723 34) 38),Z6099,(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨(R u63 Z2826 63),(R Z7048 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3828⟩,⟨⟨(R u79 Z794 79),(R (R Z5401 u86 86) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2016,(R Z6422 u104 104),Z2016,Z2016⟩,⟨Z3068,(R Z7219 u82 82),Z3068,Z3068⟩,Z4178⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4538 u48 48),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1290,Z5709,Z1290,Z1290⟩,⟨Z2318,(R (R Z6763 u68 68) u82 82),Z2318,Z2318⟩,⟨(R u127 Z3295 127),(R (R Z7571 u92 92) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z477,Z4827,Z477,Z477⟩,⟨Z1495,(R Z5907 u92 92),Z1495,Z1495⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6945,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3587,(R Z7799 u104 104),Z3587,Z3587⟩⟩,⟨⟨Z711,Z5154,Z711,Z711⟩,⟨Z1812,Z6146,Z1812,Z1812⟩,⟨(R u116 Z2886 116),Z7102,(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3868⟩,⟨⟨(R Z940 u20 20),Z5471,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u38 Z2046 38),Z6510,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z3120 u92 92),(R Z7246 u82 82),(R Z3120 u92 92),(R Z3120 u92 92)⟩,(R (R Z4286 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R Z4354 u48 48),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1086,Z5543,Z1086,Z1086⟩,⟨Z2146,(R Z6635 u104 104),Z2146,Z2146⟩,⟨(R u126 Z3216 126),(R Z7292 u82 82),(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4633 u48 48),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1320,Z5765,Z1320,Z1320⟩,⟨(R u126 Z2390 126),(R Z6858 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3412,(R Z7642 u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4880,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u126 Z1533 126),(R (R Z6004 u68 68) u104 104),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u116 (R u84 Z2688 84) 116),Z7008,(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,⟨Z3651,Z7848,Z3651,Z3651⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5336 u48 48) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1912,(R (R Z6208 u82 82) u104 104),Z1912,Z1912⟩,⟨Z2980,Z7151,Z2980,Z2980⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4426,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1171,Z5598,Z1171,Z1171⟩,⟨Z2223,Z6683,Z2223,Z2223⟩,⟨(R u63 Z3234 63),(R Z7386 u83 83),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z349,(R Z4694 u48 48),Z349,Z349⟩,⟨Z1366,Z5823,Z1366,Z1366⟩,⟨(R u49 Z2509 49),Z6899,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3489,(R Z7680 u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z621 15),(R Z5078 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1606,(R Z6056 u92 92),Z1606,Z1606⟩,⟨(R u113 Z2744 113),Z7027,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3733⟩,⟨⟨(R u15 Z760 15),(R (R Z5369 u48 48) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 (R u34 Z1937 34) 38),Z6298,(R u38 (R u34 Z1937 34) 38),(R u38 (R u34 Z1937 34) 38)⟩,⟨(R u63 Z3024 63),(R Z7189 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4142⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4496,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1260,Z5653,Z1260,Z1260⟩,⟨Z2273,(R Z6735 u68 68),Z2273,Z2273⟩,⟨(R u127 Z3259 127),Z7440,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4788 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1465,(R Z5857 u48 48),Z1465,Z1465⟩,⟨(R u113 Z2536 113),(R Z6923 u83 83),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3553,Z7770,Z3553,Z3553⟩⟩,⟨⟨Z694,Z5116,Z694,Z694⟩,⟨Z1765,Z6110,Z1765,Z1765⟩,⟨(R u127 Z2846 127),(R (R Z7061 u83 83) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3832⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5424 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2025 u104 104),Z6446,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3087,(R Z7225 u82 82),Z3087,Z3087⟩,(R Z4254 u86 86)⟩⟩,⟨⟨⟨Z247,Z4546,Z247,Z247⟩,⟨Z1294,(R Z5713 u48 48),Z1294,Z1294⟩,⟨Z2330,(R Z6791 u68 68),Z2330,Z2330⟩,⟨(R u127 Z3300 127),(R Z7581 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z484,Z4836,Z484,Z484⟩,⟨Z1500,Z5947,Z1500,Z1500⟩,⟨(R u49 Z2610 49),Z6969,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3595,Z7808,Z3595,Z3595⟩⟩,⟨⟨Z716,(R Z5175 u106 106),Z716,Z716⟩,⟨Z1817,Z6155,Z1817,Z1817⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z7110 u92 92),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩,Z3884⟩,⟨⟨Z1037,(R (R Z5490 u48 48) u106 106),Z1037,Z1037⟩,⟨Z2087,Z6527,Z2087,Z2087⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z7264 u82 82),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩,(R Z4296 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4362,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1096,(R Z5562 u48 48),Z1096,Z1096⟩,⟨(R u34 Z2151 34),(R Z6647 u104 104),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u126 Z3220 126),(R (R Z7320 u83 83) u92 92),(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R u15 Z314 15),Z4640,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z5771 u106 106),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6868 u68 68) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3420,(R Z7662 u92 92),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z556 79),(R Z4887 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u126 Z1542 126),(R Z6011 u68 68),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u116 (R u84 Z2693 84) 116),Z7012,(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩,Z3683⟩,⟨⟨(R u79 Z744 79),(R Z5342 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1922 u102 102),(R Z6226 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2989,(R Z7157 u104 104),Z2989,Z2989⟩,(R Z4036 u48 48)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4454 u48 48),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5610 u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2235,Z6696,Z2235,Z2235⟩,⟨(R u63 Z3242 63),(R Z7397 u83 83),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4709 u48 48),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1390 u92 92),(R Z5832 u48 48),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z6904 u82 82),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3496,(R Z7698 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z646 79),(R Z5083 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1630 u24 24),(R Z6075 u104 104),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u38 Z2769 38),Z7036,(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3756⟩,⟨⟨(R u79 Z786 79),(R Z5377 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 (R u34 Z1942 34) 38),Z6306,(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨(R u127 Z3049 127),(R (R Z7195 u82 82) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4158⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4504,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1274,(R Z5683 u48 48),Z1274,Z1274⟩,⟨(R u76 Z2277 76),(R (R Z6749 u68 68) u82 82),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u127 Z3263 127),(R Z7468 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4795 u48 48) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1478,(R Z5864 u48 48),Z1478,Z1478⟩,⟨Z2541,Z6933,Z2541,Z2541⟩,⟨Z3566,(R Z7777 u104 104),Z3566,Z3566⟩⟩,⟨⟨Z702,Z5127,Z702,Z702⟩,⟨Z1796,Z6126,Z1796,Z1796⟩,⟨(R u127 Z2852 127),(R Z7070 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3849⟩,⟨⟨(R Z885 u20 20),(R Z5439 u48 48),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u38 Z2031 38),(R Z6470 u92 92),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R Z3095 u52 52),(R (R Z7230 u82 82) u92 92),(R Z3095 u52 52),(R Z3095 u52 52)⟩,(R Z4266 u86 86)⟩⟩,⟨⟨⟨(R u38 Z263 38),(R Z4564 u106 106),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1298,(R Z5728 u48 48),Z1298,Z1298⟩,⟨Z2343,(R (R (R Z6822 u68 68) u92 92) u104 104),Z2343,Z2343⟩,⟨Z3326,(R Z7605 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z491,(R Z4852 u106 106),Z491,Z491⟩,⟨Z1505,(R (R Z5962 u68 68) u82 82),Z1505,Z1505⟩,⟨(R u113 Z2632 113),(R Z6978 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3614,(R Z7822 u104 104),Z3614,Z3614⟩⟩,⟨⟨Z720,(R Z5187 u48 48),Z720,Z720⟩,⟨(R u34 Z1822 34),Z6167,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u49 Z2932 49),(R Z7116 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z3986 u86 86)⟩,⟨⟨Z1064,(R Z5504 u48 48),Z1064,Z1064⟩,⟨Z2121,Z6580,Z2121,Z2121⟩,⟨(R u127 Z3163 127),(R (R Z7272 u82 82) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4306 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4384,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1129,(R Z5570 u106 106),Z1129,Z1129⟩,⟨Z2155,Z6658,Z2155,Z2155⟩,⟨(R u126 Z3224 126),(R Z7352 u83 83),(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4658 u48 48) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1339 u82 82),Z5777,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6883 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3455,(R (R Z7668 u92 92) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),Z4896,(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6028 u68 68),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2719 49),(R Z7017 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3707⟩,⟨⟨(R u79 Z748 79),(R Z5352 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1927 38),(R Z6232 u82 82),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2995,Z7163,Z2995,Z2995⟩,Z4044⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u82 82) u98 98),Z4470,(R (R (R Z87 u68 68) u82 82) u98 98),(R (R (R Z87 u68 68) u82 82) u98 98)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5628 u48 48),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2240,(R (R Z6714 u68 68) u82 82),Z2240,Z2240⟩,⟨(R u127 Z3249 127),Z7422,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4716 u48 48),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1401,(R (R Z5843 u48 48) u106 106),Z1401,Z1401⟩,⟨(R u113 Z2528 113),(R (R Z6910 u82 82) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3521,(R Z7714 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z658 79),(R Z5095 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1655 u92 92),Z6087,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7042 u82 82),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3813⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5393 u48 48) u86 86),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1983,(R Z6404 u92 92),Z1983,Z1983⟩,⟨(R u127 Z3057 127),(R Z7201 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4170⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4524,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1286,(R Z5694 u48 48),Z1286,Z1286⟩,⟨(R u76 Z2288 76),(R (R Z6755 u68 68) u82 82),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7481,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4815,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1482,Z5883,Z1482,Z1482⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6938,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3578,Z7792,Z3578,Z3578⟩⟩,⟨⟨Z706,(R Z5141 u106 106),Z706,Z706⟩,⟨Z1800,Z6136,Z1800,Z1800⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z7095 u92 92),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,Z3861⟩,⟨⟨Z889,(R Z5457 u106 106),Z889,Z889⟩,⟨Z2037,(R Z6490 u92 92),Z2037,Z2037⟩,⟨(R u116 Z3105 116),(R (R Z7236 u82 82) u92 92),(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R Z4274 u86 86)⟩⟩,⟨⟨⟨Z284,(R Z4576 u48 48),Z284,Z284⟩,⟨Z1302,(R Z5736 u106 106),Z1302,Z1302⟩,⟨Z2348,(R Z6830 u68 68),Z2348,Z2348⟩,⟨Z3355,(R Z7613 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z502,(R Z4861 u106 106),Z502,Z502⟩,⟨Z1512,(R Z5987 u68 68),Z1512,Z1512⟩,⟨(R u116 (R u84 Z2680 84) 116),(R Z6985 u104 104),(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,⟨Z3618,(R Z7832 u104 104),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5323 u48 48) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u34 Z1833 34),(R Z6184 u82 82),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u113 Z2947 113),Z7123,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4006⟩,⟨⟨(R Z1072 u86 86),(R Z5514 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2134 u106 106),(R Z6603 u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u126 Z3208 126),(R (R Z7277 u82 82) u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4340,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1083,Z5532,Z1083,Z1083⟩,⟨Z2143,Z6627,Z2143,Z2143⟩,⟨(R u126 Z3213 126),(R Z7283 u82 82),(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4624 u106 106),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1307,(R Z5748 u48 48),Z1307,Z1307⟩,⟨(R u126 Z2377 126),(R Z6851 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3395,(R (R Z7636 u92 92) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4866,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1529,(R Z6000 u68 68),Z1529,Z1529⟩,⟨(R u116 Z2685 116),Z6991,(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3639,Z7839,Z3639,Z3639⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5333 u86 86) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1873 38),(R Z6202 u82 82),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2958 113),(R Z7145 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4022 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4408 u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1158 88),Z5588,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2214,Z6671,Z2214,Z2214⟩,⟨(R u126 Z3229 126),(R (R Z7378 u83 83) u104 104),(R u126 Z3229 126),(R u126 Z3229 126)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4680 u48 48),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1349,(R Z5784 u48 48),Z1349,Z1349⟩,⟨Z2503,(R Z6894 u104 104),Z2503,Z2503⟩,⟨Z3464,(R Z7674 u92 92),Z3464,Z3464⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),(R Z5075 u86 86),(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6043,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2738 113),Z7023,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3725⟩,⟨⟨(R u79 Z754 79),(R Z5365 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1934 38),(R Z6278 u83 83),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u126 Z3009 126),(R (R (R Z7181 u82 82) u83 83) u104 104),(R u126 Z3009 126),(R u126 Z3009 126)⟩,Z4134⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4488 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1247,(R Z5643 u48 48),Z1247,Z1247⟩,⟨Z2250,(R Z6726 u68 68),Z2250,Z2250⟩,⟨(R u127 Z3256 127),(R Z7437 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4761 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,(R Z5853 u48 48),Z1447,Z1447⟩,⟨(R u113 Z2533 113),(R Z6917 u83 83),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3538,Z7725,Z3538,Z3538⟩⟩,⟨⟨Z688,Z5105,Z688,Z688⟩,⟨(R u38 (R u34 Z1729 34) 38),(R Z6102 u82 82),(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨(R u127 Z2834 127),(R Z7049 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3829⟩,⟨⟨Z811,(R (R Z5404 u48 48) u86 86),Z811,Z811⟩,⟨Z2019,(R Z6423 u104 104),Z2019,Z2019⟩,⟨Z3071,(R (R Z7220 u82 82) u104 104),Z3071,Z3071⟩,Z4180⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4540 u48 48),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1291,(R Z5710 u106 106),Z1291,Z1291⟩,⟨Z2319,(R (R Z6781 u68 68) u92 92),Z2319,Z2319⟩,⟨(R u127 Z3296 127),(R Z7573 u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z478,Z4828,Z478,Z478⟩,⟨Z1496,Z5911,Z1496,Z1496⟩,⟨(R u113 Z2572 113),(R Z6959 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3589,(R Z7801 u104 104),Z3589,Z3589⟩⟩,⟨⟨Z712,Z5155,Z712,Z712⟩,⟨Z1813,Z6147,Z1813,Z1813⟩,⟨(R u116 (R u88 Z2892 88) 116),Z7105,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,Z3875⟩,⟨⟨(R Z941 u20 20),(R Z5481 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2049,Z6518,Z2049,Z2049⟩,⟨Z3124,(R Z7247 u82 82),Z3124,Z3124⟩,(R (R Z4288 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4356 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1093,(R Z5547 u48 48),Z1093,Z1093⟩,⟨(R u34 Z2147 34),(R Z6639 u104 104),(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨(R u126 Z3217 126),(R Z7294 u83 83),(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4634 u48 48),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1321,Z5766,Z1321,Z1321⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6861 u68 68),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3413,(R (R Z7653 u92 92) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z550 79),(R Z4884 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u126 Z1536 126),(R Z6006 u68 68),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u116 (R u84 Z2689 84) 116),(R Z7009 u104 104),(R u116 (R u84 Z2689 84) 116),(R u116 (R u84 Z2689 84) 116)⟩,Z3661⟩,⟨⟨(R u15 Z741 15),(R Z5337 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1918 u102 102),(R Z6210 u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2981,(R Z7152 u104 104),Z2981,Z2981⟩,Z4032⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4429,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z1181 u83 83),(R Z5601 u106 106),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2224,Z6684,Z2224,Z2224⟩,⟨(R u63 Z3235 63),(R Z7387 u83 83),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z353,(R Z4696 u48 48),Z353,Z353⟩,⟨Z1383,(R Z5824 u48 48),Z1383,Z1383⟩,⟨(R u49 Z2511 49),Z6900,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3491,(R Z7681 u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z622 15),(R Z5080 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1627 u24 24),Z6058,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2745 113),Z7029,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3735⟩,⟨⟨(R u15 Z761 15),(R Z5371 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1938 38),Z6299,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u63 Z3025 63),(R (R Z7190 u82 82) u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4146⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4498 u48 48),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1262,(R Z5659 u48 48),Z1262,Z1262⟩,⟨Z2274,(R (R Z6736 u68 68) u92 92),Z2274,Z2274⟩,⟨(R u127 Z3260 127),Z7442,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4789 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1468,(R Z5858 u48 48),Z1468,Z1468⟩,⟨(R u113 Z2537 113),(R (R Z6925 u83 83) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3557,Z7771,Z3557,Z3557⟩⟩,⟨⟨Z695,Z5117,Z695,Z695⟩,⟨Z1770,Z6118,Z1770,Z1770⟩,⟨(R u127 Z2847 127),(R Z7062 u83 83),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3842⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5427 u48 48),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2027 u104 104),(R Z6452 u92 92),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3092 u52 52),(R Z7226 u82 82),(R Z3092 u52 52),(R Z3092 u52 52)⟩,(R Z4256 u86 86)⟩⟩,⟨⟨⟨Z255,Z4548,Z255,Z255⟩,⟨Z1295,Z5714,Z1295,Z1295⟩,⟨Z2338,(R (R Z6806 u68 68) u92 92),Z2338,Z2338⟩,⟨Z3317,Z7587,Z3317,Z3317⟩⟩,⟨⟨(R Z485 u12 12),Z4839,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1501,(R Z5954 u68 68),Z1501,Z1501⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6970,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3596,Z7813,Z3596,Z3596⟩⟩,⟨⟨Z717,(R Z5176 u106 106),Z717,Z717⟩,⟨Z1818,Z6162,Z1818,Z1818⟩,⟨Z2912,(R (R Z7111 u92 92) u104 104),Z2912,Z2912⟩,Z3885⟩,⟨⟨Z1046,(R Z5491 u106 106),Z1046,Z1046⟩,⟨(R Z2104 u33 33),Z6532,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u127 (R u126 Z3153 126) 127),(R (R Z7265 u82 82) u104 104),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩,(R (R Z4298 u48 48) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4370,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1098 u24 24),(R Z5567 u106 106),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2152,(R Z6650 u104 104),Z2152,Z2152⟩,⟨(R u126 Z3221 126),(R Z7331 u83 83),(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨(R u15 Z317 15),Z4644,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5772 u106 106),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6873 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3451,(R Z7663 u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z557 79),Z4889,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u126 Z1545 126),(R Z6023 u68 68),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u116 Z2694 116),Z7014,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3686⟩,⟨⟨(R u79 Z745 79),(R (R Z5345 u86 86) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1923,(R Z6228 u82 82),Z1923,Z1923⟩,⟨(R Z2990 u62 62),Z7158,(R Z2990 u62 62),(R Z2990 u62 62)⟩,Z4038⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z4456 u48 48),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u88 Z1218 88),(R Z5613 u48 48),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2236,Z6698,Z2236,Z2236⟩,⟨(R u63 Z3244 63),(R Z7411 u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4710 u48 48),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5833 u48 48),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u113 Z2525 113),(R (R Z6905 u82 82) u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3498,(R Z7705 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5084 u48 48) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1631 u24 24),Z6078,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2775 u62 62),(R Z7038 u82 82),(R Z2775 u62 62),(R Z2775 u62 62)⟩,Z3763⟩,⟨⟨(R u79 Z787 79),(R (R Z5378 u48 48) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 (R u34 Z1943 34) 38),(R Z6323 u104 104),(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨(R u127 Z3050 127),(R Z7196 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4160⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4506,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1282,(R Z5688 u106 106),Z1282,Z1282⟩,⟨(R u76 Z2278 76),(R (R Z6751 u68 68) u82 82),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3269 63),(R Z7470 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4806 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1479,(R Z5869 u48 48),Z1479,Z1479⟩,⟨(R u49 Z2546 49),(R Z6934 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3572,(R Z7780 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z703,Z5128,Z703,Z703⟩,⟨Z1797,Z6127,Z1797,Z1797⟩,⟨Z2855,Z7071,Z2855,Z2855⟩,Z3854⟩,⟨⟨(R Z886 u20 20),(R Z5447 u106 106),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u38 Z2033 38),(R Z6478 u92 92),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z3096 u52 52),(R (R (R Z7231 u82 82) u92 92) u104 104),(R Z3096 u52 52),(R Z3096 u52 52)⟩,(R Z4268 u86 86)⟩⟩,⟨⟨⟨Z264,Z4568,Z264,Z264⟩,⟨Z1299,(R Z5732 u106 106),Z1299,Z1299⟩,⟨Z2344,(R (R Z6825 u68 68) u92 92),Z2344,Z2344⟩,⟨Z3328,Z7607,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z496 76),(R Z4855 u48 48),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1506,(R Z5978 u68 68),Z1506,Z1506⟩,⟨(R u113 Z2634 113),(R Z6980 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3615,(R Z7825 u104 104),Z3615,Z3615⟩⟩,⟨⟨Z721,(R Z5188 u48 48),Z721,Z721⟩,⟨Z1825,Z6168,Z1825,Z1825⟩,⟨(R u113 Z2940 113),(R Z7117 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3994⟩,⟨⟨Z1065,Z5509,Z1065,Z1065⟩,⟨(R Z2130 u106 106),Z6583,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3164 127),(R (R Z7273 u82 82) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4308 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4390,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1141,(R Z5573 u48 48),Z1141,Z1141⟩,⟨(R u34 Z2156 34),Z6659,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u126 Z3225 126),(R (R Z7363 u83 83) u104 104),(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4660 u48 48) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z5779 u48 48),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6884 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3456,(R (R Z7669 u92 92) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),(R Z4898 u48 48),(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6030,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2727 113),(R Z7018 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3715⟩,⟨⟨(R u79 Z749 79),(R Z5353 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1928 38),(R Z6235 u83 83),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u126 Z2998 126),Z7165,(R u126 Z2998 126),(R u126 Z2998 126)⟩,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4474,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1228 88),(R (R Z5634 u48 48) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2241,(R Z6716 u68 68),Z2241,Z2241⟩,⟨(R u127 Z3250 127),(R Z7423 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4722,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1407,(R Z5844 u106 106),Z1407,Z1407⟩,⟨(R u113 Z2529 113),(R Z6911 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3527,(R Z7716 u104 104),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z659 79),(R Z5098 u48 48),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6088,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2806,(R Z7044 u82 82),Z2806,Z2806⟩,Z3823⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5398 u86 86) u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2001,Z6406,Z2001,Z2001⟩,⟨(R u127 Z3061 127),(R (R Z7215 u82 82) u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4528 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1287,(R Z5698 u48 48),Z1287,Z1287⟩,⟨(R Z2289 u106 106),(R (R (R Z6757 u68 68) u82 82) u104 104),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7488,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4816,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1490,(R Z5887 u82 82),Z1490,Z1490⟩,⟨(R u49 Z2550 49),(R Z6939 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3581,Z7796,Z3581,Z3581⟩⟩,⟨⟨Z707,(R Z5144 u48 48),Z707,Z707⟩,⟨Z1808,Z6138,Z1808,Z1808⟩,⟨(R Z2883 u24 24),Z7096,(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3862⟩,⟨⟨Z934,(R Z5460 u48 48),Z934,Z934⟩,⟨Z2040,(R Z6492 u92 92),Z2040,Z2040⟩,⟨(R u116 Z3108 116),(R (R Z7237 u82 82) u92 92),(R u116 Z3108 116),(R u116 Z3108 116)⟩,(R Z4276 u86 86)⟩⟩,⟨⟨⟨(R Z294 u86 86),Z4578,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1303,(R Z5739 u48 48),Z1303,Z1303⟩,⟨(R u38 Z2353 38),(R Z6831 u68 68),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3357,(R Z7616 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R Z510 u106 106),Z4862,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1514,(R Z5994 u68 68),Z1514,Z1514⟩,⟨(R u116 Z2681 116),Z6986,(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3619,Z7833,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z727 15),(R Z5327 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1836,(R (R Z6186 u82 82) u92 92),Z1836,Z1836⟩,⟨(R u113 Z2952 113),Z7126,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4008⟩,⟨⟨(R Z1074 u86 86),(R Z5517 u48 48),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2135,(R Z6604 u104 104),Z2135,Z2135⟩,⟨(R u126 Z3209 126),(R Z7278 u82 82),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4342 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1084,(R Z5535 u106 106),Z1084,Z1084⟩,⟨(R u34 Z2144 34),(R Z6630 u104 104),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u126 Z3214 126),(R Z7285 u82 82),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4628,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1308,Z5762,Z1308,Z1308⟩,⟨Z2378,(R Z6855 u68 68),Z2378,Z2378⟩,⟨Z3397,(R Z7638 u92 92),Z3397,Z3397⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4877,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u126 Z1530 126),(R (R Z6002 u68 68) u104 104),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u116 (R u84 Z2686 84) 116),(R Z7002 u104 104),(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩,⟨Z3641,Z7842,Z3641,Z3641⟩⟩,⟨⟨(R u15 Z735 15),(R Z5334 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1897 u33 33),(R (R Z6206 u82 82) u104 104),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2961,Z7147,Z2961,Z2961⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4410,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1159 88),(R Z5591 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2217,Z6674,Z2217,Z2217⟩,⟨(R u63 Z3232 63),(R (R Z7381 u83 83) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4684,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1355,Z5786,Z1355,Z1355⟩,⟨(R Z2504 u104 104),Z6895,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3465,(R Z7677 u92 92),Z3465,Z3465⟩⟩,⟨⟨Z618,(R Z5076 u86 86),Z618,Z618⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6050,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2739 113),Z7025,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3726⟩,⟨⟨(R u79 Z757 79),(R (R Z5366 u86 86) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 (R u34 Z1935 34) 38),(R Z6291 u83 83),(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,⟨(R Z3015 u106 106),(R (R Z7183 u82 82) u83 83),(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4492,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1257,(R Z5647 u48 48),Z1257,Z1257⟩,⟨Z2256,(R Z6729 u68 68),Z2256,Z2256⟩,⟨(R u127 Z3257 127),Z7438,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4764 u48 48),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1452,Z5854,Z1452,Z1452⟩,⟨(R u113 Z2534 113),(R (R Z6920 u83 83) u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3539,Z7726,Z3539,Z3539⟩⟩,⟨⟨Z692,(R Z5108 u106 106),Z692,Z692⟩,⟨(R u38 (R u34 Z1730 34) 38),(R Z6104 u82 82),(R u38 (R u34 Z1730 34) 38),(R u38 (R u34 Z1730 34) 38)⟩,⟨(R u127 Z2837 127),(R Z7051 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3830⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5412 u48 48) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2022,Z6434,Z2022,Z2022⟩,⟨Z3075,(R Z7222 u82 82),Z3075,Z3075⟩,Z4182⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4542,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1292,Z5711,Z1292,Z1292⟩,⟨Z2326,(R Z6782 u68 68),Z2326,Z2326⟩,⟨(R u127 Z3297 127),(R Z7576 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4831 u106 106),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1497,Z5931,Z1497,Z1497⟩,⟨Z2594,(R Z6964 u104 104),Z2594,Z2594⟩,⟨Z3591,(R Z7802 u104 104),Z3591,Z3591⟩⟩,⟨⟨Z714,(R Z5168 u48 48),Z714,Z714⟩,⟨Z1814,Z6150,Z1814,Z1814⟩,⟨(R u116 Z2896 116),Z7106,(R u116 Z2896 116),(R u116 Z2896 116)⟩,Z3881⟩,⟨⟨Z1023,(R Z5488 u106 106),Z1023,Z1023⟩,⟨Z2083,Z6519,Z2083,Z2083⟩,⟨(R u63 Z3140 63),(R (R Z7258 u82 82) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4290 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4358,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1094,Z5548,Z1094,Z1094⟩,⟨Z2148,(R Z6640 u104 104),Z2148,Z2148⟩,⟨(R u126 Z3218 126),(R (R Z7295 u83 83) u92 92),(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4636 u48 48),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1324,(R Z5769 u106 106),Z1324,Z1324⟩,⟨Z2401,(R (R Z6864 u68 68) u104 104),Z2401,Z2401⟩,⟨Z3417,(R Z7659 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4885 u48 48) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1538,(R Z6007 u68 68),Z1538,Z1538⟩,⟨(R u116 (R u84 Z2691 84) 116),Z7010,(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,Z3680⟩,⟨⟨(R u79 Z742 79),(R Z5340 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1919 u102 102),(R Z6214 u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2986 u62 62),(R Z7154 u104 104),(R Z2986 u62 62),(R Z2986 u62 62)⟩,(R Z4033 u48 48)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4432,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5604 u48 48),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2229,Z6694,Z2229,Z2229⟩,⟨(R u63 Z3238 63),(R Z7390 u83 83),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z364,Z4700,Z364,Z364⟩,⟨(R (R Z1388 u83 83) u92 92),Z5825,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u49 Z2514 49),(R (R Z6901 u82 82) u83 83),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3493,(R Z7683 u92 92),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5081 u86 86) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1628 u24 24),Z6059,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2750,Z7030,Z2750,Z2750⟩,Z3739⟩,⟨⟨(R u15 Z766 15),(R Z5374 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1940 38),(R Z6302 u92 92),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u63 Z3037 63),(R Z7191 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4148⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4500 u48 48),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1264,Z5669,Z1264,Z1264⟩,⟨(R u76 Z2275 76),(R Z6742 u68 68),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3261 127),(R Z7454 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4791 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1470,Z5860,Z1470,Z1470⟩,⟨(R u113 Z2538 113),(R Z6927 u83 83),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3559,Z7774,Z3559,Z3559⟩⟩,⟨⟨Z696,(R Z5120 u106 106),Z696,Z696⟩,⟨(R Z1786 u33 33),(R Z6122 u92 92),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u127 Z2849 127),(R Z7067 u83 83),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3847⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5431,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2028 u104 104),(R Z6462 u92 92),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3093 u52 52),(R (R Z7227 u82 82) u92 92),(R Z3093 u52 52),(R Z3093 u52 52)⟩,(R Z4258 u86 86)⟩⟩,⟨⟨⟨Z261,Z4558,Z261,Z261⟩,⟨Z1296,Z5715,Z1296,Z1296⟩,⟨Z2339,(R Z6816 u68 68),Z2339,Z2339⟩,⟨Z3319,Z7603,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z486 76),(R Z4845 u48 48),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1502,(R Z5956 u68 68),Z1502,Z1502⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6971 u92 92),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3602,Z7817,Z3602,Z3602⟩⟩,⟨⟨Z718,(R Z5179 u48 48),Z718,Z718⟩,⟨(R u34 Z1819 34),Z6163,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u49 Z2920 49),(R Z7112 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3978⟩,⟨⟨Z1048,(R Z5492 u106 106),Z1048,Z1048⟩,⟨(R Z2105 u33 33),(R Z6574 u104 104),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u127 (R u126 Z3154 126) 127),(R Z7267 u82 82),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩,(R (R Z4300 u48 48) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4374,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1100 u24 24),(R (R Z5568 u48 48) u106 106),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u34 Z2153 34),(R Z6651 u104 104),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u126 Z3222 126),(R (R Z7342 u83 83) u92 92),(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4652 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1337 u92 92),Z5774,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6876 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3452,(R Z7665 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u76 Z595 76),(R Z4890 u48 48),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1547 u86 86),(R Z6026 u68 68),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2700,Z7015,Z2700,Z2700⟩,Z3697⟩,⟨⟨(R u79 Z746 79),(R (R Z5348 u48 48) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 (R u34 Z1925 34) 38),(R Z6230 u82 82),(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,⟨(R Z2991 u62 62),Z7159,(R Z2991 u62 62),(R Z2991 u62 62)⟩,Z4040⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4458,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5614,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2237,Z6699,Z2237,Z2237⟩,⟨(R u63 Z3247 63),Z7412,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4712 u48 48),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1395,(R Z5838 u106 106),Z1395,Z1395⟩,⟨(R u113 Z2526 113),(R Z6906 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3505,Z7708,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z648 79),(R Z5085 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u88 Z1646 88),Z6079,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u126 Z2781 126),(R Z7040 u82 82),(R u126 Z2781 126),(R u126 Z2781 126)⟩,Z3765⟩,⟨⟨(R u79 Z788 79),(R Z5379 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1977,Z6334,Z1977,Z1977⟩,⟨(R u127 Z3051 127),(R Z7197 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4516,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1283,(R (R Z5689 u48 48) u106 106),Z1283,Z1283⟩,⟨(R u76 Z2286 76),(R (R (R Z6752 u68 68) u82 82) u92 92),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u63 Z3271 63),(R Z7472 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4809 u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1480,(R Z5875 u68 68),Z1480,Z1480⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6935,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3574,(R Z7781 u104 104),Z3574,Z3574⟩⟩,⟨⟨Z704,(R Z5134 u48 48),Z704,Z704⟩,⟨Z1798,Z6128,Z1798,Z1798⟩,⟨Z2859,(R Z7075 u104 104),Z2859,Z2859⟩,Z3858⟩,⟨⟨(R Z887 u20 20),(R Z5450 u48 48),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u38 Z2034 38),(R Z6486 u92 92),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z3097 u52 52),(R (R Z7233 u82 82) u92 92),(R Z3097 u52 52),(R Z3097 u52 52)⟩,(R Z4270 u86 86)⟩⟩,⟨⟨⟨(R u38 Z267 38),Z4572,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1300,(R (R Z5734 u48 48) u106 106),Z1300,Z1300⟩,⟨Z2345,(R (R Z6827 u68 68) u92 92),Z2345,Z2345⟩,⟨Z3351,Z7610,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z497 76),Z4857,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1508,(R (R Z5982 u68 68) u92 92),Z1508,Z1508⟩,⟨(R u116 Z2678 116),(R Z6981 u92 92),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3616,(R Z7828 u104 104),Z3616,Z3616⟩⟩,⟨⟨Z722,(R Z5313 u86 86),Z722,Z722⟩,⟨(R u34 Z1829 34),(R Z6174 u82 82),(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u113 Z2943 113),Z7120,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3998⟩,⟨⟨(R Z1070 u86 86),Z5510,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2131 u106 106),Z6595,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3165 127),(R (R Z7274 u82 82) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4394 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1151 u24 24),(R Z5577 u48 48),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2159,Z6666,Z2159,Z2159⟩,⟨(R u126 Z3226 126),(R Z7368 u83 83),(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4664 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1341,Z5780,Z1341,Z1341⟩,⟨Z2492,Z6886,Z2492,Z2492⟩,⟨Z3458,(R (R Z7671 u92 92) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z4899 u48 48),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6034 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2731 113),(R Z7020 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3718⟩,⟨⟨(R u79 Z751 79),(R (R Z5356 u86 86) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 (R u34 Z1929 34) 38),(R Z6262 u83 83),(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R u126 Z3002 126),Z7166,(R u126 Z3002 126),(R u126 Z3002 126)⟩,(R Z4128 u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4476,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5635 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2242,(R (R Z6719 u68 68) u92 92),Z2242,Z2242⟩,⟨(R u127 Z3252 127),(R (R Z7427 u92 92) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z406,Z4724,Z406,Z406⟩,⟨(R (R Z1415 u12 12) u20 20),(R (R Z5847 u48 48) u106 106),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R u113 Z2530 113),(R Z6912 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3528,(R Z7717 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z660 79),Z5102,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6095,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2814 63),(R (R Z7046 u82 82) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3826⟩,⟨⟨(R u79 Z792 79),(R (R (R Z5399 u48 48) u86 86) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2002,Z6407,Z2002,Z2002⟩,⟨(R u127 Z3062 127),(R Z7216 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4174 u48 48)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4534,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1288,(R Z5702 u48 48),Z1288,Z1288⟩,⟨Z2295,(R (R Z6759 u68 68) u82 82),Z2295,Z2295⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7567 u92 92),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z459,(R Z4822 u48 48),Z459,Z459⟩,⟨Z1491,Z5895,Z1491,Z1491⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6941,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3582,(R Z7797 u104 104),Z3582,Z3582⟩⟩,⟨⟨Z708,Z5146,Z708,Z708⟩,⟨Z1809,(R Z6142 u104 104),Z1809,Z1809⟩,⟨(R (R Z2884 u24 24) u52 52),Z7098,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,Z3864⟩,⟨⟨Z936,(R Z5466 u106 106),Z936,Z936⟩,⟨(R u38 Z2042 38),Z6502,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u116 Z3111 116),(R (R Z7241 u82 82) u104 104),(R u116 Z3111 116),(R u116 Z3111 116)⟩,(R Z4282 u86 86)⟩⟩,⟨⟨⟨(R Z295 u102 102),Z4580,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1304,Z5741,Z1304,Z1304⟩,⟨Z2355,(R (R Z6832 u68 68) u104 104),Z2355,Z2355⟩,⟨Z3359,(R Z7617 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z512,Z4863,Z512,Z512⟩,⟨Z1517,(R Z5995 u68 68),Z1517,Z1517⟩,⟨(R u116 (R u84 Z2682 84) 116),Z6987,(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,⟨Z3620,Z7835,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z728 15),(R Z5328 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u116 Z1852 116),(R (R Z6188 u82 82) u92 92),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2953 113),Z7127,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4010⟩,⟨⟨Z1075,Z5521,Z1075,Z1075⟩,⟨(R u34 Z2138 34),Z6615,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R u126 Z3210 126),(R Z7279 u82 82),(R u126 Z3210 126),(R u126 Z3210 126)⟩,Z4330⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4344 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1085,(R Z5538 u48 48),Z1085,Z1085⟩,⟨(R u34 Z2145 34),(R Z6631 u104 104),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u126 Z3215 126),(R Z7286 u82 82),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨Z300,Z4632,Z300,Z300⟩,⟨Z1311,(R Z5764 u48 48),Z1311,Z1311⟩,⟨(R u126 Z2384 126),(R (R Z6856 u68 68) u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3399,(R Z7641 u92 92),Z3399,Z3399⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4879 u48 48),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1532,(R (R Z6003 u68 68) u104 104),Z1532,Z1532⟩,⟨(R u116 Z2687 116),Z7007,(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3647,Z7845,Z3647,Z3647⟩⟩,⟨⟨(R u15 Z737 15),(R Z5335 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1911,(R (R Z6207 u82 82) u104 104),Z1911,Z1911⟩,⟨Z2965,Z7150,Z2965,Z2965⟩,Z4026⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4422,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1165 88),Z5596,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2218,Z6675,Z2218,Z2218⟩,⟨(R u63 Z3233 63),(R (R Z7382 u83 83) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4688,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1364,(R (R Z5819 u48 48) u106 106),Z1364,Z1364⟩,⟨(R Z2505 u104 104),Z6896,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3488,(R Z7678 u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z620 15),(R Z5077 u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6054 u92 92),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2743 113),Z7026,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3729⟩,⟨⟨Z758,(R Z5368 u86 86),Z758,Z758⟩,⟨(R u38 (R u34 Z1936 34) 38),(R Z6292 u83 83),(R u38 (R u34 Z1936 34) 38),(R u38 (R u34 Z1936 34) 38)⟩,⟨Z3018,(R (R Z7186 u82 82) u83 83),Z3018,Z3018⟩,Z4140⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4494,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1259,(R Z5648 u48 48),Z1259,Z1259⟩,⟨(R (R Z2264 u12 12) u48 48),(R (R Z6731 u68 68) u82 82),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R u127 Z3258 127),Z7439,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4785 u86 86),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1464,Z5855,Z1464,Z1464⟩,⟨(R u113 Z2535 113),(R Z6921 u83 83),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3542,Z7732,Z3542,Z3542⟩⟩,⟨⟨Z693,(R Z5111 u48 48),Z693,Z693⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z6106 u83 83),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u127 Z2840 127),(R Z7052 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3831⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5413 u48 48) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2024 u104 104),Z6442,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3084,(R Z7223 u82 82),Z3084,Z3084⟩,Z4184⟩⟩,⟨⟨⟨Z244,Z4544,Z244,Z244⟩,⟨Z1293,Z5712,Z1293,Z1293⟩,⟨Z2329,(R (R Z6786 u68 68) u104 104),Z2329,Z2329⟩,⟨(R u127 Z3298 127),(R Z7577 u92 92),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4834 u48 48),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1499,Z5939,Z1499,Z1499⟩,⟨(R u49 Z2607 49),Z6966,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3593,Z7804,Z3593,Z3593⟩⟩,⟨⟨Z715,(R (R Z5174 u48 48) u106 106),Z715,Z715⟩,⟨Z1815,Z6154,Z1815,Z1815⟩,⟨(R u116 (R u88 Z2898 88) 116),(R Z7107 u92 92),(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩,Z3882⟩,⟨⟨Z1025,(R Z5489 u106 106),Z1025,Z1025⟩,⟨Z2084,Z6526,Z2084,Z2084⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z7263 u82 82),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩,(R Z4294 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4360,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,Z5549,Z1095,Z1095⟩,⟨(R u34 Z2150 34),(R Z6646 u104 104),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u126 Z3219 126),(R Z7296 u83 83),(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨(R u15 Z309 15),Z4638,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1333,(R (R Z5770 u48 48) u106 106),Z1333,Z1333⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6867 u68 68) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3418,(R (R Z7660 u92 92) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z555 79),(R Z4886 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u126 Z1539 126),(R Z6008 u68 68),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u116 (R u84 Z2692 84) 116),Z7011,(R u116 (R u84 Z2692 84) 116),(R u116 (R u84 Z2692 84) 116)⟩,Z3682⟩,⟨⟨(R u79 Z743 79),(R Z5341 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1920 u102 102),(R Z6218 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2987 u62 62),(R Z7156 u104 104),(R Z2987 u62 62),(R Z2987 u62 62)⟩,(R Z4034 u48 48)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z4444 u106 106),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5606,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2230,Z6695,Z2230,Z2230⟩,⟨(R u63 Z3241 63),(R Z7393 u83 83),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z366,Z4704,Z366,Z366⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5828 u48 48),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u49 Z2515 49),(R Z6902 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3495,(R Z7687 u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z645 79),(R Z5082 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1629,(R Z6074 u104 104),Z1629,Z1629⟩,⟨Z2753,Z7032,Z2753,Z2753⟩,Z3741⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5375 u86 86) u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u38 (R u34 Z1941 34) 38),(R Z6303 u92 92),(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨(R u127 Z3045 127),(R Z7193 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4150⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4502,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1268,Z5670,Z1268,Z1268⟩,⟨Z2276,(R Z6747 u68 68),Z2276,Z2276⟩,⟨(R u127 Z3262 127),Z7459,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4792 u86 86) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1471,(R Z5863 u48 48),Z1471,Z1471⟩,⟨(R u113 Z2540 113),(R Z6930 u83 83),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3560,(R Z7776 u104 104),Z3560,Z3560⟩⟩,⟨⟨Z697,Z5125,Z697,Z697⟩,⟨(R Z1787 u33 33),(R Z6124 u92 92),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u127 Z2850 127),Z7069,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3848⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5436 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2029,(R (R Z6466 u92 92) u104 104),Z2029,Z2029⟩,⟨Z3094,(R (R Z7229 u82 82) u92 92),Z3094,Z3094⟩,(R Z4262 u86 86)⟩⟩,⟨⟨⟨(R u38 Z262 38),Z4560,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1297,(R Z5725 u106 106),Z1297,Z1297⟩,⟨Z2342,(R Z6817 u68 68),Z2342,Z2342⟩,⟨Z3324,Z7604,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z488 76),Z4849,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1503,(R Z5958 u68 68),Z1503,Z1503⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R Z6975 u92 92) u104 104),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3613,(R Z7821 u104 104),Z3613,Z3613⟩⟩,⟨⟨Z719,(R Z5183 u48 48),Z719,Z719⟩,⟨(R u34 Z1820 34),Z6166,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u49 Z2921 49),(R Z7114 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3980⟩,⟨⟨Z1063,(R Z5503 u48 48),Z1063,Z1063⟩,⟨(R Z2108 u33 33),(R Z6575 u104 104),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u127 Z3162 127),(R Z7270 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4302 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4378,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1102 u24 24),(R Z5569 u106 106),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u34 Z2154 34),Z6655,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u126 Z3223 126),(R Z7351 u83 83),(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4656 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5775 u48 48),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6879 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3454,(R (R Z7667 u92 92) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u76 Z604 76),(R Z4894 u48 48),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1553,(R Z6027 u68 68),Z1553,Z1553⟩,⟨(R u49 Z2707 49),(R Z7016 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3703⟩,⟨⟨(R u79 Z747 79),(R Z5350 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1926 38),(R Z6231 u82 82),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u126 Z2992 126),Z7162,(R u126 Z2992 126),(R u126 Z2992 126)⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4462,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5615,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2238,Z6711,Z2238,Z2238⟩,⟨(R u127 Z3248 127),Z7421,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4714 u48 48),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1398,(R (R Z5839 u48 48) u106 106),Z1398,Z1398⟩,⟨(R u113 Z2527 113),(R Z6908 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3517,(R Z7712 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z657 79),(R Z5086 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u88 Z1647 88),Z6084,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u126 Z2790 126),(R (R Z7041 u82 82) u92 92),(R u126 Z2790 126),(R u126 Z2790 126)⟩,Z3771⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5380 u86 86),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1978,Z6346,Z1978,Z1978⟩,⟨(R u127 Z3056 127),(R Z7200 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4522,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1285,(R Z5690 u106 106),Z1285,Z1285⟩,⟨(R u76 Z2287 76),(R (R Z6753 u68 68) u82 82),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3273 63),(R Z7473 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4813,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1481,Z5879,Z1481,Z1481⟩,⟨(R u49 Z2548 49),Z6937,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3575,Z7785,Z3575,Z3575⟩⟩,⟨⟨Z705,Z5138,Z705,Z705⟩,⟨Z1799,Z6134,Z1799,Z1799⟩,⟨(R (R Z2881 u24 24) u52 52),Z7080,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,Z3860⟩,⟨⟨(R Z888 u20 20),Z5454,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2036,(R Z6488 u92 92),Z2036,Z2036⟩,⟨(R u116 Z3099 116),(R (R Z7234 u82 82) u92 92),(R u116 Z3099 116),(R u116 Z3099 116)⟩,(R Z4272 u86 86)⟩⟩,⟨⟨⟨Z275,(R Z4574 u48 48),Z275,Z275⟩,⟨Z1301,(R Z5735 u106 106),Z1301,Z1301⟩,⟨Z2347,(R (R Z6828 u68 68) u92 92),Z2347,Z2347⟩,⟨Z3352,Z7611,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z499 76),Z4860,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1511,(R Z5986 u68 68),Z1511,Z1511⟩,⟨(R u116 Z2679 116),Z6984,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3617,(R Z7829 u104 104),Z3617,Z3617⟩⟩,⟨⟨Z723,(R (R Z5320 u86 86) u106 106),Z723,Z723⟩,⟨(R u34 Z1831 34),(R Z6182 u82 82),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u113 Z2946 113),(R Z7121 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4002⟩,⟨⟨(R Z1071 u86 86),Z5511,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2133 u106 106),Z6600,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3166 127),(R (R Z7276 u82 82) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4404,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1153 u24 24),(R Z5581 u48 48),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2210,Z6667,Z2210,Z2210⟩,⟨(R u126 Z3227 126),(R (R Z7370 u83 83) u104 104),(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4668 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1343,Z5781,Z1343,Z1343⟩,⟨Z2493,(R Z6889 u92 92),Z2493,Z2493⟩,⟨Z3460,(R (R Z7672 u92 92) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),Z4901,(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6036 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2732 113),(R Z7021 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3719⟩,⟨⟨(R u79 Z752 79),(R (R Z5359 u48 48) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 (R u34 Z1930 34) 38),(R (R Z6266 u83 83) u104 104),(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R u126 Z3004 126),Z7169,(R u126 Z3004 126),(R u126 Z3004 126)⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4482,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1235,(R Z5636 u106 106),Z1235,Z1235⟩,⟨Z2244,(R Z6720 u68 68),Z2244,Z2244⟩,⟨(R u127 Z3253 127),(R Z7432 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4752 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1418 u12 12) u20 20),(R (R Z5848 u48 48) u106 106),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R u113 Z2531 113),(R Z6915 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3531,Z7718,Z3531,Z3531⟩⟩,⟨⟨Z669,Z5103,Z669,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6096,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2815 63),(R Z7047 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3827⟩,⟨⟨(R u79 Z793 79),(R (R Z5400 u86 86) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2015,Z6408,Z2015,Z2015⟩,⟨(R u127 Z3063 127),(R Z7218 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4176 u48 48)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4536,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1289,(R Z5703 u48 48),Z1289,Z1289⟩,⟨Z2300,(R (R Z6762 u68 68) u82 82),Z2300,Z2300⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7569 u92 92),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z466,Z4823,Z466,Z466⟩,⟨Z1494,Z5903,Z1494,Z1494⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6944,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3585,(R Z7798 u104 104),Z3585,Z3585⟩⟩,⟨⟨Z710,(R Z5153 u48 48),Z710,Z710⟩,⟨Z1810,(R Z6143 u104 104),Z1810,Z1810⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z7100 u104 104),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩,Z3866⟩,⟨⟨(R Z938 u20 20),Z5470,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u38 Z2043 38),(R Z6506 u104 104),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u116 Z3114 116),(R Z7243 u82 82),(R u116 Z3114 116),(R u116 Z3114 116)⟩,(R Z4284 u86 86)⟩⟩,⟨⟨⟨(R (R Z296 u86 86) u102 102),Z4581,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1305,(R Z5743 u48 48),Z1305,Z1305⟩,⟨(R u38 Z2357 38),(R Z6837 u68 68),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3392,Z7625,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z525 15),(R Z4864 u48 48),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1522 u62 62),(R Z5996 u68 68),(R Z1522 u62 62),(R Z1522 u62 62)⟩,⟨(R u116 (R u84 Z2683 84) 116),Z6988,(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,⟨Z3633,Z7836,Z3633,Z3633⟩⟩,⟨⟨(R u15 Z730 15),(R Z5329 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u104 104),(R Z6190 u82 82),(R (R (R Z1866 u68 68) u98 98) u104 104),(R (R (R Z1866 u68 68) u98 98) u104 104)⟩,⟨(R u113 Z2955 113),(R Z7138 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4012⟩,⟨⟨Z1081,(R Z5525 u106 106),Z1081,Z1081⟩,⟨(R u34 Z2141 34),Z6616,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u126 Z3211 126),(R Z7281 u82 82),(R u126 Z3211 126),(R u126 Z3211 126)⟩,Z4332⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25618 ok25618)
