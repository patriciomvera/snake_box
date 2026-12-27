import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s34873 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440907) (lf 13556711498) (lf 57349)) (node (lf 1564815) (lf 864786796906020910) (lf 1564815) (lf 1564815)) (node (lf 178127595151426) (lf 9150593966940080570422) (lf 178127595151426) (lf 178127595151426)) (node (lf 16175145189) (lf 101164465455116) (lf 16175145189) (lf 16175145189))) (node (node (lf 9597722763) (lf 3473723) (lf 909830484728037436) (lf 9597722763)) (node (lf 58827026571307) (lf 927848738507571264) (lf 58827026571307) (lf 58827026571307)) (node (lf 113813078204559) (lf 12819005460) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303419347177) (lf 7748461254658811691028) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1812111379) (lf 3178861) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286629) (lf 1116971880478507024) (lf 33538930286629) (lf 33538930286629)) (node (lf 67626206978131) (lf 14966784056) (lf 67626206978131) (lf 67626206978131)) (node (lf 113643749955258445950943320) (lf 108856349327396) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10537361547) (lf 963877532305375248) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029098) (lf 117653515960364) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564941984) (lf 1062958370959122502) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445872513899808129212) (lf 11409227818) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1335435) (lf 3293461) (lf 16375513176) (lf 1335435)) (node (lf 12953329809) (lf 107214866432052) (lf 12953329809) (lf 12953329809)) (node (lf 15503909063) (lf 9150593980134220103758) (lf 15503909063) (lf 15503909063)) (node (lf 16846250187) (lf 891789696731480076) (lf 16846250187) (lf 16846250187))) (node (node (lf 9887652997286160605194) (lf 3342661) (lf 945866977925742660) (lf 9887652997286160605194)) (node (lf 33538124898317) (lf 1008919579315667022) (lf 33538124898317) (lf 33538124898317)) (node (lf 50033618214931) (lf 1098983322371915796) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846332147) (lf 1044916484390453268) (lf 16846332147) (lf 16846332147))) (node (node (lf 7748434236364146507923) (lf 3277173) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 9298023783451228373008) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029609626) (lf 14966997074) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058410180968632) (lf 115454627168292) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 51131384569877) (lf 878297595318222876) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221977629) (lf 1080969471201902636) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892547) (lf 129757338239064) (lf 1892547) (lf 1892547)) (node (lf 2105583) (lf 8707809052178392956970) (lf 2105583) (lf 2105583)))) (node (node (node (lf 10000343173) (lf 3309861) (lf 945853783786160178) (lf 10000343173)) (node (lf 1368103) (lf 138551552344116) (lf 1368103) (lf 1368103)) (node (lf 12175328519691862294538) (lf 12818907144) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980484331) (lf 1044916484390027284) (lf 16980484331) (lf 16980484331))) (node (node (lf 5301723143) (lf 3227987) (lf 134148203937872) (lf 5301723143)) (node (lf 96218744414351) (lf 1080983768276009050) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443400341) (lf 111057050353700) (lf 16443400341) (lf 16443400341)) (node (lf 13724918087124272316468) (lf 11945787428) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1237015) (lf 3506557) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 981870486713892892) (lf 3825655861) (lf 3825655861)) (node (lf 16980353243) (lf 860290894866645042) (lf 16980353243) (lf 16980353243)) (node (lf 9298289549712696230074) (lf 111061815083046) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914386137229) (lf 1080953531236483100) (lf 103914386137229) (lf 103914386137229)) (node (lf 1135012671898730652) (lf 1116988373152989230) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315693605) (lf 9127362568) (lf 7315693605) (lf 7315693605)) (node (lf 8658067569) (lf 108863999754296) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13356032135) (lf 3162419) (lf 909828285704781880) (lf 13356032135)) (node (lf 2617548809) (lf 1135007172595253302) (lf 2617548809) (lf 2617548809)) (node (lf 15906611341) (lf 14966423564) (lf 15906611341) (lf 15906611341)) (node (lf 16040943823) (lf 9932767252) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035172900632860393480) (lf 3375457) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 133603213631667) (lf 702640709660016656) (lf 133603213631667) (lf 133603213631667)) (node (lf 103366625961301253300994070) (lf 122606687125542) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712130803) (lf 891810587452260388) (lf 16712130803) (lf 16712130803))) (node (node (lf 12416360585) (lf 878287698908119056) (lf 12416360585) (lf 12416360585)) (node (lf 33539064487979) (lf 8855301932278463594524) (lf 33539064487979) (lf 33539064487979)) (node (lf 778327) (lf 1004418178241675324) (lf 778327) (lf 778327)) (node (lf 139105067245789) (lf 8117396146029278461990) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 188431) (lf 117658683621420) (lf 188431) (lf 188431)) (node (lf 11806492703664705568800) (lf 1080977167783411764) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040927463) (lf 7748299120674179547148) (lf 16040927463) (lf 16040927463)) (node (lf 17248952545) (lf 127555966140476) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 155655) (lf 3326221) (lf 720976) (lf 155655)) (node (lf 4362346525) (lf 963865988708352046) (lf 4362346525) (lf 4362346525)) (node (lf 1459221259480481796) (lf 8265069192104676802624) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925227) (lf 9395961868) (lf 1925227) (lf 1925227))) (node (node (lf 11476787339) (lf 3375425) (lf 945859281344397372) (lf 11476787339)) (node (lf 90068884532267569981440010) (lf 981891934036115520) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1071978770998050958) (lf 801722103908155412) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140753663541484) (lf 9002857866071852417044) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5570256915) (lf 3342701) (lf 5570256915) (lf 5570256915)) (node (lf 64325255864341) (lf 927820693310439440) (lf 64325255864341) (lf 64325255864341)) (node (lf 50033349713947) (lf 1564740) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905775554793) (lf 129749620391972) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698111123) (lf 1008913528579162128) (lf 14698111123) (lf 14698111123)) (node (lf 1548349) (lf 136347495333932) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 1062960569982378058) (lf 876647) (lf 876647)) (node (lf 1056879) (lf 134151828045866) (lf 1056879) (lf 1056879)))) (node (node (node (lf 7158066364012550996100) (lf 3440925) (lf 129757942218856) (lf 7158066364012550996100)) (node (lf 303139) (lf 113262784528436) (lf 303139) (lf 303139)) (node (lf 15637995657) (lf 8265123247394833252438) (lf 15637995657) (lf 15637995657)) (node (lf 68727060930667) (lf 1062926485121794060) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9731940491) (lf 3260743) (lf 120952453791812) (lf 9731940491)) (node (lf 59927477723173) (lf 1117005970372755534) (lf 59927477723173) (lf 59927477723173)) (node (lf 12470512451469747699730) (lf 122606955348004) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880243) (lf 801731996492808228) (lf 16577880243) (lf 16577880243))) (node (node (lf 1243008891726479364) (lf 3375481) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 101717107957911) (lf 8043744265628499492880) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555816989) (lf 14764728412) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615675) (lf 127550328864804) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280076) (lf 878301993364799516) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311901) (lf 1008919572671741996) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925283) (lf 76974940848136) (lf 1925283) (lf 1925283)) (node (lf 2056431) (lf 101167015591986) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2617319431) (lf 3424553) (lf 1098976173398556722) (lf 2617319431)) (node (lf 30239724199943) (lf 878307492667850806) (lf 30239724199943) (lf 30239724199943)) (node (lf 13893197963) (lf 122604673859592) (lf 13893197963) (lf 13893197963)) (node (lf 16980484325) (lf 747678907909849108) (lf 16980484325) (lf 16980484325))) (node (node (lf 11745239183) (lf 3490135) (lf 11745239183) (lf 11745239183)) (node (lf 855780147877691534) (lf 1135026965952036954) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134155184259220) (lf 14965997604) (lf 134155184259220) (lf 134155184259220)) (node (lf 16712114419) (lf 13288128548) (lf 16712114419) (lf 16712114419))) (node (node (lf 1499287) (lf 3408255) (lf 1499287) (lf 1499287)) (node (lf 8120639543) (lf 1134992876326191132) (lf 8120639543) (lf 8120639543)) (node (lf 16980386013) (lf 1004411580500721714) (lf 16980386013) (lf 16980386013)) (node (lf 70926889492573) (lf 120957419880486) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6936696433977169445004) (lf 1134996726765027356) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516155) (lf 1116992771199516724) (lf 516155) (lf 516155)) (node (lf 15906709733) (lf 9127526408) (lf 15906709733) (lf 15906709733)) (node (lf 8658034785) (lf 12348751928) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9731907719) (lf 3391797) (lf 945857082723811384) (lf 9731907719)) (node (lf 7046750217) (lf 927843788759089210) (lf 7046750217) (lf 7046750217)) (node (lf 129757137682572) (lf 909832137485139980) (lf 129757137682572) (lf 129757137682572)) (node (lf 16040714415) (lf 129752305074196) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035389081661512728584) (lf 3490145) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1089971177395601554) (lf 8264843985735028801552) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1108007568553951430) (lf 122606687289382) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880279) (lf 1044932977064558628) (lf 16577880279) (lf 16577880279))) (node (node (lf 101165808402580) (lf 878297594512916496) (lf 101165808402580) (lf 101165808402580)) (node (lf 94905178124558541550665754) (lf 8855364982673246896156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827031) (lf 1099000917242314812) (lf 1827031) (lf 1827031)) (node (lf 141304224719085) (lf 8560136018197622521894) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1319067) (lf 123156241842220) (lf 1319067) (lf 1319067)) (node (lf 1153027620231151800) (lf 1117010363385823284) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911047) (lf 846753699786424332) (lf 16040911047) (lf 16040911047)) (node (lf 3162371) (lf 720964) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3490065) (lf 16375513168) (lf 1204357)) (node (lf 6510092321) (lf 1080959579020197934) (lf 6510092321) (lf 6510092321)) (node (lf 56630151012359) (lf 9150566950839874437184) (lf 56630151012359) (lf 56630151012359)) (node (lf 8255266891) (lf 134149814779916) (lf 8255266891) (lf 8255266891))) (node (node (lf 13624500363) (lf 3506497) (lf 990895278289256508) (lf 13624500363)) (node (lf 837765199679471754) (lf 1080971125838446656) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 53331750412305) (lf 122605479165972) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986913395) (lf 1098959680724041748) (lf 7986913395) (lf 7986913395))) (node (node (lf 10403094675) (lf 3441009) (lf 10403094675) (lf 10403094675)) (node (lf 64324987297813) (lf 1116971880478572560) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608357357895706) (lf 14966898758) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283577) (lf 108857557303332) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8043618171440365453450) (lf 1116999919636250640) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 1080963973643681836) (lf 68723839311931) (lf 68723839311931)) (node (lf 106994141370981130044981282) (lf 134155384815696) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007711) (lf 9002839863767970807850) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4630585349) (lf 3359007) (lf 7305739413381651562546) (lf 4630585349)) (node (lf 1368227) (lf 123156241842228) (lf 1368227) (lf 1368227)) (node (lf 15570878600) (lf 14965833791) (lf 15570878600) (lf 15570878600)) (node (lf 68726792429613) (lf 801722100888141844) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10537279629) (lf 3293515) (lf 1099008059235991620) (lf 10537279629)) (node (lf 11068532865973856059404) (lf 1008923975214694486) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14430134419) (lf 1826852) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056519836713138) (lf 1098969576328445988) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1243022086335799300) (lf 3506553) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 135801968418983) (lf 9298239956233342550032) (lf 135801968418983) (lf 135801968418983)) (node (lf 1567305453124927516) (lf 15570108511) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16980599019) (lf 1099005860212703268) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386186381) (lf 878307490923020316) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570745373) (lf 1080983764853276716) (lf 68723570745373) (lf 68723570745373)) (node (lf 8929278100447367282850) (lf 846751500763168776) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2023647) (lf 115460666966066) (lf 2023647) (lf 2023647)))) (node (node (node (lf 9597689991) (lf 3391789) (lf 9003056040948131495986) (lf 9597689991)) (node (lf 127005875364007) (lf 981884785264377910) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314800843) (lf 122604674023432) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211047) (lf 7748398204264028389396) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745222791) (lf 3359067) (lf 11745222791) (lf 11745222791)) (node (lf 8781505959233624260750) (lf 1117015865977405536) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 129749620613156) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 720932) (lf 16712114405) (lf 16712114405))) (node (node (lf 12282159239) (lf 89619861889040) (lf 12282159239) (lf 12282159239)) (node (lf 8120705081) (lf 1008892084880834588) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218653) (lf 122607492595762) (lf 139103322218653) (lf 139103322218653)) (node (lf 68726792364093) (lf 6789203551122010554406) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414155484147122316) (lf 13086654508) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564859) (lf 1135009369000722484) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 134149546344456) (lf 1892455) (lf 1892455)) (node (lf 8657838145) (lf 134152767569976) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1122437) (lf 3424567) (lf 945859281344299068) (lf 1122437)) (node (lf 7046897673) (lf 1008908582051905594) (lf 7046897673) (lf 7046897673)) (node (lf 44535523139655) (lf 990896930777956364) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129856946257) (lf 801722102096216084) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 720655664502898824) (lf 3228003) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339638579221) (lf 79168327221264) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798001593970114710) (lf 122606955561002) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 101160975794212) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 878301992559493136) (lf 1269787) (lf 1269787)) (node (lf 138001394393267) (lf 9298275991627431346204) (lf 138001394393267) (lf 138001394393267)) (node (lf 70925010280529) (lf 115454224400447) (lf 70925010280529) (lf 70925010280529)) (node (lf 141304224522429) (lf 9003056034351061729318) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1826977) (lf 136350381572140) (lf 1826977) (lf 1826977)) (node (lf 1597507) (lf 1135030259721961524) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 6272640659568023879692) (lf 15503777959) (lf 15503777959)) (node (lf 3285391) (lf 16375513156) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3490067) (lf 134154512400466) (lf 1204359)) (node (lf 15100813469) (lf 1135002774548742190) (lf 15100813469) (lf 15100813469)) (node (lf 12027736550504384708614) (lf 9298276011418640646208) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726091) (lf 9002839847275296391180) (lf 15906726091) (lf 15906726091))) (node (node (lf 15944059559941) (lf 3195205) (lf 909835981346619460) (lf 15944059559941)) (node (lf 8633913991695749628042) (lf 1135014321366990912) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513262256791076880) (lf 1004418175557320724) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8255332403) (lf 909808494495481876) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161207443) (lf 3539313) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 7600923328666862616592) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 1564752) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445854497302812360888) (lf 111056580591652) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129237069837) (lf 89620667007004) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064438813) (lf 1080966172666970156) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876163) (lf 1098993765584617535) (lf 1876163) (lf 1876163)) (node (lf 909407) (lf 945849385739649066) (lf 909407) (lf 909407)))) (node (node (node (lf 2483200005) (lf 3522847) (lf 846774592386596914) (lf 2483200005)) (node (lf 3020201989) (lf 136347495333923) (lf 3020201989) (lf 3020201989)) (node (lf 50033081278475) (lf 105012487553032) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788191944845590572) (lf 891794094777729044) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3154255887) (lf 3539279) (lf 9002956974950468698186) (lf 3154255887)) (node (lf 61026049810471) (lf 1117010368419266646) (lf 61026049810471) (lf 61026049810471)) (node (lf 120410953375891) (lf 122608163455012) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867061) (lf 909820588183601188) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10537312389) (lf 3375485) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 837755296490553372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103322218715) (lf 15839518828) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846315707) (lf 101166210285606) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914654638229) (lf 981874339434151964) (lf 103914654638229) (lf 103914654638229)) (node (lf 139101174472861) (lf 1135030259721961516) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047258181) (lf 93467615510536) (lf 7047258181) (lf 7047258181)) (node (lf 1827007) (lf 129754318340146) (lf 1827007) (lf 1827007)))) (node (node (node (lf 11208351879) (lf 3440943) (lf 101160975892536) (lf 11208351879)) (node (lf 1035923583015338118) (lf 1080963977066709046) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478159274122) (lf 76972189581324) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 103364025614356) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187857) (lf 3178845) (lf 1187857) (lf 1187857)) (node (lf 92487031319406406334308386) (lf 1117024662070427760) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 65426915254343) (lf 14966636582) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121147479) (lf 16375513124) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416376981) (lf 102265520676922) (lf 12416376981) (lf 12416376981)) (node (lf 16711622839) (lf 7084387479601361141788) (lf 16711622839) (lf 16711622839)) (node (lf 16980353181) (lf 122607895085112) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792889672121417788) (lf 6936804525309719674918) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778273) (lf 105564055535660) (lf 778273) (lf 778273)) (node (lf 11806208975238779568160) (lf 1116998268757737524) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7986798663) (lf 9003056017858387312648) (lf 7986798663) (lf 7986798663)) (node (lf 17249050817) (lf 12617121852) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 5033271307) (lf 3326265) (lf 8117459208518689669180) (lf 5033271307)) (node (lf 1333122668064702472) (lf 1116999922454822970) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 43435743043599) (lf 122605478903828) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161132323242064) (lf 801722103438393364) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 87970662170760) (lf 3424615) (lf 87970662170760) (lf 87970662170760)) (node (lf 64325524299827) (lf 927820693310373904) (lf 64325524299827) (lf 64325524299827)) (node (lf 189124053770326) (lf 1062942977796333610) (lf 189124053770326) (lf 189124053770326)) (node (lf 66528306077785) (lf 103359999082532) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3959644179) (lf 878307490117713936) (lf 3959644179) (lf 3959644179)) (node (lf 102816351084699) (lf 100059182432300) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471083827036192) (lf 129757338239044) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 139104127525053) (lf 11409063978) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1826971) (lf 95668450787374) (lf 1826971) (lf 1826971)) (node (lf 680003) (lf 8265006136212335362102) (lf 680003) (lf 680003)) (node (lf 136905372803303) (lf 7305676342096147333132) (lf 136905372803303) (lf 136905372803303)) (node (lf 3350935) (lf 127556637229126) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3178765) (lf 127556905664586) (lf 90117)) (node (lf 1826959) (lf 878307492130979886) (lf 1826959) (lf 1826959)) (node (lf 178125514752004) (lf 8855301948771138011194) (lf 178125514752004) (lf 178125514752004)) (node (lf 16712016101) (lf 103363488743436) (lf 16712016101) (lf 16712016101))) (node (node (lf 10403029131) (lf 3506491) (lf 8117477222917199183932) (lf 10403029131)) (node (lf 90068884532267570048622626) (lf 963875884313002048) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 131405532684431) (lf 9932890132) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153054011731837160) (lf 828743701202665492) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3422724115) (lf 3244397) (lf 3422724115) (lf 3422724115)) (node (lf 64325524332597) (lf 1134986279256424464) (lf 64325524332597) (lf 64325524332597)) (node (lf 67626206978123) (lf 12819333180) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643749955258445950943288) (lf 115454224400420) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550643867) (lf 981874338628845584) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150620029082) (lf 119852807651372) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752589668512) (lf 122609103142986) (lf 140752589668512) (lf 140752589668512)) (node (lf 9335178535360133824700) (lf 120957688315946) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597579) (lf 3326229) (lf 127558113624156) (lf 1597579)) (node (lf 15100813457) (lf 105564055535668) (lf 15100813457) (lf 15100813457)) (node (lf 14430036103) (lf 9298167932724164952142) (lf 14430036103) (lf 14430036103)) (node (lf 16846250155) (lf 945832893065232396) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887652997285959254020) (lf 3162439) (lf 111056580591684) (lf 9887652997285959254020)) (node (lf 59927477723179) (lf 1080977171206242382) (lf 59927477723179) (lf 59927477723179)) (node (lf 63227757748243) (lf 1099000914557960212) (lf 63227757748243) (lf 63227757748243)) (node (lf 16443662547) (lf 9003056024455457079316) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 3309941) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 8265069165716397735952) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 1564760) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056315) (lf 1062964968028782628) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569869) (lf 89620667072540) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311925) (lf 1116998268757737516) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892515) (lf 134155384815704) (lf 1892515) (lf 1892515)) (node (lf 2105567) (lf 9002956957358282653738) (lf 2105567) (lf 2105567)))) (node (node (node (lf 10000375941) (lf 3326245) (lf 97862441009202) (lf 10000375941)) (node (lf 3691372583) (lf 837769597188259894) (lf 3691372583) (lf 3691372583)) (node (lf 99740291233317385788735498) (lf 14966390792) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091621) (lf 1098959680723779604) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301985295) (lf 3277139) (lf 1099005860212703312) (lf 5301985295)) (node (lf 131403384971431) (lf 1080983770423492698) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443482261) (lf 122609103093796) (lf 16443482261) (lf 16443482261)) (node (lf 13724936101522781798452) (lf 12348489764) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5838921751) (lf 3539325) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136309) (lf 1008892084880769052) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832853149) (lf 1004406082942500914) (lf 14832853149) (lf 14832853149)) (node (lf 2072701) (lf 11140726822) (lf 2072701) (lf 2072701))) (node (node (lf 121506572181645) (lf 1080971123422527516) (lf 121506572181645) (lf 121506572181645)) (node (lf 138551150198940) (lf 9298023799943902789678) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852564549) (lf 108860778528776) (lf 7852564549) (lf 7852564549)) (node (lf 8658067553) (lf 111063023042616) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1122313) (lf 3309875) (lf 101160975990840) (lf 1122313)) (node (lf 7046750245) (lf 1135014320695902262) (lf 7046750245) (lf 7046750245)) (node (lf 15839494346) (lf 860285394758287372) (lf 15839494346) (lf 15839494346)) (node (lf 16040943791) (lf 9932832788) (lf 16040943791) (lf 16040943791))) (node (node (lf 82209907356971112272592904) (lf 3408225) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 133603213598867) (lf 702640710196887568) (lf 133603213598867) (lf 133603213598867)) (node (lf 103367511432038939215151126) (lf 1004413778718703654) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 97861903990820) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416458889) (lf 89619861700624) (lf 12416458889) (lf 12416458889)) (node (lf 32439015923739) (lf 9150449837458353291292) (lf 32439015923739) (lf 32439015923739)) (node (lf 778319) (lf 122608163684412) (lf 778319) (lf 778319)) (node (lf 139105067245757) (lf 846767993974652966) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 778263) (lf 117660831105068) (lf 778263) (lf 778263)) (node (lf 106115557171361) (lf 1117005965339246644) (lf 106115557171361) (lf 106115557171361)) (node (lf 16577798375) (lf 747674506507878412) (lf 16577798375) (lf 16577798375)) (node (lf 17248952513) (lf 129754989428796) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 155659) (lf 3375377) (lf 14764703824) (lf 155659)) (node (lf 6509830173) (lf 981880387217866798) (lf 6509830173) (lf 6509830173)) (node (lf 1630279) (lf 8855365002464456196160) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 120955675049996) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624270987) (lf 3408193) (lf 1062952873400860732) (lf 13624270987)) (node (lf 102816082649227) (lf 1008911880586788928) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998018190) (lf 1004400583371014164) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140753663541480) (lf 891794094777991188) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5570453523) (lf 3285391) (lf 5570453523) (lf 5570453523)) (node (lf 33538661720085) (lf 963849490866274320) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825608357357961290) (lf 778308) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905775554745) (lf 134148203773988) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12550627467) (lf 1080953530431176720) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026805) (lf 138546787024940) (lf 35738222026805) (lf 35738222026805)) (node (lf 942183) (lf 122609640030288) (lf 942183) (lf 942183)) (node (lf 1056863) (lf 7305739408983605051434) (lf 1056863) (lf 1056863)))) (node (node (node (lf 872488965) (lf 3473693) (lf 134155988795496) (lf 872488965)) (node (lf 319523) (lf 117660831105076) (lf 319523) (lf 319523)) (node (lf 1900742) (lf 9150666047623862812768) (lf 1900742) (lf 1900742)) (node (lf 62129722712109) (lf 8707809035685718540300) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 10537246859) (lf 3162443) (lf 134148203937860) (lf 10537246859)) (node (lf 59926403915789) (lf 1135020366734786638) (lf 59926403915789) (lf 59926403915789)) (node (lf 12470512453668770955282) (lf 516132) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846315731) (lf 828753594659684388) (lf 16846315731) (lf 16846315731))) (node (node (lf 1243022086335799314) (lf 3408249) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 135802102669491) (lf 9150593946049359642640) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605853) (lf 14967079004) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255332443) (lf 129749620555812) (lf 8255332443) (lf 8255332443))) (node (node (lf 85837127663781805736230924) (lf 837759151358033948) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 33538661785629) (lf 1080977167783411756) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990851) (lf 666607514057605128) (lf 1990851) (lf 1990851)) (node (lf 2056415) (lf 103366038880306) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4764803079) (lf 3457321) (lf 9002956961756329164850) (lf 4764803079)) (node (lf 56628540203047) (lf 927841589735833654) (lf 56628540203047) (lf 56628540203047)) (node (lf 15772377291) (lf 909801897895477256) (lf 15772377291) (lf 15772377291)) (node (lf 1135039063399416036) (lf 93468420816916) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13892722831) (lf 3211609) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176664260774) (lf 1080987066810892384) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16376283284) (lf 120952655151140) (lf 16376283284) (lf 16376283284)) (node (lf 16980549875) (lf 13556596772) (lf 16980549875) (lf 16980549875))) (node (node (lf 1761431) (lf 3473791) (lf 1761431) (lf 1761431)) (node (lf 4362543157) (lf 837755296490618908) (lf 4362543157) (lf 4362543157)) (node (lf 15101304989) (lf 1004413779524010034) (lf 15101304989) (lf 15101304989)) (node (lf 68727329366109) (lf 127554489745446) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8117288054694580748428) (lf 1135014318951071772) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516151) (lf 864793387331960884) (lf 516151) (lf 516151)) (node (lf 16443580645) (lf 120955406614536) (lf 16443580645) (lf 16443580645)) (node (lf 8658034753) (lf 120958627840056) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9731907719) (lf 3424565) (lf 990893079266000952) (lf 9731907719)) (node (lf 3825508361) (lf 963872585778118714) (lf 3825508361) (lf 3825508361)) (node (lf 129757137682572) (lf 122604942393356) (lf 129757137682572) (lf 129757137682572)) (node (lf 8855513644349823500462) (lf 134150351650836) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10035389081661512712200) (lf 3514795) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1089973376418857106) (lf 8855139796094808195088) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 999917328870719638) (lf 12819185706) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880247) (lf 1098976173398310948) (lf 16577880247) (lf 16577880247))) (node (node (lf 101165137297544) (lf 89619861766160) (lf 101165137297544) (lf 101165137297544)) (node (lf 94905178124558541550600218) (lf 8855446047466539712540) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827023) (lf 122608834625604) (lf 1827023) (lf 1827023)) (node (lf 141304224719069) (lf 9002857875967457067046) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1319063) (lf 123158389325868) (lf 1319063) (lf 1319063)) (node (lf 9445602264933595545760) (lf 1117012562409111604) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040911015) (lf 891789696731217932) (lf 16040911015) (lf 16040911015)) (node (lf 3187075) (lf 14764703812) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 3522833) (lf 14093582418) (lf 1335429)) (node (lf 1319069) (lf 1080971124630487086) (lf 1319069) (lf 1319069)) (node (lf 12027736550504854511682) (lf 8855446067257749012544) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7181262891) (lf 6789203536828359393292) (lf 7181262891) (lf 7181262891))) (node (node (lf 1155085) (lf 3522881) (lf 1044938474623008828) (lf 1155085)) (node (lf 1053944579064422562) (lf 1116998271643877440) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62127843434513) (lf 891794096455729172) (lf 62127843434513) (lf 62127843434513)) (node (lf 8255348851) (lf 7453376399873705295892) (lf 8255348851) (lf 8255348851))) (node (node (lf 12013707411) (lf 3457393) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 1134986279256490000) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510733439179) (lf 13557555274) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905641238713) (lf 1062958370958917668) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1286173) (lf 1134996725959720976) (lf 1286173) (lf 1286173)) (node (lf 33539064504365) (lf 1116992771199516716) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892581) (lf 115455096979538) (lf 1892581) (lf 1892581)) (node (lf 1007679) (lf 8117414162626811232298) (lf 1007679) (lf 1007679)))) (node (node (node (lf 1409392645) (lf 3408159) (lf 7748461271151486107698) (lf 1409392645)) (node (lf 1400995) (lf 123158389325876) (lf 1400995) (lf 1400995)) (node (lf 1900680) (lf 129755190755423) (lf 1900680) (lf 1900680)) (node (lf 13429788193594314408036) (lf 828743699055018004) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537246853) (lf 3359055) (lf 9002920943954426413126) (lf 10537246853)) (node (lf 11068532865973856010252) (lf 1008923977362178134) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16309248211) (lf 122607492284452) (lf 16309248211) (lf 16309248211)) (node (lf 2007157) (lf 11408850980) (lf 2007157) (lf 2007157))) (node (node (lf 10537312403) (lf 3539321) (lf 10537312403) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 783712100156801052) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1567320846287716380) (lf 15571083368) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16980599003) (lf 1099008059235991588) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572230797) (lf 927831143905607708) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557187741) (lf 1135026961187029036) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876069) (lf 91268592222216) (lf 1876069) (lf 1876069)) (node (lf 2023615) (lf 11946098738) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10134560903) (lf 3506477) (lf 846777890921480248) (lf 10134560903)) (node (lf 127005338427527) (lf 981891933365026870) (lf 127005338427527) (lf 127005338427527)) (node (lf 120410416439435) (lf 1062924286098661384) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211023) (lf 765693306419363860) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706439) (lf 3391835) (lf 13892706439) (lf 13892706439)) (node (lf 1466419) (lf 1135030262339436640) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 129757338239012) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980549861) (lf 14764703780) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429642887) (lf 10939293740) (lf 14429642887) (lf 14429642887)) (node (lf 11511308769138242404404) (lf 1080949679992504348) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 2072797) (lf 1062947375842844722) (lf 2072797) (lf 2072797)) (node (lf 114852675792889672658419804) (lf 6936777503711955402790) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8117414157133615890572) (lf 100066497314860) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564855) (lf 927847081589604404) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 8117414143935113560072) (lf 7047274567) (lf 7047274567)) (node (lf 17249050873) (lf 12617023548) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1187977) (lf 3473719) (lf 103359999148092) (lf 1187977)) (node (lf 1333096278577676296) (lf 1008913531397734458) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 61028331806795) (lf 1062954524816015372) (lf 61028331806795) (lf 61028331806795)) (node (lf 62129722695761) (lf 7305712375291212873748) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 720655664502898824) (lf 3260771) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64325255864371) (lf 819734300642869264) (lf 64325255864371) (lf 64325255864371)) (node (lf 66526963769431) (lf 909820589593149482) (lf 66526963769431) (lf 66526963769431)) (node (lf 9150697582724241866934) (lf 990893079265738788) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1946378259) (lf 837759150552727568) (lf 1946378259) (lf 1946378259)) (node (lf 103916399583387) (lf 95661001654316) (lf 103916399583387) (lf 103916399583387)) (node (lf 106390194929471084095537232) (lf 122609640030276) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 139104664527069) (lf 97867943788586) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269911) (lf 136352529055788) (lf 1269911) (lf 1269911)) (node (lf 565315) (lf 1117024657037197364) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 91268860657676) (lf 1908841) (lf 1908841)) (node (lf 3293443) (lf 13288210502) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335431) (lf 3178773) (lf 14764703832) (lf 1335431)) (node (lf 1319057) (lf 100066497314868) (lf 1319057) (lf 1319057)) (node (lf 14430101703) (lf 8265105228598277226574) (lf 14430101703) (lf 14430101703)) (node (lf 15906726059) (lf 7305757406889440149516) (lf 15906726059) (lf 15906726059))) (node (node (lf 24740957921293) (lf 3227973) (lf 945864778902454340) (lf 24740957921293)) (node (lf 33538124898341) (lf 963883583041880142) (lf 33538124898341) (lf 33538124898341)) (node (lf 1513271052884099088) (lf 122605479329812) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7718199347) (lf 1098959680724140052) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013756563) (lf 3391859) (lf 12013756563) (lf 12013756563)) (node (lf 30239992635415) (lf 8265006115321614434320) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675210) (lf 778320) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315284664) (lf 115454224498724) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 33537319477269) (lf 85766403620892) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860077) (lf 1135009369000722476) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876131) (lf 1099000918718709842) (lf 1876131) (lf 1876131)) (node (lf 115457138689183988937637950) (lf 93464394498090) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630683653) (lf 3178789) (lf 8117414167024857743410) (lf 4630683653)) (node (lf 6778363941) (lf 136350381572148) (lf 6778363941) (lf 6778363941)) (node (lf 12175328519692063694914) (lf 74773166325768) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314358828) (lf 81369229459476) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5301739535) (lf 3211601) (lf 990902974870650954) (lf 5301739535)) (node (lf 11142328850567594852390) (lf 1135024766928781398) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8929206034056095482002) (lf 6375899172) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329300533) (lf 93463857414180) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1286293) (lf 3391869) (lf 1286293) (lf 1286293)) (node (lf 9076653868811560468630) (lf 864776894657429532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810651) (lf 16376127604) (lf 1810651) (lf 1810651)) (node (lf 16846250203) (lf 103365233573926) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914654638221) (lf 981891931620196380) (lf 103914654638221) (lf 103914654638221)) (node (lf 105565801365660) (lf 1117024657037197356) (lf 105565801365660) (lf 105565801365660)) (node (lf 7047258149) (lf 97865662087176) (lf 7047258149) (lf 7047258149)) (node (lf 9445859000902036996286) (lf 134152364916786) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13355835527) (lf 3457327) (lf 7453376419664914595896) (lf 13355835527)) (node (lf 1035927981061849222) (lf 1080971125167358006) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15906611403) (lf 122604942032908) (lf 15906611403) (lf 15906611403)) (node (lf 16175194343) (lf 9932668948) (lf 16175194343) (lf 16175194343))) (node (node (lf 44531361898505) (lf 3244381) (lf 44531361898505) (lf 44531361898505)) (node (lf 92487031301390908245950482) (lf 1135039058432458864) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106488855) (lf 1004400584578973734) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 828760191729549348) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416376969) (lf 123158389325859) (lf 12416376969) (lf 12416376969)) (node (lf 16711688377) (lf 8855274910680699322396) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 122608163520572) (lf 1826911) (lf 1826911)) (node (lf 114852565098911132447113276) (lf 828753595465138214) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 221207) (lf 107215269134380) (lf 221207) (lf 221207)) (node (lf 11806492703664705601592) (lf 1135012667535654964) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7986798631) (lf 666609713080860684) (lf 7986798631) (lf 7986798631)) (node (lf 17249018097) (lf 115461338054716) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2885902347) (lf 3359035) (lf 8707755018878469062716) (lf 2885902347)) (node (lf 1400875) (lf 1135009371618508858) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 747678908379611156) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323209296) (lf 8560090972305744085012) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 87970662154376) (lf 3506535) (lf 87970662154376) (lf 87970662154376)) (node (lf 29140480991253) (lf 963849490866208784) (lf 29140480991253) (lf 29140480991253)) (node (lf 189124053827673) (lf 12819251250) (lf 189124053827673) (lf 189124053827673)) (node (lf 66528306077753) (lf 990895278289027108) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107127827) (lf 927831143100301328) (lf 6107127827) (lf 6107127827)) (node (lf 138001260109995) (lf 102258474123308) (lf 138001260109995) (lf 138001260109995)) (node (lf 140752589668572) (lf 134153237332036) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445872513900345131228) (lf 108863060230186) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1237135) (lf 107214061076526) (lf 1237135) (lf 1237135)) (node (lf 1630403) (lf 9150449851752004452406) (lf 1630403) (lf 1630403)) (node (lf 16175145191) (lf 765688907835981836) (lf 16175145191) (lf 16175145191)) (node (lf 3490055) (lf 129755660517446) (lf 3490055) (lf 3490055)))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 129755928952906) (lf 155653)) (node (lf 8191210140627507527822) (lf 927837191689322542) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1459221259480481796) (lf 9298023806540972556346) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712081641) (lf 9395798028) (lf 16712081641) (lf 16712081641))) (node (node (lf 11476770955) (lf 3522875) (lf 8707773033276978577468) (lf 11476770955)) (node (lf 90068884478223274941366282) (lf 963877535526600768) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1071978770998051014) (lf 14966489108) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1153054011731837160) (lf 7305757411287486660628) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5570207763) (lf 3260781) (lf 5570207763) (lf 5570207763)) (node (lf 31339638464533) (lf 819734300642934800) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398212635) (lf 12617244732) (lf 51133398212635) (lf 51133398212635)) (node (lf 113643749955258445950812216) (lf 5906137124) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698127515) (lf 981891930814890000) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150619963546) (lf 123151745187884) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 1004418179181199434) (lf 876645) (lf 876645)) (node (lf 9445872510601273245884) (lf 127554758180906) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1335443) (lf 3375389) (lf 129757136912476) (lf 1335443)) (node (lf 15101075617) (lf 107215269134388) (lf 15101075617) (lf 15101075617)) (node (lf 15503777927) (lf 9150666037728258162766) (lf 15503777927) (lf 15503777927)) (node (lf 15772246187) (lf 7748524300655548481548) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887652997286160605188) (lf 3211591) (lf 115454627168324) (lf 9887652997286160605188)) (node (lf 59926403964941) (lf 1080977173353726030) (lf 59926403964941) (lf 59926403964941)) (node (lf 12470512453668972421186) (lf 122606686879780) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16443662515) (lf 765703198936973348) (lf 16443662515) (lf 16443662515))) (node (node (lf 29139004465171) (lf 3342709) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407757334) (lf 9150512881256066826256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 778328) (lf 1810525) (lf 1810525)) (node (lf 8389615731) (lf 1098993765584617508) (lf 8389615731) (lf 8389615731))) (node (node (lf 85835946946058649289785356) (lf 107212853116956) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 35738221912093) (lf 1135012667535654956) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990891) (lf 5460866824533992112136) (lf 1990891) (lf 1990891)) (node (lf 2105535) (lf 990885382684606506) (lf 2105535) (lf 2105535)))) (node (node (node (lf 81373256810629) (lf 3162407) (lf 1098976173398458418) (lf 81373256810629)) (node (lf 3154436103) (lf 878304194132918326) (lf 3154436103) (lf 3154436103)) (node (lf 14698537163) (lf 1004400582565707784) (lf 14698537163) (lf 14698537163)) (node (lf 16175177957) (lf 91269397528596) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956875) (lf 3359063) (lf 1098993765584666706) (lf 9731956875)) (node (lf 131403384971407) (lf 1117012567442522202) (lf 131403384971407) (lf 131403384971407)) (node (lf 16376365266) (lf 14965932068) (lf 16376365266) (lf 16376365266)) (node (lf 13724936103172250566708) (lf 12616957988) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1237139) (lf 3359103) (lf 1237139) (lf 1237139)) (node (lf 4362543159) (lf 1080949679992438812) (lf 4362543159) (lf 4362543159)) (node (lf 139103053766813) (lf 105015306387506) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727732084797) (lf 115459861659686) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 121508719730837) (lf 1116982328255512604) (lf 121508719730837) (lf 121508719730837)) (node (lf 138551351550108) (lf 8265069182209072152622) (lf 138551351550108) (lf 138551351550108)) (node (lf 7852564517) (lf 111059801817096) (lf 7852564517) (lf 7852564517)) (node (lf 8658067521) (lf 12348686392) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1140924423) (lf 3326259) (lf 1044936275599687736) (lf 1140924423)) (node (lf 3825524745) (lf 864793393975787578) (lf 3825524745) (lf 3825524745)) (node (lf 14765605004) (lf 860290892316508172) (lf 14765605004) (lf 14765605004)) (node (lf 16040911055) (lf 120956211920916) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035389073414974177288) (lf 3440993) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 837769598262853778) (lf 7084252365015470014480) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038939215052822) (lf 122606687223846) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130775) (lf 945853783786012708) (lf 16712130775) (lf 16712130775))) (node (node (lf 828750302433935496) (lf 107212047745040) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 67623924949035) (lf 9298023790048298139676) (lf 67623924949035) (lf 67623924949035)) (node (lf 1843423) (lf 1062952873400983612) (lf 1843423) (lf 1843423)) (node (lf 139105067180221) (lf 846767995316830246) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 778255) (lf 119857706909740) (lf 778255) (lf 778255)) (node (lf 141300197728441) (lf 1008923970718318644) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257863) (lf 765688905285795852) (lf 15638257863) (lf 15638257863)) (node (lf 17248821441) (lf 134153036005436) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408145) (lf 15570108496) (lf 77978150488493595035746308)) (node (lf 4362346513) (lf 1008901984982138926) (lf 4362346513) (lf 4362346513)) (node (lf 56630687948871) (lf 9150512907644345892928) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742763) (lf 127552744914956) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476885643) (lf 3440961) (lf 945859281747066940) (lf 11476885643)) (node (lf 129205167055019) (lf 1008913531800387648) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092016033906830) (lf 828743701672427540) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753663525096) (lf 945837291111743508) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 82814444134824463330082835) (lf 3375473) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64325524299813) (lf 1008885487811067920) (lf 64325524299813) (lf 64325524299813)) (node (lf 104575551798932480008470554) (lf 1826884) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905775456441) (lf 909835981346619428) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698111115) (lf 1080971122617221136) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026797) (lf 864791188308672556) (lf 35738222026797) (lf 35738222026797)) (node (lf 942187) (lf 14965997648) (lf 942187) (lf 942187)) (node (lf 1007735) (lf 7748461266753439596586) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 134156257230956) (lf 1409359877)) (node (lf 352291) (lf 119857706909748) (lf 352291) (lf 352291)) (node (lf 1622152) (lf 9298240000213807661152) (lf 1622152) (lf 1622152)) (node (lf 68726792478765) (lf 9002956940865608237068) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 86321394720901) (lf 3195211) (lf 1062977062656868420) (lf 86321394720901)) (node (lf 59927477723149) (lf 1135020368882270286) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698602707) (lf 1564708) (lf 14698602707) (lf 14698602707)) (node (lf 16846315699) (lf 846767993437601828) (lf 16846315699) (lf 16846315699))) (node (node (lf 1243022085866012676) (lf 3424633) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 101717107859607) (lf 9298167898639304491024) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057693) (lf 15570108479) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255135803) (lf 134148203937828) (lf 8255135803) (lf 8255135803))) (node (node (lf 86322065875085) (lf 878304192388087836) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570810925) (lf 1117005965339246636) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990819) (lf 81372987424776) (lf 1990819) (lf 1990819)) (node (lf 2056383) (lf 11945934898) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4765048839) (lf 3162411) (lf 1044932977064869938) (lf 4765048839)) (node (lf 88859811120685952352403462) (lf 963870386754863158) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698504331) (lf 945830694914506760) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 765693305077186580) (lf 1957999) (lf 1957999))) (node (node (lf 11745222795) (lf 3277145) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664260750) (lf 1080987068958376032) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134155184259220) (lf 122610311200804) (lf 134155184259220) (lf 134155184259220)) (node (lf 139104933028069) (lf 655396) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159251) (lf 3506559) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023605) (lf 864776894657495068) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980386013) (lf 122607492530226) (lf 16980386013) (lf 16980386013)) (node (lf 68727329366077) (lf 129753513033766) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8117414157133615939732) (lf 95668450738220) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516143) (lf 1080966172666970164) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 127552476479496) (lf 16443613413) (lf 16443613413)) (node (lf 8657969249) (lf 127555697705016) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1122439) (lf 3359031) (lf 1098979471933505592) (lf 1122439)) (node (lf 7046897701) (lf 963877535123947578) (lf 7046897701) (lf 7046897701)) (node (lf 15839494284) (lf 945860934504169484) (lf 15839494284) (lf 15839494284)) (node (lf 1974385) (lf 6789203541226405904404) (lf 1974385) (lf 1974385))) (node (node (lf 79724190736521) (lf 3539297) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929061901273685835922) (lf 9297861653864642740240) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553951382) (lf 14966669354) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781975) (lf 846777889042399268) (lf 16577781975) (lf 16577781975))) (node (node (lf 101165808402568) (lf 107212047810576) (lf 101165808402568) (lf 101165808402568)) (node (lf 103916399648939) (lf 9298167905236374257692) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843297) (lf 122609103093828) (lf 1843297) (lf 1843297)) (node (lf 141304224719037) (lf 91265371242534) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1319055) (lf 131952334995500) (lf 1319055) (lf 1319055)) (node (lf 1153027620231151776) (lf 1080987063388209204) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577781959) (lf 76971182948364) (lf 16577781959) (lf 16577781959)) (node (lf 3219847) (lf 15570108484) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 3391763) (lf 127557442535506) (lf 1597573)) (node (lf 10805813393) (lf 1116988376039227438) (lf 10805813393) (lf 10805813393)) (node (lf 12027664488512300269574) (lf 9150593972437638709312) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040960235) (lf 7305739392490930634764) (lf 16040960235) (lf 16040960235))) (node (node (lf 15944059559947) (lf 3547567) (lf 1098981670956761148) (lf 15944059559947)) (node (lf 1053937981793255562) (lf 1116999922857476160) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62128917192721) (lf 1004411578487455764) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679251) (lf 9002902902068126203924) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161191059) (lf 3482023) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 7084369458605781860368) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138003542139091) (lf 14966931530) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956185273) (lf 1098987168514752548) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 33537051025429) (lf 1135014318145765392) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064504349) (lf 864793387331960876) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925349) (lf 122609640079442) (lf 1925349) (lf 1925349)) (node (lf 974959) (lf 8707709972986590625834) (lf 974959) (lf 974959)))) (node (node (node (lf 2483134469) (lf 3473695) (lf 828760193877082162) (lf 2483134469)) (node (lf 1466531) (lf 131952334995508) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 630578720997998600) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144620) (lf 846758097832935444) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 702640716170477700) (lf 3457359) (lf 9002956972751445442630) (lf 702640716170477700)) (node (lf 1433647) (lf 1080981569252753494) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 105015708942372) (lf 14698569875) (lf 14698569875)) (node (lf 66528306159669) (lf 846770192460890148) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1220755) (lf 3187075) (lf 1220755) (lf 1220755)) (node (lf 9076653869361651925158) (lf 85765396987932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 15839256684) (lf 15101305051) (lf 15101305051)) (node (lf 16980598971) (lf 93469628776486) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719730843) (lf 927848736091652124) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472891) (lf 1080987063388209196) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315726437) (lf 6936723444023752441864) (lf 7315726437) (lf 7315726437)) (node (lf 1958111) (lf 120958225186866) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208302727) (lf 3359023) (lf 891813885987291192) (lf 11208302727)) (node (lf 819750800901554310) (lf 1008906383028650038) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206509461643) (lf 1099000913752653832) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584210991) (lf 97866467393556) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892968591) (lf 3490139) (lf 13892968591) (lf 13892968591)) (node (lf 32439284441139) (lf 1135030264486920288) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426915254355) (lf 134155384815652) (lf 65426915254355) (lf 65426915254355)) (node (lf 1135043461982863588) (lf 15570108452) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429905047) (lf 13086654499) (lf 14429905047) (lf 14429905047)) (node (lf 12953526455) (lf 1116978477548339228) (lf 12953526455) (lf 12953526455)) (node (lf 1810589) (lf 1098983324385181746) (lf 1810589) (lf 1810589)) (node (lf 114852675792889672658419772) (lf 801731999043043366) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270363) (lf 107214597963820) (lf 270363) (lf 270363)) (node (lf 1564847) (lf 1008911876090232884) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 8560136001704948105224) (lf 7047274535) (lf 7047274535)) (node (lf 17249050865) (lf 108864268189756) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1138699) (lf 3506487) (lf 7453376421863937851452) (lf 1138699)) (node (lf 1333122668064718884) (lf 1080966176089964602) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 44535523139599) (lf 1098983321835044876) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577380161132323242088) (lf 801722102901522452) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 79724123619464) (lf 3309923) (lf 79724123619464) (lf 79724123619464)) (node (lf 33538661834789) (lf 837748699420786704) (lf 33538661834789) (lf 33538661834789)) (node (lf 1549304248956297302) (lf 122606955724842) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2039929) (lf 1098979471933243428) (lf 2039929) (lf 2039929))) (node (node (lf 3959660571) (lf 878304191582781456) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393259) (lf 1008901980485435436) (lf 138001394393259) (lf 138001394393259)) (node (lf 106390194929471084095537184) (lf 14965997636) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 139104664527037) (lf 101166478721066) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1269903) (lf 138549404860460) (lf 1269903) (lf 1269903)) (node (lf 581699) (lf 1135043453861691444) (lf 581699) (lf 581699)) (node (lf 8121098345) (lf 93467883945996) (lf 8121098345) (lf 8121098345)) (node (lf 3318163) (lf 13288276038) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3227925) (lf 15570108504) (lf 1597575)) (node (lf 1581217) (lf 107214597963828) (lf 1581217) (lf 1581217)) (node (lf 15503843527) (lf 8265123242996786741326) (lf 15503843527) (lf 15503843527)) (node (lf 16040943819) (lf 7748479264659274694668) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887580933094851559428) (lf 3260741) (lf 108857557303364) (lf 9887580933094851559428)) (node (lf 24741897609229) (lf 981897979403911246) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513271053890756624) (lf 1062930883168428052) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 111830139851395719213236274) (lf 945837291514511380) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14161240211) (lf 3178869) (lf 14161240211) (lf 14161240211)) (node (lf 65424633258023) (lf 8855301925681393827856) (lf 65424633258023) (lf 65424633258023)) (node (lf 8191345281055680184474) (lf 1826896) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1121531563521933496) (lf 129749620490276) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 33537050976269) (lf 107212853051420) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 927847081589604396) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925351) (lf 120952655151192) (lf 1925351) (lf 1925351)) (node (lf 2105595) (lf 9002902914162754109482) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630814725) (lf 3227941) (lf 9002857882564526833714) (lf 4630814725)) (node (lf 3557072901) (lf 136352529055796) (lf 3557072901) (lf 3557072901)) (node (lf 12175256455500754599946) (lf 122604673597448) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104396091627) (lf 945837291111481364) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5301723147) (lf 3244369) (lf 1098989367538155594) (lf 5301723147)) (node (lf 11142328850567594852366) (lf 1008926174237950042) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16443482323) (lf 14965833764) (lf 16443482323) (lf 16443482323)) (node (lf 13724936103172250681444) (lf 945849385739436068) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1220741) (lf 3416479) (lf 1220741) (lf 1220741)) (node (lf 1515577) (lf 927827290380140572) (lf 1515577) (lf 1515577)) (node (lf 16980353243) (lf 16375513183) (lf 16980353243) (lf 16980353243)) (node (lf 16846250171) (lf 11140628518) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506840682637) (lf 1008895937198424092) (lf 121506840682637) (lf 121506840682637)) (node (lf 138551351550138) (lf 1135039055815114796) (lf 138551351550138) (lf 138551351550138)) (node (lf 7852630117) (lf 101164197019656) (lf 7852630117) (lf 7852630117)) (node (lf 2105473) (lf 103366441533496) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208417415) (lf 3506479) (lf 9002902921859335503928) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 1116992774085738550) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832722061) (lf 860280996711710732) (lf 14832722061) (lf 14832722061)) (node (lf 16175194319) (lf 108861583835156) (lf 16175194319) (lf 16175194319))) (node (node (lf 18143082815497) (lf 3277149) (lf 18143082815497) (lf 18143082815497)) (node (lf 92487031319405306755432466) (lf 1135039060579942512) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 65426915254295) (lf 1004403883113906214) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986896951) (lf 846774590507466788) (lf 7986896951) (lf 7986896951))) (node (node (lf 10805747849) (lf 131952334995523) (lf 10805747849) (lf 10805747849)) (node (lf 136352328261814) (lf 9297996768450533867548) (lf 136352328261814) (lf 136352328261814)) (node (lf 794719) (lf 891816085010505788) (lf 794719) (lf 794719)) (node (lf 114852675792886373586534460) (lf 7453313359374526644262) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 221199) (lf 113260637044780) (lf 221199) (lf 221199)) (node (lf 96718788228421268288241696) (lf 963883575726948404) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6912794663) (lf 81373255860236) (lf 6912794663) (lf 6912794663)) (node (lf 17249018081) (lf 12617187388) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 5033517067) (lf 3391803) (lf 9002902924058358759484) (lf 5033517067)) (node (lf 32438747504683) (lf 1135014320964337722) (lf 32438747504683) (lf 32438747504683)) (node (lf 100949364644900102929432590) (lf 1004393986301149204) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132188991568) (lf 9002812830075578630164) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1204243) (lf 3539303) (lf 1204243) (lf 1204243)) (node (lf 64324987412517) (lf 1008885487811002384) (lf 64324987412517) (lf 64324987412517)) (node (lf 1794139) (lf 14966734898) (lf 1794139) (lf 1794139)) (node (lf 66528305946681) (lf 1044938474622779428) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6107389979) (lf 927848735286345744) (lf 6107389979) (lf 6107389979)) (node (lf 138001260044443) (lf 105557411659820) (lf 138001260044443) (lf 138001260044443)) (node (lf 123709958095008) (lf 134155384815684) (lf 123709958095008) (lf 123709958095008)) (node (lf 9445872513900345131196) (lf 111062083518506) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1564823) (lf 819750800632234030) (lf 1564823) (lf 1564823)) (node (lf 1663171) (lf 9298023804341949300790) (lf 1663171) (lf 1663171)) (node (lf 16712016103) (lf 7748398199865981878284) (lf 16712016103) (lf 16712016103)) (node (lf 3211529) (lf 134153707094086) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90119) (lf 3293453) (lf 14093533264) (lf 90119)) (node (lf 2214830097) (lf 927848737299611694) (lf 2214830097) (lf 2214830097)) (node (lf 1459221259480481796) (lf 8265069188806141919290) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1117024664621465828) (lf 9395896332) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13624254603) (lf 3350935) (lf 9002920938456868274236) (lf 13624254603)) (node (lf 90068884532266470469812234) (lf 981890282822516800) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 999912930287337614) (lf 860285395295158292) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 132507124990184) (lf 846758099712180244) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5570224147) (lf 3309933) (lf 5570224147) (lf 5570224147)) (node (lf 64325255864357) (lf 864770297587728400) (lf 64325255864357) (lf 64325255864357)) (node (lf 67626072694859) (lf 14966816828) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643749955258445145505848) (lf 127550328700964) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12550627475) (lf 1008895936393117712) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 131948911951916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942181) (lf 122609103208522) (lf 942181) (lf 942181)) (node (lf 1056891) (lf 129753781469226) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1597587) (lf 3391773) (lf 134155183489116) (lf 1597587)) (node (lf 1335331) (lf 113260637044788) (lf 1335331) (lf 1335331)) (node (lf 8486466157489704943750) (lf 9298239990318203011150) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 9002902897670079692812) (lf 1941613) (lf 1941613))) (node (node (lf 86321394720907) (lf 3227975) (lf 1098993765584617540) (lf 86321394720907)) (node (lf 33538124849165) (lf 1117005968225271886) (lf 33538124849165) (lf 33538124849165)) (node (lf 12470404365078690807826) (lf 93464864047140) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880275) (lf 11140382756) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004465157) (lf 3252619) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107957927) (lf 9298086833846011674640) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 1826904) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615707) (lf 120952453791780) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736280084) (lf 819744752848519196) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311917) (lf 963883575726948396) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925315) (lf 630578717038575624) (lf 1925315) (lf 1925315)) (node (lf 2056439) (lf 1098971775352111146) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1105927) (lf 3375401) (lf 9002902918560800620594) (lf 1105927)) (node (lf 6912598055) (lf 864791194952532022) (lf 6912598055) (lf 6912598055)) (node (lf 15772278987) (lf 860288693024784392) (lf 15772278987) (lf 15772278987)) (node (lf 16980517101) (lf 6936723450620822208532) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731956871) (lf 3424599) (lf 9731956871) (lf 9731956871)) (node (lf 131403384938639) (lf 1135026963804553306) (lf 131403384938639) (lf 131403384938639)) (node (lf 14765670548) (lf 122609640030244) (lf 14765670548) (lf 14765670548)) (node (lf 139104933028083) (lf 557092) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 66524816023607) (lf 1116978477548273692) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843421) (lf 122607492431922) (lf 1843421) (lf 1843421)) (node (lf 68727732019293) (lf 11140792358) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 121508719730829) (lf 1116999920441557020) (lf 121508719730829) (lf 121508719730829)) (node (lf 532543) (lf 864791188308672564) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 9127460872) (lf 6778560549) (lf 6778560549)) (node (lf 8658034801) (lf 115461069619256) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1188959098322862084) (lf 3375413) (lf 1098979471933440056) (lf 1188959098322862084)) (node (lf 7046897703) (lf 878307492936286266) (lf 7046897703) (lf 7046897703)) (node (lf 15839346828) (lf 122604942295052) (lf 15839346828) (lf 15839346828)) (node (lf 16040911023) (lf 127553281785876) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035389081661512728588) (lf 3473761) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1089973376620322978) (lf 7600761199080276983824) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 135804116164807) (lf 1004418176765280294) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130743) (lf 97862440861732) (lf 16712130743) (lf 16712130743))) (node (node (lf 87970997764232) (lf 783715955024183312) (lf 87970997764232) (lf 87970997764232)) (node (lf 94905178124558541550665770) (lf 8265069172313467502620) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827035) (lf 1098983325056270396) (lf 1827035) (lf 1827035)) (node (lf 139105067049149) (lf 8117414160427787976742) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 86441664369572614215221262) (lf 119859854393388) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 869299194305118368) (lf 1080981565829988404) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15638257831) (lf 9395535884) (lf 15638257831) (lf 15638257831)) (node (lf 9482761497348356702400) (lf 655428) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1106053) (lf 3457297) (lf 15838576720) (lf 1106053)) (node (lf 6509830161) (lf 1008913530592428078) (lf 6509830161) (lf 6509830161)) (node (lf 47834057990151) (lf 9150548936441364922432) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449960523) (lf 129751768203276) (lf 7449960523) (lf 7449960523))) (node (node (lf 13624369291) (lf 3473729) (lf 9002956967253887303740) (lf 13624369291)) (node (lf 129205167022219) (lf 1080969474624847936) (lf 129205167022219) (lf 129205167022219)) (node (lf 62128917192783) (lf 860290892853379092) (lf 62128917192783) (lf 62128917192783)) (node (lf 1990771) (lf 81369766592532) (lf 1990771) (lf 1990771))) (node (node (lf 10134659219) (lf 3408241) (lf 10134659219) (lf 10134659219)) (node (lf 64325524299797) (lf 1080943082922737680) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357961242) (lf 13289119814) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283625) (lf 945864778902454308) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698373275) (lf 1116982327450206224) (lf 14698373275) (lf 14698373275)) (node (lf 35738222026781) (lf 1008906378532012076) (lf 35738222026781) (lf 35738222026781)) (node (lf 876579) (lf 129757338239056) (lf 876579) (lf 876579)) (node (lf 1007727) (lf 828755795830571050) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2483101701) (lf 3522845) (lf 828760192534904882) (lf 2483101701)) (node (lf 417827) (lf 119859854393396) (lf 417827) (lf 417827)) (node (lf 15570878600) (lf 14965792804) (lf 15570878600) (lf 15570878600)) (node (lf 68727060930605) (lf 9932406804) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731940485) (lf 3244363) (lf 1099005860212703300) (lf 9731940485)) (node (lf 11068532865973856059428) (lf 981902379597906006) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16309215443) (lf 778276) (lf 16309215443) (lf 16309215443)) (node (lf 16309182643) (lf 91265370996772) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182836931262867980292) (lf 3449251) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802102669479) (lf 9150666003643397701648) (lf 135802102669479) (lf 135802102669479)) (node (lf 1567320846489067610) (lf 15570821224) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16980599027) (lf 1062977062656868388) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914386186389) (lf 864780749122306076) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570810909) (lf 1080981565829988396) (lf 68723570810909) (lf 68723570810909)) (node (lf 1597603) (lf 9127100424) (lf 1597603) (lf 1597603)) (node (lf 2023663) (lf 11946033202) (lf 2023663) (lf 2023663)))) (node (node (node (lf 79187223900077411688054791) (lf 3309867) (lf 1098976173398622258) (lf 79187223900077411688054791)) (node (lf 100617059360903) (lf 963877534855512118) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772246155) (lf 1004418174752014344) (lf 15772246155) (lf 15772246155)) (node (lf 7584211051) (lf 7305676346494193844244) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892706443) (lf 3342681) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176664227982) (lf 1117015863829921888) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16376365204) (lf 127550328922148) (lf 16376365204) (lf 16376365204)) (node (lf 16980582645) (lf 14093533220) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429642899) (lf 3539327) (lf 14429642899) (lf 14429642899)) (node (lf 8120639541) (lf 963856087936040988) (lf 8120639541) (lf 8120639541)) (node (lf 15101304989) (lf 1004418177570586674) (lf 15101304989) (lf 15101304989)) (node (lf 68727329235005) (lf 134151559610406) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117414157133615939724) (lf 10939170860) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1581247) (lf 1116994970222805044) (lf 1581247) (lf 1581247)) (node (lf 134156258181349) (lf 129751499767816) (lf 134156258181349) (lf 134156258181349)) (node (lf 8657969217) (lf 129754720993336) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9731907717) (lf 3408183) (lf 891816085010546748) (lf 9731907717)) (node (lf 7046733833) (lf 981886984287633466) (lf 7046733833) (lf 7046733833)) (node (lf 1695823) (lf 945832893937762316) (lf 1695823) (lf 1695823)) (node (lf 62129856946281) (lf 6936777493816350752788) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88520417976457) (lf 3162467) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339638579237) (lf 783705503087034384) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108007568553853078) (lf 93464864260138) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577781943) (lf 945857082320945188) (lf 16577781943) (lf 16577781943))) (node (node (lf 101165808386184) (lf 819744752043212816) (lf 101165808386184) (lf 101165808386184)) (node (lf 103916399648923) (lf 9298239962830412316700) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555800657) (lf 14965932100) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304224653501) (lf 1098969576328855590) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1564833) (lf 131954482479148) (lf 1564833) (lf 1564833)) (node (lf 1153027620231119008) (lf 1117015860944044084) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781927) (lf 945832893064970252) (lf 16577781927) (lf 16577781927)) (node (lf 3252619) (lf 15838576708) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 3424531) (lf 129756465823826) (lf 1138823)) (node (lf 12953329821) (lf 1116999921649516590) (lf 12953329821) (lf 12953329821)) (node (lf 12027736546106338197510) (lf 9298167925027583557696) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846266603) (lf 7748461250260765179916) (lf 16846266603) (lf 16846266603))) (node (node (lf 24740152582155) (lf 3178821) (lf 9003002003250161090620) (lf 24740152582155)) (node (lf 1053944578863022218) (lf 1135012670153392192) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1513271053890756686) (lf 122605479264276) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7852679219) (lf 7748542319452104507412) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 3506545) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593222676) (lf 9150404794865009737744) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510733373595) (lf 655423) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315284712) (lf 945866977925742628) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 33537051025421) (lf 85764860043292) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860085) (lf 1008908577555300396) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990885) (lf 1062964968028889170) (lf 1990885) (lf 1990885)) (node (lf 974943) (lf 891806189405896746) (lf 974943) (lf 974943)))) (node (node (node (lf 4630618117) (lf 3490079) (lf 9002839868166017318962) (lf 4630618117)) (node (lf 3557138469) (lf 131954482479156) (lf 3557138469) (lf 3557138469)) (node (lf 58829979639883) (lf 666607518017028104) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314407980) (lf 81368424153108) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1171471) (lf 3490127) (lf 1098987168514900038) (lf 1171471)) (node (lf 25841409253391) (lf 1080981571400237142) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309182611) (lf 103360468844580) (lf 16309182611) (lf 16309182611)) (node (lf 68727329415221) (lf 891806189405683748) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10537312403) (lf 3219847) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 819740897712635932) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 15838576735) (lf 15101305051) (lf 15101305051)) (node (lf 16846315739) (lf 97867675353126) (lf 16846315739) (lf 16846315739))) (node (node (lf 88521223348365) (lf 963877533110681628) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100906021021) (lf 1117015860944044076) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852597349) (lf 9002758780282980319240) (lf 7852597349) (lf 7852597349)) (node (lf 1958079) (lf 127555295051826) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13355786375) (lf 3408175) (lf 945857082321043512) (lf 13355786375)) (node (lf 1035927981531652258) (lf 1008913531129298998) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129207314768011) (lf 860268902083624972) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449731119) (lf 101165002326036) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600842263877932630150) (lf 3539291) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 63225878470707) (lf 1117024659922944112) (lf 63225878470707) (lf 63225878470707)) (node (lf 48934106587159) (lf 12819152934) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023543) (lf 15838576676) (lf 2023543) (lf 2023543))) (node (node (lf 10134659209) (lf 10939293748) (lf 10134659209) (lf 10134659209)) (node (lf 136902151184567) (lf 1134992876326256668) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980353181) (lf 1099000916571226162) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792889672658288700) (lf 9002812839971183280166) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270351) (lf 102265520603180) (lf 270351) (lf 270351)) (node (lf 1581121) (lf 1080969471201902644) (lf 1581121) (lf 1581121)) (node (lf 7449927751) (lf 9002857859474782650376) (lf 7449927751) (lf 7449927751)) (node (lf 17249050849) (lf 111063291478076) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2885787659) (lf 3522871) (lf 7748524327043827548220) (lf 2885787659)) (node (lf 1333122668064718856) (lf 1116994973108994106) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 61028197556295) (lf 81370236092436) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577312605488510992464) (lf 7748434233061047418900) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 87970662170764) (lf 3342691) (lf 87970662170764) (lf 87970662170764)) (node (lf 33538661834773) (lf 864770297587662864) (lf 33538661834773) (lf 33538661834773)) (node (lf 189122443157590) (lf 990885382885965866) (lf 189122443157590) (lf 189122443157590)) (node (lf 70926621122649) (lf 891816085010481188) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 6107144219) (lf 864780748316999696) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393243) (lf 1080959575597105196) (lf 138001394393243) (lf 138001394393243)) (node (lf 106390194929471084095471648) (lf 129749620613188) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 139104664395965) (lf 103365502009386) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1564827) (lf 138551552344108) (lf 1564827) (lf 1564827)) (node (lf 614467) (lf 7600923349557583544374) (lf 614467) (lf 614467)) (node (lf 13282196226605860044900) (lf 6936741460621285212172) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326211) (lf 120959567364166) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204363) (lf 3277077) (lf 15838576728) (lf 1204363)) (node (lf 1843361) (lf 102265520603188) (lf 1843361) (lf 1843361)) (node (lf 13893165191) (lf 8855446074954330406990) (lf 13893165191) (lf 13893165191)) (node (lf 16040943787) (lf 8117414146134136815628) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887652990688889487364) (lf 3293509) (lf 1098987168514752580) (lf 9887652990688889487364)) (node (lf 59926403964965) (lf 1008919577168183374) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728595) (lf 1062972117538930708) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 990873288056700948) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161436819) (lf 3195253) (lf 14161436819) (lf 14161436819)) (node (lf 65424633159703) (lf 9150449830861283524624) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956933029675162) (lf 14094426194) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315186360) (lf 134148203872292) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 51129237020685) (lf 783715955829489692) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738221977645) (lf 1008911876090232876) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990887) (lf 127550328922200) (lf 1990887) (lf 1990887)) (node (lf 2105591) (lf 1062942977796210730) (lf 2105591) (lf 2105591)))) (node (node (node (lf 9463472261) (lf 3260709) (lf 891810587452407858) (lf 9463472261)) (node (lf 88255274414894044026257412) (lf 138549404860468) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12175328513094792527882) (lf 1004393985495842824) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177963) (lf 81369766330388) (lf 16175177963) (lf 16175177963))) (node (node (lf 3154239495) (lf 3162451) (lf 127550328864848) (lf 3154239495)) (node (lf 11142328850567594819598) (lf 1008926176385433690) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832787605) (lf 122608834625572) (lf 14832787605) (lf 14832787605)) (node (lf 13724936103172250681396) (lf 93464394285092) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10537312389) (lf 3441021) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558581) (lf 963856087935975452) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832853149) (lf 16376389748) (lf 14832853149) (lf 14832853149)) (node (lf 16846119099) (lf 108862791794726) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719763613) (lf 1008913529384468508) (lf 121508719763613) (lf 121508719763613)) (node (lf 1135012671898730652) (lf 1135043453861691436) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315693637) (lf 103363220307976) (lf 7315693637) (lf 7315693637)) (node (lf 8658067577) (lf 12348588088) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355901063) (lf 3522863) (lf 7748542339243313807416) (lf 13355901063)) (node (lf 3825524773) (lf 1116999922186387510) (lf 3825524773) (lf 3825524773)) (node (lf 15906463885) (lf 12818939916) (lf 15906463885) (lf 15906463885)) (node (lf 16175194287) (lf 111060607123476) (lf 16175194287) (lf 16175194287))) (node (node (lf 44531361882121) (lf 3318163) (lf 44531361882121) (lf 44531361882121)) (node (lf 102816619585683) (lf 1135043458626453624) (lf 102816619585683) (lf 102816619585683)) (node (lf 47834326425623) (lf 1004406082137194534) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 97861098684452) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458901) (lf 734172510832263184) (lf 12416458901) (lf 12416458901)) (node (lf 1531963) (lf 8265006121918684200988) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 1004411581171810364) (lf 778331) (lf 778331)) (node (lf 139105067245805) (lf 7748461264554416341030) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 778267) (lf 113262784528428) (lf 778267) (lf 778267)) (node (lf 11806492703664705601568) (lf 1008919572671742004) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 108203214782563847118569510) (lf 7305577262904345001996) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 17249018049) (lf 120958896275516) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 80396297311661228071944203) (lf 3440955) (lf 7748542341442337062972) (lf 80396297311661228071944203)) (node (lf 25841543503883) (lf 927847087293972544) (lf 25841543503883) (lf 25841543503883)) (node (lf 131405532717255) (lf 1004396185324437524) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192107241) (lf 7305739396888977145876) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1543675923) (lf 3211625) (lf 1543675923) (lf 1543675923)) (node (lf 64324987412501) (lf 1080943082922672144) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398278219) (lf 12819300408) (lf 51133398278219) (lf 51133398278219)) (node (lf 66527500640313) (lf 1098981670956531748) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537361555) (lf 963859940119330832) (lf 10537361555) (lf 10537361555)) (node (lf 7010609527555859234970) (lf 113254932578348) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564941984) (lf 122608834707526) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445872513900345000124) (lf 11409162282) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1826967) (lf 837765199141748782) (lf 1826967) (lf 1826967)) (node (lf 1728707) (lf 9150512902146787754038) (lf 1728707) (lf 1728707)) (node (lf 136905372803301) (lf 97865930522636) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326217) (lf 13556645962) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p34873 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb1c102522380c217c4213522181a20334014521f8b42007412c521d87a61b9c0a483368aff15743e885748a9315242bf4e659cca3f7c0ce8e0aa4370f540649100a43308241c78175034d485e10588ed034e485644a882ea3fb08448fe52138e6a0e02908c073043603c402c80c904a9483e14683808af315742bc520d8cb619642d8520b87a60524199520991ca24b6497892ca40f179c30352058f3e1e9c3bd440787e600ec09690e1080d480e1ff84caa40315a4376842109dd47fe2b487ad23de1bb427751fd8aba1f442ba915721b147ee1fe86250b6147e62d0801d04b547de2b2821f0fae15fa1c1c3d1070547d610f857e82cb05948f9c21303e607328f8c7a10c2a1e028f7c05504b547b62f785eb0f750b6e11782da82cb084c0b251eb855a379a8f4c735070545263ea9148a3cf1f641f551e5843605b28f1c083005206441ff83fd0e66150428d50f18462179c12b4855a1e221528f0c0b9057d47762ac91dc870b0f441c251df87a21cd41c251dd8306073a8edc62501220a5a8ecc7bf0d721d5a167c3d5059d475e1e7821707cd475633386630b61474e26984f8a3a308b403b82868fd70a943f54803a1da200a8e7c7c10ead47360a584ec91630fdc30988b12391101601b8404a39707a40f98166a39308b403e8286a38f1a8c26347eb8b7e18341f9822d00ee00dc3f5489f91be227a8e2c1e903e605b28e1c10500720c44888910ba21604b28e0c8df104146fe11a8147022e096c2cf82e8a37b17343ba86d4a1c32284411c88710451eb62f890e084a71eb43d4825305a146ee3ec8780a3731f9411283eca36f19541e680b90579243e49d893d121d46d606480f6a3670ee48d8c7d907d90f7e3e183c704220e9c1ef51af8caa18bc33c51ad8f8a0f728d5c55d0f9a12542bb51a984420fb28d3c3f3080b16fc20251a580ee240a43cc5bd10f1468e34b8103025a0b6c8d0c0fb1035467e39787d30f7546761fd856b0ad2109a8cdc7e50b05466638687150f75465e03e828481f724d443040f581f607b407a45838aca08942c151958436464e06580f2a163464c2e285c12161464e78485bd1e1505be76382611e7905ae0b581eb02dd464608f84ba86470f2c191518f8062101403387fd8ffa22628a9c3c722a546360188404a3170fec02d80d5084d462619390e0a30f0f1c3e6915522ba46164449183928e21528c0ce2f04c239128bfc8e322fb24f4413517b829605b28bcc67b21e222ca397c7310e5e16c28bbc221019203e28bacecd22e73d0c1308dc6a2e31874335425984620962870c23121c145be1e787df06ae0fba8b6c3cf07dd45ae2e586cf0c0d45a62e587130c0d459e0ee80e6a2cb1ccc2a28780a2c70fec11080f900b6032c213516182ee14428afc6550cf5457632a8243057d12262b580d50911456e39b84b30a3d45662ae821122a615dc8abc89111d323ac474515587960d148a9c21107c14546021810f0051453e0a4821d06aa05b28a6c72d02fa0da28a5c3d10e7a452632c87baa28f15942a5857ea28b159c1e8873f0f75450e2fe8716a2831b3c3bf41d38d5e047c17441d183a207a40e9512d8b2244b431c513f85fe040c097513d8bba013420c47fd926e1ff289dc65f0d1144e618682a9047d44de03084308e431cd43dd471d8e421e7c38e51358faa1dea899d11d107944c63a58638920700ac06f809e8fdf1fbc4818634a25f228c44b440187e61002896c901126a23ba895c229006a0aac11f440987e61022894c60d054a18d2893c21302d1449605a81ad036e0812891c373040944862028639223f226c88ec9271205446e0dd80ef0169213688d884c8fe31fc449086c28fd70a1c42687eb112e1022455c8ab223724d444b511982ba055c10251178b8600ec20451158d0219fc3dd51138d5a1cfc17551118b8a0c4411f510f8de20554276510d8416079c2ba8831128e2382885c83f103f242c40f510983ce234c49e8832a20f028c455893510054416384870f0f75440e32e8688a203197c16750ff8e66147a87ec085016943ee2b285828c77179c196805d04b518de31d85850c6d1a360af815904091a1e34387a10d1904463058638821f04440878204a1f3218449a891c891319a424450f787aa0b323c2c56b0cd212323c1c7830f3a1e12865c235219543d62b58488a1e71e6c33d894521e3251c48650ef926a22aa451c7eb11453ae6306860b1d7143b649a884c914b229445648ff8c1a43b243cc74d0c711fe63fc887891871fc446147ed8fda23fa452c7ed114943b64808638916310fc3fa884e85930f5416447f58fea22c2422c935108943ae35e84f70e0d43a6075880f91ce054e48a880e82a3053c0a98028829b05440a68028a1cf051c0a2802887db0f3c1f650e5817203a2871c6890b921a2a870c06104b5437e2b38445091143761d9821707d9436e43d8947127143661e383dea1af044c17450d5813603825fdc34b069e0d045fd50d39bea0aac7c350d19bce3b5c1528eb2a19f08c41608290a19b0aac70850cb82261a941744ddb842605240b64dab83da07d40e743039b560c0c1808ed88f4b1e943ce8183070536ae761830d1fa1369e3d287a300b20174102440387e6100a6d2cda71b4a00ac0178dda9b4b369c6d580351b49369e01680330072369a864c2a305523aca863c21107b9) (ReplayFast.packedGroup 6 0x13e475804e905b23ac41648b791d622da443c8eb11a920464758810801b221c0064843910e210a404c88710111ffe44387fe90cb221c43247f391be1fca403c8df100d23f648a8912916b245445a485b922a216a477c92f11dd1fee49787fa90d724bc43548c7925e231a34ec93d0d391fde49e87f691f724f449d48d3927a234a43ec93d10f921a649e886890a324f442848f1928e23c2400c947100123464a388d0918b251c46248b3928e22ca43dc94710f521b64a3886c91f3242c49048dd92162372466c90b1199236e49388da917b249c45e48af924e22ba402c9271009232e49b88ca917724dc45d4835926a20d23f4c9350fd122fe49a88be8f37252c3cd48f7929e1e6a47ac9490f3523ce4a6879a91e325143cd469d92361a722efc8fd0bbd23be47c85de907323ec2ef459191e6164241bc8f10b2120d64778590906323dc2c8481991ea16420f3c83703cd205e41a81e6902b20e40f348019062079a086c81902191fee40b810c8fef2054086407f900201fa027c7fb009d00363fb800c8fe71fcc00647e98fd20032413c20b0aba15dc471893d104e05d40d3893b0e521d5c470894710f60bfc1b45139845216f489c436987920da21b5c3c906d5143e2af850e89c7158427144e18ac21382272c56109c911f62b1847c887b0fdc21e444187ee110221dc3f7087512ae1fc84aa8aeb15742ba45738aba15ca2bfc2110afd484e1e89212a1ff159c87f51e7879e479a8f8c7a923e147be11891eea39b15a48e651fb846647ea8f4c3d123d146262f89188a357083c8d551538fa2454a8e4c6132391488e11091b484a7034412951918d5e464288bc3f3222d44ae2e0912aa28f08648a35113846a444a8a6c3c9229944f61fa913ca2b7159c8ad510187aa4402165c3d505950b461ea82d0891b15ac246429184660a4214ac23305290a4e11982928a37159c28d445987fa116286bc23521ad121e2b58486890b15ac242448b8ad6122a19ac3d306690ce61e9833886770f4c19d438787a20e1a1c0c3d107010dfe1e8837e84b708c412d42578462095a12ec23104b90a5e1198296a19f022486742e5846a0b92174c23505d112ee1ff84ba84ab08c412a44f18ad213c2277c56909dd13b62b484ec86670f4c199433787a60cda86ec3d121b90bb611a82ec85cf08d417342eb846a0baa14cc2330531109e1fd842689d315a427444eb8ad213aa1f4c3cf07d10fae1e783ea87cf0f3c1f3521d8cba437a291c5670a45147e2b3851e8a3b159c28e45218ace14822bec5650af915ee2b2857a8b0315942c0521187f6488a8fcc3592439476e11991da8b5f16bc8fc51b3842e46ca887c569221d074e11a81d28c7708c431d46dd8dba0ecc5e7868f14760d549088bc88dbb1b74919c35516aa0f3c51d807100da01cc5888b8901363a9c6f3825521fa02d406682cc8dbb2fd41aa83e314761b7409181671d4e20be0a392588dbb0d541f18ea716aa0e244178b110dba2fbc8fac56523e91b765e483890dba48b604d8b88a4230b9c16b8ec0a3eb151c8fa482f979228ec90880930dba43ec5f746dd8dba0f2c39287c30a5a082c0d58827105e24f444a886f12860c8434b8756a3ff172c36a48738cbe1a2a425c0b12369212607c851580b209621f7c849079e087428a83ee904305040a4814b24ae2f2228ac849104228ec1aa8bc9079648cc28a806302b63a9c13991ff10e6212a28ac21d079e3a9c3d68ec91c5e32c451d8bf502ce3b4492681fb028e46fc5f482cd04b63b0426985930b3a167c8f681031d9e1b541ba87410a2a3b64922922ca467058492a923290e32f241e58a3b249a2fa42b086df02860c9443a887111d624bc41b887f03ce0dac05b827b059b095412d85eb0599496e2698be8a4b31eb412d85e7086149565fa8daf24aa491665891f5248a3b4a92ac4c324873b649218ec6909320845ec8bf50f8a0e241e383db111a24bc424827300c621c41e2821324aa376c0b6917b1792050492bcbe90dbe0c9292acbd9078a084c5fa838906ba1f141e383db111a24bc424827300c6494e0a492518276059a419c83303cd491e29284c4a47f00ec2044eed825e28e68708408904328e45fa9247245e208276ec105080d20865ec8821247e3bb2410cbd90f8a0d7491f8319078e3ab471a83db064e223476e892f0206212416d827310c600b446f88210259491e5fa84c302762d5492383a9245e2f62927c5cb0c0e48d62cf86d494732fd451c923490c3218449a891d0d81492e497884894733b0c925922f147149360a591ff02cd232647588c8a34724bc4384a3997b20d743e28319064e48fc1e38a391dfe38d41ed8edd111a24bc4248273005a468a925cec302be0fb4925487397d2245436f814310e60c92925c12317b20d741939233078e0ea410491ad112223ac41692470a4a48640d38bcf02e205dc1c192498e7e2faa923ccb923ea3bec922c52d17dd43e687c82daa483086c07c523d8306072291acbf51e7248f49208bd902c248d47b58f631b6a490e018923aa483057c1f6523da45e2f6491e923f874e2e2291ecf6b1ec6391c01d923b8d82102491cc89f124548de0818406a46b0ea4919c13b16a948c610b83eca45f08741f6522d8d8204ac915d1c1124548a602c922104b1489e10f816ca44b18f432185b0a26f015489b42c78f76)) (q (ReplayFast.packedGroup 6 0x6bc93d83b90ab24a945f783b7179e085405892a92557191c23652a997b20e241088b890fa24364444918317e64a9e07b80b701922f0432a827d05794a9610c8580a547204444852a1819243da94fc7d121b14a7690684630d06112c2fd85b0a5371924369877aa53301cc21684330bca45ac30386490ef54a5e0cf8e66a52b46ac8bf81a8a527124424a8bf317c64a463239102a51f0324933528d8fa24a1c86c528b82d64a260a4835ca50f455c2bb5283817611ea940c0cb243949fe47e867aa4f749ec5f78b5524fe4a04294928317d54a162228be2a50706bc3a192830eea3b6476385c3080248e691c86c4a50706bc3998a3d14761dec23186d30d9611147668be3091e2fcc9068688a5033b4c93fc553035d49f641681a8a4f706bc93cc54d0af5498693080e6a4ef224c48c527584461602939c2230a9149c69348578a4df07741b5526d8ca619ea935c57724d323a448b52678cbe43da932cbc124c719a487b52578cae0afa8f5c5e723dd243e0748871a3d619ea423c15310551b76461889c855f243c3ac41af8dba2f64157884717ea28f451d81ae8dbb0abc92b8846855f211c1578bf5071228f451d833d0dba2f641ae83d30292084c87d8bef10e214942938beb0276159c0c28167098e08140e5806d00e212d4040802890e315743e283db111623ec446924b1112084c1e387250eb244443ab86270d2223c409d864d0ce2059c5f980630d0617cc13c46dd867a211c15788710db9211e42383c4a4bf2fac21a8926908f211c91952558eb248ee47d88e29de746ac6edc80f01d1211e5aa8bf523ea2fbc29687c30aba0abc3928389067a211c5ec83c711aa4444444888b11f61d643ab86270d2223c432686710d122fca423c35517920cf45aa8bf523ea2fbc29682af0dba3b4c1218bc11712211c588809b1bce1184766913b092a2fca423c24100e603246d78847199b09a476a42af97ea28f451d82af24762f6492f81af842643ec5f781af0a4a149c92a8bea835f2fd43e282110712436444888e90aee084c51e8a3b1de60d145e483d31bb60524036807300e205a45888133038a06bc2488029199a2f8c0678204a4c302ec5f14ef38aaa3bca92fd23b0789463e32e921d231e43d292ecfcf1eea3efc3f58e00a4b706145f552599002238292bc21722d9495609d818502d605a40e580710156439a929c05100a60812926c13700511fce3f98818a48b1794921c5c90c0d48ee1579233843a45b2874c49521d246aa914c1e711e5483e073867923d7204c48c51e38cba122a8f0c5c32475470e2e49206a35b149426751a584264942157c2af17b20e2419e8bf50f8a0f6c446924b06ba28f451d83c5042646b4031806d00e601c40b08279162217cc87d8bef234a14942938beb030a131c0e584b5237f02ac01451a58f8a0f6c44588fb228e2fbc8d286270eba15548d7c6b3099d46b61099252a34b4444248849517c62fcc32e8682a32f106c277518f97d610d48c6c727124d20be05d80e8855f0abc417887199622fd443883e3079e28f451d914717de0d54038816102b62f241218bc10aaa3b4c2938beb030a131c10284b5244121c61208b891b5e09a476a83e3147a28ec1aa8bc904862f0442381fb02ce04e40999220908f0b3c880866717e6181c31785c91dad20be157882f04820d545e482431782211c5aa83551792090c5e085b304820f8c5fa92451b5e09a476a918d02ce07ec438518d8986458676385c31db121c616791010cce181a417c2af06aa2f241218bc1048220bc423c07300e22c445aa8b890136379c87e80b5019a0b22417c2af06aa2f241218bc116aa09041f18daf24aa09a40b38ed503f60b3c880866722d2490a1f7c65f05950b3608f86af05d50abe19e83ef07c60cf45fa8389105e0ecc5c48bcf0c621ca41aa8bc907920f3c8a3813b17de0abc031806d00e62c441078ea704e621c48a1884703b62fa443686df06490abe1e781671d4e07ec0a38821059a21bc13d8851055d20be1f1835524663a9c5aa8bf514761eb441781671da2491476484bf1d9e13ac92d51598eae16f43ac515583f2478a163c3d5058d44960219124a21b1574886512187e64482166c231059945261189258a28708c4926514187e6463a89fc231245144c63e091aea23716f48985111878e456286ac20721a9431e10b884a8a9315942a4494f87aa483a4a6c731229122c603e88b092970aa48f54949879a47824a3c149237d25161e391ac927b08a48e1493b87e6463249bc613232d24d615291a4925f1f8c34449278abe4582490c0392221246e3e89154922b00fc88d4913807644fa485c6e3228523ae3e9914087c30f1c1f042bd879a0af2141c22d05050a1e1168286851308b41444285845a0a12221c3f70885237e10690e48aef15742bb441387ea104a20cc3f508310c961e58324849b08ac12642bf879a0afa21fc3f7087d0c861e5832086cf0f241b342bb879a0aea11fc229047d0b7611782dc85b308bc16c48d5878e431a1eec3c707b90f6e1e383da87b30f1c1ec48958076100a254c3f9095110561fa8414882f0fd420b44a587f21292253c3f9094d14362af850c8a23157c288447b8ac611ea285c55f0a15205644a8814912722544494885912a221243bc89510ed217e44a885e9027225440941e791d6079a086c8eb0219) (q (ReplayFast.packedGroup 6 0x1442705d2df22aa2fbc11c8bf5077a060c9608b1109222f8c70585250a4e3fda705d15517de08e496f838905762fd45ec8211253e0ef49608b1109222f8c0c18b89111623ec44888110f86382c2aa92890c4e1d64391872725854a26031865d0d0e40942148ed309160aac05b80e09c1708e496f92c116224a2451e8a3b1c1607040dd80b30156439c0b352898aaa372a705c0df1c16084c0e2816b2512059a96fc23907894b7621a8445231a2faa8b3c1ed03f6059a5e4c149067120860399240847320845e482bb0fc606bc5c482390476459c40f889d08123f9a8b3c193026204ec7304bc990422fd45aa916717922c4296dc41d0b614b5e02a8258a5ab0a4c14891db0c7e02ac2344ff797d61cfc94c4821857645545f792d5162212445f1865d17ea1f8c0d783cf147a28ec88190e30d16189c31f85fb171216c411d823925ae0ecc10b8bcf22da0f24394833d0aaa20842938beb09660614222851c904317cc8aa8bef09221f0c1c48759127e492c8d1882100c610a413b8feb1fee01342ee840925b344bc20b48219b96037c1308e0b104207040b352d7971215ac5fa8b55078614b404d87390f761aa496b845b08be382a96bd0f5091207d40678295070d4b565e492c181624ade03980f497930aec3f181af17ea45545f78b550a5a2f2495b92bf80e6372a95bc22100c609bc130917701f2408c7a480c70bf609625e4cb890fc608848b6807306aa45dc07a80f917922f040548461018e090c34482550cb23d3414a9255853e3cd2916d2550aed459e8aa8bef041e1f0c1c4852d0aee238c473917d02a648b48b381a8a553179c12c4551843215442c051558576214e3f091f48b071f842c142bb87122fcc95b8bd9259e2fbc10882bb0f7a436444888e925522c4424a91ab10a61f9c444887b17120edc5e7876d0ede064c808900f1d9a16f411c9154a5534adc9678bef0576214c3f383b7179e02c410a92a8a56f214c9678bef05762fcc1c487d907664b045fa48cf830a1482429d2cf17de0aec3d08bf310a61f9c3b787710eda0e245aa8bd92566224441688b70416233c946852917d6133c091846d08c6024c21a8445034a2f8c0ee92238ca611ea467c38916aa2f649598891105a12542478b1117c6233c06590f5088a488a429cb55259e2fbc15d87d917ea14b410587bd17e64adc2bb92bf10a54ade9678bef256e2fca969c54f25a308642be52cf8a8e4b2610f857ca563088c2be52a782ee14ac942c7270a21214e1c492b0857706bc1c48bf3250a0aec0c983b9076e15645ec8bcf17124a943e7823b04722fbc10890d911222224474918310f6214c5888495235645563a183891fce102444e88dd11f214cc362817d0e5a40441b58775053e403a429cbf317122f3c0588215254d0aee5f99285035e0e245aa82bb17b208243e792b31122223c40888fd10a62fbc967928d0a4a14a45f5873322aa2c4496892c917c54b4605d865301d209bc33d515597e64a1415d8bd907122d544298bef04124b3c8aa928ca59f0e245aa8bd925662244416848f17c6154c467852917d61ccc964c4450a42063c1dd48cf96aa2f6410483bb0e6a233c0b8817725872fac94cc4450a41233e1c481a9034e024c09188cea32b01cc8ca48cf88da1dd42674853a4f24a1215dcb55250a06bc1c483b5171208e49618bef10a60aec5f98bcf02ea2c445c4809b24ca14a45f585250792233c5f1844508c612243208bc105264a5613e8f7ea4cb082c94a48cf84161f342ae80bb0ca6039c405880d02a622cc400917d11ce11f40d2857901fe136c27c812d1046233a911c52917d50aee1c481af17e64a145c483b5179e4b0c5f782bb22ab14942948beb0e664a6215dc20b0f9a05d42bb88e311d245f40d482ab053a0aea429cbf3250a2d549618bef147a28ec24a848f16222f8c06588530a4a14a45f58733088a4a6c87a851b0cca198425985b090a74a145c483b5179e0e240d78bf316aa4b0c5f784951622123c5f192650196088410587cd02ea455415d882d0352024c07b42bb90a62174441891705620dac049878f244619d45e0826305754996065827b04fa49928aac0cb16aa2f3c0ba8b891476189c14f82ab0352209443d836b0e461cb45f58541088a121c2348521083e02bc0c49154a587153495dc2250b014a165f9838917ea1f0495d914717de4b0c5ec821121b2223c47e92c9251a14942938beb030a4a12965c21325954a165fa87c117120ef4317873f0cf214843299284a59b02c410a92cb8276072a964cbf3092a123c5888be3258b02c410a927aa5872fcc5fa92bb228e2fbc1c483b325832e245e7862f258249bc5e087c1218e2c44961852717d64b145f192c7888a1222962c20f0176194c33c8917102222dc074847d00c6102c21652c38f824ac48d5526f8e5244c432a827d121a460c43d926f05794b0610b8495091e2c445f180cb016203da95dcbf317ea1f041c48b55257647d45f7852d041615dc95892bf8c5e2e2295ec9170cf54aee5f983c50b062fbc95bc495091e2c4495b8be2a573063c39f8520a56f032c110807301f14ad620d848b0f131ebc277467d844643ea33bc67d0f1219da959c20925594ac647188e711f623f43ac878f0cf14ab63e790d8a4f7032c07b41afa55a2c4493d81af0ab24a945f792931d994abe313846aa55b) (ReplayFast.packedGroup 6 0x12545f98be98faa4772458cbf51622463c5f48bef11622fcc3f0857a9163463c5f48bef16aa431c5ec8209264a22444168887014e124c5f188b1012649242958beb25bb11142be857b03d21e7429052498752082496e81a9264e05dc97e9249179d22c6053849317c6463c5aa88b10a5649ee5f58bc1888a1192458c0a709262f8c8c78b55218e2f6410493251112460c44888870f8a0ea40d792dd1c3e1224841846901362f0431391b7260e1ca4458518fa6e22fa65aa90c717b208249928891110e23a41e380a7035e157424a84910a5a15fc5f98be3231e197496e80b7090a106c5f491df17d614ec9a851df910e05dc39381e709ae143a863d0c7035e2d548ef9331035e49ec9aa8bf4a51b28f451d8529262e2fac22f8189090e107c014527b835e46a45f98b89076218bc9a981af08c23f8a8efc1af2662029c86381af23522fcc110848f24f62f8a863d0c71621477605381af147a28ec2488be30cba191c34185fb0c021cbc2a98780a18f08748638bf30fc606bc1f650c7814e12548cd8bee9a3b05240b446a984224a32053c6a926de08540d78a3d1476347468c8fd91712431c5ec83a7071a2fd45e781830e6a0e0c8ef91dd014e02b49b38295019203e41029253022e00a28eec21523b9431e5c481af1fb21aa49b7821526aa46a41f68bf517e61e741cd862f179e403c0c183850c3602c48638295018a03da9b7d36f1711382e14a82910c4a382a9b7d36f16aa1aa40d793551fb20e945ec536f97ea2d540d7936ea6e3151c5f7536f97120ec47ec536d883e122a9b5c8d311c54d8e86c9333835249864168890a44b02ec07346a9835e28f451d926117b22e2468e8d191fb20e941d3838d16aa2fd45e781830e6a477c8f49363010a4d9c14a93330cbe1f5489d868b0f761aa42f19224a66749845ec8b1126662fca977d2ef08114cce0d78b891fb20e945aa838d179e060c1d38bf523be4d8c0429367052a024c2a88bef0fa24ccc9b4862708be12245f186530176483a9b4d3651fb14d9e30d9365a01e0aa47665363971206bc9afcfd91c0e0a9c7665329886a1222930cb11035e46e45f7935f042e46cc99e83ed17ea2fcc3ce8b89265218bc7ec8bc1201e0e6c5e78183070a0a3432585cd1d9a4044153874f24c2381a9b0c7e3245d4d7e5aa81af16222e2404d8e071fb20ec41cc8bf5179e1f641f681e923be43f40218e610342154c805526181264ccc8d5900b11ce11740a9848924c14d763138466a6b7093c16f8028a3531f8c8d4531182ea4c429acc17f030200a29abc18704094c461ce9310a5fb05c40bb92fca6ab08848d853538a5a0ec47ef53518a5a0ea47ef534f830a073a40bc153102d4d364868678a697060c8ef532d82fe04dc0e653298f9a083c99a91ab0c5e4cb40499328a66b195405c88e111ce460c0a988fd236e4cd407353498f3e1e9c3c04909901224229a3c27d1eed4d1637487baa687195c23d53418e720e0c99fc6a90f754cf610b933b8fc60fb299cc65705794cde04992aea66b0a9433c5333835e08341078bd9266346e45f7532f8e7a0e12996c21324b54cae256851f0f4e13b292dc1af0a4a149c92d81cea65302e432a920ea64f05d41c781a8a64b0ea43e290d8a64702e407353218a5a1f0c2bb531f874a2e2298ec7d9245d4c6e47388fd02a623848c180b90caa4c668af894904d203a2971c3a925c54c5e0d785250a521e043998beaa62b1ea41c2531382ea4c46394836aa61f1f842c0530d8c360a4a8a3c7e1228d4c2e3e29306a6131f8c3455307a1b21d64982c8fb11154c0e09c924ca6031f5494852ff84fa0daa97ec52117d515463eb8550a5f7153c10c92f98fca160297bc73325eb061494c5271a4e219e209fc0b3027e072a8aac17702ea2fac5e7873322a94bce21a847aa5db026c97652738fae49ca978c2c9059e198c14b52bb8a9a1f5c95d52ef90862282976c0b904fa039c8db92eba306202a974c55308d14b9e061847ca5cb1f5c93c52e3841214b496652e18e7e148a0b9c173034d4b7e36f814309c94b5610d80f0a59b125494652c382920cda941c65325054afe05c929da1b24a8c07342e38e720b8a949c0c701f10b8e0c382e3070d49f632a92b324ee19e28aac4451c17063c2904dfba42a250a15dc2ab1bf508e60be872d06d506be15d82390faa06bc93e86471c162d541db92929c1708e415d86470faa45545f78a3d14764afc292852917d61ccc705929b25394afe8aa8bef041608e415d864724fa1f540d78389251a2f641da92939712403c89d8689053e19641498f7ea4fb0aec11c87d5035e45545f78647252644ec5888bc124fa2d541db855901622f3c96a8b8904fa434a93ec2bb04721f54323913b1782440c5f180c3147a28ec344915517de1a1c300920d25262c443d4864d035e0e241058e0b24fa2f6494f888923060afc1308553257d49f68aa8bef04720aec3ea86470d121ea451e8a3b0d0e18049068e0b041644ec5e0910317c6030c32c864d035e0e241da8b8905262f3c0ba827d21a60af4049927d10b9382e29286cb0ef508e696f8e0b22aa2fbc11c8bd904222fd41c48a3d14764a7c94688910a4a149c4088beb0ace06149668b111a32084c09d81cb012602cc05580e721ce02dc102450b886a11145f587270a161d5c24f86b3251315542624ff782fa)))) (q (q (ReplayFast.packedGroup 6 0x1102a0ac779038e0f02a09d10b047d504637c86c0a81f4bbc11f540d87a20f4c08f86af05d9502e1e883d527f150261e883d52619501e096922b0d81501635282e6a8070e3c5e854018d2e1b0a9ffc07701452016402883ca7fb2d345a5839116ad4fee37c80a6a7f3021414853f78ba6012c20c53f58dfa029a9f9c69b021612a29f3d3e7047d4fc647c883ea7df1d0c9f6c193077d4fae34b86c0a7d31dd41de53e7907e4f9647c86c0a7c710a427753e187a60f549efc05504a94f7632a8678a7b70e8c4a253d987921ca447853d78f9e4a76106929c9c9b00f401c8e4ca7ab08cc11882caa67f1ab499f53d38e521d629e8c7e124e94f3e36586d323a94f3610f814b0b021e7c27753cb8c4e1a225f9c5f317e610c29a1c0c326854f260a58166a78f1e7c9e2c7af0d094f0e47488870aee0754288522d8a4e1c9c3e1820b26420ebc91653c18116020423352b1841e02ec9588578a77f02c410a81cea77b08741f347fd8ffa100a9ddc18f0e7e147a9dcc7d30d9e1c6a926c7c324994ede3ee871aa54b0314063802880df152c3ee92a480d301bc0348028a5474a8c1f053b582ea1ca41b453b38dde0cea9d8c7c30a4e15da6d3c7a11b4e0b3a912c20f092248929d7c6df02860c92989c3b104fa4c4a9d6c52d03514eae1358ed4a753171c20453a7a4761d729d2ced704da40a29d1cdbd1f9a09bc7615151810a08cc8a853a19c1a0aac76a539f9c020aac7614bb3a73e2ecc2948b48a73f149c2968b40a4db17d4936539d9da2407c1558e08a737055427853998e4e483a08ec6d90e09046608e811904094e5e25684e8a72b0f440c18204a6db034c32e936ca4a3060c1c24c2b830a112c2904c258f3a1ce439e90e30b612cbe109915524a113860fa840b0902138424f851c96571c9c2938758964b2c946158b2f09223092592cb25092a124c6104b259656123c59253938cd24e4606a848aa7074e0c5dd538f853a32b29c6c29d1b5d4e2e7628e03053a3dda863c143218d4e261c6823984fa08e29c3c36b270e436294fc27d071a1cb40be929f06d64e1e43e888aa70b02149c05383976e125458053818c360a529bfd18505794d2e1db934aa6fb084494f537b8e5a3fda97bc54125ed4de60c191e8962f0cfc58b5377841a46dc3e7918311120f829bac09b1bcd4b6e2a98733088a492494d851b08c607d4259864125b6121a9a6c8f126994dce05d820709224c849b8c80f01cd4dbe0a186df03ce21d4191536781a2093c1675353826a04f40144817902e039a9a8c03f01694d0625684eca663173436a51938cd2464a993c2c9263f07ec19d53178c460a5a987c7270eb14bf618482ff06452f8e5f181a6a5a30bf46e852b188f622d645a88e6a51b0b548a6527b85aa0da2931c11305c9497e0aa84eea4b7052c277524d8aea48b691d8756a41f1f0c91651dda4420b3a226c44d095a1e9c28f51bf87fe0ff428e519381aa0b3a8aac55503e6051c0a292cb027e46fa863c6df06451136256851d09da11340a84e1f8912476c2854dd391c215da6d5c18d0a4115f62a3857c97df11145f74bf58f82081c317809b241d2fce03180e897df1e743d0852117d707d487a4be99bf606a25f1c82d11052f662dc8408971314ec2904b11808643f251ec0430169209e29688269477052c8cb48b183ea1482427d1c1109d143612183411e71142e06a9262835f027c40488a082e7228420440f3824a05ca053c0a701e62c42053c1af014e2fd20d7c50d218e2fcc10c8be917dd029e2868bf3014e06bc5c483a7267a2f62053c0a701e7143410a90c7035e28f451d80b103a236ac0e7925f01e5029e28690c717e608645f78b11014e2fa45fa40a79622143405381ed042e142c5ec40a7814e14348638bf304322fbc588849117c606bc51e8a3b1ba602cc05588b117b2142c0fa80d3249a0732285c0a70a1a431c5f9821917de083c94f888b11f6224444387c309222f8c32e921d21ea2fac293850a916314344588bf29ba72fcc053850d218e08645f7849117c619740d78a3d147607446d581cf24b6387c245817f0302037c20f80290082374a10cc219261d2fce5f99155162247745f1850d042a431c0d78a3d147602c48c981d1039e497e020806b26b147762868215218e029c247857d17dd4556863850d014e12549688beea18f15542864bcf87a24d025aac04124a600a2458c1af267914362868bef23ba4ac4458450da5fa2fd48ee8b55218e2f6410481af0a1a024c5c483a5253e2244416915517e61f543238781262e1cd49938bcea2ab431c5ec8b55116214345c483a5015202bc04992fd17ea1f448ee8209014e123c5f180cb22aa4d8c2948beb088a492487a87a1251914368638bd916aa4c7c97e8bf523ba2d548638bd9041206bc94f8891110e14345f987d50c8e1e0423493170e461ccc92f450da3ba2d54053848f17c61434294927a8a1b029c2478be3218e2f645aa8209253e2244416888723ba119421a844517d605dc0d3850d0246127c26352fda18e2f648ee8b55035e4d4294cc1f501f147762a98b55218e2f641048bf5264a222c47d8891105a221c3e283a90a4a14ec5f581770e4e069c3ab850f231f048c359849f099522c6458918f16224a645f987d523ba15ec5f75299814e12548fb8beea4931ccc94c518f91622c44053854d17de) (ReplayFast.packedGroup 6 0x41460f981eb0395412630e84589dcf18542e485b09d47016c102427184e24eaa74dce9b1cf20bd471f4e9b86160bdc7734e759cea0bec18890489ceb3a6c17e8e749d2b3a8c17e82fb1d293a8e7398311208d39ee7519051062239ea751c2fd05f63a8a620ccd704c23102a84d33f05d5541e2948574a9d713cca75550589fe527429988db1181540e16a8314a5bb19842d845378a6e4b72a80c0b9092a4dc48d551118fa24442a7fc0bb0926194c23e52f9844a4be2a7ec085052d53ee3d087a90ef553e63e98716a86f1f7ca1b40f7844603daa7bc21707d553d63299462a9e705dca7654f18416069aa77c20f09224ec2a76c20b035153ae3e4811ca9d323b44499152a9cf1a5c16d54e586220bfc65954e3a9a2102c21554e189a64fcaa6fc1c1162153762cc86d4a9b717cc21554d982060bec20347938a1e1e4c40054d786aa05a2a6ac6a30975534e3528c689a871a9436a48c5918a24a265cccb919660c2c6a14cb985f60bdc65c50f982061a5c87c9420a95315a42b594a8a9a334442b585692422336266fc30b19bd533e0e08a3ca99b0cdc12d53c581f608bc41a82dd0c124f12a65c4bb0995532600c82e8a98f1b3c1e254c5807204b2a61c89b2983447431954bf810a0a52a5ec3b90169315e62b842aa977228c89e50e9841e43a2a5cc2e9070d52dea388d2099bb33746585485a42a23da88dc3f3290a446aa5ac32704a950b6450880928593376699826f04da098c66e8c8502c2310a66ec5690ad63374908842aa96711c4a4a54b1898634faa57c89d119a474aa56c61b052d52ae3098834a95332949088cbea94f08443e883e122ae15faa52c49f099951662b4856728b1528e2dc8173806e028c4048172a943186c325549f8b7600d411f549d89fe0b5aa4dc11305d5526619390ca97fb171c5fe4c758d4a31d2a3cc8c328f1525e2c68440a92b01342ee8416a92715640e65491a4121c1aa47c60b1182230c457889d0882000c8d3548d912e1002883d10708811fc63f8889ca917170c2035489820a521ea3d812ca2370a9488d51218b7e4482a42c907113e1012a41c5670ad65206048862508b151fe089947d8d4a0baaa3dc81f28f322742015477806604141fc9467080911de23c84772451030600b80b4817b02f406087e8a8eb23ec3aa547386da0ef2a38c5690ace4642a37c36d077551b6096922b0d8551ae0ff81f100e605b299cc0c3267151a610594610aed519e8708128a8cb232c44c537f8186195c9bf527fa4fe0f82a31c7cd092a46aca30d2690cf5517e0249140a8bb1f3c1ed527fa4fe223aa2dc2110fa21c9c29383a327b64c143ab5459822a12eaa2bc66d0c9546461ff9190a8ab1f0c3ae54538e7e063c1c253078f8a1c9c983544f8b7e510a34cc6990e520b72a1bc21d06b645b2a0ad2090e094fa63ed871e8e431f5439051a182061a5c17f812d23420b729e2c35f052d4e6e2f38c6ca6c70aac49052ef86da476a8e8c36d064e0b92885c7db278a1c5a6b3c30d054e08fa6aac7330a3535162cf825a9a5f0a542ce82589943037c0524c8f88de31ca643c1850a4531d61b682ea98e701e4305843e98e3183415291d098db0c9c12d4c69864e0ba2632c8230259318e885912a98bb1bc49cd4c57884e015c2194bfd807a08fa1b0c6dd081109266568d451a1200f42e38bfd06c231746318c5718ca514c17d8103047e20ec420883d108603ec8e0911d025e06841248c7105ba12f434d8c6c98bb317463482f505f6323a634cd030b8e00f46394c5d8b8e00f46438d41061631ca1b0c5c7007a0d846348c5d18e6350262ec5c7007a31746b38c73a5de513a62ecc811a06040c34b85c7007a3174a274c6986c2171c01e8c6318ae3194a298c75020608fc34b8c5d9076210441f80fb238223e416e8913073a1b0a5feccad286e317c6568d091a8a31745fe84cf07a20f3ca0a4c5d98ba0d8469a940b0b8e00f49778d2f047d0d861b08c870622355262ec3d107a60f3c1de86cf06b92ff61e883cf27d12f0e1049362906306a4383892d10510d8617e82fb19410b5e085869b0955092ea1188f284930d846348c5d02060fcc1e983d5079e06841ce838f18e20444639877317fa2f0c16b8cd704560f441ea824b049220c43f4860900ea0a62a29c29b05523174a048c72a8a3171c01e8408a89f08fc14d940b19d551363068638a8970e445be544987c224ce449893290cb219441854478b7e00ec890544181f60b6a6a2ccad05a651042e385c51a895106684943b1902510437a940d288e0c4488b889d11f21b0434a8d1ea88f50f469d54458c1a18d2a20d441286f50dc66b54438812447c31a544187a650fe1e7835ca87b0f441e99404a8770f441e99262a86f097c67f511b8c1a446aa15d1330c6934be14f8cea99af32b4697826f19ae4f846204d2fa86e34ba634cc5d285631a2484c0a312120442a1cc8a5087d50de66b83d307aa43c2a1ac105025950ce8768286a83b0f441e983d5052650741485431a7ba21544a453e5913a1a5c9f2542f8b3e095a6bdc5a50da935161e883d31af650146a2542d80ee027aa15c3d107aa50a631280910531509e309843ea84316dc17f9420a84b230c45454238ac6030c0f354218d2e5042a0fc6050e2d50762ce801704b9506e2e3940ea83349840d3540f807a503aa0bc07d0c26)) (q (ReplayFast.packedGroup 6 0x13cc0524b1781ae55ba58ac5390ef52c165828b15163d2c1658b834d068e2c1258bcb17014d2c4e3e188b495c72c4c1d183a915c52c4e57683a11625532e29d94caab731ebcadc92dcac1704542625609859a51fc263556f8f6e1ed408b956eac070234b01466b8b4616a433556078f960f72b02c5e9084d300e35282e896c3032c2434b5396a62f5c601839516c1577eaef85748e0f1f2c38356038c3e0a62078c1eb01e15676ad6959cac03289454a86b9153157ce1c583a107462d72ae5c1eb2b954cce35295f296b7044c5ad92a4a4c308241d095d924c206925e6c20907424cccaec4b5b8b560ba25a9cb5b16a60e3c5e64b5b87420e2c5ad4b6f87420e8c5b755ff8f6e1ed4af2c08301020812aa1c7b70f6a0b0c1629542a2471edc3da95e52b06448aafec11b06de0b92afdc61f052957e616a90c6abef0234102529983d24a62afac3ff098957cead484caabe3009c01282e3241955661ff955882ab0554ad4833aabdf08cc11a8a872a8e2992af6c53b0a3557aeadf8a46a1b7436c9e955e982820cea6fdc7270a5605dc6fd47058d721f24382515b831e456a886c52902ee4432af3c53b2775579630f8292a2b714ec8ad55e3878a0e0aaf0c53b0a3d577e36c9490a64f08cc1188235264d577612193aeabb71e843d7941eabb308241d083dcabaf083c2488578abab167c2d2866a9bf7069c6fd91d8aba702c42ac92aaaba30ffc1fd8c5d13c5573eae78b35071e2deaae7c3a107162ce2a94c3812a520e0aae6c18b052957263d487a12b91572e0fd80f8ab93191ca9b55c7a092119a87fc1f321fd571625984450a35570e30a864aab8315540e855bf846208d419a55bd8c3e52fa382c7050ae956ee2f0860697c74ed41ce817517c556e620d9598a5bb199496e55b7968a0ea45de55b58a9a1dfaad9c3af167556c63d091f4ab5f12bc27655ad87fe0fec27455ab8d9216c2ad4c23507fe1abc2d855a793e227cc2d849eb93d227ac2d855a582920d648f255a385c20e0aad0c72d02fa143aacfc2fb283554ce11982312a6556760a884eeab3712bc8e65599895e13a2acbc4af221d56561a593daab271914343559181ae08123c6c6b90f921e32ac7c20b15c956362a08520ab171804ac4c0730865561e16a86db0626562443381db2b0d5626189886710d221ec49583690f0e1c0aac3c86d2a2156160a593408f1b15cc382c8e511c624b447d87050f1a4762ac1c0890529560639381770eae55fe6fd81a6aafb1ca41b3557b8aaa11b2191d1a30645212696b8848aaf3151446753a78db64f6290bc7c90af13c7e0aa833a89c7050c2714ee98a5a4c841d793a69dc705842194e7b8f421ebc38b4e75a42e15da57cc495091e2be2720ce7b1c823ba47984e3b9cea3c7c71d82ff1dc5515647d94549dd30bfc1888ee8aaef07a428f557583e60cea943c7d1250e2352ab9c8fb125555763e685789c8339ec7204e959d2a5572aa1d543040955c63db87b50f5e0cec1bc8204aadf046c102556d82aa0ce2ab5c19307891e063d487a1076e1e02071c80f01c5554608d9550aad308244a2c3a91289559e2aa92caaacb11b4048853b08b1558e0bb8be9261d554ea1b8b46a90b554c29053ad8aba52149d64bed8622506a0d5c52d264245fc0d548278f86209a5f0d21123160b22587cbe1161e12445f64b15962a0d0c5835561838e0f12aafc05d04b5557678a8e3905fe3b82aa4c0832a91556e0c0818b078555662588028aaaf15043bd5547831e0e1a609c06104b1302e02e95469267302c2488c128e0f0f744998706a82b1ae4a0a8578aaab1ae4916554383ea550c1645553831e06141e1555186de0baaaa7c53b095a1312aa6c7bf0d721c12aa5c63b0409014e02a80530675030600780c09d530bfc7545549836202d2aa3c32d04b5551644b88a30831550e1b9808d25e155061b98296aa7f1554267553d876a0baa078c1fb01e115fe2bf915711a954ee110916caa73007c05a55378aa61dea052d4910af1028636d87068007029400180a0aa6b12445d5553381920b225cdc3a317792e565ca83a307162e6a5cacb95072e2e92a98c0c9042a03e2a97c1e903ea03c2a96c11705d154ae07d82dca9cf040ca7354c9864e53246365529811a0a52631c03518c54dbe2b0936e984b1ea4612535b846a4d6a650c02b19414e662939398a563124495854318caa50c2a93d3a120514eb610593aca2ab07ac8aa527d8f9e49f2937c39b24dd4afe10692be904f0e5c4134ee78bc23b9aa83c20b2a0d54061079500a9e714a4a79523f8b7248fa87cc2ff21f11c861e88720a6c708a49b15525806e1022088c5bf0221508e1e694229b4f03446d3413f8aaa04fa94dc55325354b3610792cca2bb0f348ae4285854a0a12a91c7e322d94ace1d292b2a76b0e749da4c2b8a8630aa992c20926494c861059320a493150492452f58a864bd24a7c73d129d15263eb8548880b0fcc2024937845a24da490c229124123563e888d4aa43032c8f1551faa3e548453d838f139154861c883a91355547e5328a97073a26baa8ec2350466546e1de83c52a33060c1c3428580ee183414255178b861022a8ac449019e121a92fc6f124bd544e2f085e30f75543629f950caa231b6c191550f810a020487b48b58aee22d423e550d895a542e0c2851ea7571ebc3d486b12419) (q (ReplayFast.packedGroup 6 0x7640f2878b199e00f436e96c328a25aac44b88a121de208c42188a31b3e17246cb96cf022a32744908675122e204407090d5012e0a741538913087a33e46b28d5325de362208acc330b3616642b1855f0ab6010408a802900ea10f46c4808f01164462b67c5630ac2011c02b84151b01367e6678d9f28a2227446685610aba13da667d6cf199d1b7620486dd2da3157c2b0869509495b3e2e48cd0ad97157c2ae96caad9b021c01456c98abe158434a96c9234d5b2e3a5852ead931b7425256c78102021c87a443b8ac6157c305843aad8b045401456c38ac61574a2896a509315aae2b1855d2d5501ee876807b050e05e43f456c18d360b6ab5fc60b08815af63e68576ad7712542498bdea50f084494356b987a61b9c3dd56b78dae1ebc19296b584820b3a738c5ff0bf216c271bce3706220bf473853178dda13ba76fc375262d38de71b82ff1dbd5ab632f91012d5a0b2ab59d33f05cd4f9e2e293e6aa97552c88056b1802e033412d91008d571aac35387baad5f1ba43dd86ab09e15ab60668296ad575144b528496a827040c17d9412ad53179c12d56a7893a5a9645e889aad471a8434f87baad43081c1d8809b0351571639b95c4ad3f1cd41c3569d841a0e9c86c569b8c0a1a0ab4cc7db2275495e0619256ad2f195c1218948ad2b340467f9114ad271b8c37085b0ad23102c9c9568f8ca6124c33c5685841a5a12b46c20d01761f3c3298493121d5a2e1ac8bc8ad13106c8cb81fb09155a1e30293e8ad0b4a8c074567d8bfa5a12a75c7cd2cf951263e4834d289253aab42c6030e5d5a0e3e9877aad03106c9c9567f8bea1f1c05c915f10aa4572380c7c7092a59f447288e7125a23f438087950cf559f610784950af159ee36394f8856708dc15956798396024c12450d38dca13ba2bdc7dd0af537de6fb90d304da099c75356778c3211622f6c5ed0f7506063ee8580827304e409983d5244208140c09302aceb4f54014922100aa0b3ab39c23105a159c61069644acdf0ff423554d5899e5354263566d841a4362b35c5930b3a192aa25cb7b28962e2ab34c2070762026cab156678c2e192ab32c7a90f3a1a12b31c5fb0c021cbab30c5530f05597e3ce87a70e2d597636794f8acb71ea43ce8688a70f17fc2fc872e857b052419d41dd871a09f43e786552cb60af40eb81dd270d596e42b918310fa22241b581d52559589e99c9343116e2172098c21f0fba43ea095c131000a04aaa34c7cd28d1068e0cf81a31cb14a5e94b8e0ca1a30fec868402d805a102294fc211253d3cbe2e38f2eab5f189cb13559b8dd256baaccc6e92b314b9e32b92e68cfb1f7433e55798e6655e2ab6c6e92b355186378956c982717c46094c2b8e7630aa9bcc3b726f12fce3398bf2a3bf157c8ef444da37e1132a16d4612ab9434e7a5825f1da943462f485b09e3b1f242ba4e29806e50b42044df79f9a3b0c1318f389bd31bec37e86ff20553006868964f21a60a7470742bb85763004714829d1e3937966f482ad05460aa46f24de9ac9637a414f8df6ac970aacb25415582aa443ab2cc15b0409595e766941b1fcd59568c1915ca127106c92f4f65a1263d941318ef8aca73b4480e82631e8d4fc69f886c4aca30154b1c54bb83e6147a46dc8db11353a96a5d88969bc7378c1508ea4a473170c01d9238a4ef38341318df29f3f3e7c7f0526b9d9a40341318f429f3f3b141318f3a98030aec7cf4bf997f20d141a88c008bd717ac12b4ebb8f9a49ac33c4deda4ee586215dcded053e0aea6f6cded054a3aeab27d0d1053e434ab26d6492051592e15282ad1d6959266e7826f1dad24d60818c62900724d4401828481e303c48f2564781e2059ab22d27725592fe660a834917f1590e1368ed0a4ef49dcb0b542780fa509a6f8c2a7053637c2b20cde71c5e067c7695239a47210223f9c04d0fe53cc62e18f30ac7f0d441a48b8c9b6709ac6d9563d853e3dcab1dc5c520593cbe2df85b91e5d42b62dd85c10b8e42b2b1cc5eb04b145868b085c50b8e3fc2b1bc69523c13da614f8e4a9bab3e0414f901e9b9b33346e68dd51b5d33367b48ccd1d4d3da613782611e953bf66e6826d1b5d375613782631b6536d634a86c29b633bf46ea8db104c636d277ecf691dfa09a47564f6984c209bc7b45635915610fab19cdcf1b5e0a7c6dc56319e7236f41308ec2ac5f37247a382611da158b6807829f1efd58766e48ed104de40721c7c38f2c3957ee16195faac5711fc8b85629a1ce05b2b13c5bf2161589676682ab1c0d587e864961e9f133e2414f8ed8ac473b547c2829f205158867bc829f1d8d3dee764829f1ef543268648f8705363b5ab0fcf771fc60a7c76254618f9a5182b0ec1751785586e0bb852929e158663e783e0ac2f1f3c33c5269a4d219da37dcfc9203a1bec8105615a3060afa938c7cd24e1584e10896118fa215e48ab937cac1f1f3c33a55cda4ee4ab28f4d2132b9a47a2b01c3fb085955fe08f84caaa2355fc3ac54158f925052442c7b70f6a187c14c9603011208121e4c3c90db60d0c16a88f710ee22140edd51103b60da2383c4f30e0d2c5e172801f162d583616a88f510fa4ed286dc53525f1430686d9310962f0b9400c8b16a17f0e541cb8b64a0cf05dc5e65065a0ca1be48335063a0c6430437d90beaadf08442bc40e381c615da052c7c90db2) (ReplayFast.packedGroup 6 0x2d9c12984230842062421485630abe157460e8aa1153e12642b08c1b0f2207643c584ad15422a7c359814b239a1b94610844d0a3e1494261853d02ce05ac611821d067a1b74604444d831a4d4c8e541e5831a21620c4c5610aba158c2288c1b0abe3074256825308462a8454f8433089a06340c4802900820792226c5610aba158c2288c1b0abe3074256883115422a7c129842109325782151c03f2d99094e2ae84510ac620c45508a9f0ac2306c2af8c1d085a01c422b41e58a76131a09fc4510ac6157c2ae8c1d0a8604fa0e7c14b0373084c0b3413f83ca11442b1855f0aba30742b08c1b08da04fc25c8c06827f15842ae856308a2306c54f80650abe30744568831154230ac2d886ed0c4e06143c8855b04a604fc0e781ef042e30240dc8c230ed21ccc32387bb183e2ea48ea81dd178906e603286b30f2207643c5839109e21d5209fc185037204fc22642538426072a0f2c4510ac6157c2ae81930f22077c0ec81e5012602c45d48b2304a6189c23182a30b820a7c15485d1180e476c1b58cf719de220c40880e11276236c29845d18ac215742b18c1b0abe12e460e42a38ac215742b18c1b0abe307415184b98e7e5432151c5630aba2ea40c9855f23b6332c65d8ca7054632dc0e08c77007614c446d91a684a715742b18451153e01942af8c1d115a20c45508c2b0b6217442b1855d175202cc055855f183a30ac0c28aa1153e158460d8cd108be233c28e92b90972301c14b8029194e094c13e8bc48ba3019422885630abe157460e88ad030a20c45508a9f0ac2306c61585b10ba2117c256851c8ba311446bb85d10ac215742b18c1b28a2108444b8d811146104a418c0650b9a34dc03285cb1062114403285cd0b96158c2ae8687183d114e5f4875688a3114c228853b17dd1b761d4851888a74b3c228855f0aba15842298c288a331d5c982960689e34c1486c445189e2114428c806489e3114420d84512b3247d422886dd0abe157445e84f1157a2afc96e848b03f6111c98b85b0917b01942e5842a89e347d42ae855f0dba2af455f845100ca22f446e84f1090a1a8c96e48dd8836114245ec8bd00c91b76228844508361b7245ec5cd08c5114645e91f50aba15845588ab30abe30a403288dd2b8a111423185cd25ba2fac22848dd8abe15742b08c29088a157c2ae85611852107436e4451893216c42288520917b47d42b0855d0abe14ec6144519897a1462458c44508c522b635086a32a15229e0c7873f070520e61ad83e8906319cc69847fb8dca465a28cc41b1061144e20d91e288a71e843cf968880ff1814345406580ca01fc29a92c880cb01943fd807e80cb20e403f80650ab615842ae83ff114e10b42568ab1096a12cc96e84850916114c28c851303da08045aa84ce914f0ffc41c807f00ca15842ae841b083a2ac424c84b325ba16c422890f503ea2e2242cc189005120e62b1855d0ac2306caa7807e8ff714ec2624457895a56649cb84eb0f4e1bb40f981510b62115c2914797889657b203fc5630abe15842ae87970ff630a460e807f106313ac27481fb0f5e122a3fdc7970f33151c2624797a59e15742af8abd0ac630742b08c2907fe019403f95b9091607ec98b91970f5e1ba424284470b6113c624284870f5e07ec278473783ea148a36ec485090e1ea4458462b816211922efc18f25c113d629e8d5489331cdc39d85b08877197487a42838bc61ba42d841e38faa1a2208ac8bd114d0436186941a812f232c48f407f8ac6157c2b0855d1852106c60e4075917622b2032cd0b1a7a01942d98d250ac2157437c840128ca13d2032cd3d012e34c42e488dd112e228408a90ef108601946298c3b087600f4b648c4b189a117425f8c3526c630da032c8991176225c87785630aba34dc21d8499092e037c0328c5908ba3302032c0650062228442191390a4a227446688230f2e077c0ec878b0ac2157403a8311124209ac3179239186613dc41840758ac2225c4518563082a0364877843b0b6600c436e889d119a23e4450807504d6098403f858b0d2e327463d8c6f195e021c0428cf280ff21fc2b088a30ac610544219139045203ec1f985b30f321e5c3c881df03c601fc17e8bfd053e18ac1b5883505b2177c43b832480ff21640f28799057e21fc2b088a30ac610544219139045243bc21d85b30dba43b41f9879103be078c1b487fb10720434006807f0c1a0a0a41cc7990f2e24c441c8c828ff708a43cc879703be078c0f2829f0c5601fc41a87e9021a20e203ac0d9125a15844518563082a08a42d980310dba210c1f987990f2e077c0f1826b04c223bc641862b106a1a5c3fd800d00ea31ec6578c6f897e31ba63dcc93191a32248c48c7a995f070c51e4c83845216cc1f98bfd190620d431487970f1615842ae90ea990716346414c9d84522284421889707e6183414f883517fa320e35b912098670c4409542d98d2e0bf416c48dd8b6624ec6298c3b0a5f00f48d34115913a237469b96cb1a51025e69e85b3291a22fcb6880970b660454200889d11ba23342b0855d09ee5b2c6ce84bf1b25045665780972d865aac01e94511142210c89c889d11ba208c031855f03be07640f2855d022a0384406917d186618bc64e8c830a5e06a40954c9d8622320a619d4511142210c4908c82822b4d8c641409780c616cc3cc85630abe))))) (q (q (q (ReplayFast.packedGroup 6 0x5e63f191b321ba48c40bc8994a2df14944ba85a70fbe16bc8b79491a1ba5ab28b7c7df0ab2166401185a721ba48c44b2864b052e071c6004975842e25d48b7899092eb25b41fd83ff18ba260436c84f30f92542c4be834f26c6263424785f5292215ca0bcc38912e225d40bc896cad8b57844c055edad8257b2b61d6c315a21f3456c56c38f8e1f2456656c187fe5aae09d84c6ad4f5a9c56a4aa58922125455256a78a522b22b52c0230b4e1ea439a829721ed5a26013801d0046169c2d096ad052e064412d926703da080c0fd916d065e0b1ab3bc3fd07fe3552afbc09b046e379aaf9d5f30a5614b455f55f3937e149c4dd55ad8aaa26c2ab1c553153154d637295aca61f0fec1ff86db0db2292462e8a84a4d354d44bc950b15020ff4af98a8d092257dc231820f0c4e191c4ed8a990f86558c47188fb24d226c4a308a890a4e4c3a934c52d24d1558e99093b12ac559cea308a88abef542c54089792a6a57cc5468491041e1494afb86270c8e276c54c87c30aee238c47d92691362150c544930fa61e0eb45125269841e1f0c2bb88e322fa0ff41ff83b12d4259a4934817115121c8c29155f78aaa57dab1ac7db2d3557de011801507fa02d423355f38a8e451caf6c023002a0ff405a8464abcf154c23155e187f60ffcae2c14b09d554d6a9a9602ab7313d454455aba5a626c2a9aca9112f2542c5408653092602ec0319535153256ac9728a8cab57083c3e680e902a620444738917235619ec29285f5152a566636795f489eb0ff41ff84f4aa6b2a44a9a959187f61fbc215553580c6542c54095352b21542e334950aab23018cac891f51519565e53387270bbe2a22ac8c0bb0926083c074815311ce46aca7793210a4a558e5449461136154d61fe83ff0f3a1e843ee87d32a162a3454c8a81041e124405d80e902a6239c8d594ef0a4a146c544550b87f60ff406a848ca99709f4975548d8cba1212a30c185237d51561fe8464a5d7489497593388f0b03543c24d1d86b23472a03c7ad2325500e1099394a7fb0ea4629536b98a657cca015363843a1f8c9abc35522d9390e721830d1919390e9ab8e4305f238c29abc2f7061e3baa9a2d6a509354c161aa920aa5e7082c2948e74a5db0e449e952e18a821162934c52d0416483a71bc08f08b1216671b88588c2f14b44a283a928aa222a30ac6150c2e1eea210d5e52b21055621086f102a949362aa8464a42f0b049ab94ac95db0e9457651578f3e45b2875d1d50b62186c87b50d58dce4ee2822c6150c364a82798caff2a6a2ed2797c54708d935ee2ca8d7a9e3f12246094f098eee11b2776c7af0f421c7a22ac0cf08a93a4685686cd9e5e3c242da8f068d8f1b1c36685b09d13111c2134139842604e40b44e7d87aa033404782049cdf0ebc6024db38f424a826cfc2950522188c1c14d9d8aa6133a0c4c7db0311365e3ed95db0d1534de30d8d369b270fec21095970b6136261fd84212ada16c26c0c4d1095135de3ea868a9acf532c2674d65ad4e10020cac2b5182504060ca8101025d354e01d8103290d34f63cf87af0d1534dea56829301120b3a694c4610399115622a90f49a4b00ec7764d0b8fc621ca67cc65d2c09032e065843a99ef052c37284ec99e7082c29485768447088c2be4cef8c3653f2668c7db0c0a21ca5e3c349178d333e107921699970524aaf4a39947204aa4a5c94b1dae0a9c7074cc18de23c7a65dcfbb05f639aa42cc8591e15128e02583f911461fa425193f68eab1d549084cb7856a0a12657c25b21e2016487b47f78fee20ca653c69527cd32761888c6299270bf418683111cdd323664682fb061640f2646ce8905ea39f2644c1fb03da01c409e816699071b9cb454c7b8a56558a41cc7df107131de05a82ba98df082c29496bd26d6143a62cd1c70da9314e9fe95f3217e2d62626c2a72835312e44888b70926194c05d92f30176124c448888f102223f407393372d1d30ee2b493448fc312b4af340f7819203dc3f093d108c21a2261bc4932c8930d634a8105280d30ae2e28d6698532a041a88aa883af171ca9240eb80825b12072c0e503ae03aa0fec1ef03fa059a610c7c502ee14ac5e14c1f8aee4dac28843e98fc60fa260ec7352375306e17f8ed8980f59ac9214beb8fc654ea5f4c5eb21e21a2a5e2c49524d246aa5c4c39702f12c8e14880892bed2ac61a8915291df097c1308dbc91bb36cc79c48db8f9a53ac24a9334917b081c97648ad82165b02433c4652cee11b242cce37208a0bec74848318b723cc23f9c59d0b2a181a3f7c5a10b32181a3c8c5a30b36181a3c5c2332ce51d5688787ac8dbb497c60994608cdf0f543f085d18cbe1eea298c34d07461ae418a44b9a6b2072222bd20d0d09028e019819d0145068e0d18ddd0342380a1e4c22b0fe506be0d7893a86cf134c9fb4321a9c6098c6994313ac6a51420efc6950955076e01e803b1c6105e61a182d50db61ca43df86b903b6219c49489392a060c4c3818755007216d4190887f276a0da41b381df02f2183414f83c90cde04a43f7881c86431ae439487bf05aa0d0c0ed86db12521c0c43383132346098c19041db90da21ec0ed44518a5a082c926444da9d6455cb0c42538da256aa0ecc3d50cce1eea0c4d20d0d1504fe35191cc80cb01942a392c900cb114403285630ac2157460d8831027e) (ReplayFast.packedGroup 6 0x202c4d89183236e0a544ed827d104d1cde26e80930c562a444bc80f71406149439b9501151913762468a9909ba2a342a694548e6f12342a68a9889bb1cdc26e4827a696299a26ec9790ea6083c07b8a030c562a4432a848d15320ffcb37862724e2137426286cf15291cde24695628c57123454c85738c8e212a246c5730e6e209c546848d1362149429396728ae715cc3138827151a0ff43a989790c56119a3a9c49509222a440bc8a808e6f12344d885550ae6189c4138a8d0f8603dc501966f012618ac4bc80b9041e4dc42bb462b891a15d605889b08ae7209c54687c3091a26c42ba80f714060f3439b862b12ea5184544852714924c3c54a9535150a324c3a9894111d2221c2bb857303aa41e626a850e992725d424689b107fe1acc62ec13b099929263e1855d07fe23c449c87530d661312315c62b1522209c546848d13620ff40bc8a81092225e4058924c944b1814215462b8c5625d624695ac8c57209c546848d13625184544852712ea12344d883fd0c5525d607b8a030caa25e410784951d75209ead5848d891a4b3c546457587fa0ffc3949596891b1cdc2468a950f7e4c3c07b8a03079a0ff41ff855d041614b426e857511c223a447993d92b2d1cde07b8a0307f60ff43268657090a2a0226ec4f32bc22a12246c73701ee280c1e68131151a15743e1820b0a5a54d4542848d151205dc393882723be245c4ba8a810cae23cc26a84dd2212143a4bac3fb07fa2d84215848512f217cc302864d1522125433d4827aa6a2a1407b8a03079a44340a18a490dce487cb45473781ee280c1fd83fd0172030c4bc8b61150112360988a8d07f60ff41ff85df0a76146c8df87a903ea12345408a67073a14b40c9874307f60ff451283bf104e41e4238908282f30fec1fe948c81ef05e439b897518ba28944ba81790e6e317454c89b12a162a042d5859907f60ff41d780f7151a324c2478a9119a2580436a83c5210e11c483e4c9382f21cdc4ba8c5d13620ffc1fe907b0bbe2a240bb8a9901ee2a343e183af041614ac73a922d02461acc90140f782f2324c32f80f6992705e439b897518ba0f144ed83fd13622a641d7950b150216642d383fb192541ee39b817912ea31744d88a99075e542c54085990046169c1fd83fd077e276c14b928f19272a44325862f20f64214238908a98bb324c95080c9059e3174110801d0b42096c8abc35513de0db41f35115abe65a9c4e549f7875e0eac4fb4f138b3216ac6d9c6d52405324e32f8c93286e1fba649c3fb0855317611080230b4e0f0c14b8db307d925d639b817912ea13d49aa83b50046169c14b92a10f6a032497887d92a7608841ea80270b420644605820492eb56e439b89b112ea2a34294820b1096542c54089d58c4e191c5488653091e3aea4bad27302f114e629c967690970ff4af3473782f208544254179a4d257b439b89750aaa05e24dacc9319190fa630583c882f305e41f489c32a1626d424989a50b560c6401382e9003a168412d83411f8a270c4d29437138e1fbc4ea85f51b9a4c743bb8a1d82c239024eac9cb138626942d58599138e1fbc36a85f50d7240aa3c6c547137d160e05a8c0087d30c643f1801d0b4e168412d9491003a168412d91010b0605e4a8589b5134a26fc2488583137e07b499d83892a460cf40fd8525286e271c4ea878d07d2272a4eac3fb07fe13cc27589b6921f1f1c48749758e6e49a44ba95ec921f02ec24986530bea243a4bac3d50b5600742cc80230b4e16844ba8c5d1e2628740e383b3052e2754600864b0cbe5ab493385432612080c3a091151e470cbc12d4a1d93aa0d542d5859914c628741d688390daa297c35c82371dfd27561aa89d49e27085c2cc85a72a46192c2d580270046169c8eb81c707660a5c1758c0113de275262ec3fb07fe26a44d2821d18ba0d54a9189b71386272c2cc85a707f60ffc4ce864b046e18bc7898f2309a63caa4bac7d9236626a410e93568e6f49a4af689750e6d27be10e83550292455c19b473782f21cdc4fb81930046005405a85250b5616642d385a107fa48c4a8589df0176081c1fd84910f864c84473815311fa4f4c4f794f517e65a3a9e9c5a10b4e16642d5858313d600741fe83ff286e4d8cad3825b2d5a177c4e8955513cd48c64f585830c96119a39bc1930046005405a81792a161cdc2c1923126ea08dc51952318326008c00a80b522de4dd411b8a28a2df026c2488e068e6f05e40c98023002a02d42cc85a70c96026c39b8de71c1e18bc11b8a408e6f57dc51b45af908e53ca1f4c0230b4e16bca9183e903da0ed414b92668b5f1f6401185a707fa0ffc2d783ed076a1d9c14b96890e6e499a2d7c65f07aa07b40f896a522021eec19785ae92eb154caf6496594ae3174559417982f2151c4c4417992ea26343f181790046169c00a8965016a45bc14b926703da0fb46008779078545be4b28975131a1f8c0bc896122de48bc0bc896107fe0ff42ef898502ee25d44c687e30cbe082c29285ab0b320ed44ca87c30e4e44ec98486270c0a544436a8123099525d64ba9437132145be1d5896ca1bb18bc9e949758a4a05e44b0950b12fa123c32985f528d105e6a85897d0ac614941fe83ff12ea25c41e5916f13221f2436d8179131a194c24790dd11c223c43918c87130a1c9c2ac8994a1bb1f242b984f32d89)) (q (ReplayFast.packedGroup 6 0x28ac4aa83890a4a0fc41fd817b09a6135c25085d10fda37ac71c8f0d1d6e00dc03c87eb0c2650d43ad881b02d6320c4a090ed0fd2018c120804f017e0a223f6d5351456134c1fd85c70fda101c6ef47ed9a3a086c109896d134a17de04d941a8ba30fec1fe8e211e023e5c84c8e8b006a0a74096884f239105ee1ff83fd0bbe28bc1c4817b1f32388c781829d13a105ee52087270dce14941ff9687146e473c2e889411bde38f444380370806143c450817b18c91746b4385990b4e0ffca0d85d11bfa192c14f8e2a8ba316642d383ff28365a1c14e82ab0c963e820edcfad06c2076ca448e5486c30ffc7d842dd85ba3b4217ccdd51da10b767c0829d1c1108be01e85c706c10036542800d045e3bc482c85c7007a1742117d60307fe0584263400d85f208bcb01802307e216841fd83fd07fe17dc460800d1e0a3c647908f111e5a042c2e188610d820c6448e91ef1d5e177441a93c50c263afa006c3ff0bee230417c822f2c06008c2d383f10b420fec1fe800d213a428c85290ab02161714360891d01f622b416e831906be47bc14b8f6d1f361774a55400d8b8e00f41ff88c105f208bcb0180230b4e0fc42d083fb07fa1fb484e90a3214a42ac08586c1123a249407d88ad05ba0c641af91ef052e3db40068f9a8fdb0ffc4608409112e228407d87ec91831a6c34b90c48fdb0be411796030046169c1f885a107f60ff41ff91e1217a431485b810b115a0b7418c835f23de0a5c7b78fa7001b013403e800c8bef17dc5428fc88bef130c17c8e6307fe029c389901305f2580c2d08fe9203a48fcb29889723de03ec18c88ac85f3137c11b82f88ba30ff41ff905920d24184835836186c2527217cc2d309be0ff41ff8f191e42174477c83ab075a0be474d95051e5a130c79345d187fe3c8434d8a851de208bcb0185d10bee3cb417f81611c7d17de1fd8f1107fa3c6478285ab0b32169c1f884c30eee38fc36a87131e5216e42e9923f112e226441a87ed0c1617dca2b8f2a8ba30ffc79083fd1e32332478285ab0b32008c2d38d231e4e26c4a4e88c1291e13144578f2b282e46f43ba8ebf0e161c4432593811dbe1742542ca8515133b4412f8f46950b0b4c00e85a107f60ff412d921f2a1603dc1eb90011fea2a142389008950b47e461448618b861a5c43088ac95031b9c19a48ab88e254944558c729493060c1bf4a2986022ff24f3c0bb1502276e514950b13f525e69fe936a8a1350dc24644f580de1b5226fc9e709be3b441fe83ff09ea154c262877508c513d62d5859907fe13d426286d502620ff41ff8509222a406a284c5df286e0efa27ac3892c0616ac2cc83ff0a76151c28486d50996048c0b084f5134a29045178a330f86586c8bf950689eb16ac01383fd09ea0c1c177904f217a42ac175945106be0db444b89791f4d13d62d5802707fa292482c82eb28a20d7c1b6889721da13d2284c5470a7614941c485ab004e0ff41ff89db2146429428486b309863a3c54282fb060a410c5339058950b26945208a2f1466141c228450987fe42941fe90a30dea580c85584cb0d2a058482c871d060e26945178a3327ce01cc3028509006a25b49328a3693b7580c2d5802707fa0ffca28941b112e43b44ed84cb02c22a1417582e906be0db464184f5243e0d2c07b4a85803a16848fc825b1492097c1838f6e949340d417e906c93b7580c2d084c313b6292417782fb1d061c4c1ac8ea123de098c7244a49ac06168473c8305206a1c4c1ac904d23de098c7aa49db8b56009c1fe82eb05d20d7c1b6835909ea0c1474c91c91ca513d683091c91f1d137e76885ab003a16642d084df20e6514444b88a1117e210c5fe89db13ce13d436a81311492130c74382fb060a40e48298c6d0e263d92524c3ff211a0ff484080272122527488a90392226146a27ac3ff211a0ff484084f50aa6292484849e787fe1554b5549dba12a41cc5fe9603060e248482981611d0d137e76889db13ce137c2a9830d0602580c54284c302c241b2542c30b060200742cc85a11d36480c7418d4318da1c4c72482631d41137e2a989a507f60ff41ff8a41073a0ea451080f7091a177c4fd8a2f079a2a048cd8a33150a506c84e84df21492a163e1910c950302e406189f792da1cdc51444df87f60ffc0a084df09d628aa4f3c9d113b63b442d585990046169c2d083fd06020c2c5409451112e43b44ce89f7072a0e8427a80f7091a279c14a92f913d614a485d91c91f492a06b01905902c23a3a533c35905d1276e768960307fa299c4ed90a328a222844218bfd06020c2c83081611d31299eb0183ff214a5144450884317fa0c04185906902c23a724edced10aaa51844ed8a4989fe279a501c13b03a1276eb0190a928a222844218bfd06020c2c83581611d3d275607b829493630ff41ff8f1909fe3c824bcd0ed239125d6261846a90970bf48f04827a25e1022315c7a70f3a1c6a2bac09309bb189cb27448d8c562a3426e848d15320ff439b8a810aea212c4d8820b104d212e27a80230ab202c44334575891a2a6401184dd0e6e13d4544862b151a1494294857510cd209e4ea95e68ea701ccb01473787f60ff45b0462b89ba12349398a9889bb008c00a84dd016a18ac9698a8c8c57123454c87372cee2a2426e809301ee18ac5488a0312f202e401185a7041e1d4ca8080e70a52) (q (ReplayFast.packedGroup 6 0xf3441c848d0412135c0bc8acd0f9e436414480b7090d135e1d4855315a9075e05e81772bc2007429281d709ae2a6c30b83a90f25185e1fd83fd0c2e2d844c04617a59a05e455b44d7803a57840bb80bd03ae149426b86170f1a281c492897d127f086c8da49258fa202fc4ef478daa161cdc4b492cd02f2284a30bc3a113b5135e30b84d7074227da26bc52507f60ff426b80b7090e1e344be486187f60ffc70d84d31c39135e3e883c7041605dc86c82898abe0fec1ff88911112079c14484d720ed185e10585250172141c2a98aad0bee4b340bc8adc8a975064b364507878e477c2a541d784160fec1fe80f7091a075c41c8a1715521cdc10e83cd0a0e02e430b83eb0f42121230bc33d06aa4dbc52f41d790c2123205ed5e1003a14942a980bd03ae03dc246861710c320e455c4617a6c2185a419c3fb1449185e30b87530a0e02ec41c820b02ee285c56c96c315be0f3432b87270a62135c637478d80e610b230bc48f0922141c8d4883915b1141e41c899083af0fec0eb8ab9157611d42478a25156d11d61d487d1041605dc73a85770246238c90188fb0d66213a0ebc7d1078e082c0bb855f07f60ffc2fb804f03ae185c83b84d70a0e200423a8dd28c2f0a242388dd283af013c1fd83ff03ae11e428390768bef0ea41d08a4083af07843e883c7041605dc2af84750d5102f60bb83f107f62b44559895b15aa1c9c0bd83c704120ea4027854b105a221c8ef81a70352143c23c8033020a3bdc83780bd112e075a2a5c891264914c62af81e7106623cc469907888eb013c1fd83ff08e211cc23a907703ce1354479417b90721232027c3fb07fa0ffc83a84d320fd0076af085ab0b3205ec37a801d24061ddc36a401d82f6071400e89b709e61e3200ec04f004e130c0bd85ab003a168429883d701ee152c12e82e90c2e05842fb8eeb10c23d5a2fbc5ab009e009c174801d0b420f5c07b825d02f61ae43c985f710eb3cdc430c2611b751e4e2a98aba8c2f16ac01382e907f60ffc30b86fd1ea240bc709903120663b6c02685dd03ae134caa246178b56009c174903709420d0c527454b804e130c2d5835513de0baca9e861706da574455d86b9069e3bd47c8829d1c3114c60e2812307121494246834d0f9608241ee888d112221ac416853110de21d427989250fda2b220bdc04f071214941fe83ff02f60cf43c98123038a2184246854b06b2271c46a8891105a48644378a790bbe2b1246ac8d52ad257645688adf0f7a49e22a5c1c510c21234091833d071214942a589b7041221d48be888b07b121d61fe83ff243221bc53685df155d152e24683890a4a0ff41ff854b218e26a410483d9112220b490c886f148a177c529454b891a0e24292887510da20b444488d5124a152c43789cb0f8a0f6a492c3890a4a1dc493c853d137e2afc437c20902ee069a430c5ab003a16841eb835506b603dc12d90d714be285c1218f368f2705ec19e85ab0b32480c3bb86d50f2647e4430835b0a970e2424687ed155e2b2452990c710da222446a9569157e152c4dd4861809e05ec90186b30eee16ac2cc86d50f2647e419e838906b6123443789251576218486349258a4a516c427893f1286468c44990c72ad22acc460c54b136d21be2928a6328b6213c52b89430a96224cab489a890c31494437886d11f6222446a884f0a8e2b52427c7270f8a1d5a3f6c3fd07fe177c29f83be8f27480c2d585990eee1b540138a6682f7013c1c485ab004e0ff41ff855502f60ba417585df0c2e2ae486a86e70f26347410e83c48f272abc55d8727136e05dc29283fd0246130c38d93b70f7a2acc105935d2a21185e2d5802705d60db41af83fb0fda130c30b884f0f26218446082871c2a0c146ef48c187f60ff4749830520b521867c583051c9d1e4e1fd9055060a3a2a30bc3fd07fe134c30b88611e0638f478b8ebd0f262252430c3fd07fe0c146f08e8d1d2e0a1c72847ed8b56009c175836d06be0ff41ff87ed10c2134c85c8e2d1e4a3e8c14390a690c30fec1fe90b31c4e427c78a82871f391fb61fd83fd0fda213c2e2830720b638547c5905500f2549414e86132866225a427c3fb1d911fb61fe83ff09a6185c1838f031e2e37bc75e85c32a4a1e4e44b90ef284e11c478d461787fa0ffc82f8eef1c2e3e3482b828780f20a743098287109a51420bdc04f07f60ffc0bd87ed0bee130c25083070f2512861fd83ff2096134c823417b8aa6013c2aa8ab902f6130c8fc8a4f07f60ffc55d9437091a0cfc81b902f1c2640c481986bb295e54920bdc4a124061ddc55d86b323f2293c4db820b02f6189ca1b848d067e185a3f6c3fb07fe17442fb83050f2740c426990328bef0fec1ff8ee509a63b822e8c3fb07fe39dc2698e7283b715544db417b87fa119a027c525009e05ec0e281db06c112862a38ab286c3578451541db871216ac01383fd07fe076c4d282eb0bbe28bc25081770ac2048c1fd83ff2c0601cc4b6820713ce069c41282891002135c1b0909a89430f1c1e680f713f50d861fd83ff1c4a17dc787428991a2158426984db0f25076e0ed81612c05076e0ed83fb06c2134c7709031208e00f437e963683b70fec1ff904109a640fa0bdc04f240502fe04d8bc2809f16ac01385990d661ddc26186d503b60ba4175836d06b229041ff83fd0bbe28bc393835f2a6a) (ReplayFast.packedGroup 6 0x18c03987ef017a43a42aa8960817b0074a1b848d012614942a9853b0bee4b344ca8c21130902761fd8a250ea6578400a801d0126027405e80f7038613cc2a9855515be271c0bc93731551070e2a395e1002a158429281d715a2283c36c80b902f22a842a985550a76195c56a89bf157e1efc393820723be23ca05ec5472bc20054292820d017a05e455085530aaa14ec05d8ad5137e141c55f40bdabc2005429284f30aa6155429d8adf138e05e45628aa9092211d204ec5472bc200544c484f31321005604e801d004600543a980b4813b00740e3809d091a20e40e1409d803a024c2928a2b08862acc3e8809d15720d340e189b708822f3405e8aba838716ac2cc81c30aae36ca04ec443156628ac00e85250b56009c21e84a105d2293c04e838b074229b49bc89b689430d6486a443d956628ac049852515760e8c04e8a4f08ee10f44db4477838606f468e4443945604c400e80930a4a2ae43e5834d0886154429c89b720ce2aba221cab9003a024c2928abb118211061d186b9069a1f2c1fe83ff04122f3428c817102ee1c8c2918aae887b0ea430b9603153601cc9b9898087e326042488a9a878f084c0e4828983e605a205ec1770a7a2aba027d4650805007602783fb003a02f4279842b02f2181455489f3256e15544c8916f138d02f600e85470a4a16ac2cc85a70b420fec1fe842b08ce10b430286270c8e2b4456a89eb0f7e155429d8073137e2afcb348988803b0fec00e80bd085505ee1c483a902f5075e1e383cd01ee283a00ec547009e0074169852507f60ff456684f315b2154c2aa853b23f22b744e18ac314b61f0c10581770e4e0f2c0a18467085a189c039898d0512075c55242898e4e082c23a920f091a0e2441c41978f9e19ea05ec547017a0a24507801d05a60ff423387530c4e076c2f983fb07fa262405c842d00c6065c2498aa1090e12140fd87af07e2243433a960f0f825b0c2468ad50ef220e21f8c0b903b6460c15f82410676457452b41978cee245c40880e9040e065a144c547017a17cca8580f7154224fc4c4968d00c6580a0edc6530caa2a84a858a0e817b17cc027801d05a614941fe8753017a4d745e240bd8f9a13cc2b0852507f60ff44c891f90aa6155429d8971132a25844c283cb02861b7c105872702ee02f44be81d7890e121405b864d0a6102f63e6848f0ca602f2027d5e1009d065e2aa89be817b23cc4748cf2813b185c54d960300e626042488345250d013e2d58599009e0e242a980bd1572151c04e89b7038a36ca05ec0bd02622aca05ec01d009e154ca1b848d04222aec1c482d307fe28ac3f68aaf017a1acc17982ff09964f6c0e28891136e20b4b0d40bd955e2aeca2d91f9067e293a027c7930e86013c55c8555136e151c29d82891565027629d8ab3032e2aba027c555136e00742928839091a1e4c1698a2b009e47e4527404f8f8a0ea41fe83ff05aa0cfc53695690bbe22444458aaf105a23ec393886f05fe1d5a00ed5e1017a076c05e801d0aaa154c4e5401d817a00742a3804f0aaa26fc1b084f3138d013e0eb8861006e013c03c85250aaa26fc279853b138e100c4dd8839112e2284393848d21de2024108809d0d524c2c2488c7286c320e424683a3134902f62a380bd06c200741f8440f87424c7424643f189e61bd41fd83ff0aa62b541f88f13098628cc35c908f09a641f21f8c4f3075e28ca1b0c0bd2bc2151c55985530a762aec144caaf032e0ebc51541979576082c37a83ff032e132c0918dfb06c1065e2d594dc817b151caf0852507fa0ffc05e819715662abc10585df0a7a29b455d8729276a1f0c1ce8be310f6048c49c92030d661d5a0cbc0bd003a0fec1ff8289032e21841f8840f09a637ac186830b1c4e130c6ef440f9bde0c341858e2d098637821f8c0230b4e0ffc1f884d31bde388ca0d83a5053603dc14a8dfc87e3008c2d383fb1c4237aca0d829b074a27546fc419787f60ff41ff84d7033a065c1f8840f189a42842699098881f0fec1fe83ff1e1a134c78b43f187fa0ffc1f884d31e2e3a5c18684c321710fc61fd83fd1e1a3a4c18684c32165065e0ce85ab004e0fec1fe83ff032e134c1f884c30ba238e474582a70b8e503c1d0830105d20bac246860f1cfd0fc626983fb07e23c0484f830d054e00d465343f180f216ac01383fb006e100c44b88a1113a43bc42188f9088216142c683f109423c54153940f14520e8482e82e906aa12321f8d1e1075e1af20cbc3fb07fe18442618197216a3c3c84d830d1899065e03c819d032e082c2b083ff09b2136c1f887c3075e0ec420780372836100c792889723c243bca4b440f80f20ffc7818d71214e00d43a28c2b27ce20ec2c690ef08ee110a1f8c3ff07e23c0c853830d006a17149f88c2a87e301e42b083f107fe00dc2018897113a43bc47c8441087a16142c6858f081e11e435e87e91b321fda308c19d0b56009c1fe83ff0ba23a3471e82a728360e8418082e905d61234740860f8bbe0d5c56244d787f60ffc027807903ae00dc2018897113a43bc45f88f9088210f42c2858d0c1e184426b907708e2422226bc20b0ac2149426984d5095635740828109034e3a1441284c311e241f43e186bc83af0fec1ff81d6851314ec55f41d7a0e2134c83740bdabc2007429283fb07fa05dc05e81d715a22acc550950b141e)))) (q (q (ReplayFast.packedGroup 6 0x48c00e459993f20fec50585ad046a166c119921314321b541d7903d1dfe0becac0458f90ee485411a823104661f7c3158a810e360e044fe86d70dca0e2450489f92c36050c97e447387f6282c39387c30a52082c476894311ae15dc3ab918d0d6611cc50a91d913f111ce21a83fb1416157c11a823104661f7c3158a810e360e1c4fe86d70f5e07d41e588f721ea11cc50243fb831e0fea00ec235046233044fe84cb099e127c25685550aa6282c4cf8a190e4e05dc105850f11ae234490a88931272163c500859913f21f0c1058235075e476407981a929e200743ab8a15193a0bfc1ad8eda8b331f0c4fc83af29e20c243ab458f928a0cfc4fc45858bea141a2b9c7d12d0914e63ae87870eb514c616f83868a471f240504519801a1b3c3d3967d29f114261c1837f0c4652fa283c211091e194c00a44df876e073226bc5c70b723b52246cf3d1fda098c76344438076110a23bd02908eb3d341318ed68887519c2044441801a1ce439e8e70887b268c51885291459103e17e93e68347068c73243ff873a2f6a1fec20b0412081c58d43fb846a08cc39f838681ef0824103897680ff1974013c7db00fd00762968758802b1f3c93f400d803a1bd400a800d01ee16ac0138fc914ce3eca1f8c7db283d075e3e881d681ef0074098875301ee20cc00e40f7802a580c03183fb2a1603dc1f8898915422b34b21968c87f7005490f8a8887e300541fd83fd2a163fd48009009154a11c44be4369817612446ed95d686c3026c13e8df4864723bc46e40bd8ac602f2125cdf11bc5076e24a867883af53a4ab7401d803a15ccac841a787662922011cf751d860a7c7e7401d804616ac2cc86d515be00740d341ab841e236a00ec3d70039069e520801507fe12341a6960309be132c0d3839f02760f14829417b9f1240b2011c5990b561b541ff817b00460ebc1d692891339008e01185a7035603dc14a848d071216ac01389d107360ec451089a5030649441bf879d05d20d54a7b41ab87460e9c4e841a787fe0584265417b82f616642d586d5003b480c246821d0046169c07b82950b32580c00e81612a46192a0bdc5ab0b321b540d3817b0a7657d20bdc5ab0b321b541ff817b0a4a317488a417b802a47f45688a33157e05ec1a686b9109e55ccaa641a787fe1e620bdc3fb07fe1b6436d896482f310e43f440bd8cae092a00ec01505f2137a00ad5e1002a0ffc00e817b017a15ec4df84c5098e06ac359812314662b541d78179159a075c88a8abf034e20b44a0884f0a11069e0bb87db10de069c246820706b654ec4c441d782f6005405e857b03562b5400e89bf14660ebc1ff84c70246131435985ab004e0ff42ef8a7305d647e452b82d5276a21fc43583412a0505e60bd8015017a15ec0d58ad51466075c00e89bf02f215842d5802707fa0ffc0ed87c10646177c28d8a7305d61c8c8fc8a570dbe5832191c17b002a02f42bd81ab15aa1f040ed801d137e28cc1d783ff098a1acc0eb81790ac2445455f81770e4e473c4a08939110e41e447840bd82f60c8c05e8a32864705e419186d902f6007400a83ff098a131c05e86b3137e0d8424685ab0b321b543ec821d07f610b40b0916c86c30d3c1fd87cb04120e84b03888d125a536c381432382f602f4568417b82f2007400a85ab0b320ffc279817b138e13142638123014e1b54b3b8ac506460e242074323ac3645f4445832306962352191c8292346123410e80f7142e16ac013921f0302297c0a48355066654f48f34181868257720bdc01d002a16ac01383fd07fe05ec26284c703561acc09189a51396060419180f7091a268490f835b190626a4174834104863d847a88f5d1ebe3d6c1178eaa86470ff41ff82112b2a0d2c446945b10d626ec18a85df05a626b48fc82d5135106061c4836082f706041c4817b107212341d081ab148106060c0801507fe131435984c70246070c294817729e245f447181ab04160fec1918a2515b90c8eb5e91ab091e265439b8aac838714a410587c32b0106ae00a9598830306ac0c087d10a1106ae00a95f483031b3c3598179002a0ff41ff84c7024606ac2ef91bf0a360604a3f81710e4614b48fc8a4114fa298c16a81430dbe0da41a0832310fd06ae105801507fa2b2451781c303564cdc77441c387f610ac216860500e62b0c24a89848303048c35983fd07fe177c8df851b28fe05c439191f929e22094416887b12821d5c5208a7d24f6298a0bcc01d002a0ff41ff89b7098a131c3598123145602f4559820b02f21b3c55d852d0f860ebcac08aaf0bbe29b4a3f8be323f20b545274179803a26dc05e8ab304160ffc00a84c71456048c26285ab0b322ae436a87c92cee2abc0bb852902f239d41d589e282f30fec216959100e605e41f840bd87fe005426285ab0b32087c0c085490da902763298c36803b5b0400ac5472bc2005400e809d017a2b34ac8809307f60ff43a98989038626fc1039437085610b424685f300c65a34550950b090e283c90f80b71906038452b96551015070e0ed81d70ac20ff41ff81c7036611dc41c8a57091a1b7c3e7820d068a0f844468889234623c4863872305a6321c1c18abf0e5a29ca05ec09d2bc2005400e84f3017a2b6451b80930a4a154c2aa853b15ba270c56187c3286e05dc246834b179902f604e801d012614941fd842b085a) (ReplayFast.packedGroup 6 0x8c41198013034e0e041bf80b50f4e07cc125833b10e2090c5304871803a0ec412189a690df00742d682350b3608c44fa821d10720fac4f886d5139e0d5435c89d304863d5c7b582f51d6121864d5809b12e51fde56987f7146208d41198397075e29c40d389bc8fef1fdc4f4483b84c236fa3fbcad30fee2b2c419c02100264cf4414c0b50c2d1fde2cd85a90cda18bc3258fe28fdf0b547da47ed8fda1fbc4eb83ab13551fbe1c9839513311fb64e78a1f0732268a3ccc799139e287c1cd8a3e8f331e641cb83ad13ad1e664fa839314f51e4e11a823124151e360a590d28f171f3432988712449160e01082330026160a3aec35b27711d6e2f9867a8ea713644bf43ef8c96300215dc36506360c74914401d803a08c411983ef05750f76976930707b91d1601085a908ce4b84236460fad3e0eea283c6d706750aee00e836b2a660aec283860f131612445514507846249ac3c89437057600749ea87af264e08cc11882c9016e54cc283898b151e29643e8834522ea018cb42450785761f34118926b0be608d400e93d50f5208cc16481f5070e1ebc99380b70c9a54cc8ba8ecd1e8619ec031842904be244492d85072d0a468c5418a65148e57e451142bb803a54cc15d836b04622a7c56589870c1e45d47668f4324d6018c1318791286e5a34545473781765a1233ac35b0f21141e15d801d06d6261c4bd850712ed183e15d801d06d6183c2d3c5a7130d183e15d801d06d617de24a8493153d16ae96686a90b4f123c4bd45a1846a08cca8c453793b22a5c1cd8a6489eb16b42cd84f487bb260c1fd897286d70354334878a857700749ea823104660b240f687a121f500761b5899f0b420f743a2860f003a280415d8537141a47f4b0885250a52282c232846d088a191c502848f142114de97285a085770aec4e6801d14020dac4cf8a112566223c47e85a107ba4b9450685370c4e1cdc502919512ce026c24a8e06857716841ee860f139a007450082330c8e214c15d8a0d0ade4df444888870b4e154c2d086470faa0f742348d2b240a1deca7d84350e421c8c39989ff1fee282a2d3c5a10c8e0f7478485f686d716843a98675142217dc2d089f90b4e183c00e8a010e8a0f6444788fd111221ec11a937913fe0f744e685ab0c4e1d9439b8a0525ea4b1450589670e5a05f424a836b1c0e0a7476647378ca6123cb0b45378a6e273233ac5a10ab20f7495545a18bee00742d08a0b0c230fec1de45a18c22286433a85270b4119d650c8727003a28043e2860f0e8a436444588fb0bee273498386270c5e284433a89f92a3a47643d4969b142919d62fb801d0f3a5472308c01d1402267c3078a190bee0f041fd8a0b0a561d142d58627260d16ae4e683dd0a6f08cc60043dd8e8a17dc00e853707ba1cdc1fd83c087bb004c0108537016a1d14307801d140249cc50687d10c2245f444585ab07b9184600980210a6e02d49398a0d133e024c2fb860f003a19d229bc5370c221d4e2a88a0c8c23007450080b112ce183c3a285f70a6e27e42d383d9111221ec4488811046a4de44ff81c703620704049802504624894502924914164a344fe8cc129a914de4e6801d140202c44b385f7038e1844049874514321cdc3e2969d1122204429b8a0d244a22c450245378e8a183c4e6801d1402451c29b8a11140a18bc04e4745803a28041088209141a4b4c4cf47379432282c00e8a010126183c4e687370c5e28443a28c21133d1d16505801d14021f142fb860f0382071c058914712ce2834b368527111623ec8d7884e8e6f007450087c5012617dc3078c7b133e06ec98385270afa2832308c0930bee183c00e8a010c4e184450c87c50e6e267c1e0820907f631ec5054737803a2804308859b0b52192c31380b1228e259c506820d143217dc307801d14020ef4a8e83fb0e46282c293930a8c2317dc11a87750c8e284439b899f0382184471d89f88e6f273400e8a010c8e28442fb876f08c2024c30780210026064c95980b5112249d44168a0d0ceb53cc50583fb0775069617d81a48bef183c4e682330c2e17dcb0f461784664e2a2fbc60f003a280411a859b0b5208cc04985f71422192c3e791e91fb23ddc7d58ec513fe0d8c308899f13f2169c17d92608c2302c42a88967092a2832307c9cd003a28041cf89f88bef17dc4cf8233228e02c422f8a0d12ce3f647bb8ec51fae3f4c248807d0c260c4a2fbc0210026064c05a84610c8e4f4450c8a0d0ba314b47ef45b9846a425c77d82fd207516ae4fc85a7803a2804118834d067e285464189fc8b434b4c50645998a56213a2c7c2311e7511ce11b8ed8803b08d4118801d260a27f2229c7911bed007600e89ff046a27e416a89cd046e3b02228c1611b61070e3e090dc803b08d411981a7133e16b42cd89f9003a484c1bf8381143207a43ce83af07d6070c228845306b61b52229c235191a3bfa228ca190386267c4fc83af0b5a166c118816110721b547b58eff04c2375a0e1c9f90d720d6c50a401d93f200748cd8a0c803b0ed450c8389046a08cc0d3899f07f6282c00e86b30d7228541ad858f08e500761da8a190f8608d411981a7133e082c1fd8a0b0e4e14ac4e6838902ee114400e81c308a62854091809b06b6259c039816a803b0fec5058529041616b42cd86f50f9213cc504859907120ed450c86d52b02)) (q (ReplayFast.packedGroup 6 0x69c10a87d503b6191c8b28559004216a496280b108b211a210ac2b903b602c40ed82b9042a069c15d8545269d0aee15d82b903b600842d492c508b10aee0ed81a70ab2119215cc1db034e46cc15b867d0572027400e83cd046a08c4119896313da276405c8655041a1f3c9568f771e763414444836306ca200415d88f10282141c4e942b9813a0adc00e8233268d027615b82350466069c909801d08a225cc4eb837f14ea0ae45328ec52c3e185c7bb820d0c4e117c140827f013a3f4c1898fd686ff08d411981a724260dfa228c2350466069c90989d703b602c415b861687bf069c3ea81db0c8e45944f2438f83b6451c4f4437f93ae191cb0f431d9bea0a6c6f342b783b6069c8d982b68573069c8d981da856f0adc11a8233034e484c15c8a1f073e275a15cc2b7071a0e2c4e742b7846a08cc0d3921314ca288c1c989d883b7076c97281a684474df48c282be83b7076c11a8233034e484c00e82310446275c4cc89e902ea082c1bf867d1e760d9415c82b7071e274c18e931d13b10e3e16a89ce86ff08d411981a724261fb218ec55d003a0f3411a82310fa24df4448888903ce21dc47842b18a52249a111c1db046a08cc0d39213003a09f453882350466069c909801d04fa09fc14087ed0466587c11a81a72426185c762845f0c8e3f5c7e98a751fb2123c18941db846a08cc0d392130fda0dfa0e1c6550f9a46dc42a81da834f008400984510a6e069c4148223034e070c18e858f08a2007415889ab0a5a29c21bfc2331eed069e00e8451034e0ac613e82330a6e3dda0eeca8b12ee124453f41a788a2069c18e8a650b1e1f140e185250a6e166c2d487f70c96451c53883df10de22344488185118e20449df89730c2e149400e82350462024c22f92bf244a1474290856f14d212b43d387a9243a121453581fb09c20cec0a18a428387114411988dd034e0c740ee8a65038614dc2c78fdf0a9e150c5388a6f04224c1a0eec53708a20074119887083870c7429b8451003a08cc0e193471355070e0ee831d0a6e163c22881a7003a0ac4532827d02ea4c4c441888110f620b442d89392d42070c4bb8a8f25024ce453f42b183ba14dc2c78451003a4c94444888b230621ec428931305620dfc14f853b1df50dfe228801d0b1e4c94444888b10f64c4c47d85110a6e163c29c86b3063a16e450f42b183ba0c7429b8451003a166c2d482331f264ce4534837f1f2a0ac4325928110c10dfe18e858f08a2008411980130c5e379453a80b508ba032a0eec31d0a6e163c22881a7003a08cc0ee838f034e11442c78537063a077400e823306fe2994438c27d1f26144645884610fed077600e89af137226ac393827d271205f40ee8883110221ec4e0888710b62224288933910fe10d406589b2871f2a1c53787c504fa43041c782ab1d690dfe0bb85370b1e114411987c50412235c5e1431d8a6e163c228823504660fec1bf887103060c7446a8a51134e08242958c2111af592c98348d591ae08d411983810f3a0dfc0c183fb0b1e236c29292751183235429688c091b708d4119837f030611444588093063a163c3e2817107021c8c29b8bc311b62376313961e91b71f1498587590422250c4de889302620f6c1a389c491af114411a823306fe060c29b8021002620a246ac9b90a4e26f2460c52b15790c76458831d0fef1fdc228431d846a08cc1bf81830126069c4d7858f07f62a1c2958871148e07a40b883810f3a1c8c29b801d079a08c4230858120763e4c7b38a8b063a0ae43e193ac916314dc30b84508a6f163c22881a7046a08cc1d383b10a6e29244d7458f88a2069c11a8233152e163c1c683a514f629244e4458f88a20074119858f04862984438934714f521fe3e2966d264a257a2ccca610b32269c4a18893264916664d38a430b320fec528467d846a3eaa33acc832b4d15860c2853f25951146458867d08a2069c00e8235046227644fa899913ae1f141c8858f0486274c66089e10ac219d44b1820d10fe59b233ac2310b36168c8a386751f3d22c622881a713b227d44eb89e90f8a0e442ae821126fa21fe4488889003a0f3411a823104663cec7bb8fab04860ae415b836313a64f640f388778dae57a2437ca7b0a4e29ba3ccc2130276073233ec9f5034e11440c9951f13b2275c3e293250e52222443d9311003a0f3411a82310cfa27c42c782430572274c66089e10ac21b64478467d84623cec00e82310486320c4e946758cfa181a228c45110e2298411a823306fe060c4e4801d0486069c54b82311e760e8451f4451846a08cc1bf8183034e114433a89af0746268a33ac1a708a20ea44ec4451803a19d412184508ceb21c44e9445184623ab411a8f5310e2069c33a834105fa0bec7ac8f6b1c8e0d7438984508ceb08c4756941b1ec5069e11a823310ee069c1c0879d10dd069e43b801d034e090c11a823113ae1e644e782d51ea5069e2cd85a9034e46a4325824b0ce920ce11a8231106521de2cd85a9034e46a432587f690e308d4118823307020dfc3d395748fef08ccb0f46758466587c4e941a7a3721fdc00e859b0b5208c411981a70c96587c4fa896313da1f0c1078495263646ac99093b10a4a26644f2821723ae061433a81cd02c237320d3c7e3034e21ba419c3571501069e0d38832849708d41189304834f1e6400e82350042) (q (ReplayFast.packedGroup 6 0x2b042059397156903ce5658aa3017a2b6c3e1809d0712007435492bf0a4e024c2b08ac0817b02741c4801d07720edc5478a7513da4df413e937e813300744c580b9012a2b2c551809d0712026456d80bd151e1f444c689ec817b027400e83b513da29d404d94ca81334dcc04d89ec812b008400e82b50036035c96988530cd62a8c9728adb131627041038563003a02e42b283cd0b5a009401085a9146a02541e782250fca026453a872902ea436c56081910e8208143dd81410dae079c05e88830f7e184456b96b914b10266103801d07f62b044f681770a56026cb5088472645025651a8adb13162704103801d0cae158c4ae809d07120f341df8a8f07f61f1443f8ac1257e2244444888b0e4e14ac04a8099105a221c45b918311f623c43ab875901e6456495392e724ae176c34883e8834b379c0d28dfe8bef460c15293388b4f17dc2d349a5a4de25ca4d0d26f14e1267e0fb81ef2cf126762e4864a826f12d409b84c6932b017c75149918c0617f42d8490b8e661b3c3e986171216131494d8641096616c24c6c09b253926262aa898592aa072a4c0c0910c4a0a5226fc18309bd25f612091ed0bce538a4bcc0d3005121c65f788708a2b0e1c10282c10a291e6629f81850f3125c625693410a7a43fa4b6c1770416307a469c495041e3bca374c4e924be1ba417445d78e4e106420a85d708e223d4469928480030004004812c92d30a7c2e0889b223a51343a18d7a86ef0ddc1df4967a77611742ef49658a6a16040f593408b33179c11885988bdb17a42f64189896e1a94090400d801a062209cc00d0271258600690ea8d8f0034363495b801a4772075c00d01d5094e0068252854700341514499801a1262141c00d0505115e006845683cb00340f244b9801a12e24acc00d2ce925560069358928b0034b3e4943801a4e1a4a0c00d2d2524fe006966292730034b144927801a4b72492c00d275524760068ee6922300349e74069801a01a2477c00d254923760068b2e91b7003498148d7801a4d4a46ac00d22a122c600691d4915700346124877801a4552438c00d25b521be006935a90d700345aa4863801a44fa430c00d241920c6006919e8e5f0034397414d801a053234cc00d21cd054600681508053003401445b1801a16c2308c3972519166600691050c46094a1edc599046237346fb861102c20f6a308c2311b9a37dc0b08e448b3308c4b29859908ee007411a861104861a6401c82631f6e40aca7385c510c6227c2048fec8d3308d476a8ec121f23b62308c01d046a08c41198ea71e963cdc79a8f4f00721a5c08194210df2103c48e827d2a5516660918477046a20c4720826309eb306c7604477846237346fb809d003a08cc15c87770eea058423b8cb1195a3acc7538ed71c5e090c30686cf09ea0d741da8a4304fa274a27ac15b02c6058400e82b5013a08d4012801b004208c41198013198201cc27a8c012a9202d421092f729a913d63a18231288e123223bc2311bee37340b0809d05721dd411a84770b8213d43088f370b323912308c2311bee37340b0823504c60f6c7db85998072504a27ac2310466588c14f82631e690f6e71782631ccd0ae62cd85ad013a1b5411882b91b9a0cf4359801d06b250dc0b083db0486166450d8a61148e13d452a945b0c2229421edc09d071208d411882331e6a3cdc7538f4b1c8a040c01c85bb05f604b45118a3f1036207c3e280fb107e0f6c34c823f11160a7ca3a48558072103a2ccca47013a0e241df835f0b31103e34b840e906308d411888291d620bec7ab4829846a08c41888ea88e0f25fc4c382110e0d205e2df9140900329544b7849114951fde3d4868a862f08d4118835d062e163a228c59708a116161a88584832f19540cb47ed8b7e22aa370c3d712f119f61c48e428ceb08748ab466f8752308230bc7332aad1136108844c8b73550c1b2458faa3a0272298c1870a61157e6208cac806b00d461545598b8e20c22a7c7e32275151610696188a73159433745378dc259ea288c0851dbd115633084548a0f019468d44e1801a0ad400e922081c7083c07144518b3e4cca1efc52b2b010e3e1a1958686ff0cf46f443658c3e448a1b1c23516b50c8e1c590be8637142c5f043178f4e0cea189c24314b90ace04e8389056628c215dc3231d4e3b0c1328dae857316b42cd87130da909feb168ecc83b708d41188cc113c227a42d6859b0b52168c279867482fb574c04e823526f205f40d383b90712007411881db13b2258c106834b07b22244408827f056f237c031917484ff1f542a889e909224a444ee41db813a00741dc823526f205f40d3866d071208c413e8237050209fc4ac8a6512e63a9c106834b048e09141ec888d10d6076c76342158466191c60041db846a3b0404e8389044e076c717831703821a5c2e18de7106a225ca9241db846a3b043a1809d044e0bfc081803b1db21fa43ba89011dae16fc31941a7803a287c13e89ce82fb064c11a823104663dcc7598f3504be09847ba8db902c23de47258e4d0b8e0bec51c409d803a08cc15b809d268e085404e82b703b6069c00e83cd046a08c42ac864707be0e3c9a4855f02fa0ae44b180b9041e0aec049831313ba195c2489225102e202c0a0918310f60cec4a4914d0636274a189c2152602069a15dc1a703b6156495582148573) (ReplayFast.packedGroup 6 0x26432a809d07124b4c4d789c92ce218bc4cc42af842a026404a82af013a007456989bd076626844f442af842a025404c92fb0cda166c01085a90466004c05a83ef1331085604c809d042a0ee495d89bc842b007409280b9012a195404e838904660abc10a8a7f2ce24f5c2ba89dc855f007405c8655013a0e241198a8b2ce24f5c3138093180227a210ac01d024a02e404a80990caa02741c48551135e1f3cb3893d72cda189c0498891116e4a0c21a854d08d1049604c895f25a6261a061c09d003a0ecc4d289628133007404a8655013204944bd898712e6030c97289930f8206a400e896b049625bc16a93b51102216c8ae41a982ea00740618563013a0e2411a823101ee25dc86c88911112508c8c193d902820afc36b831f067625ba092c125012a02640d48207003a02e410a80e71016460c8db82af13b209f453242af803a0abc13e92e514e10abe95d89e8842b026c4f492bb13b106a6103801d0172064c04e838907ae1f3cb3683c1131a27744f4854d1895049604a81a9024907567358e5505fa38ba0d4c66d034b50dc093c79107b5049604c8193077e027204cc099046a08cc09289e913ea5a7c0f48548824b025404c80a5040e007405c809d0712026c99193d7101a45f40928ad323362a5a092c0210326004c05a809d071208d411983b52d3e05c40d28a22814b064c04e8389003a0084119801313260ed405a896312ee137493e4099812a1d0c1fd8193003a195404e83c5013202e45fa919b13d102663e0809d071200744c189630e4e14ac31782af2261025609381d5014a026404a809d071200841198013024a06a410a8999135e26ac35483fb118227243238c76842b083c04e8389003a085411c809b2646054c473888f26424df454b8a650e6a57ba10ac09d071214a410a86a913b106a600e80b9013a0e244f48a71137a2a2c04d83fb040e26349918abd0f7a1f143e5880d02ee2b4c567917d0e6a06a43238525056f1b3c3bd4125824e07540528095013a007409289e914e226f404d83fb076a081c9918abd15a620340bb88c122fa5a82092c021014a004c05a812703aa026404e83890466083c092899913560fec1da89b9139213749cc4125841e0074092823901364c8c405880d02a622cc8be88e726420adc5348a7b14de4d0c21a83690a4a191c23543698e6602741c494ed02e2563215bc09d07f60ed4563423993ae0fec4f24125841e157400e80b9013a0e241e681770a5208544eb89dd12a60ed432b89f5139e4c843e193990e4e2c4c91688e112da4bcc30588f10d76049210ac20f013a0e2400e809b0b5e4c8a093c1d5014a025404e8389003a0f344af897b12a2261c4b9820b0ac6030c32b83fb130605dc2948963042a0ed44c9896b26421f0c9cc8727162648b4470896d25e618c431688f1024b1adc4148439024e04942ec83c8842b02741c486a912ed07560ea80a5012a02741c4801d12be25ec4c38963041605d413e9627267210d442e885711d222dca11887d25ce4bfc3c387230e5a15dc2bc89830a4a136c28d84ad12fd075601080a5002602d404c81d5003a08cc4d9836113b9075604e835f07760f0c0108013016a007410a81d510ba495c12182258496274a0eac01d116e4d0c21a80f38c8e4ba2052c09d003a08cc05283b3077203cc4fa929514f503ce04e80a50766026404a801d071203cc0ea8a9f13d229c4518827d2672215c43e957d05aa092c52a41d5813a0ecc00e82350462089450f89d703aa29ac6608a43048608dc75341d5813a0ecc1dc822514d21f0c00d85a309a2109c11c81d50e461c9c537801d0cae02742a19485086a4ac4279842b0c0a29da11cc6d90dbe29dc4198a4283ab007432b87c3041e15741e688f110160752112c01d0466089494a89dc844b1ca43e1855d003a0f3411a82310cae089442e88f3267209f411c89e119825a5c4e942398b5a166c2d485a30db21b7cad3883313a50896107881103ab089441740f3813a0e2400e83cd046a08c44bd898712c625cc4b585630cae1f0c394827d2672217442b885b11d222dc43e879b25ce55f497f82d503aa25bc2bc8cc10ea5029604c8095013a0e2400e80a512f6261c4bb85630cae1f44b09937d0d5222444448525116e4d0c9738435017a264c2938983030a0fec28e8973095a1d4c9ec40bd813a00741db957912e6258c94f8982814b027400e80a5017a0adc5698a9f076e29c44f4827d2c4e4ce421a88572af221f49c48abc817b02741c4801d14fe2a5c1db8a6513b209f4b139339086a215cabc887d04722a1a052c01d017208d411880bd01e6083c3e182b714fe291c32b8cc115060fa42bc836911c20294b0a43e9846208d46608a830f2613cc1ac8a92814b08c4666826504d218140528a92856f02741c4801d26fa224440888df044b018c118917481e702741c4801d04622a2c3e2966d1122204415b40bd813a0e2400e80bd15162a7c3e2966d1112460cb4b40bd803a02741c487c3017a4df435492bf1112149c04991832d2e158454e40bd841e02741c4801d14fe02f453283fb13b22a1c9d8939911c2239c8c1815326720a9491240bd86be1d0c1de809c813302544c580991382007455186570ac62b2c04e83cd017a2b6c3e180f3151e0ecc4f68a750e5209f499c885d10b623a445b879b2bae53bc97386d709b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a5496c9524855f01fc04a8021002602d40be831684f301fc04a8027046a08c43cf87e304f109f603f8065012a1974013823504621a2c984879f04f30af404c407f80ca01fc04a4223862239b210cc2350462482c4e94095804e02544c58219131e09e43c8822284f30864118845284330254013801d046a47e410c896e824f151c2674095812a049a111c235046217d450e8dcc8433090c0924215846a079e7d7901105fa3b320eec2350387379c6ff82fd1c2106ae7f882fd1f5902661ae8bfb013102560139437024a08d48fc801d035604c4121809514b106ae00e80b9013a0e241218a4714b208341a5865526ee37b49eb82a513a5049611a8231024906a611a8140834b12042324099846a01ee7e88ec305fa3ea2013c0270352069404e87770132007411a82310b4611dc2f9879122d21c242bd8a8100f6295452c896f2bd6083c32a834b002906a60d2809d0eea168c1dc858308ee1e448b4883300f6274a0d2c099013a0e2400e85ad046a166c11886d508ee0ae42f98a8100f629644b78a610caa1f0433d8919112659b4a1b8a46833302d423640f784264b2c09d828881e7083c07340a58f9a19ea04cc5ad0b36026409892e50da9026611a8231004e11dc3c887130e120cd403d8a5912de025624a8a5480f70074118850c804f019432e8027013a16b42cd91bd03c61b52032c09d0b5a166c03d8065012a03cc07b885303ba026405241419b5e4b446dd40a581e601ec00e8095014a019407b885303ba08d4118824b1002090c092cf371d4e0bf47a74099a86e46f436a80990e8903de5518a8f0922466c56540f3812a019403d80f3154612449678aca81e7025410683d7014a01ec04e838901e6451c1a5817d07b20ef42c7888d11160fec3ce87a92496214447d868b0d1217cc31380f709221f445558b2b153903de2d6859b0b52168c4f582b3046e037c13c40f38042004c05a83d7013a0f141dd80210b520fec22c80f2814b0254032807b146a289c2488853146102564b58095003a25ec03d8235003600842d482310b4602944b983fb08b2258c11b8ecb1d4e11c41218ec912de330421340a5814a092c4b740a5803a08d4118824305aa3cda04ac0f712ee02944c9897b00ca262c04a8211228e261a04ac96312ee1f1404a897307f616844c1879d0f52049429285270432261a092c9770f8a02741c490d9111623ec9e583dc81ef25dc052899312f602741c4801d12be03dc4b183c107f621fc4c188890a5619bc2fb9306814b25ec032898b00f600842d487d525ca261c323855308da118c22c83fb0c2e25cc367898f0f9202640ee8211012a258a04cc09d0042004ca5e4095813a0e2400e827d26fe4362032c07b0b4e01944bd809525ca264a04ac01d0caa1f048cd823504664b4c8fa857d12be1e740f481a9070e25ca032c01d0caa019424992e515561f0404a919b14fd025604e83892cda22249728aab012a04c45534095846a08c411991f50afa1e7c3ce81e903d60cec1c38a4b274e29a203dc09d0712007404a86550132029405c80c3024a01ea061c20f01721f3432a88b91166217c409890d263101ee04a80c3014a069404c820f003a1f342ae8655250653fc0cc81ab00f63aec93885030a0a085203dc01d038610dc21c83f70172089c0a091ab11a65404a7a88e10056012c2da85d311a218e489689010e5601ec251850e8283140c282820f003a02e43e68141263655720a0c40b0f9a157400e8655079a08d411882af0cf643cc48b890d0dae1364a1191830282079c15f41c38872083c05c87cd0caa46dc975885d230623a4408890d19e603a49ee867b005616d448441ab886a0264052820f012a1f342ae801d03564cd42bb85250a0614140e18093255e0856205801d0caa0f3411a8231286219e49a689170dae1364a11814103cf0c7c19d84ef1499070e157878a8333029404a80c30132066400e86550f9a0da20d2c09d003a2aac53f83b9076a27744d988bd14d10666107801d0172027440880e703322aac53f83b913ba026c4d94199841e02e440880e701d21f34474857729d615741e6928329fe01e40d284db03ce066429988d921de5afca0b81c2834b02e432a81a5121a460c8db82bf282e229489e41a58caa4f7433d96bf114a4fda052c0c3012a02643e6809d003a25ec4c980a512ee0ee41da895f12c625cc105817504fa4ce442e88e9116e508caae8cf325ce050426d8983081625fc05ec4ad09d50296061899312f6026400e80950caa02741c485ab26fa0844b2288911112223c45b918311fa4d0c99c8197086a16d405e895f014a14a44b9941704fa43bc47f40c3812a02643e6855d003a195404e8389079a06944bd80c30b56584c9be82112c8a149c3a388911112260c47888b70dae4b9c20584d9272e25fa061c01d12ee030c4af932111ce23f48988962834b025404c87cd003a1954336820f042a088c33c9271121a460c0d2801d14fe0fa4b4b8a468447088c00e820f0f9a4c6c99042238c5e007432a80b90f9a27741118369a57a0abe2f983da844718a4317820f11d2204445b93b101d2039c015928300f2441a10ac01d012a195404c80b9013a0e24092d37d04462244447881111fa237c13481968133007404a8655013a0e240928215055e02645458ad32ce218bc4f44099855e085400e8125012a) (ReplayFast.packedGroup 6 0x11a61f780051a56130c229842906d2089419a8c791936325464c8c8b192200f42e38409112e228c1ed843718f9114e1f780051a5607fc0f884c302cd10e61f780051a56130c6b1830b19350fbe1f78d3e886f01549cd43ef9a0e0c346584107985e1a54002855b29520fbc02591d30952105427b80670dee041c08480bb0922083c92c8576844b0014695849f097a12fc11243fb866a33f21f5c01f052d0da610a8d00866b0cd417d8cb0866b321465882fd000a52c46954215867a07fc0f8816906260cf43d181f122da08541c4833506d20cf41a5834f0f621e8c38d813b00c6048c2b285670ad62d8c6068c11182a082cb0d882b02a651ac58f8491105d08563d8833d0f46001469583350e36085425f834f069607fc2b481f107d62fec607833904820fbc18383011ad10fbe66384d329510da619e83ee866b0cd466a830918f10cd6182830719450c4e00284c31a5508566d18307199100160028d33196209b410a427985fe48da122c10305e204b211dc29f28990016002812f0476005c1b48043062500160028d108477001410a85250ad2159ca6a84c701fa0064a38812f1ad632546a482f1033104be2b4856b0501001609781ff03e200140b441998076521a002cd27000a516434784c128e208540cc8d3f0dfa170c200889d11f21b0417983071965066600287b1025e1e8c260871b28e208546a38d7d05e64fd2002c215033204bc29281ff0f62159c2b584c7098a001413c8cc919d235d411885e728a2225c45090ef108608ec12285b108b21a9400b94cc848b520c67a82310c32113c6d0829f28360bbc1358d5118a2044c02a8041005108ee6ba8cc90a4a1314263823b1b0e0914a3f86a5282e16c467a861b06da36846b182a9145109e629284c7098a0854002812f04f207fc3d88335066e51fc08981f102da179c11887b504060154020802904b20a2c87b43ef83fe07c40b643358a4a131c2628215000a09e486591eb066a331c65e8cb3187a53840189478866b0cd41358c4e866b0cd41358c48866b514444b88bf29c209ac6224279825e07fc3d8833919ce329467090cb28a2336c44b88bf29c10016002827907b60cd213cc25f1991001629284c5098e228c44b80051aea514466440059146225c45488c3025e1ec40ff82410672432c20583ef04f2351c6a784010806161c00284a887df22a446194e1066b097c66342818bca109a10ac12f1a0107e626983db284a4fca0ccc5cb042904be0cc87ab0f721e8c19a897d0482538c2b4856b2422172c3899207085a47bc18c805518da19b465882310a4a07fc0fc856702c201cca6a8c5901fa007c0c487430c8e219c2d8846326a21824a418193025e0a042e384010886327c4b48c7e8503351c17d8c90825f0a04095812f07de20746bc858729810fbe095812f103651046a343b99a7e47846864335833215a42b592110a4a0cd42674361aa1e00a210ac5250b2e0852140cc910502506a18bc59d25ad0ace01d8a3883330664159412f807651ec09741998f6207fc2928361098e51c419d83170e26172c62c83b90eea15a4292856729aa007c00881ff03e20d740b38073236606621dcc3170e2614941b087b103fe131ca38833b0f4607c41f6835c86c30d841dc83350bca467400b83e9827628f21eecc51187e313c1edc4d322790f666528cd3197e32f462d8cc7199210141e6c4d31d490f2630d87750c950ee619a83698a4a159c2b585e5233a005c4334361840620820d7c0df035d089e1138b82862f46b418b840b066b0584216431f8aca15ac5874227970a149c5c542258ace15a41129191044e326218bcd11056614942b3856b0bca467400b84cf10ce0acc2f2919d002e003c189c429040607c407c813b0169077eb5f800b03bd0b662e282fd28010afe6b6948319e10ae6361858d10f10ace66c82af1a65092e1258cfc855f098c6584281a906117c63f829f193d09f6036802884f3353c2698d488497464469042478d3a23d2122c4c11b0e13fc6ca423b999235d46a88d95045e361a113cd9b0622331a112c225194631e417e8c8a844b53946ab82fb19a9085626794590989077634a8697034f35cca388d4682fb154c367920482e322c44ad40bf8dbe138a04cc63f0c8a16c204ac08d02c65962032c0cf01a6235a013c6e9029e13aa010c5cb0e26350a009c013046608c42d480210b3600740138065147e273c04a8a1b04863cd475381a7053e0a741fd8f4d1be628b43258461016a451c7a48527146102560328235046247e4125920b02920c5a032c02712d602640138065013a268c1dc817d144628d43e7809481330074013896b12ae064c04e82350042089c1188233002602d44e7858326ea026c1b08775047637d46f98dff1c220a0412182470d2e219416c409587ae273c04e8389046a08ccb368891111220b443d809513460eec04d83fb2d3e28b40b881e929e602fc51885250fae160204ac9cf003a02741db8a1f27124bdc516407f8e860f12013c1dd04f2019404a865d0d1201fc0138125042a026404a801d0486191c53082250d7211ca10ac3130039077604a885304fa17cc03f809d071208d41188cc12416092c0a4833d06761b5c0ee89770e0e263a0eec149049608c411a920b004e019410a812504fa11bc00e8247048a0abc0ee80df03520584214916110b2)) (q (ReplayFast.packedGroup 6 0x4e2209c0031645076600181d88823000cb57440d800654221fdc0032a950fc600195e487bb000c35543db80065a8a1ecc0032d710ee6001911886c3000ca89432180061c8218fc003267d0c5600193948627000c46a41198006046216dc00310d50b1e0018bce857f000c929427180060b1a125c003224908b6001894c844b000c8cc4215800620c2102c0032209080e001914a83ff000c346410f8006043a0f8c0030f750776001820482eb09c477e412f842641440b4410792821c6a04bc00304621d7c3b4864123da16c2002c59f0d4e4b5c19d4003800a34ac1dc8003012e04bc0ba8093006e3374214810703ba189c63c8cbf097e1fb48d38cc307b2225ca41810921da32dc65441dd820e334c08383b9025e05d466e84290006025c01b80051a56116c65f8cc90496330c20184d300f211c444b88a321de104c2c4843e834f1bf48f04107825e321408381a71a4d041e0018175020e506c1538d06834f000c0ba810728360a74155831319da34e4097817519ba000c01b83b9000a34ac3d587b10b92186c3bc864b044a34fc37e81612d2905d663081a71a6605d413194e2834f069c1dc84291a21069e0ba8003007a4ea444b80fb1146001469583dd034e12fc0ee8d8503e2338c1ed8d8683e3001469584bf07ba36141dc803f020e1ed4118805523d6042418c88ad1a96044c1b041dd82ea000c01e93a9112e228c04b94b319b2025c0018175007a4ea444b90ef114611c407180fb034e0ee43da8203021243dc1dc91eb06320154118803f020e021401480fd02260b6c67e41a7825e32120bac00302ea16fc0028d2b08c2334a0bac00302ea34cc0978401113a23e41258c85020e00146958cc90986335434a941082eb0ee421483dd007e04bc04b8003020e1ed40ba91eb02120c6465f8cc318f2092c2008471112e03ec87788ad284e32cc6548113010a25620bac3b90852329465f83dd012e000c6618401225e52ca097c107000600eca44812f1a7e001469584bd1a41038e2c6858b01c504be8c794b719fa09e400140e3887e001c20b40979b1a038c04b84d31b16000c0028d2b097a12fca388d911a9a09e464b40e381c634cca6882631989038e1dc84291afd025e205842b02ea025c1dc80e30212000c0ba8097000a34ac6c18ce508b60f7489e8d8f18d6228c44b84048213015495440e38f6a080c87b94831a29025e23c80970772018c08380051a5615942b480a717ca1f240398b0b0aaa038c5a7809b1701025e20583b9020e15942b48be500e62c2c0f88a2517cd000e6ba81091afa07741dc8107000601b40d38d6b025e34cc2db86f90d82025c27d41a783fe000c0848d7d03ba041c0d384fb1196247c36085c51979069e0848d7d0772041c0028d2b0dfa35640b084cb192235bc24f8471034e35b4081845b07ba35e46338c63197907fe00181070aca15ac5ef400382120ee43d187b103fe1c5c1f88429042a35ac6b785710772041c2b2856b00e6000c18f96bb161107fe1dc810703fe10a410a8d6b1ade15c40398003066a05d608385690ad62f72001c1091afa07746188107000a34ac2b4855b0ace123c24884711ada520c22d83dd19e235e4633822d054a16f430686351202241c48290ed114620d440388f918e21764208840d00061b0c0ba85d7165107fe0848d7d020e4fec69941f18772018c00280bb11a505e62ee88348213001469581ff03e20c5465e8321077235d40b08c91197a041c0028d2b097a35cc08294c5103622fc01c8229057e319c1ee8d6d07f215a42b584291ad6134c2538bdd021205e215fc0051a5612f46b984c31922041401982bf07f2041c0ff81f102d204b440d8cbd117e08a43f483210213011c6ba80051a5612f46b983b9085235aca70804d02110afe03c8077057d0fbe06f914087bb001422e8d2a8773310c2b4856b085a484466c826119610da621685e50c0d0d9e2cb8606849700146958cc7097e31e2112c5690ace34fc11286970d2a092a19ac4f3014d0c56261816884f3170c13c42af8c7e1a22112c107077108561f983f51ad504266a3939b19c1041e2298439044a0abc23483fb021233546638cbd187a170c0188409112e228444e88a3117e1ffc46683db020d042668681ff03e2059c09182af07de0e2419a8215007a171c2048897113a228c46681091b360c5462a84d306ce474c434804b09ee1f2449584190bb21c0a084c5c7007a07fc0f881670812225c45183ef06d21ed4101810907ba0c9c93190d706da167c87b82568213171c01e8409113a233445087ff07de001469581c50246012c03382370212474c69041098d6a1bdc690889d119a225c45f88a307de0e242b484d3082a12a425284f7092204249798b3e88d310e46588c4304c25342229c4391992114c64d8d7518a200bc19a8d5107de0da42b3856b2752225c876826104de08dc6748d33064e4e6c93190d721e2005c1b685a5056a33d422c89371b0d10e61b48161190a0abc21c4453855e368c1888cc88873048c11284ca855f0fbc1b480051a561ddc1fd8021055d0f262e683c887df0fbc157cd33055e538a1f7c3ef087233221f7c4a307de0014695836908d232e4010877308a610a411284db00720c2c6b08d5f1ab60f6c2e3882689b7331c65f8cd3197a0f6c2df803b104d128e1b4845308d232e421b8cdf1949) (q (ReplayFast.packedGroup 6 0x177407585bf00fa159e95b866d01b20be422e85670ade359203ec1150bba03ac75c8eb32c6610a403e41158bba23642ee8905053e177408a84291b71045695b85dd053e3cd4075866d28a2036444c88bb093a15a47c081150ade3df422e85668bbb17740398daf1d8e16fc06c945f1d4d23067638ec90c5e3b2a08ad4b308e204522eec0eb256e1774154921b2b7a24bca5f940b0cda15d411682610b8203647a38f3d1e7624ec44c88bb093a15bcab08f488bbb4adc075921b2b7a24bca058073297e19b406c8dc1118215d46e49451045a226445d849d0ade55846e540eb84fe3b3495b921b27f252fc30480eb22e50fce1308f4281d702141198093007e03bc076842900d63b347f38f431fe64da4014822928a217041f985dd06da03ac44b88351f5e1a6c803407d9d4e15a403e8eca8443088442446138c2601f603e8471287252ca483c471268a5142482c29f04c23cd2460cdaf1b9e0aa46df410f8d3200a408781688527188c14948bd917a23045ac839b16c918be238862e9203023401448ff98be34d41558cac900f0cbc40348f5814e0d445e348d9ac423fba46acec51fc209bc6df48cb8bc61bca461c08d052e0a540c3865f12b123061c683a716b922f61d283b107323012457c7d50ef90eae72c83111fc9097680f82a91da1092e125825c853733ac14d8cac863b0e7c1d583ad16c90a869c5831d054e0a8475948a5a8122292321c63d0c861cbc1b948a992963b1470182ab1fc52296675938f18bd0a967ba8fcf054a3802443c03b1c5d220e2e0963a91030fc4a67487f8e420cda43ec721258521e60fd81ed02d121be1ea807102c613841fd486b83f618ec1674869811a5502432c2972d5a179cb58485fa63e440242ec36d05ce1694a7e485b851a0db442cc7210675215e25884ea90a3086c0b348478b620b8c477420b8f92082c63d47398e7a1ce44c8483786c245a2419c06b252520c68b1842c80d301a447792409057170c2e395af1e6520a61c387390e89209e2e583db0da9207606388d69037201c1de481385c600a238dc7af0f421c6a075c0eb04920462406c5e5262d201e1e881f10f2f080c3cb469d8d3a104a400c9410e2d1fde20b864a8fd31cfcaa347e58b9a35ec32544a38fbe128a3dfc65904a6576a224c44921e91eee1e182212b2602a405792990f724c2407c83872be2031c11a80288f731e743fb47b58aa611b23b3c14b27920fc446b472b865607c231ac7670e550dce39081f084a3094415a801d07aa0db41458373029a000a318c0170c610bfe77a8edb05fe38ca056c0ad0c691ec616085428f5725f412d47a3865e07c2013c1d3004d1e6e09080288f2f1ce42d84631801e18c23c9cc3b0dda16c23acc6db068650523a9c5a5052d1d4670f92108e8f0b8c1c387458e7a16c2396c7d30c2d1cae3b881f08e53071c87e4723a7265202390c6ef0dd616c2383c2b5003a0f5414583730d320772381c4c308d91b1e3b181f083cb07942904663856a0074333866304a639ea0ecc7d3056a007438581d90d8d188631081f08dd31b4c2d846df8e161c440f845d9856a0074160828b0bb11b0e30d85b08d770ad400e83d50c360b0c2ed46b783e20e1c18f86f28d570dcc1dd46a786e60234a56469d86e60772347c7650ede07c2346c1ef040203e2337c08901ad19ae2aa81cc8caf020c05a46298bde3c8a30ac6290c29176e2ed864a8c73090466b831f0662105c2d8463584b625540a681dc8c6300644ac462f8b7e4d1449d462d83ea07b40e642c7837a06cc0ee40c9813a03244b0865f251e4a641638cee8c530e9c576405d810a017451e461595ca0ec4590431388ba0732125c65f2a1e00fc4ac83d5013a33bc2108187029a045c8f583830f3a1a2a0dbc0850c4a476c4b38458822b045424d405d810a092c0db805d0625184608984fe8bef02bc43785ed8f5a10ba2edc9410429176634c84148baf1da41ed45ab813a16aa2e9cd93242116be0b1815b07e116b60b1815b03b90a469c080958112025212ec03f00aa52fc042859d04ba0a422d5c8ab070916a61f880b512aa34a2284d3e90e3a17344a0425d813a00a412e818705be14222d3c95503b9168e08980288ad71d2c3a88fe489eb15ac27a45a18e5e1dea2ccc30506123b622c8c4990881163e1828ecc8b171a64893458985be0a3c01445839db243348164577ac4a403a28dc4990a3515d63cf87af0d1115c60818fb08ad70c4465d45699ef63fea2b3ced31f060a7c8124565a73e3f3a255c58d0c1212ac27e8458820f094c083455b811e022c1dc42af8cb20aba27fc31f05d11106310845887ef0f4422081f083bf3b647658ed71d4e3b4c767822b0b7a182c1fb84ff0d2a20dc2c888af1186077a2a8c30b061a39aa2a6c119005115260c58547830e00a22a1c3d302920772299c21b0192077228ec9b51c691456141959c8a1f12b43cb450d8516062c98a90f68a0b0db4166450380ba01640ee44f7823e1abc63441af806206ba271c5c729b1137617f94e689b7244c8709516895303548f144a7811a0772252ced9205609bc6e844a38dca1c7a052c4910176083c0a988fd17e60292001c0030a2911e6001899488d3000c2cc4453800617b204ac003012910fe00196b28873000c73e44218006485a20cc0030841105e0018614882b000ca0141398006) (ReplayFast.packedGroup 6 0xfea4a6c7c724d905560aa925e926f0844a24492f9c5e392c14e8ddc92573fd47c090092002184c7a3425d84ba3f7248fc335174518be317846692334f0406b49139d8e3fbc1558e04921338bc73482ab1bb9241e7618e011f9e3efc7ba85c728a2447c89449059d923b2c7538ecd0c263aca47ace5b1d8e0bec7d648c19e7a097c76348bd8fc648ca43fc089011a0ee2439cfe91cc63b442718fb290cb3fa47318ed117da408242bcff11d8e0c4472d47eba03e3fa47c087eb1c1121567f88fad1d8e215472d404b8096119a424c46708b2211e29d846c866f211c42483a307522d420a6c3372b7e0532199c87f04620cca424cbd5075e2d7a423cb6d182e0e845f8483b87ba13b2419c11b03b920c666b825f1959062e00f818b29711efe8158ed904c63d3a3c9c6d310c10ffe1ff8bca86470c8c737415182a213b23c6c78d029610a40b645f98f2607c22b3c3d30faa190c3444265971609945be44f5972a512a1c8c12309e908665ca8b8b07222dea101c2032b662e920edc7db0d1603ae32d87be800301ccac480010bce332c0ed40af9996086c075400180e602bc0648beb0ace0004b1880d90632086410d92b7104221e4ae5883307e2010c2d18332815f562403980af0bce18ec0edc24119ae086c94c80ea815f02bc0a483d304364adc429883307e2076a1b2c3d30d0218fc04c8721063e0cea0edc14900e6086c00081672c5e076c46b42399d8a082e41d8f3a815f082c039921b2b12086c95b88212b1617ec94c95cb2cb615d42fc91a9125e0d9432c80af016208e41e18167108e13b441848478982572211cc847046a0e1a105d21b00e6562407a9385012649042e486270ace000442985fb0bf246a41c48647015e18fc05883c306be211c11c89f513e227a410589988bf30d742b3c0731092215c2fc8ccb0ace479242bc07302ea159e42483590acd212630280731b9920064a088010ebe07c240bc34f093a2e8a409c37105cd1eee28182588e3338bc1318e448c6718042d8462fa3b6568c8fd460f9d8a506c7e945f784862de223bc6050fb634f434587170cb2196c23b82528bbb3b0ca0d8fbe8ad30f147de45678fb608c45f4928f0cbe5a64822887321c6049443245338c0a365a24ec34b06a2029a19acb4707522efa132c3a91669092e39981f084070e8c1d08b4881df183c1e240c999ae0324132825f18710366b1f8ba3068a2e4a064ccd7188e098465a406992aa01a2054ccd712f901d65c28335170101ae2ce85a50de6080a024c05f02cd000600086470002127403592990d02172495b8049235217ec06493850b56092c00092b7009212742e4806b0d0217ec06493850cda03647bb8fd900ea36fc7628c1304c23cea035c49d01de4a3c08492b7000200fc02491a9013a01ac2fd842908be145c05880a90132204c45e45179eee3f6479d8fd50c263f5a24ec073256e012400087b92532127430d938529fa021490d85f70705127603992990f724adc02491a9070a2354125c0b1117903be95b80ef009200049c2824b243501d622f8fd500ea3f5a24dc31d169a0e9c5ab439987322d3221ec38d074a2d2a0c6c18d03161d02006c7db1a7a00342e6871881970ba4a8d404980920004039864701964c248bb80f52b7a10f20bac175274510f605887ba8823005c21343f788224c5c2d8414f829e215a1e0cfbf1f863f2c7d48fc7045e3b0a0d4d2771bcd01263028048824b25041fb407f9d9a3d0c12f8fc480934adc0588001256e01fc06580732482031c8bb92a9270a19fc34083cf104e117c2e480d9078602bc230863f22c24f4495c85fb108e08d40d483c1024a01248a081ab83563b1a1e0c43d04a106a66e581a9087909466e58ed304c23d22110c3d103b9032e95b80b1019505be0b78dc0836f3dd47e28f391f86184c7e0411597f623d2065c07f078902b67028ec7053a3de203fc64700030004343405f80be052c213407da4aa3a9a034c5490781012e22c851708d900060258ed700d210a402586010bf601f460987ad251e153c89d95312cb6373c94c87d5015a3fbc2e3901f201e19b406c80cb0eaa51444508899104622ec24e856f204a12fc73482370002450203ec04b00d210a46e782611e9901d6238849b00ea509a034c04b1ff6548402592b71dae403c30085fb0cda03647f79451113222ec24d8471200a01f4034928f23f606dc259948080fb012c80780d90cda3b5ca2888991176126c23890050b8e486c4c08566809701f40258c1322761f5421492992cb654c494791770f5a18042fd807f015b476c8fd82e12bc501fe03e804b18264adc32f950f00c208c42fd80cb084e1d540579558809701f4056804b251e04242fd8221256e19b475996331d8e587c058860d0b7e24ec44d911d00fe18ca056d5210c0217ec056804b1d9a19b406c88c100e636ba025c04b00fa4a3c034d2a90032005c007823100d103ae29988488097548430085fb009602b6a4091db22b647ea025c0d90cda0aa4025807d00e602b407592b701620214afd86890faa24bc1e240eb9faa3f5c3178fd2815b37146e189071b81012e03e85c10bf603640568fe71b8e3fcc0259140815b4adc04295fb125e090466b8231007e03bc076810923d618c4b2d868926d2094405687d5078101f603e81150bba036475388d90092205a03ec5dd11b2)))) (q (q (ReplayFast.packedGroup 6 0xddc0f84a179db23d3c1308dd0891f123c58d48c588f20a0236dd60b099d139636d84f3028613944628522859313841644a15883a10ba509cea728363cf2508d18b059d283e0e981d4941b3b1c7f6826f1b81282e76c941b1fe10bde17b898b1d811c8639082bc81a7121c24280d32c710a1e7668fe71c0e3dfc1438ffe941307d40f681c8940f3eac72c8fd304f23f922f6c5ed1b99281627090f68dc323bc96a43ff87fe1b82500c3cf07a20c8a370c30d1bb209847b843ff861a09bc1318db686470ffc62986e10645123e247849516310ffe37083ff18a527fe86581d3098d174e2e987ac9307124c604497993061ae459240cf819e25e24fec48f15cd0af615e835c93f710cc922842c93f30d8492149f78ab217142dd90ae93e733dc887835c89db052c276879f13e519de2fa867693eb17d48af49f38f4e1ebc2fc486788ca11fc43349f1841e4c6a4f5c96315d2124c5b349e98f4e1ebc3d985f88443088417441bda3d61eb421541b3837a06cc20c49e7979204524f2c47903ba022401449e38e422f22253c089094d2786008953893af275c053834916f1277eac1869c93bb02cc055869893b70fc451e440d822610324ecc8610d11045e00c80d7022d1aee1bd86ba93ab2d0c57084911679274e7f28fe30e963f7a4dccdc71d9a09bc806484d8c1a513a41dc84d2391205e39a83ba901b16fca6191a68dd31b2c3744283901a16c4141883a8f771704a15823e8e83197c39d40af82ea02bc21685e5244e332c15d46bb8c461d02317c0a90f7517be31f850887ef04ec0b5413f829617e41fb87af027e43422b3c14b24be4c5c12d4547850210b210ac13b13a6235a057c0af02e9032624e881716f902be05782bb00c210b2057c2bb0bce332c0b6821303da471406480af046205ac4ea96a92552159c8fc86050c06151c87b86bb0429151e2f7871a842b1b9c2f3823121ee0854234805d078a22a41818b8b170e2e1459a8af125c62df2181c3030a8e26e47f2456785764aa4b5485e7199605b410981ed238a05ac4ea856706ce181c31790f70f5e1e843d492c32536526c1e283848c5f0aec2f38567238a032405791c3199605b40f6823102d601740b584670122235a2b3c2bb25525aa42f38ccb02da07b430085670cbe179c1188681097218e437592c28acf471406482bb0bce02bc665816d03da05ac954865f21ee017430096a9042608c44ea965b0c5e159c1e249d7869e0d045c949d582ea08740b68147229e5aa415d49d383160f0a4e8cecd1b8e273e1358fc4939b0d842d849cb8bce32ba379c4cb099e14ec8c844f983e2114c379404f809e13e24e4cff11cb646847d649c7801206624e2c03100cd270e32085b09383172c30342ed822e0bb23a8cc1308591b163a88c128d7f09ac76b45878d8a161c35f49bf9e3e48424dec0992c6917be35288b082fb19040be44eb81fa110a274d10f0f5a13a427585ef2abd26ee1798ec08237046c1c249b9860e3b124dbc11705d5151e1818fbc8703249c242428b87020e0c14585468df7169437d4983930626dc5968493184526de2478495164d176e2e485fd0bb526d667c868293670ca41b781dc936319a4b0241f389222e720f5c1f303d526be0df81b503b926b67258e2f053e39a203ec07d1e991d1e0c387468933126428f44db990234ec26d8cfa93570c2c5fe41bb837606c40ee49a98b320dfc05349a78b2648d24d2c2eb2baa10324c1cb31185a12446134833930638ba08bc1171065268e3d3950c934325cc12941198996133c08c853b097526562e684170ebe192a4c9cc030d4a088608d811704420b9a2ccc5991d86395c1888fd0931f4a5c811498b8616262a026cea71d920134126c5d504992636600836d1151262e17d8faa820f17f408349879f7e3b0c7e08f3912d725aca28424b8fb2092a310c61d0c4125768b487d90ebe0d8201bc95d007600dc6ee45998b3238bc1838e6a93070c3c76c496f961e5aec584848f1619163e2c78e608a3b25bc76a4391872214724bfcfe71d9a40445f68e60881f103c79b43ab87563b124bec3b1074a2f6a4bdc1132afd25de7308311202125ce311861f0dbd0cde19b8495091e2b8c58c483184c6391417d8f368c2b0f147cf849b10624dd430a496f9cce0c44815485586fe2c923c4d16110aa07561c881d487ef1e241fb437387a60dca4b6d40727251e1628591db0f09256601e89588ddf1bbc3788e890e41215642a941b08123b649f28ec092d744bca4a4969930230021b3c59f06cd146e259851a90031f4c400461399d6343c3098d1292cf3d2481182631da51bee2cb864a86ff0dfc37d8fcd0df23f424b1cb6915d612445b54961924e122a4afc8b1059d257670280331cb5256e7068ed5054e3f824acc0371bcd20c615392768637304c2f8831a90273b4470482a71fb919f67338ed505f63eda1cecb3517160e745bd41eb83d6072202ed41d00b9147633e851c8b1308cc2c440978c92025a3c5c48f0f1512e64a88960887b027425c431d887a573a101c31d040510f61cf843c89b700ec26d40058d5e001211dc5c10475030e24a80c2826f14fc09b473ba7aa256a228c5a508a11ab64188cfe8a1f1ab4409450d8e76143a066c0cd0a1902664a9809892af124c94149538002004a4a8d533002502a612080a88a97081c2a543fb87aa) (ReplayFast.packedGroup 6 0x18143868715023210a40aa871302c236720aac5c9133a1fdca5086190c25046601280ad0bfa004c2e487130e1a1c540aa89450232063432085b10aa615043bf84c52b5212bc216821503b61194433847f082108560e08b1100860eec32b969e83b7157c112418d804a02b4389870d0e2a36740aac6050b92157c3fb40ad804a02b43678025015a10cc771870b0e22173408c816302b605543fb95c306ee15544cf4155804a004c0ed411986b60092056c025015a14dca7c86e30c92270a056c02508660d640de81311dc60d6c26784cb03a614cc93581d5148a1554230861480d70d642f6404596fa529c5c24025815a011401287690ebe01ac4fc895d07a60d72035c045015a1da43af877500d61734009931d00da10ac320835d07a60dcc09f90d113621a946098720815b00943f2804580d605846ce806b004a05840b1966b180e1bec21580ad0f4247d408c84d1083601148088fe71d9a40248068e610df200e402741198f6e10ac62b8483023102b60358025180e10ac37d966b002602b420d815524d64b3c022415580e2058c9f091ef06aa13a496784b10fce0632056c06b004a301c215966b02c201c4036801318ae112407e815514220a442ac84cf0de611840ea8865125e101c056415582b6058c9f092d708420c6a035c02513f501164b789eb12f211ca012c013004a173402287af0cba196c33f88610d46473462b4045804a004c0358775008901ae2e686d51a8635ec34f89ed26120af4771956d18b210ac22d89be804b191c01240458faa1a2c2fd8643263a0d72012c045004a056c0b1806b02c2004c31f8645078a0ef41ae8415042a0a043dc81552a350a0632285fb0cfe206c1b2421585220b0442d402580d601141e783e302b601b40388355037a0854aa4845f0c7e0094b5684190cba52342149308842b0114035807100da0f8c0b08013004a26241e140258c8a18fc1aa806d0fc60f3c009802503a657f41b6850f09da08542158cf90d1508562fd867f0d6d0096322807100da056c1f187e3079e0584009821508561ee434584530b72009210ac6450c7e01c4036815b0fc60f3c00985fb0cfe026445583dd004a0254461879a804b0e1c012955b005101ae022816100264d840b1815b00da01c41ae83d30b5201140b0936106ba01c40368163087a18fc322806b02ab0c9c0aa86f280d74d841ae816300260e44390804705420a4446187b0808f2df45c58b350752183a022c013086617242fd86810cfe10b436285f1008a05241b24045802610cc2fd86810cfe10b436285f1067a0d741e7821d008a0564440842d0cfe1a042fd85c910a6004c09d813d026a0f0c4558047084617e461d861b0429011e00985fb11560d7c3a0867f0d0213fc216840b0b9217cc03584f913be456c5248829050238dc0239161050e58bc27280ad100e272c1f7814112bd272e51280df2719201e6d48de704c237ca272c07509ca050406f81c289cb2bcc57e8afb09ca2c02022c21d079e19fc00991672396059c23c814500be10ec22f8045089117c66058a510be11b1621684330cfe17ec2e4801326c20d740a483650cfe1a042fd85c914a2201c362481b8cfe1a042e489cb06aa0cbc40d49cb8cfe1a0412d8be91396005c4f194ac8be317c43d68c130d8a0d541e2918b082907ce0f98b9e94a317241208c0b14a2335c1414a518482335c30d8417065e272a0c6d137065e218c014841703e206342a149c38026270a4aec3cf12ba301a4f1c25b001e006406887071409184e66b86131a31257e4af80a68c7318e44f14a4fa01a3b341368fc4947f1c4c9274a158bf628524fbcecd1fb20c2c73049ed8b9a1c4c8ff86810cfe1a844138373287d038610692a301c1257e58684f3161518e631c887c92831184964487f90fe235a337c2c10cdd041e4a081070e3d17fe4aa8120824b17fc092464387a6190a4a9c7d72b691d1e4a8895e804b00943a3439387262e5247fc05913ed092e1e7824a914b229447f490b8c3e28fa2d1c2350b451b0e11986c28fb7004c00089ec814b194c052436592a60d9235bc3d10d6d000e1e880028843007c21041258fb60492321c7d50c850036006868690b708cc42d4291a8120a4231cc2350c7115062a0890a84330f5c10c48358c9e194441a4a4d88f210b2525c669149327f42244a4791f2161a4fec41f143927ae7988af915fa124c5d4496392c627ac24a896313fa27aa1d6cb8b166a14b45c24393873e0e4c1d68c0482370ba408d82e6897707340bf8185097529165c38af1092a2e12226cb3b16862d142268ae094873b647f282a71c21289e5138f4e87330c745e5839916f92906ab889b6947f0b14ac14a398aae133a51bc4e1146b22c487b4a3389c212e2518c07104f927a63cf89e8945f418c83286fd0dfe430a1b4c369086528b6107958e94570c446d740d38912304c0694a29aaa2072a513ce4506223a9a512cdb91bea037c7bf4a23843e059a4fbc2c104a91c86390835c8ab327dc2ac8f0b0b6e3c1a2a6c013012a19bc2a64a2192f225ba500c013005202541644377840228041bb8d02943f0cac1b881f0943b033c2454a0b87a20b92432ca0b10c9112601480cf0891282e0ea8a1b014e1be45054a1b9fda399c81582791f6d123e2478b1c86ef0efc1e88376890f033c151848694330f943f3437783ba)) (q (ReplayFast.packedGroup 6 0x2ecc01293b884a711bc32e86690cca19845a295b11686094c24a848484a7094c23e848484a7094c242c0b115c1094e5a38b451666266405c94371676461c59b825306b21c6a23ed5b116862cf43348b330cba2d143e387af041e28ec59f84f32636333a03cc20f012602ec242820f092e20bc05d87c90c9a333c95888e1116611f420580630126333c47388fd0f92193403c84310eb62d12242c7c90f521e8432687af133213cc59f91cd24b655b4256840b08fa22d44598bb3121a4a6c242861d21a1125e05d864d0f5e202c0a988b311ce11f4667840b09e6496c59f40799c0e10d403c84670cfe4034a518fe6890b193497486270c8e19e45a242b78f521e8429282b71765111e03180ae88772b8424a8b45083b2d0c00089d50cba0004570820f087610742f98605168e13e42149515090a10d42228447092e2d0220ed36d0cba00044cc842b083610742548b472c6a00942f744a9967e102c0008ae1041e26642798f1d11ca23b4463889325be2ac459b8b3b0fc60d544da863f0c8a18e224bc65d00022b8410789990be618142fd8601168e16c427c80710852287428a848b09522cfcac184f305c63c7459c849711c113e63e4842d015e106c19e8b3f09e6577a21dc65d00022664292856f09f2348cb638a3d26a205ac8b38a150866009486f843b0c022ecc22385b10faa0f6c2d044f98a4a2f045d986470f6913b639387c3016220e45708389041e1d5c91d93b089d3151c21943eb980226341f582e489cb0b94173801f0ea5135e2fb8b7289571c6cadd449791a24dea08cd5cd032d042e08581612c39042e0b08dc91fd23b44b17810b283640847688d23061a04647ee939b064e57f402c81fe8217179c7688fe9007a171c260949922d2404c7d9866d00020094085893b203e225c44c889b288622fc45d911d0c161834261863720023e0480d809109560b5c2378527092e4022266c535095a25942c087a72aed10fe0f8832b087d12de160805c8963000401240d780a2035a257cfb71b7609bc760449b9c5e399c1378dac891f379c6d4826f1c1911fe281862888cb464c33487a287631f241d844558c460a521d8c7cd177506fe0df8c1907622d8a21ec5e92c550fee5a1961316750c560f5841303d60c52194c329018a07721f1d5b717410e463a7856b20590d8e812874d204d0c7e18f86bb03e10cce3d087a90ef909963b88a1884370c9ca178c6882ab20ac85840f98eda1b1a07ac77b102e1e0a078c34b06822e32062c08d06f21d4c4db40b180e603d40588073018a569410d80010866055409e81350f2223bc07c40c580e6031404e80f10436572c920868d02ce0fc440e4203840609920fdc6cf2cc103be72c8ec51fa6138c7d540c580e6031405740ed829605a2063c0310ffa2712062c0f1000220840fa80c5018e03b40fd813d06c6235c119859b01de0d6c1b441fb81e2208407681fb10a10a1e92d95c509824812132c28704c903c6039833301e10cee9d28fce866701cc19d8333026a04f41ad80010dc21e44219433b866604d409e952f0dc208cc11a80ef01390cd62e187f08667086cb2343178f4e1e744ca424f8d32235c0b44215a4160c5c19941bf866a0e9c1d28b70836b220c3664191864e43c2022c075008905560a4816680930ed498e4005800a1f54012801308b654da002c049004a004c0c8800512f650ec0aa813b02be04f40b083bf06de07fc03284e1149a24620aac049000a50ec4bd8191004a1f8c1f1815902c20d5417495fd02aa566c32e8687118a10b2002c049004a004c21e81bf0d0e17ec3008161000a06d421641cf87a2063c4f287e8837f00940c8804900260f3c3f183e30d0e1a2488185fb0c0219644928861095e04f40b0842d084e005c23c9549009506460df80250092057c0ac813b287606444ed846c832306fc4bd8049004a004c21e8ee326c204f41ae832702c210b40af813b287617ec25f89f30a76064467c82148323005c23c819106f2587c0238203047106fe02480251dc610f40099361037e1314002c161085a04d409e815f02b20d742fd8575000a0af43d08c13049e218c50288d7011a0fea0dfc049004a4d840b0842d087a3b8c30085fb002612fc0dac35d0aea596c15e86b118261d5412785b108aa235a024c025087a06d43ea84cb00261a1c344913b0bf6180432c84732b52012439041b5804a01241ae81b524be132c3438429039e0f141c884f70472080c1438046836b0094232804906ba052426584cf0d0e15d4b2d85fb067611fc1e283bd036a06fc29f91910006217a23fc5550722464416695a9051a514a1c8c391008e0a1c503433b867611ce084875086771bcc19d40058d0e18042fd857506ba1a2489d865910c256a400287510579119630085ce809300943f1919b0a9e0f3c26580130d0e14cc34491030bf6180432c95a910c2075425784b7043a21cc03a804900da01c40ad854d005257fc6004049809210b222dc93f2cc9114e9e081dc887b181488544218f8615e220cc0710051104626b8ec70b763fb21d4cff9227a3d2a0a8c01f09620542013d25f004d0a6e14d8d0286ef0bd472a43659b5a28ac6e8431b941e1332143c97d09350a062478933092a260a10aca49084d076e72c898b1d89063600980290bfe02d20aaca0b09fd04668108fb305fa3b42012c0ad004a) (q (ReplayFast.packedGroup 6 0x2cd403c8b4701862cec1a680e680f303a40a78b45017e030c59d87cf01622b8405280790e6e2cf203cc0b115c2030c59d820d029e2d14b0c88911022029405f80eb07aa223492580bd00f2266405791930a1618c443f82411cae09dc13985f30e3a2cd4a63830b1f79039e05e8fc4817f02c4570849502622d0a05ec0b115c2030c59d814f168a0834052833d2c32223492580bd168e0d640738b370be65a3413b8b3d0482090c8c98b32817b02c457080c3167608340a78b45067a586444888110f9e02940a98b43017e02f439b80eb167e5a0459e415382a647d2073c15301ce0d6459b80c30162053c0a98ae1167608345a2833d2c322244408888d23461f3c0528079017e15cc888873701d602dc0f08b3d07aa0b3cb5b87ad03e259743c2873f1765054e19e80c3167602940a98b470fa61f741ac871116862cd410183c51b7e02fc88881610a4a0c6a0a9c79f05aa030c59d814f168a1f3c0588ae1014a02fc05e873704962cfa0a7c14f10a610720a7c0e901862cec05280b115c201e44cc885316861f442b991110e6e02dc2928b3d029e2d1c90e8bb31aee1b3c32389432269053e5a180bd0a262cfa074c0c316760d2c59a40c3aaa602940588ae100f226640618b4925ca2d0c10780bf017a2cfc0748b45121e2cf420d848b024f053c64480ce81d3052c900956d0aa61f6410e83cf016235dc04c84630c020a0c3da844f01824d443b340c3879e02940588ae100f226640618853083a1f8c5a180bd041e2cfc0a5956d240202642a786831666180414180b90a1a03a45a0815311ce4ec2061c21d014a02c45708b450afa2d0c10780bf121e02f459e8b3f21265a0459b967f1665029616a8063018605ac19e9167014a2cfc03c80bf017a2d1c1ac835b166e2cec59a9153111a468c0c093af2d6a2cca061c0a5167e01e409a813d166a111c19e815f01862d0c05f80bd168e0d641ad8b37167644448a98525111a468c86381812bf24ebc1698b33167209041ea84e105a21c1c45381ff06fa23ac5d940c3888e057c2be40bf8ada02c421d40bd89e602fa052c063016202945a280bd2b8a030c2608005015d030e05e814b24be049c031816702d608741ae40bd8296018c05e8167043a07f40b580a5168a049cab680b1133210cc4f9835d0c0200142738d93045a1b5205ec063015e02f40528b45016227cc2608004817b057c0528b45024e052c900956d00c602c41e789db0866026430080050f6a1b52052c127168e018c0588ae101861bc459b80a527920c7459e8493017a102ca7f88b3121a253205ec127168e030c3d986f1166e029403193c922f60c7459e865301622b8424985630296276c1e586d70f8e02f4ae28b41097e4f340128b43050e11ac5a48bb3086a1c9c9e188f2863b04f409a807913322922052c7c7029602c457081ed043a087c59d8b43068e1514448888f116e029495a8b3c814b23f40588ae129fe5a3c20580a48187052c03180b115c2465c92d8b3d081653fc45c88930186059c0b5821d067a151459d40c3a4b6102c0588ae10296465c59e94ff1166238445c889308464d045a08127168e018c4cc88d7166a0c745a492e51686030c59983d9043a2cec1a6854487b30f5492d8423029602c48bd876708720094974431d81622b84a7782d5a59e2d0a093c14b00c602c457090d3024e1b9467b87fb08162d249a08b3d16820b545a294ff11662384a778b430af612fc51142d582964804ab680791379049e67b86e500f226643e9851907b207c459a81d3166e0f3c1e88b3b16720c741dd82d51a8102fe05f8b37088a2d240588ae1041e0fec59d9437024e2d1a1fdc0bf166e02c4570820f088a2d2421088ed1126246a05fc4450ada02fc10183fa817f02fc9b18b44888b02fc5a28445089a4d8c59d444d888a075c1a884a1168d111659b80bf168a1f540588ae100f22cd41a081d7167650dc5a38ccf11ca24b432385230be61a0a05fc4450e8602fc5a380b115c2083caae88e711fa266c4cb86770bea50b4380864f0ca216f489686b51669111605f8b4701622b845a48b350d720ade2fa870084a709a44a441278eb22cd205fc0b115c2083caae88ed112619b42b68127166e02fc59d844d067e2cd2125ca3b167902fe0588ae1041e5574470887b11da224c0938b3711ca468c03c8839071202fc1da8b3516724a345a0824b0dca2cfc1a095f8817f02c4570820f2aba23844768893024e2cdc1e588e5118e2d2415b86d70dca2cfc05f92df093e102c12980b111662b8423d87271682177c21a844512ae2cf223dc7cd0aba01e447886550ca62ccc9c88b3c856f2d243ef835b079e01e40f88253228a2d045d984ed0d6618aa129c3c31071049e3e684a1286e02c45708b3b040659b2075d0e5166502ee09186b3024d01e64cc80bb168a01e40758b4680f3094c05880bb168a214c4ea8b43167a01e457040bb8f4202ec073d1f5168502ee33682b704a62cf40588ae1092601e605d820f092e01e407342b7968e2d143d080b115c2094c59e849323ea02c457080bb16862d143e6864d133211f429282b7090a17cc2f086030cf61e2c48b8093116e11ec21a851b123a11aa242c7a10f5e5974331871f0e2e0d6c1ac94c7040617ac7cf447d96861f340588ae1041e1934b5e9463263617cc3318b32856f02c45a187af056e) (ReplayFast.packedGroup 6 0x399a13ece05033a3f4a13dc1c901622802124c1930885002e0cf800a83ef0a7ca2241478392051a0f7c281066e2dba0e4c249079e0f440f781f707aa340c675930d281634d462f82ad04fa0722124c27d04f60f3c0f781f704920a6c04981c9839201e41948c80879f09f4124809319020f3c67d844f1a110f3e68483d1079e5034a1e8d1f1a7604142e19117113a23e42288d2527de36d2228c3111959113e65688a52b3d11360588b04888f1d843b580a8888b0bcc9f54027804e1bca220d16721ed10ee2798f1c887300ec19a42b98e9a16f415c43f581fa00a219ac3352a2d0ca60ce8d0281bf02c4012406781320da2015d1db1302229c391400781be00ac3ff880900ce001c481417987ea05e2110c32904410c5650483148847040c34b946c884302642844201a8761842044c2010111070613e81c087a71ecc23f41518022054200dc01b07a5107622a8e0a831b1f5c0c64401876a307202cc0590cdd095612d859f0462164c51a825487f708440588a2c87df18142ed43dd807e121a1ecc2310ba50f4e00789fc8797254451b42f787120bda145c27d13b5073e04e828a83671b3cb41418d8e662c520a3c4a7052904fe09d858a80bf599400080130faa1dec3658456800b0f2c34383d30c02017c45e818d07961f8c10e83cf0002004c34491032cb6196443080050d4604fc0b0815b00e201b426381cf03660fc405a413f802604fc216800f002e051c23c8295234a195c60043d38796153a02fc18d286e22f43f183cf0002017c32f88270009017e02f936321e2135c50943cd8aea496a0c6d36107961f8c1e783cd0ec60d84000801307a5017e9b0805f076a4d8c0c69263000222f41e781c102b205841e587e3043a1a2489d888518020f7430083d887bb13040e1814103ce05540d583ef000e06ba1ecc6590cb6000400986e9124906369b0805f07961f8c1e78001002606343b1836107a71a2432c86e8831b08749b187e30796017c9b083b500021a2489d9103162e075202fc3cb00be1f8c45e815b02c21a241e7800100261804038806d10c2030c35186a5039e16bc0c641cf87961f8c344865922064d8410e83cf1092556c229413f827e13a202fc3cb0fc61a2400080130c02218432c865b2cb6440c9b0821d079e0f34352813f085a13a402f800f002e00648d283d3039e02d4ae343d3885a017c8d283c2879b000400288bc879712c445e43c78b9210ca1d5c6490e5e17e21d3c96908cd0e6e7de8fe104da3b121c9c21313090e4636886030e3905ce2aa862c801700cc20488a11046002c0b940a38066028c0ce800b801604a21c6c225015d0d8e1778fba868f074403c42e393a60e441b1428f815600a213ec55f02c21ab20c5c7a90f3a17ec3424167834234920a2c12b24564faa092c2130162004c038806d02b626bc4c240cb815a084c68e80cf280a1c2c1ad80cb2cba0ef407780d78726035c0924083842602c400981cd03a2472c041817f007e09f2092cbdb17160e345e840d78e8613d41cd83a71795033e065816b042634740de8df68197084c05680cb0e2605a4a1b831d078e41443bb83bc81970d1c06582131a3a47ac214806f019e1c6c24580b10b3225bc03f40cf8162004c038806d12aa084c68e80ad0326056c0ee8d0909b6114417340cb90f21c4ca9f40ad842602c400983d1030604ec68e80ad01ae032c0b3841502d20afc30286030e7201c4012806f044a04942708029019e0254aea818a824b064c07e81550162004c48582e30796249c4f5897e81970d1c09d814501ae084c68e818302b618ac1d583b3076e04941c3845101950496038813b01ae056c1d5836d063a0edc38d80ad06be064c05880130dea1a641478125133a07548b080370f12272415989088757056c058801313ba0f1a06bc0ad0276084c38980d6815b084c09d80ad01af05a4058801310ed02b61d5818301ae597c1c3834702b61054109813b1a3a23fc0c980ad036a075450d848d05661c62056c0b101590226044814e8757060cab387110e160d1c06b80b1042604ec0ad841506fa060c1e882bf06be064c009803f010200a496980fd004a3a441d5814f038e0e1c3f483cd0882120421543cd87960f3447a82271fd50f3622184011c9620ec72f43cb91b2110c4d640d78276114406b437188863b1a06bc3cb06e2084c09d8d1d05d2007c0e9835b13e60d1c0ad84150426060c1e882bf01620f3436f83d301ae120c21543d3936210aa1e6c13b016213240e380ad2af50f2e109813b0757060c335437d83060edca4943478162004c46e431d8162004c4ee431b8162004c16d893885db096c2cf82ec855f1b3c38e40998002009415785fb0c0a0c6c340867f015e10a48f588bd01320f7408a8ec31f823efc7e48f391f8e0f34a2842af8bf60004340867f0b92004c25882af0c710c6e30283d3079e0d741e783d3022a33fa16ad1170612291c44e42d185e2354a143c1a102550a0e1af93ec826702c409989e0842b052410a40c7938e031a125c19f00f107f60398024838307040af815913b507ae1d5855110650786b2d88ae82a728a40e8414f9dbe242c0f840eb8e3a26a2074c5970b265322073c7d50b961d7c31e867f0bae2732061c001000902fe43a8ec0817b05640f540a5936e0bac00f80d680f302c4570814f168a01e424a82d480f3))))) (q (q (q (ReplayFast.packedGroup 6 0x3732005cdcd016237dc03196530536002402881a9091a104401280330812226c88e889d119a2284404889721da013403b8c0108ea002c1429445013e02e42fa88d309f501460e48dcd1bee0144246829b007610447cf80b10b5e00fc004801300da00940148475219203f4088840680a307246e680b11bee16bc01f829b02b6004c24684110146064c0dd844300a20fd2051c1c91b9a37dc05885af26a1013679a82631d65002600487bf014a16dc6e680a3007e0a6c02680b1091a0acc0c990fc814b37dc05880f91f3e0294012902881f300246e680a3007e37dc05881610e52133a052c29b1daa00e400487bf009a0aa489c883f107a23e488e82b8814707240d48dcd1bee002404a80a3014a03e40a9938081f337dcb29829b00121efc02681b501f23b5481489351f6d03e601984750df2029c1ad80f91d82108c0a291a10e860a0a07cc2630556103a052c1a905363e7c0ce804d001212342ac82b2814706a40268009053637346fb965301f23e7c08280a5014504160e480b1012a058c009811f059a0de415f8418814b0674019816302c2041491e8079054e256c52185b7014904160e48095295903e60e48dcd1bee0254282836d295a028e14d81a9006601340049653036a0294051902b202a549c49e40a384c63d3c0518f44814b3b5476c8ecf01471be461a404d839200246e680b11bee02540b181610a3a07ac51381d504c61754115850506da3b6476785b707f21a5402681a902a64e04a14829908ea3b2c30485a5103202943fa8c8e809b00fc677872923b6077a004cdcd1bee0a6c0268f9f0012028c07c810505ed044614d830b0812110c44d81a1075e44744b3811102431174765410583921a9404a815b02c60a5420982211af6014498e835d00e2162207cc29b020a00e407c4105839200240268f9f1b9a37dc04a829b02c6058476a8105270204840d48315033a252c03c41219b9a00fc14d80b1002601b401480fd055904162da82911dad03e60e480f9001201347cf8dcd1bee02541318121020a0a44856412185524e048144105847e210444f9451091903e60e48009009a3e7c6e68df7012a0a6c7538f4b007216ec1858121047e21048e0828701f2259c08284bd1e89048615493811e9903e614d8ea706165312051c1c9001237346fb815b02c625cc0a34009839201347cf8dcd1bee0584004835b12e6028c3d4865f03b2032c10140a3839237dc004804d1f3e02c400986df059e1b3c4d08dcd016237dc1ad919302c200940c580a324d604c406581ee8147373414d848d0822101c15980fd033a138401f81a8801301347cf829b1bee002424684110146173407c82f7014e048415e87a70f5e4f1c16781f5080e0acc1c1810303262d4c2fa8fb6824337346fb815b02c248bc3d084bd059e07d417540f98146165c2c98dcd1bee0a6c0268009091a10448c98f9f0162004c07c8355245e0ba43cf815118ad03e60ad816306ba0cac07c82cf02421dac09b82df00e2138209bd47d064603f41244121839207c41bd876128fa0c8c09b831e81f307241628a4081470724004804d1bee02c400980a30d4a350c458931d0ed61d84395835c814700240268f9f053637dc058801305ee028c390828d1af6155c1cc40a39b9a37dc0ad816302c202c4009922f0f4212f416781f500e2048407c4009809a00246e68df70536259c7cf81a1091a1044275803f00da09ea004c29b12ce3e7c0d082b5035200cc24684112a4a225c450884510462024095812901460c2c17b800901fa256c75386a505d20c6412640f98e7605c43d787a10d4a0fb415e404d839203e46fb8dcd016202540ad8163009a4e0414a8413130235ec3bb83b726a211aa026c1c91b9a37dc0b1815b029e02c404a80f9033e35ec3bb804d03ea0a6c6e68df702c605840c981cb007e138407e848d0822110a0cfc1c901f237dc6e68095052e0db40fc8329033e1e7c1f282bc865307246fb8dcd012a0a5c1b6816302b6053c0fa85b902c212f4175c12105d507e60e48dcd016237dc04a829701f20edc026419f839237346fb815b02c616e4058809507b6053c07c829b02c21b542d9848d033e01369a8804c833f07d40c981cb007e13ac270414f839216e4167869c81f307246e68df7012a056c0b187110e1625cc0a385b9029e0b3a026c15301f206a414d91931b9a37dc0b0804d000a0f24194867d106211d476085b5020607e44b3819f06e107e614d81031d4e3734b298777097a12344d38ecf080a07e434d88971d9222fc02b8d81084d0ca60d4829b0652259c25e848d08223b742b8840686530a6c019819f0256207c44e848d08221022026c15301f237346fb82bd0f5e0134175c0710e7501366e6815301f237dc15e87af0c620d74660815b27662844375831903520a6c01982b502c203f4175885b0b6612342048407112e19f4418884500990bae07e80111b9a37dc0b080b100260ca43bb8393077503e60e48dcd1bee058c352836d05ce26dc175835906aa0cac16280fd01f20ca614d86d5077e16cc0c984430919054e6e68df702c201b4038827b01fa054c1b681d50ab20ca20a9c1c91b9a37dc038806d04f603f404a815b02c605842dc8d37052e3b7c0da85a502a60754194c29b055b101c2464153839210fc3cf83e528de0ef431a8152853737346fb81610e32) (ReplayFast.packedGroup 6 0x4009806910de06248ff40038002334404c865f0c6200140d780710bf6180489d87d52cb6058c0b0886b00260a74a8780b500522554028835d02e60ef429882df0006216a14ec07122761f540b08039000a197c3188001002622a4489890900d2225443788a101fa208cab58128842f06bc32f886b013215d49f141af815e000404c865f0cda10a49c981af1f7e3b0c7e28fcf1f82171c01e9451113644740fb8f75042e38042b287ed289e3f0c3049564842f02bc00980f72a1e0a1a0d7c65f015e18c40d787d50fc61e7c04c80010026085c2f38ccb02720f1414e88a901ee587a14ec1af0fc603c210bccd113cd06be04c913a80ef01dc2e3829d035d047e3b4811e8307085c0c1410f821e0f1217bc02101850bb612189490f2a0c92175c697007a212a0d1c50f2bfa068a174c1eb280a076a0eec70903ba062a16dc21d06b61e34251428983d20a2216cc11323a10ae610e814929ad039e8ff85cb0faa039c4ec4235843a45b43ec9437000a08d42cc924f134e47bc00442a784aa002211ac149043a05a20e8c3230c1d04665cf811916e9072e5da9613174105c615f8c5882cb00040098448825f403c76682a90aee07047ec4125833a168a07bc08526a103263bb89ff019202bc06486cf0da61ddc3ba86a5046a0cac15f80b112222184add8125086210f423540c98d9e1ddc3ba8073024a27fcb04835f06da0ed44c680f70656032492e40f781ee1b4c36786a5046a0afc43095bb001103de3ba80730eee04944ff80f708d50496092876d0d4a08d436989d8824b1b3c36986a500a6278417480c10eee1db43b1823508c60a8c09286e906e643442f0842e824b08d40ee87f30dde10ba07bc76d0ec608d40548331054d033640794ea80bf0ad400e88b080a70ae402f876300a5017e109855702760ae436791b3050a014c02f81cb024a03da02fc2b902e2017c09d8053057e4b0400989dd042606c40b483d30011014e8d9813b05721b3c14282130aae137c36581652582004c9a481d10c5a47cc01f805103de05a4029835c80bf155c0b282b90da6017c36786cb04264b0400991b30f421e044888927019a1ebc09d8213050a594415e812f042b27740b441718aae059415c82d902e208548b587af02090b6615c813b0aae1db40414215857205940b8811f0aea45aa0e5c1f514121ddc0e54165a582009416c8213057217343ba8773236604ec36586cf01da4cb48f9862d02ca12ec22f841503de00fc67783cb0782085408a42d985721dd43b98a0283ff1d7c3b480e703fd0b3e7178e6905523962166c50721e50b1e2838814858b141c47b42bf8eda1d8c08f42a783ba1ba201cc039110e3b1a01cc03d0072396a0ddd2c1002627740dd41db83b60bdc1bb8e2e829b168c0a640f181920a9c00880f084e305e405741f184e207c215cc13b14710ab60ea83270b31067e0cf825a854f2df4064834500222de214dc52501050a660a48050851f4b04009828e852f14344f4418b8b96062c2d84295843a4f22088c4cd0f3e1e740884291854e0c2ca4f428780e201b446d858a814b28fc3b680a4839b1d2c16c418383060ecc0e64285a51606e2005c5f30015068e0cf81a283e707cc57b422385fe32ec17e8222841301e4104820715ed07260e483aa850707242d7427b839216b2126c1c905d909260e4831a824b072409242478392156a116c1c9094d039e0e480e6845707244d9422583921192062c1c9018908860e48a1e840b072443f41ff839227e20fec1c9081907e60e482c683e3072431741ef839226da0efc1c9062d06ee0e481ba83bb072431041d983920fba0dac1c90d1d06a60e48800834707243d541a183921b7a0cfc1c90a0502560e48094833b07241f8418b83920f6a0bcc1c9077105c60e4836082a7072416d415183920afa0a7c1c9044905160e48204827f07240ff411f839207c208bc1c903b904469a084ad297504160e48001002644d411686e881af07241618468819b07244d2801f022d025e0e48096802312840e48c8323f20d6437380b10026033408286a528fa004400f80d70bce172c38785b1027e105c31089e108cd035e06681111072035c0a24105822220e406680d723f20b341ac86f506063f947628fdb0b8a1a543608923113e3f4c01e9516819b044441c8c8306b202c40568203023e053c082815102120c0c06693511152183a0a8c3590e3904160a783590e3a47e417080b1002626440a783590e7a1c6c082414fa3f20b840888c8306b202c400986d1029e179c0a885b11162187c9978109238905460e485e70e8a08120a7c111107202b4101814586b20e6a08fc359023e044441c80ad026f080c1cd411fa3f20b840888c8306b202c400985e70b9216c4361932f238a07d425c8108822350dc08880ad09420f12088c4a10779043e05683bc820b07241c640f98f4e1e5a052c1c9106e1d8c51f40a38392129c08740518392084c2d3404d80220b7c0a640339152068c1a34009839237346fb8161001600240199623091a3b54b29829b283619f45f6902b0d4a0c2c7cf95510b5a3e1481490ad0072102444d911d0476225c87782fb109a19b430680b1009a49ac04f942720061204028409f8cda02c42378051a59e27aa026c7c111463d2c1158d2d1a620ea47fc84d309b205e4a4a87250ca6091a019cdf703fa)) (q (ReplayFast.packedGroup 6 0x2ec40bb81c9239a127c08f8d9d0246052c32487830712586c412917d11a2222cad0937d17320ed45d0414b8296072427780ed01622bfc3ed8d890fb6167432085a10f061ef43ec83890a962e8208fc14b09de102c8e681432ada03b405887db0d9e1b4c2608bbb170e05c40f3811f04661cc48dd8ba1069a049a119c0ed0da61f6c6c441e7a3e243420b8c6cf07621b4c57f820f0ada1f6c0b8801d0c9a249c5bb8bab13d602e445a41c981da1f6c3cf87a70f5e1bc437286ed03924a6c5c88bbb26921dec5c382330686049c5d084010fde2e620c2c7db2b0a12b43768d55098a112c374414381da1f6c02980790a522ec4ac2850d2a9e1bb437440ed977a03b4292852d0a4e01e40c28bb081db2ef42b6814b01621f6c0768143067a079c5d083e30d5227ac03392b4828701e45de81431742079e03c81e705b62eea0f3c56d03ce497c88783550572453c21484c1063628ba0f3c0b115fe2e4437a821d177a1f0c107856d170e0ebc35c8b8917321f845d883df245a048c0f3831b22862ddc9278243144d03b609d80ed067a049c5d0835b06aa2eec5c38b911712060e5cc8555030503b6109813b01d9050e2968127857e049c5d780b115fe0b345c8814304221f442b683e12222223444489eb2346460c4b682ed16ed049e2b687db0162052c88889eb0836049c95a4325816227aa18dd58913d6106c21542cd89e600445dd42bf970e15fc5cd857f00a60b8a14ec34f06822eec0088b908447088c14e83070599007615a801d12220afa0b6c16d02d201b417f41078fbe0d6c08343178162057c0ac828a842b02c409d821300260852184c13b2b8106fe279811d241210ea0c2c185037d0c060ed802103d50b8e1d0839f00f1035e6d78dc11b7e035c6d6427f8f060b8c5c541ad8b2e09fa04ec09d0359059632e816485e71f1c4fa40f98f3a03e2177c6cf0e5908ce0648d42809b007c02640c583ea031200dc0190035072632081c8820f0e4408340c583d20312102c23304090b5e1b58a4a859b0bcc1848e30853b39ac7dd82f1044509fe2d286a510f908c62a98870845f0a748e241ad835a0cca0f0c7d503c21a240d6c6cb0f2504ce1de8053077502ae055858b042606b4099824882e7187c311814e80f701ec0b989bb1db108a619682c1022d05462fd8632811f0f1410b88a901e101ce9e0808f022d005e00b800f122a01ccaa4815083ef268cac241e7ad0227aa022c951027a235c09a804483531f14278884e825f27ac0698008825b0ab4513407f8352192a033c06510f100be0178e611fce00ec1148fc50b1e04bc0f380672022172c76681f7103e04b40818faf286a401c0e9807f0bce042400880030c0d08a6766812f03ce01cc0098067202200bc7f38e61062e1c4c27196571f5e0c540108fd903fe4d920fbc89d28a1079e0178fe71cc23b340f384e31f5d079e527812f00120c9c0de412f886600bc7308dc71fce019c8088ecd04c2138c7a18faf139e1a9411885cb0e26039c9034067805e398476683110b8a3f9c033812f22ea09e476e8faf09ee401a097c067005e3984097900d063610aa097c0671fce3b342e2802f1cc20c44359945104f23b7420388971f5e401c07e88a3086e1abc7a184291fe644f42688d6680cf00bc7308fc51d9a402437e8fe7062209ac6e38a4f00fe47ac18c945111421fe41a98011093900be01789b902c2293a017c02f200e3b348048067201604bc7e281e703ee404434a85c50dfa1b04491889f064907de03384c32015079e18384c320210736030939a825f04bc0b08067201610b48ba91890986079a097cecd1fce506c058812e80cf00bc8038ecd1fce07342e5822f0e2605841149451283607dc7ec806726c908a60e6822f1d9a3f9c01790071b8e51440fb8fd905ea3ebca4c83f283ef225c45f83f90be6402418a8faf0d3653849f982d71fe6135427e850103ee52747bf8fff04665204048841f11ad07de44d911d112e3f9c2e382291a2e037c80781f7047620d43a482cc845f27447e281cd0b963b34020822f05de0c047d78fd902261a9463a83cb021201fa117c07300823f9c766941b045e15dc9b2827f29be3f62117c1cd013208bc30c845f133a1dd49af422f839a172c7f3802f200e3b347ff822f1f5e01fc08986a50bce28cc23941cda48e00be7669009097e402c195900f005e3f140e684c120221bf43a585871246227c2978fe6839b0c1c194402f865612fc76684c1202205846e3802f2016403c3a58fe728a2228444e889b108623e488e9139039a08ec7ec8faf0a0a3dfa195c0df013201fc4e881bd0022470a194c4c120210c5e7668123062e25da192d4511fcd0c7e0749206825f0094097431b9fce002c8c482791f5d0c5e766812313ee0bec7d783158192008208fc75f023d0bfe12388d685fb0524a9642df843a0ae443c8992853b01b403885488503258c4f583a5050108ae1fd83fd16bd085e101856883df3b5c17e8fb881af0c2ca0d405f8b96035c364805f21ed044629a8110837f052c9954189845607ba0b9c30706c501a68c886dd03a501460df891e808b08b45024003800a197c31881af013233440008013042e44ec42987d500e2000c061802100a201144378901140901160b081db00e20cf400f80690a4a0112034c083016a00ca028c071000a197c318816110d6) (q (ReplayFast.packedGroup 6 0xe0018315001d000e002871306ba052405880130b9617ec00780e71af6216407680f7050a000c96b40f7800a003c07383c481db001409d83c481cf1c4c05880130d96039a072c20d04222bf2070cf691c5d035e3299179244503563c881fe81a744cc11f40b38166035433482d721ea05fc18940cf8f0e1e3c33d40cb8442080205fd2b9119e0eea046c0390ab20c642528009141a0c9c20484af112e03ec26e849a80cf037c10e916d0fbe1f8c05e966b0fca019c92180ea80cf08748b687df0fc602f43f286fb2cd61e743cf83e70162004c8cd813b0786019c11780bf070e186ca50899d078e10ac0bc808d29be069205fd0d705fa044c19c914f0a8601c443140bd8fb248ca04ec91d1dd9019e06f8066811b215401740678aa612fc09e9437000a087409a916d0f3e1e848e6966b0162004c5248c0718ad0176033896080b336b46dd82fb1b5d011e09d80ce805716542d286190701003e02c8001008e003c010c28326a1003e0078001008e0304954809900560c5c01080c280b3027406140478002004c02389dd0179011e029813b06020264015933d001e0cf400091a500c6011c1ac8b7316fa029c57887cb01720384049957a808f181499e835c801f003c04c802b0006197c15a8001005e02fc2ba965b0d1214e43ea804703e6016487b81f5070a08646df8fe31eee200c70140598006032c02e808d013200acb2d85750a72003c065865f0d121f5418080031b4a1ef419e802f017e000402381f304120f84446924b0cda17cc120805904ea182414687bb06463f8a065c65f017e21ac668815f06ba4d9c022408d8276197c001886b03710166023800100b2090404c802b005e596c2ba8539017e07cc32f86890faa1ef40078003067a17cc10483e1111a492c046813f060209d4a0d80ca811b023402540478cbe026434487d52cb602fc9c991931c3e462403087a5039e04f4023400f8cbe543c001800107d2003c02ed1672201003e000865f2a1e0fa4001800f00ba1102007c0010cbe543c1f48003001e110205fc4b10a9d003e25880010026003c05f405d8582000425b80852bf618ec30d8625051a00ac0f183010a9e03b40e8400f8582000425b80852bf6179c31d802b002653f4007939b0c52076c190805d0a9e011e0ed802b008d01760fc87a5031609fa007c001001e1764060402b800222a4b0f805d297e53f432f886b00560de406982c12736045c10980c081a7587c454805d0002004c05fc0bf02a100aeb0f88a900ba53f445394bf0cbe0214000965b0d120e0c3d281f5030e2c4407b910101a6117422c802b08365352069c4890c020f64216405dac3e22a4000859d0cb218940f180e501ae18ec34480d30fc6016402e8301059e03e4060825b04b2118c18c894f06463eac7e98ec528a2225c07d88ad09ba3f6c25e8fe481f322a4076c1f908c5039632c81e305ed035e454961f02e6021406b8d9f03d24cec2ba82bc81af587c2ba910103da4cec0b982bc817f0004009859f0b4a165ca5f94fd2202334407c81f503da0e0c99d82e106b900860728301013a19b406f8021007205bca0d8ed7289e182c090402181ca0c0401080df017e08e40b7825101ae46040818167283616fc76b40e58002004c06f81e0813b037c07287d50d123c2404e40e581be039438991ff0d3e1a846bd8021000a0af41e2835d2a36084c434822908e5039638991ff0d4235ec01080e50e060c02072c8a90c1e55ec101839d0a9e54a2065c8a91d8e396c702827d1fde37048958805194102ee7f08ed512b60bd4a0d40a18276032a012d2cf170e00940768bb5016202ec5d780e517760ec427986d9020e0cf41aa8b91014221b4494811d2a9a1acc6ce8bbc81432ed405d8baf09e62bfc0c08b77014224c447488c9199e4b7cb4889ea81430cf49d7824100160282083cbb501762ebc0728bbb09e6009407682b913ae3f22072d437004b00940768bb501762ebc5d0937d111a468c5c380e5067a049c2928107177600445c893af218e090416980090e260752083d1af126d03965c38bb5174202ec5d780e5177613cc1a68fc881cb2e1c5da802517424df44488811111a468c07680b115fe02ec5d7801102d62e44031833f024e3f2472b95f90ade2e6407280ad04950096076802517422e1c171838b0746084c5cc837d177900965c38389043a03b401291e7177a0ebc1cb818300f100965da838910720ec45dd80ed01622bfc10780bb175e0cf40128bbd075e1ae403c829b037d0096058838901da009403c8557010500961ca8025173103b6058813b00f22e1c076821d020e0e241d78395177a2e648f380258aa60094200410781da2e1c09d8079176a02ec5d78107177a14b4085811109e6047a085c0b115fe083c05d8baf067a0d6c5dd84f30e09041e5c380bb175e041c1ad8bbb09e6042a083c0bb175e1f6c0838bbb09e6044614e8fc8820f041c0be875c81db04ec05880ed0a4a0442076cbb502462e1c5d082e300f24df4448882d2c362ec405d8baf0fb603b40a181cb09e615045dd4143846227aa088cbb5174203c409340ed976a2e845c382e300f22ef41e285d0817702c457f80ed176a4b4c03c820725ca04445de8bb102ee14ac0a18ba107c61f140d480bb0a95050e076919b1769047ea1b8bba81db03b402980ed0aa601e40a180ed030a) (ReplayFast.packedGroup 6 0xd5c1b340059dae00141358fce800b003c0028ed71fde000c816801b021a06fc7f1401b8276010c0df814b2c3d00160008fef0062100c44e88f91142210c017800f1c1e1afc7e780031dae40b40aa807704c200d47c38f4d1fc6001416c8fb903de0baca0086f50e8611b4abd8f2f074e0f0c13281dd12da0dd4112400f803600dc8148ed7000640b47f7800f1b9e39a402b8e0f222e22844118bed0622031c04d8c3280af006c01b90291dae003c6e78e691fde000c81682611e9a0c440aa82b304f2064c7dc80c1273500de00796488037003c6e786bf1f9d003e03680711cd2003c0ad81630036002476b8fef09c63ee48c4842a80373fbc0018ed7205a05542718bed0622522c1598fb901fa064c21b8021011e0e9a007c0011cd23fbc0368fcf067610a41688fb91dae171c182825f03323b747a680fd202e47ac2f385670d5e00444e08d66800b3fbc001902d1dae04345f6941b04c23f8c73481ef05b23d32000c0610172001402b800108ce006c423948108da19b403984c3015206bc23980371792003c15280fa80e701cc088800f0132015c0008467029205b4057920b02ba1bca007c8530c0a00bc00d800e8223015c00084670036211ca40866d120d02ae03f83c4800311dc0888135015600fc0a58111026a02ac000815d02ae06a2000c13500c2000400281af08e602a45e485fb051216ac02b961f05d203642ee4001826a000405580050789003e2268bf90922003a09ac06102220a0c03f816e82230444057411b9dae3b143a68ed881d706846bd40d58b26165462b932b08b1004e00185cb001a130c260813d026a03ac2368087002600a421691c5084a07840c3904901a903ce0798bd7026e00bc24a92cf17a903ce4298bd5005e04dc248849517ae006c5e94047970a011c09340eb801a118a065c0cb03f9039602b8c06810704ec04140e38276060a066c13b062d030e01581fa8177015ca5040a980ae15d2052c0570791025e38781ca80ff000c09d953e80bb0c748d24051892a03340794047892a009201ec17f07f603940ec402ba59e003602b80df005617340ef80c3007a0174028807f055e02bc30d8047002250dca63820302360034077405d80ae030c01e85cd2b86025c00440518056015c3f2802b00ae030c01e876900a219040d2405180ae077c0548008807b015c0ef817301aa0514052402b80ae037c02885c9015e12ac214802f00ba00440c581bd0c32186c01581b71256241419288c1007a514411b825f112e3d047a78f3f114643bc0d3847101c5017602880df015e00bc02b80670b9210a40368c072486481c1b380531b3a02ec02e81d1040a073c28b405180a2037c38e817500120dfc07580df017a05740ab80a7060601ec3b7876502660dbc0d1833103e1014606f871d00ae59ac057837f0012019c665806d25ae04e402883c50735078ea1b810e81ef260407b416585ca0b9c00c8d4480e7015c05784290799006e030807300360444030842910f2478a088c0b900c101ce00d80b902d5006e09e865d003604d40b2404b88ce01cc02540e5841a0442069c0391d8e3de447a80d28027004c51840b1816203920f0c0130931023e009808e8057004c015405d802601720eec0b114410086058802082db004c0b6412f816204ba03fc01300fd0766058822a83a3004c17f41cf81620a020e5c01303b9072600982968383004c14340a38026028a0dfc0b1038106e6009824e836b004c1ee41ad816227820d4c0b10515069600986e8818302c4060418b802607620c3c0130b21061600987388307004c2c541818162195a032c01300c905fe05883fc8273004c09c417d80260a8a0bbc0b12a9105ce009891c82e302c49c1416f81624d420b3c0b11479054e00988d682a3004c0a9414b816243f20a1c0130d3102d605880b4826f02c45834029802600a2094c0b11605049e0588af0824302c457b411f81622c0208ec0b115e5045e0588af4822b02c4577411181622ba2085c0b11641004e058801281a70a7c069823a820f3efc763826b1b81041601d8129103e227491f91a7205103ee7df8f75109a3f3a07cca1706ca0c448c040018aa6015c000801308b601842fd8575020903de95c841d052636aa076c09311aa058402a8fdd080a227446688a90c1e03bc0f584f7231231b47ed8fd5088e269c073c6f523a502ae109813b0002004c43b8168801f003c1a4835117ed02660d7847280c31a1c02bc09900ae191c06f806702760f1409b405781be191c31f842b00ae018400080130842019c0758115035a4cc2030c039082200040098e571d863f347df8e0104c6102479c88a100c2304c3d688431a160a447de817510f201c414c83c480af10ac230845f0f7218fc32280010026037c2198057007e079405589e11b12535206ac1451381030e36586fa8177178c2f081b52cd502e600180c2813b02e4469408f805208b4164400d816204ec0ae81570516058400980111072432c36886cf0d92023c04e80bb0c0a003205dc2032cce3eac7e98ec5042e051413680ba811f04ec41c86cf02ba02c40ab828b02c2023a052c0d52cd5003e5ff83451819000e007855301ce471c389800300a647fa001c0a5016203044f085cb0e26000c00980df08c60a8c1b440a581ce000c06f80a50065039e0b080030e26172c1b4400f947e)))) (q (q (ReplayFast.packedGroup 6 0x58c0ce80b5008600140708017005203f40c98003020a2362030c04302d60184040801b009e05ecb19802d008605ac02e80c122ce236404496231b3a132c21685e5011a453c1e2408d8086096c03e82611c5e09e40e98ec0811317cc04682a6810302042f984328103010c016801b02d6020404480810086006c02e81ad013250dc14a80a91acd02660408043005a006c02e8d9d0789022650d808d10b902060218088805b010c0168081011301840b54081810222a4b0f808502de1554041402d8086020400295af0072022401781eb04ba0b3c04c82a919563b1c08d8ed91b5e00b4a4582b3018e48e421c88a101fe066c06d86f70b1a208c06b8671101902660218081000a56bc044816b03d60b3c4548fd311aa03bc11c82b32736064c0604089808607ac04088a92c3e0214167800502de064c01c812b103e22748d38ec705523f4a040c01b009f250400640438036033409d80430302059c0408270803702ec00d802b03c6006c05d80a5000a30042c185bd122625640688409113a23e40278565088a03d44c6850525120f0a027c0d10156028c4898959014a4e7460080bb06aa0f940548099014e21a41f581d5009e04fc26888cb01110346055821d0146244c0528583273a300400280bb0dfa4e7c1aa809910d20fac07a82791212056409f85b9028e034402240ab814602942c1939d000a006c05d80fb0dfa02ac9cf40fb8146244c4ac80a50b0600142de8c01003602ec204889d11f203ec00d80ab0175028e4898959014a160c9ce8005003602ec9d086f917b2227447c80090482028c081835d078a029c09d812c8207001405285830b7a300400d80bb01f71594222947301e9028e002939d12264e8405285830df225645ec8009226e227447c85bd1802087407d8565015e111403880f5131a433c0518149049903ee10e8005273a4e8405285830df2002489b8355014e45240b0803481f301fc1fb401b817603e448980bb01f2001405285830b7a3004029874312b2102444e88f900361af434b80f528de02f405d80f91802014c4c6946f06aa139200dc0bb01f202942c1939d0df2549c00286fd273e25642de8409113a23e43a1803d1b3a500400d80f481f300343bc91f6817700ac45440a5814a22a4150800d0b9a4b9405d40a580560294001807301f6078c01580a5000601cc07d8005180235ec43480f90556123c0b1815b04f6040600482c1028d03e66008d7b10d2269c0398909000a379c0818101259612f407c89128203000c0804103934e000c0c98101878a08741aa819f001103ee48480050eee032407a8103122604142719640814b00ac38180a500561594002890902024e8437f810905be03d417880fa82130014099898d01ea0bc405386cf021d04064848565000a244c01c85bf0812228441181010266263412280f4820302f4a1b80b881f7242400280f502064e842da8407122503e6a3b8ece814b204c9ce80a505b903de01e83c481eb3b041558dfe81d358f476040e7892a1f344f88cf281bb009408a849516e9035e18781010e9a0cd416386930d220b12023c213027605a2000c001008d0096000802481a7000409740bf80022702050c001014102e6000924e815300041b3409b80020c9204cc0010fe5024600095d4811f00040b8408b8002481a03dc00122e101de00087e680e70584030c0030865016e1888036809719cc002400f915201841718079075e012c039805b001d01ce0008079075e00948dc931d177204a4034c495005d018609d81ea807b4b942a984c50aa60034a7d805b007a014c6ce8061037e059ca87806900f5018600687b480b700acb30404b9c22380c1868de6807b14f4399803d12a600343c1403d805601cc25984ad096a1ccc29e82ef031a185ca7d87bd0fb204cc05f818f00b6012c030803d0fd1016e30b87d90266063c025805b03da09c202dc6170fb204cc0c787330a7a02fc03984b3096a012c03087e921ae150c09e808b049100f686b843502660d7c029803d071213dc0df815f03120b2c3f5808b02a2263400080b7004a054c032805b064a10c42f9811901ae2eb42798ba680e71ccc29e93bb0a3e04cc0f487d922da037c30b40618a7a018418180df0f050186399853d00c2148405f86a70fb2185a030c04b00a614f407b92ef0c4a02448ed807b10d20ed406f80f502be369c0a9404b8a7a133a01dc405113644744508809112e43b42de911b1c5231c49ff944d01ba2f8a01bc04b094a012c004859902c639ac7f8803b009640ac8108bd9113a23340ea84f7231200dc01a405780020c7a025c1d500ae012c6e840578852009a025c00120423b642cc81d522c23fc47358063005a227407c88cd0bce073407484f70c0e00de7fe80e7203100d615681d503d60d741f281a2806300e406991210c1a3acc725959f1ee5004e19381648023111c0d2400f82162e9404d8b64800b407c7f7800100623f3c008902d1dae003c0028dcf006a172c12f84291e9a042490393930262004a01ac33b006300146e78161001d00460028dcf001e00440b08fce802300447a6825f1dad004600780051b9e05847e786fd00023b5c00780051b9e058402a804105d60cec7dc842923d600442d1813b02ae05749e095150fe606a40258178800b0014031964c8037000400d88a91802263409984e52936) (ReplayFast.packedGroup 6 0x40d580cd0386002c0a084051142001c0174011801e002c000801104de0162008c00f03aa000c33e400f80160044000801b001e01cc00188d50616126a007c01b01be000400b801900220b4c005802b047a07ac09180cd000a009c0078e0300ae004c6df8fe51fa600ec0c2814f05863dda013c027000100ae00080110016235418684a48033000400d80110032000c0c880278016009c1868a16804f002c10540198002006c0088019022601cc10d802b004d0066000801b002207ac00494b50032534a015c00b07fd009e0058db080370044000801b0605004600f802b0022009cafe8113027a138409f402b8022009c0e990cb00560714262402b8022009c01590d72bfa432c09f8001007a01941e2809107ca032a015c011004e435c2cf82570012008c0544027802204ec00f801100e60004005914f01ed007e00580ae8023004400f80030043002c219401f8022006e00582bb02ea172c011808a80230044000801b09ee132a00dc01b00b6460200dc00b06c9004600880170b32506a008c1070017002c008801a8017002c02a801f012a05840088d2f007e0004160827b0d5603140ed401f82c2058c06f833d002200e400b801f00c6009400285c10002010c171945d111a492c005824104ee17cc0108027078a1d0c0648030804f037c0028fd31c0603b4019402180aa18a40b08163008600040f5803529f20f12005c0110072005c012833d000205840b1804305c65174446924b00c60024005800304ee00bc42b805b013e10a44b58e5c8023000410e8063286e0044136800b00aa00b40b083550c5200d49ef91ef134e00748d84011802200840174011a86e000411b801f0012009c0b08355007e14748f780790b3a269c008898e804f007c000806d00e250dc11b821d00ce018c11a916d005a1e7c18389d7029a40ac12389748043466c2149437000208dc031808f069e00b40b08026803f007c031802d00560024010803f80a6058c0b08001008650dc1aa803e8087000402980151a3a02b408782e8807f47bc4d380348057007c031802d02c210a4013c0030002009c0ea401f803e50dc021401f80da007c136825f1e960cf401f802b27be096c333950f0286127401c821d008a05a2015c06d007e052424e8039043a0ae409289ee803f0cf4214802b0046005c017833d042a01b401f801f02de06040da93c10136087c8cd854301b100a6967801701ba00ba011c0af286e006e0218028802b010c00a807f005203e200ac043002a00a41fb4015a5a6003400a8023005d0056969800d0276005c00a80d32af6155400d84ce802b4b4c01c80170162009402180150c9a155402992d300ee04ec0418001077a0d74110867c808700e41a58000807300bc0278039092a005c0904039a59e005c5cf4001a59e010c00b8051008e2e0c0538039024e013c02591ab11ce23f4000894d258e2dfa028c0170072049c027804b2356083c3e6800126362dca023c039002e049c027804700f201440738b7280a3029c023801700f200e4093804f009646ac47388fd11c2234400085f5129a033c5bf93290561011e01c8017024e013c02591ab11c623ec47088d1008e03cc09d805317161c9c02883890766473c5bd86b32b421554a5240518276029c02380f3043a00e400b8127009e012c8d588e711fa0004179894d06122dcc0598b7e8097005c025805100a6089a028c0430096005c093804f00721e642b081f7012601d402880b70375010e02380428097005c01c8079075a14a45c1801700ba003402380f30fb2012c05386170d66049c02782b70071017600b800d008e03cc3ec86170da6012c03a81c912e1011e1eb8017000200e400680f12222149402e8133008e043c39a81b280bb005c000803907ae03c488880470186089c3cc83ac808f005c027812700720f5c0789153111e23f40008891102222248c1804716e6075c05380750b0a5a045bf404f802e0092025c6cf0c2d011e32a88df04a6065a021d43701e500e600b8b84805b00a46de4001a59e005c00040299f7e00a472b8ec328a2228442180171242506c01b8ec3005200b47df80170012514445088431cae26ac7de941b046a0bec7d489470192011c1e2402d80523b0c7df801710f2395ca0d82fb28a2228442189ab112e228c214802f005a00e42e58fc11f52261c7de8f3929661a940648d4308de3f0c3a385fd00f6025a01cce57002e248401b402d9d863efc0148017085221e4036941b08e6159c01686f3044500b62f3805f017d00a60ae815700da01040dc816d033a00ac2334023802e012c012401b810e014c09d80a10036071c0d8805d18b207040ad80d50856120413d401b88ba020a00bc0430036013c0028061007e00b400b8081003e00a404280e100460be401c88d90b7e10244508823048a01f43a1808902f6032407440898dfa0b5203ec01b009e018401f802d002e020400f8029010a010c011817d10f20224046801704aa01f412f82671daa10a4482408d85720f12044c01b00c200fc016801701020a3c00fc01f01c606b2040c02d00c2058c0ad80810b72006c288803f002e067401480b5038e014c0bb827b0db6000c07581008103006c030803f005a005c0ad8163033a00a407e80b50326013c002804301c202040bd85bd08862362040c01b009e00b4030803f02b6)) (q (ReplayFast.packedGroup 3 0x244eb852d0cea013404e801a801f1acc01e4009869e2efa003c34f176d000e001800700de0052003c00325ca000401c82e3078a0042001c017000203c40068039000e000c03f82e301ee0042003c0190012003c00984310002005401c82e300220f1400b80f1001a0d74134803d000e0cbc0ca801c8027002400b80f100d60032004c017004a03c401c80b12c322234925801701e2018c00482410025007600e8028803728140144005800a0e3a00cc0051da9004e002827280230014762400f800a36ba006c0051d85002e0028ed8800f3a9c002c00501be0034972802100460392002c01f000a005c0088073001e) (q (ReplayFast.packedGroup 2 0x32003c04f00d2000c0278017000e50dc0008bb70bea003c5dc80098d720024039800a801f013c0018017286e2edc2fa800706aa2e3c0008049263a2e5c002c389001e0012004c7430d7200dc05c8018800f005c001804f043a50dc00093bd017a45b4057879f0f42018c11a813b0082003403c83c3000e) (ReplayFast.packedGroup 1 0x12cf000e005c001804f286e047c2fa800100160d5408e80090252012498e8005022d002e0018017000e50dc08f8001069e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34873 : (runProg 6 (evenMask 217) (s34873,get4 s34873 0) p34873).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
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
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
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
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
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
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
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
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  intro h20 h24 h76 h82 h86 h88 h90 h100 h102 h104 h106 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34873 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3365,(R (R (R Z7541 u24 24) u88 88) u108 108),(R u1 Z3 1)⟩,⟨(R u79 Z754 79),Z4326,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5648,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u100 Z2685 100),(R (R Z6947 u24 24) u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3594,(R Z7707 u108 108),(R u65 Z221 65)⟩,⟨Z1027,Z4524,Z1027,Z1027⟩,⟨Z2016,(R (R Z6114 u24 24) u88 88),Z2016,Z2016⟩,⟨Z2896,Z7112,Z2896,Z2896⟩⟩,⟨⟨(R u1 Z411 1),Z3810,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1299,(R Z4797 u86 86),Z1299,Z1299⟩,⟨Z2301,(R (R Z6356 u24 24) u88 88),Z2301,Z2301⟩,⟨Z3092,(R (R Z7248 u82 82) u98 98),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z646 79),Z4028,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1495,(R (R Z5334 u86 86) u90 90),Z1495,Z1495⟩,⟨(R Z2504 u104 104),Z6595,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3227,(R (R (R Z7406 u24 24) u88 88) u108 108),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3418,(R (R (R Z7560 u24 24) u88 88) u108 108),(R u65 Z29 65)⟩,⟨(R u79 Z792 79),(R Z4376 u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u100 Z1799 100),Z5833,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2743 113),(R Z6992 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3641,(R Z7742 u98 98),(R Z271 u38 38)⟩,⟨Z1084,Z4636,Z1084,Z1084⟩,⟨Z2096,Z6166,Z2096,Z2096⟩,⟨(R u113 Z2943 113),(R Z7164 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z455,Z3847,Z455,Z455⟩,⟨Z1363,Z4858,Z1363,Z1363⟩,⟨Z2345,(R (R Z6380 u24 24) u88 88),Z2345,Z2345⟩,⟨(R Z3123 u108 108),(R (R Z7278 u82 82) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z690,Z4132,Z690,Z690⟩,⟨Z1512,(R Z5370 u86 86),Z1512,Z1512⟩,⟨(R u113 Z2532 113),(R Z6684 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3250 127),Z7477,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3495,(R Z7591 u98 98),(R u65 Z63 65)⟩,⟨Z917,(R Z4420 u90 90),Z917,Z917⟩,⟨(R Z1896 u38 38),(R (R Z5974 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2787 102),(R Z7050 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3701,(R (R Z7826 u104 104) u108 108),(R u15 Z318 15)⟩,⟨Z1167,Z4698,Z1167,Z1167⟩,⟨(R u106 Z2172 106),(R Z6203 u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z2989 u42 42),(R (R (R Z7202 u24 24) u82 82) u88 88),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z512,Z3878,Z512,Z512⟩,⟨(R u20 Z1396 20),(R Z5083 u86 86),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u102 Z2382 102),Z6406,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3175,(R (R Z7312 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨Z714,Z4178,Z714,Z714⟩,⟨(R Z1550 u86 86),(R Z5429 u90 90),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2548 49),(R (R (R Z6796 u24 24) u88 88) u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3266 63),(R (R Z7503 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3553,(R Z7662 u108 108),(R u65 Z130 65)⟩,⟨(R u20 Z973 20),Z4466,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u102 Z1970 102),(R (R Z6048 u24 24) u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2846 127),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3758,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1274,(R Z4752 u86 86),Z1274,Z1274⟩,⟨Z2211,(R Z6256 u98 98),Z2211,Z2211⟩,⟨(R u127 Z3045 127),(R Z7218 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z605 76),Z3980,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1452,Z5145,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6512,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3209,Z7339,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z735 15),(R Z4290 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1631 u24 24),(R Z5563 u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2621 113),Z6895,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3298 127),(R (R Z7519 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3380,(R (R (R (R Z7547 u24 24) u88 88) u104 104) u108 108),(R u1 Z9 1)⟩,⟨(R u15 Z761 15),Z4346,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5728,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2700,(R (R (R Z6954 u24 24) u88 88) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z232 65),Z3614,(R Z7712 u104 104),(R u65 Z232 65)⟩,⟨Z1049,Z4536,Z1049,Z1049⟩,⟨(R Z2027 u104 104),Z6119,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),Z7127,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z424 1),Z3817,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1304,(R Z4818 u90 90),Z1304,Z1304⟩,⟨Z2313,(R (R (R Z6362 u24 24) u88 88) u98 98),Z2313,Z2313⟩,⟨Z3099,(R (R Z7255 u82 82) u98 98),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z657 79),Z4036,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1500,(R (R Z5338 u86 86) u90 90),Z1500,Z1500⟩,⟨(R u49 Z2514 49),Z6623,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3234 63),(R (R Z7410 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3454,(R (R Z7564 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4392 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1854 100),Z5853,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2755,(R Z7020 u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u102 Z277 102),Z3647,(R (R Z7759 u98 98) u108 108),(R u102 Z277 102)⟩,⟨Z1094,Z4644,Z1094,Z1094⟩,⟨(R Z2107 u42 42),(R Z6176 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2953 113),(R Z7175 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3858,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1370,Z4889,Z1370,Z1370⟩,⟨Z2352,(R (R Z6387 u24 24) u88 88),Z2352,Z2352⟩,⟨(R u63 Z3128 63),(R (R Z7284 u82 82) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z695,Z4140,Z695,Z695⟩,⟨Z1516,(R Z5393 u86 86),Z1516,Z1516⟩,⟨(R u113 Z2536 113),(R (R Z6717 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3254 127),(R (R Z7489 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3510,(R Z7617 u104 104),(R u1 Z91 1)⟩,⟨Z934,Z4428,Z934,Z934⟩,⟨(R u102 Z1901 102),(R Z5992 u98 98),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2796 102),(R Z7063 u108 108),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3722,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1176 u88 88),Z4708,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z6216 u82 82) u108 108),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u106 Z2994 106),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3882,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u20 Z1403 20),(R Z5087 u86 86),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u106 Z2386 106),Z6416,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3191,(R (R Z7316 u24 24) u88 88),Z3191,Z3191⟩⟩,⟨⟨Z718,Z4186,Z718,Z718⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5519 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2568 113),(R (R (R Z6801 u24 24) u88 88) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3270 63),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3564,(R Z7673 u108 108),(R u76 Z172 76)⟩,⟨(R u20 Z980 20),Z4482,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6070,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2852 127),(R (R Z7093 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z378 u24 24),Z3762,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1285 u90 90),Z4764,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2236 u108 108),(R Z6276 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3056 127),(R Z7224 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3992,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1470,Z5169,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6532,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3214,Z7350,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z742 79),(R Z4298 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1654 u88 88),(R Z5575 u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2632 113),(R Z6906 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3317,(R (R (R (R Z7526 u24 24) u88 88) u98 98) u108 108),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3397,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u65 Z21 65)⟩,⟨(R u15 Z768 15),Z4358,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1784,Z5745,Z1784,Z1784⟩,⟨(R u49 Z2717 49),(R (R Z6958 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3618,(R Z7723 u108 108),(R u65 Z239 65)⟩,⟨(R Z1070 u86 86),Z4544,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2039,(R Z6132 u98 98),Z2039,Z2039⟩,⟨(R u49 Z2914 49),(R Z7136 u98 98),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3828,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1308,(R Z4824 u90 90),Z1308,Z1308⟩,⟨Z2319,(R (R Z6368 u24 24) u88 88),Z2319,Z2319⟩,⟨Z3110,(R (R Z7260 u82 82) u108 108),Z3110,Z3110⟩⟩,⟨⟨Z669,Z4044,Z669,Z669⟩,⟨Z1504,(R Z5349 u86 86),Z1504,Z1504⟩,⟨(R u49 Z2524 49),(R Z6652 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3239 63),Z7433,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3460,Z7569,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4406 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R Z5914 u98 98),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨Z2771,(R Z7040 u82 82),Z2771,Z2771⟩⟩,⟨⟨(R u102 Z288 102),Z3668,(R Z7768 u98 98),(R u102 Z288 102)⟩,⟨(R Z1100 u24 24),Z4678,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u106 Z2113 106),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2961,(R Z7187 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3863,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1382,Z4902,Z1382,Z1382⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z6391 u24 24) u88 88),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3152 127),(R Z7291 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z705,Z4148,Z705,Z705⟩,⟨Z1520,(R Z5409 u86 86),Z1520,Z1520⟩,⟨(R u113 Z2540 113),(R Z6753 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3258 127),(R (R Z7495 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3528,Z7631,(R u65 Z115 65)⟩,⟨Z961,Z4450,Z961,Z961⟩,⟨Z1911,(R Z6012 u108 108),Z1911,Z1911⟩,⟨(R u63 Z2811 63),Z7076,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3733,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1181,Z4716,Z1181,Z1181⟩,⟨Z2189,(R Z6227 u82 82),Z2189,Z2189⟩,⟨(R u106 Z3005 106),(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z555 79),Z3895,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u20 Z1412 20),(R Z5111 u90 90),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2390,(R Z6432 u108 108),Z2390,Z2390⟩,⟨Z3197,Z7320,Z3197,Z3197⟩⟩,⟨⟨Z722,(R (R Z4260 u86 86) u90 90),Z722,Z722⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5531 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,(R (R Z6805 u24 24) u88 88),Z2594,Z2594⟩,⟨(R u63 Z3274 63),(R (R Z7511 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3575,(R Z7691 u98 98),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u20 Z990 20),Z4498,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1978,Z6086,Z1978,Z1978⟩,⟨Z2862,(R Z7097 u98 98),Z2862,Z2862⟩⟩,⟨⟨(R Z400 u88 88),Z3769,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1291,(R (R Z4785 u86 86) u90 90),Z1291,Z1291⟩,⟨Z2241,(R Z6312 u98 98),Z2241,Z2241⟩,⟨(R u127 Z3063 127),(R (R Z7233 u82 82) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z618,Z4000,Z618,Z618⟩,⟨Z1480,Z5192,Z1480,Z1480⟩,⟨Z2471,(R Z6545 u98 98),Z2471,Z2471⟩,⟨Z3219,Z7396,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z746 79),(R Z4306 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1659,(R Z5583 u90 90),Z1659,Z1659⟩,⟨(R u113 Z2636 113),Z6917,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3324,(R (R (R Z7530 u24 24) u88 88) u98 98),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3408,(R (R Z7556 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z788 79),Z4366,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1789 u36 36),Z5752,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2732 113),Z6981,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z258,Z3633,(R Z7733 u98 98),Z258⟩,⟨Z1075,Z4552,Z1075,Z1075⟩,⟨(R (R Z2052 u36 36) u38 38),Z6148,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u49 Z2930 49),(R Z7147 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3832,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,Z4851,Z1341,Z1341⟩,⟨Z2339,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2339,Z2339⟩,⟨Z3119,(R (R Z7267 u82 82) u108 108),Z3119,Z3119⟩⟩,⟨⟨Z680,(R Z4126 u86 86),Z680,Z680⟩,⟨Z1508,(R Z5360 u86 86),Z1508,Z1508⟩,⟨(R u113 Z2528 113),Z6669,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3244 63),(R Z7447 u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3467,(R Z7583 u108 108),(R u1 Z43 1)⟩,⟨(R u20 Z876 20),(R Z4413 u90 90),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1886,(R Z5962 u82 82),Z1886,Z1886⟩,⟨(R Z2778 u38 38),(R Z7044 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u15 Z308 15),Z3688,Z7807,(R u15 Z308 15)⟩,⟨Z1142,Z4688,Z1142,Z1142⟩,⟨Z2122,(R Z6192 u82 82),Z2122,Z2122⟩,⟨Z2978,(R Z7194 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z496 76),Z3873,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1392,(R Z5076 u86 86),Z1392,Z1392⟩,⟨Z2377,(R (R Z6396 u24 24) u88 88),Z2377,Z2377⟩,⟨(R u127 Z3163 127),(R (R Z7308 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z709,Z4170,Z709,Z709⟩,⟨Z1542,(R Z5414 u86 86),Z1542,Z1542⟩,⟨(R u49 Z2544 49),(R (R Z6779 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3262 127),(R (R Z7499 u24 24) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3539,(R (R Z7647 u98 98) u108 108),(R u65 Z126 65)⟩,⟨(R Z966 u84 84),Z4458,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1923,(R Z6035 u82 82),Z1923,Z1923⟩,⟨(R u127 Z2834 127),(R (R Z7084 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z353,Z3742,Z353,Z353⟩,⟨Z1257,Z4724,Z1257,Z1257⟩,⟨Z2197,(R (R Z6240 u24 24) u88 88),Z2197,Z2197⟩,⟨(R u63 Z3024 63),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z594 76),Z3927,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1430 76),Z5127,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u102 Z2394 102),(R Z6456 u98 98),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3201,Z7332,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z730 15),(R Z4270 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1627 u24 24),(R Z5540 u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2608 49),Z6882,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3294 127),(R (R (R Z7515 u24 24) u88 88) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3587,Z7701,(R u1 Z201 1)⟩,⟨(R (R u20 Z996 20) u24 24),Z4508,(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1990,(R Z6104 u82 82),Z1990,Z1990⟩,⟨(R Z2883 u24 24),(R Z7102 u108 108),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3787,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1295,(R Z4791 u86 86),Z1295,Z1295⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),Z6343,(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨Z3085,(R (R Z7243 u82 82) u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z630 15),Z4008,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1490,(R (R Z5327 u86 86) u90 90),Z1490,Z1490⟩,⟨Z2479,(R Z6564 u98 98),Z2479,Z2479⟩,⟨Z3223,(R (R (R Z7401 u24 24) u88 88) u98 98),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z750 79),(R Z4314 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5604,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2678,Z6937,Z2678,Z2678⟩,⟨Z3328,(R (R Z7536 u24 24) u88 88),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3372,(R (R Z7543 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z755 79),Z4328,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5660,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u100 Z2687 100),(R (R Z6948 u24 24) u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u65 Z225 65),Z3595,Z7708,(R u65 Z225 65)⟩,⟨Z1045,Z4530,Z1045,Z1045⟩,⟨Z2022,(R (R Z6115 u24 24) u88 88),Z2022,Z2022⟩,⟨(R Z2906 u104 104),(R Z7113 u108 108),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u1 Z414 1),Z3813,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1301,(R Z4798 u86 86),Z1301,Z1301⟩,⟨Z2303,(R (R Z6358 u24 24) u88 88),Z2303,Z2303⟩,⟨Z3093,(R (R Z7251 u82 82) u98 98),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z647 79),Z4030,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1496,(R (R Z5335 u86 86) u90 90),Z1496,Z1496⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6604 u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3228,(R (R Z7407 u24 24) u88 88),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3420,(R (R Z7561 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u79 Z793 79),(R Z4378 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u100 Z1800 100),Z5834,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2744 113),(R Z6995 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3642,(R (R Z7743 u98 98) u108 108),(R Z272 u38 38)⟩,⟨Z1085,Z4638,Z1085,Z1085⟩,⟨Z2099,Z6168,Z2099,Z2099⟩,⟨(R u113 Z2946 113),Z7171,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z459,Z3848,Z459,Z459⟩,⟨Z1364,Z4879,Z1364,Z1364⟩,⟨Z2347,(R (R (R Z6382 u24 24) u88 88) u108 108),Z2347,Z2347⟩,⟨Z3124,(R Z7281 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z691,(R Z4134 u90 90),Z691,Z691⟩,⟨Z1513,(R Z5371 u86 86),Z1513,Z1513⟩,⟨(R u113 Z2533 113),(R Z6688 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3251 127),Z7478,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3496,(R (R Z7592 u98 98) u108 108),(R u65 Z66 65)⟩,⟨(R u20 Z922 20),Z4422,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1897,(R (R Z5976 u24 24) u88 88),Z1897,Z1897⟩,⟨Z2790,(R Z7052 u82 82),Z2790,Z2790⟩⟩,⟨⟨(R u15 Z320 15),Z3703,(R Z7831 u104 104),(R u15 Z320 15)⟩,⟨Z1168,Z4700,Z1168,Z1168⟩,⟨(R u106 Z2181 106),(R Z6204 u82 82),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z2990 u42 42),(R (R (R Z7203 u24 24) u82 82) u88 88),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z531 15),Z3879,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1398,(R Z5084 u86 86),Z1398,Z1398⟩,⟨(R u102 Z2383 102),Z6408,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3177,(R (R (R Z7313 u24 24) u88 88) u104 104),Z3177,Z3177⟩⟩,⟨⟨Z715,Z4180,Z715,Z715⟩,⟨(R (R Z1551 u86 86) u90 90),Z5463,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2549 49),(R (R Z6797 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3267 63),(R (R Z7504 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z141,Z3560,(R (R Z7668 u104 104) u108 108),Z141⟩,⟨(R u20 Z974 20),Z4468,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),Z6050,(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R u127 Z2847 127),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z375,Z3759,Z375,Z375⟩,⟨Z1280,(R Z4754 u90 90),Z1280,Z1280⟩,⟨Z2212,Z6264,Z2212,Z2212⟩,⟨(R u127 Z3049 127),(R (R Z7220 u82 82) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z608 76),(R Z3986 u86 86),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1464,Z5146,Z1464,Z1464⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6516 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3210,(R Z7343 u98 98),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z737 15),(R Z4292 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1644,(R Z5564 u90 90),Z1644,Z1644⟩,⟨(R u113 Z2622 113),(R Z6901 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3299 127),(R (R Z7520 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3392,(R (R (R Z7548 u24 24) u88 88) u104 104),(R u1 Z12 1)⟩,⟨(R u15 Z762 15),Z4350,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1765,Z5729,Z1765,Z1765⟩,⟨(R u49 Z2706 49),(R (R Z6955 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3615,(R Z7716 u104 104),(R u65 Z233 65)⟩,⟨Z1063,Z4538,Z1063,Z1063⟩,⟨(R Z2028 u104 104),Z6120,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7128 u98 98),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z426 1),Z3823,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1305,(R Z4820 u90 90),Z1305,Z1305⟩,⟨Z2316,(R (R (R Z6363 u24 24) u88 88) u98 98),Z2316,Z2316⟩,⟨Z3101,(R (R Z7256 u82 82) u98 98),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z658 79),Z4038,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1501,(R (R Z5339 u86 86) u90 90),Z1501,Z1501⟩,⟨(R u49 Z2515 49),(R Z6632 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3235 63),Z7425,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3455,(R (R Z7565 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4400 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108),Z5869,(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108)⟩,⟨Z2757,Z7025,Z2757,Z2757⟩⟩,⟨⟨(R u102 Z282 102),Z3661,(R (R Z7762 u98 98) u108 108),(R u102 Z282 102)⟩,⟨Z1095,Z4646,Z1095,Z1095⟩,⟨(R Z2108 u42 42),(R (R (R Z6177 u24 24) u82 82) u88 88),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2955 113),(R Z7176 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3859,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1371,Z4899,Z1371,Z1371⟩,⟨Z2358,(R (R Z6388 u24 24) u88 88),Z2358,Z2358⟩,⟨(R u63 Z3136 63),(R (R Z7285 u82 82) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z697,Z4142,Z697,Z697⟩,⟨Z1517,(R Z5394 u86 86),Z1517,Z1517⟩,⟨(R u113 Z2537 113),(R Z6731 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3255 127),(R (R Z7490 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3512,Z7622,(R u1 Z92 1)⟩,⟨Z935,Z4438,Z935,Z935⟩,⟨(R u102 Z1905 102),Z5999,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2801 u86 86),(R (R Z7068 u24 24) u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z335 79),Z3726,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1177 u88 88),Z4710,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z6219 u82 82),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u106 Z2997 106),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3884,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u20 Z1405 20),(R Z5103 u90 90),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u106 Z2387 106),Z6420,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3194,(R (R Z7317 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨Z719,Z4188,Z719,Z719⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5521 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2569 113),(R (R Z6802 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3271 63),(R (R Z7508 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3566,(R Z7678 u108 108),(R u100 Z174 100)⟩,⟨(R u20 Z984 20),Z4490,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z6076 u104 104),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨Z2855,(R (R Z7094 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R Z379 u24 24),Z3763,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1286 u90 90),Z4765,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2237 u108 108),(R (R Z6294 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3057 127),(R Z7226 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z3994 u90 90),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1471,Z5187,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6536 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3215,Z7352,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z743 79),(R Z4300 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1655,(R Z5579 u90 90),Z1655,Z1655⟩,⟨(R u113 Z2633 113),(R Z6908 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3318,(R (R (R Z7527 u24 24) u88 88) u98 98),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3399,(R (R (R Z7552 u24 24) u88 88) u108 108),(R u65 Z22 65)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4360,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1786 u36 36),Z5747,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2719 49),Z6959,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z247,Z3619,(R Z7724 u108 108),Z247⟩,⟨(R Z1071 u86 86),Z4546,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2040,Z6135,Z2040,Z2040⟩,⟨(R u49 Z2917 49),Z7137,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3829,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1310,(R Z4825 u90 90),Z1310,Z1310⟩,⟨Z2326,(R (R Z6370 u24 24) u88 88),Z2326,Z2326⟩,⟨Z3112,(R Z7263 u82 82),Z3112,Z3112⟩⟩,⟨⟨Z671,Z4046,Z671,Z671⟩,⟨Z1505,(R Z5350 u86 86),Z1505,Z1505⟩,⟨(R u113 Z2525 113),(R Z6655 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3240 63),Z7440,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3462,Z7572,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4408 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108),Z5947,(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108)⟩,⟨(R Z2774 u38 38),(R Z7041 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 Z291 102),Z3680,Z7775,(R u102 Z291 102)⟩,⟨(R Z1102 u24 24),Z4680,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u106 Z2115 106),(R Z6184 u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2965,(R (R (R Z7188 u24 24) u82 82) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z486 76),Z3864,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1388,(R Z5073 u86 86),Z1388,Z1388⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z6392 u24 24) u88 88),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3153 127),(R Z7292 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z706,Z4158,Z706,Z706⟩,⟨Z1529,(R Z5411 u86 86),Z1529,Z1529⟩,⟨Z2541,(R (R Z6765 u24 24) u88 88),Z2541,Z2541⟩,⟨(R u127 Z3259 127),(R (R (R Z7496 u24 24) u88 88) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3533,(R Z7638 u108 108),(R u65 Z116 65)⟩,⟨Z962,Z4452,Z962,Z962⟩,⟨Z1912,Z6023,Z1912,Z1912⟩,⟨(R u63 Z2814 63),(R Z7077 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3735,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1235,Z4718,Z1235,Z1235⟩,⟨Z2191,(R Z6228 u82 82),Z2191,Z2191⟩,⟨(R u106 Z3008 106),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z556 79),(R Z3911 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1417 u12 12),(R Z5112 u90 90),(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6443,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3198,Z7321,Z3198,Z3198⟩⟩,⟨⟨Z723,(R Z4262 u86 86),Z723,Z723⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5534 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),Z6835,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3291 127),(R (R (R Z7512 u24 24) u88 88) u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3577,(R (R Z7692 u98 98) u108 108),(R u100 (R u76 Z185 76) 100)⟩,⟨(R (R u20 Z991 20) u24 24),Z4500,(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z1980,Z6094,Z1980,Z1980⟩,⟨Z2871,Z7098,Z2871,Z2871⟩⟩,⟨⟨(R Z401 u104 104),Z3771,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1292,(R Z4786 u86 86),Z1292,Z1292⟩,⟨Z2248,Z6319,Z2248,Z2248⟩,⟨Z3068,(R Z7234 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z619 15),Z4002,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1481,(R (R Z5313 u86 86) u90 90),Z1481,Z1481⟩,⟨Z2475,(R Z6548 u98 98),Z2475,Z2475⟩,⟨Z3220,(R (R Z7398 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z747 79),(R Z4308 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5584 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2647,(R (R Z6918 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3325,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3412,(R (R (R Z7557 u24 24) u88 88) u108 108),(R u65 Z26 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z4370 u90 90),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u100 Z1796 100),Z5824,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2733 113),Z6983,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z261,Z3635,(R Z7735 u98 98),Z261⟩,⟨Z1081,Z4628,Z1081,Z1081⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6152 u108 108),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u49 Z2932 49),(R Z7157 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3835,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1355,Z4855,Z1355,Z1355⟩,⟨Z2342,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2342,Z2342⟩,⟨(R Z3120 u108 108),(R (R Z7272 u82 82) u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z683,(R Z4127 u86 86),Z683,Z683⟩,⟨Z1509,(R Z5362 u86 86),Z1509,Z1509⟩,⟨(R u113 Z2529 113),Z6672,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3247 63),(R (R Z7448 u98 98) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3488,Z7584,(R u1 Z44 1)⟩,⟨(R u20 Z877 20),(R Z4414 u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1892 u38 38),(R Z5963 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2779 u38 38),(R (R Z7046 u82 82) u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3690,(R Z7808 u108 108),(R u15 Z309 15)⟩,⟨(R Z1151 u24 24),Z4692,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2135,(R (R Z6195 u82 82) u98 98),Z2135,Z2135⟩,⟨Z2983,(R (R Z7195 u82 82) u104 104),Z2983,Z2983⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3874,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1393,(R Z5077 u86 86),Z1393,Z1393⟩,⟨(R u106 (R u102 Z2379 102) 106),(R (R Z6398 u24 24) u88 88),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3164 127),(R (R Z7309 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z711,Z4172,Z711,Z711⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5415 u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2545 49),(R (R Z6793 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3263 127),(R (R Z7500 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3540,Z7652,(R u65 Z127 65)⟩,⟨(R Z967 u84 84),Z4460,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1958 102),(R Z6036 u82 82),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2837 127),(R (R (R Z7085 u24 24) u88 88) u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z360,Z3745,Z360,Z360⟩,⟨Z1259,Z4726,Z1259,Z1259⟩,⟨Z2198,Z6244,Z2198,Z2198⟩,⟨(R u63 Z3025 63),(R Z7215 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z599 76),Z3958,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u76 Z1439 76),Z5135,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2401,(R Z6496 u98 98),Z2401,Z2401⟩,⟨Z3202,(R Z7333 u98 98),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z731 15),(R Z4272 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1628 u24 24),(R Z5541 u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2609 49),(R Z6884 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3295 127),(R (R Z7516 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3589,Z7703,(R u1 Z211 1)⟩,⟨Z1023,Z4510,Z1023,Z1023⟩,⟨Z2001,Z6107,Z2001,Z2001⟩,⟨(R Z2884 u24 24),Z7104,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3791,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1296,(R Z4793 u86 86),Z1296,Z1296⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R Z6350 u24 24) u88 88),(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨Z3086,(R Z7244 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z631 15),Z4018,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1491,(R (R Z5328 u86 86) u90 90),Z1491,Z1491⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6566 u98 98),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3224,(R (R Z7402 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z751 79),(R Z4316 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5606,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2679 100),(R Z6939 u104 104),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3347,(R (R Z7537 u24 24) u88 88),Z3347,Z3347⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,(R (R Z7544 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z757 79),Z4338,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5662,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u100 Z2690 100),(R (R (R Z6949 u24 24) u88 88) u98 98),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u65 Z226 65),Z3596,Z7710,(R u65 Z226 65)⟩,⟨Z1046,Z4532,Z1046,Z1046⟩,⟨(R Z2024 u104 104),(R (R Z6116 u24 24) u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2907 u88 88),Z7119,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u1 Z415 1),Z3814,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1302,(R Z4813 u90 90),Z1302,Z1302⟩,⟨Z2304,(R (R Z6359 u24 24) u88 88),Z2304,Z2304⟩,⟨Z3094,(R (R (R Z7252 u82 82) u98 98) u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z648 79),Z4032,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1497,(R (R Z5336 u86 86) u90 90),Z1497,Z1497⟩,⟨(R u49 Z2510 49),Z6608,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3229,(R (R Z7408 u24 24) u88 88),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3451,(R (R Z7562 u24 24) u88 88),(R u65 Z31 65)⟩,⟨(R u79 Z794 79),(R Z4380 u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u100 Z1801 100),Z5835,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2745 113),Z7003,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3644,(R (R Z7754 u98 98) u108 108),(R Z273 u38 38)⟩,⟨Z1086,Z4640,Z1086,Z1086⟩,⟨(R Z2104 u42 42),(R Z6172 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2947 113),(R Z7173 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z465,Z3849,Z465,Z465⟩,⟨Z1366,Z4881,Z1366,Z1366⟩,⟨Z2348,(R (R (R Z6383 u24 24) u88 88) u108 108),Z2348,Z2348⟩,⟨(R u63 Z3125 63),(R Z7282 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z692,(R Z4136 u90 90),Z692,Z692⟩,⟨Z1514,(R Z5372 u86 86),Z1514,Z1514⟩,⟨(R u113 Z2534 113),Z6713,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3252 127),(R Z7479 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3498,(R Z7596 u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R u20 Z923 20),Z4424,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R u102 Z1899 102),Z5980,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2791 102),(R (R Z7054 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3716,(R Z7836 u108 108),(R u79 Z328 79)⟩,⟨Z1171,Z4704,Z1171,Z1171⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R Z6208 u82 82) u104 104),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R Z2991 u42 42),(R (R (R Z7204 u24 24) u82 82) u88 88),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3880,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u20 Z1399 20),(R Z5085 u86 86),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2384,(R Z6410 u98 98),Z2384,Z2384⟩,⟨Z3184,(R (R Z7314 u24 24) u88 88),Z3184,Z3184⟩⟩,⟨⟨Z716,Z4182,Z716,Z716⟩,⟨(R (R Z1552 u86 86) u90 90),Z5484,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2550 49),(R (R Z6798 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3268 63),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3561,(R Z7670 u104 104),(R u20 Z147 20)⟩,⟨(R u20 Z978 20),Z4470,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),Z6058,(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨(R u127 Z2849 127),(R (R Z7091 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z376 u24 24),Z3760,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1282 u90 90),Z4757,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2214,(R Z6268 u104 104),Z2214,Z2214⟩,⟨(R u127 Z3050 127),(R Z7221 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z612 76),(R Z3988 u86 86),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1465,Z5147,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6527,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3212,(R Z7348 u108 108),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z739 15),(R Z4294 u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1645,(R Z5573 u90 90),Z1645,Z1645⟩,⟨(R u113 Z2623 113),(R Z6902 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3300 127),(R (R Z7521 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3393,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u1 Z18 1)⟩,⟨(R u15 Z766 15),Z4354,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1782,Z5730,Z1782,Z1782⟩,⟨(R u49 Z2707 49),(R (R Z6956 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3616,(R Z7718 u108 108),(R u65 Z237 65)⟩,⟨Z1064,Z4540,Z1064,Z1064⟩,⟨Z2029,Z6123,Z2029,Z2029⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7131 u98 98),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z429,Z3826,Z429,Z429⟩,⟨Z1306,(R Z4822 u90 90),Z1306,Z1306⟩,⟨Z2317,(R (R (R Z6364 u24 24) u88 88) u98 98),Z2317,Z2317⟩,⟨Z3106,(R Z7257 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z659 79),Z4040,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1502,(R Z5341 u86 86),Z1502,Z1502⟩,⟨(R u49 Z2518 49),(R (R Z6636 u104 104) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3237 63),Z7428,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,(R (R Z7566 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4402 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108),Z5870,(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108)⟩,⟨Z2762,Z7026,Z2762,Z2762⟩⟩,⟨⟨Z284,Z3663,(R Z7766 u98 98),Z284⟩,⟨Z1096,Z4648,Z1096,Z1096⟩,⟨(R u106 Z2110 106),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2956 113),(R Z7177 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3860,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1375,Z4900,Z1375,Z1375⟩,⟨Z2364,(R (R Z6389 u24 24) u88 88),Z2364,Z2364⟩,⟨(R u63 Z3140 63),(R (R Z7286 u82 82) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z702,Z4144,Z702,Z702⟩,⟨Z1518,(R Z5395 u86 86),Z1518,Z1518⟩,⟨(R u113 Z2538 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3256 127),(R (R (R Z7491 u24 24) u88 88) u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3517,(R Z7624 u108 108),(R u1 Z104 1)⟩,⟨Z943,Z4446,Z943,Z943⟩,⟨(R u102 Z1906 102),Z6007,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2806,(R Z7072 u98 98),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z340 79),Z3729,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1179 u88 88),Z4712,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z6220 u82 82),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3002,(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z550 79),Z3885,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1407,(R Z5104 u90 90),Z1407,Z1407⟩,⟨(R u102 Z2388 102),(R Z6424 u104 104),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3195,(R (R Z7318 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z720,(R Z4254 u86 86),Z720,Z720⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5529 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2572 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3272 63),(R (R Z7509 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3572,(R Z7681 u108 108),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u20 Z985 20),Z4492,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),Z6078,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨Z2859,Z7095,Z2859,Z2859⟩⟩,⟨⟨Z380,Z3764,Z380,Z380⟩,⟨Z1287,Z4767,Z1287,Z1287⟩,⟨(R Z2238 u108 108),(R (R Z6296 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3061 127),(R Z7227 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z3996 u90 90),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1478,Z5189,Z1478,Z1478⟩,⟨Z2454,(R Z6540 u98 98),Z2454,Z2454⟩,⟨Z3216,(R (R Z7357 u98 98) u108 108),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z744 79),(R Z4302 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1656 u88 88),(R Z5581 u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2634 113),(R (R Z6910 u82 82) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3320,(R (R (R Z7528 u24 24) u88 88) u98 98),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3403,(R (R Z7554 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z786 79),Z4362,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1787 u36 36),Z5748,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2727 113),Z6973,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z249,Z3620,(R Z7726 u108 108),Z249⟩,⟨(R Z1072 u86 86),Z4548,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2050,Z6136,Z2050,Z2050⟩,⟨(R u49 Z2920 49),Z7144,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3830,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1311,Z4827,Z1311,Z1311⟩,⟨Z2327,(R (R Z6372 u24 24) u88 88),Z2327,Z2327⟩,⟨Z3115,(R Z7264 u82 82),Z3115,Z3115⟩⟩,⟨⟨Z677,Z4048,Z677,Z677⟩,⟨Z1506,(R Z5352 u86 86),Z1506,Z1506⟩,⟨(R u113 Z2526 113),(R Z6656 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3241 63),Z7442,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3464,(R Z7573 u108 108),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4410 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,Z5955,Z1871,Z1871⟩,⟨(R Z2776 u38 38),(R Z7042 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z294 u86 86),Z3684,Z7786,(R Z294 u86 86)⟩,⟨Z1129,Z4682,Z1129,Z1129⟩,⟨(R u106 Z2116 106),(R Z6186 u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2969,(R Z7191 u82 82),Z2969,Z2969⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3866,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1389,(R (R Z5074 u86 86) u90 90),Z1389,Z1389⟩,⟨(R u106 Z2375 106),(R (R Z6394 u24 24) u88 88),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3154 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z707,Z4160,Z707,Z707⟩,⟨Z1530,(R Z5412 u86 86),Z1530,Z1530⟩,⟨(R u49 Z2542 49),Z6768,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3260 127),(R (R Z7497 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3536,(R Z7643 u98 98),(R u65 Z117 65)⟩,⟨(R Z964 u84 84),Z4454,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1913,Z6028,Z1913,Z1913⟩,⟨(R u63 Z2815 63),(R (R Z7082 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3739,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1236,Z4720,Z1236,Z1236⟩,⟨Z2192,(R Z6232 u82 82),Z2192,Z2192⟩,⟨(R Z3013 u90 90),(R (R (R Z7212 u24 24) u82 82) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z557 79),(R Z3918 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u76 Z1426 76),(R Z5113 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6446,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3199,(R Z7327 u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z726 15),(R Z4264 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5538 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),Z6836,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3292 127),(R (R Z7513 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z194,Z3578,Z7697,Z194⟩,⟨(R (R u20 Z992 20) u24 24),Z4502,(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z1981,Z6098,Z1981,Z1981⟩,⟨(R Z2881 u24 24),(R Z7100 u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3773,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1293,(R Z4787 u86 86),Z1293,Z1293⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6332 u108 108),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3071,(R Z7237 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z621 15),Z4004,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1482,(R Z5323 u86 86),Z1482,Z1482⟩,⟨Z2477,(R (R Z6552 u98 98) u108 108),Z2477,Z2477⟩,⟨Z3221,(R (R Z7399 u24 24) u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z748 79),(R Z4310 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5586 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u20 Z2665 20),(R (R Z6932 u24 24) u88 88),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3326,(R (R (R Z7534 u24 24) u88 88) u108 108),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3415,(R (R (R Z7558 u24 24) u88 88) u108 108),(R u65 Z27 65)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z4372 u90 90),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u100 Z1797 100),Z5828,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2738 113),Z6986,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3637,(R (R Z7736 u98 98) u108 108),(R Z269 u38 38)⟩,⟨Z1082,Z4630,Z1082,Z1082⟩,⟨(R (R Z2056 u36 36) u38 38),Z6163,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2935,(R Z7158 u108 108),Z2935,Z2935⟩⟩,⟨⟨(R u65 Z450 65),Z3842,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1356,Z4856,Z1356,Z1356⟩,⟨Z2343,(R (R (R Z6376 u24 24) u88 88) u104 104),Z2343,Z2343⟩,⟨(R Z3121 u108 108),(R (R Z7276 u82 82) u104 104),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z688,(R Z4128 u86 86),Z688,Z688⟩,⟨Z1510,(R Z5365 u86 86),Z1510,Z1510⟩,⟨(R u113 Z2530 113),(R Z6675 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3248 127),Z7460,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,Z7587,(R u1 Z45 1)⟩,⟨(R u20 Z878 20),(R Z4416 u90 90),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R Z1893 u38 38),(R Z5964 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2781,(R Z7047 u82 82),Z2781,Z2781⟩⟩,⟨⟨(R u15 Z315 15),Z3691,(R Z7811 u108 108),(R u15 Z315 15)⟩,⟨(R Z1153 u24 24),Z4694,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2168 106),(R (R Z6196 u82 82) u98 98),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z2986 u42 42),(R Z7196 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z3875,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1394,(R Z5080 u86 86),Z1394,Z1394⟩,⟨(R u106 Z2380 106),(R (R Z6399 u24 24) u88 88),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3165 127),(R (R (R Z7310 u24 24) u88 88) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z712,Z4174,Z712,Z712⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5416 u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2546 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3264,(R (R Z7501 u24 24) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3542,Z7659,(R u65 Z128 65)⟩,⟨Z969,Z4462,Z969,Z969⟩,⟨(R u102 Z1959 102),Z6042,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2840 127),(R (R Z7086 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z364,Z3746,Z364,Z364⟩,⟨Z1260,Z4728,Z1260,Z1260⟩,⟨Z2199,Z6248,Z2199,Z2199⟩,⟨(R u63 Z3031 63),(R Z7216 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u76 Z602 76),Z3963,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5137,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6497,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3203,Z7335,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z732 15),(R Z4282 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1629,(R Z5560 u90 90),Z1629,Z1629⟩,⟨(R u49 Z2610 49),(R (R Z6887 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3296 127),(R (R (R Z7517 u24 24) u88 88) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3591,Z7704,(R u1 Z213 1)⟩,⟨Z1025,Z4512,Z1025,Z1025⟩,⟨Z2002,Z6108,Z2002,Z2002⟩,⟨(R Z2885 u24 24),Z7106,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z406,Z3792,Z406,Z406⟩,⟨Z1297,(R Z4795 u86 86),Z1297,Z1297⟩,⟨Z2295,(R (R Z6352 u24 24) u88 88),Z2295,Z2295⟩,⟨Z3087,(R Z7245 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z634 15),Z4020,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1493,(R (R Z5329 u86 86) u90 90),Z1493,Z1493⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6568 u98 98),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3225,(R (R Z7403 u24 24) u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z752 79),Z4318,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5607,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2681 100),Z6940,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3352,(R (R Z7538 u24 24) u88 88),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3378,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u1 Z8 1)⟩,⟨(R u15 Z760 15),Z4340,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5683,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2695 u84 84),(R (R (R Z6952 u24 24) u88 88) u104 104),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u65 Z227 65),Z3613,Z7711,(R u65 Z227 65)⟩,⟨Z1048,Z4534,Z1048,Z1048⟩,⟨(R Z2025 u104 104),Z6118,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7123 u108 108),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z421 1),Z3816,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1303,(R Z4815 u90 90),Z1303,Z1303⟩,⟨Z2312,(R (R Z6360 u24 24) u88 88),Z2312,Z2312⟩,⟨Z3096,(R (R Z7254 u82 82) u98 98),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z656 79),Z4034,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1499,(R (R Z5337 u86 86) u90 90),Z1499,Z1499⟩,⟨(R u49 Z2511 49),(R Z6612 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3232 63),(R (R Z7409 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3452,(R (R Z7563 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z811,(R Z4390 u90 90),Z811,Z811⟩,⟨Z1817,Z5836,Z1817,Z1817⟩,⟨Z2753,Z7008,Z2753,Z2753⟩⟩,⟨⟨Z275,Z3645,(R Z7758 u98 98),Z275⟩,⟨Z1093,Z4642,Z1093,Z1093⟩,⟨(R Z2105 u42 42),(R Z6175 u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2952 113),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z476,Z3854,Z476,Z476⟩,⟨Z1369,Z4882,Z1369,Z1369⟩,⟨Z2351,(R (R (R Z6384 u24 24) u88 88) u108 108),Z2351,Z2351⟩,⟨(R u63 Z3127 63),(R (R Z7283 u82 82) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z694,Z4138,Z694,Z694⟩,⟨Z1515,(R Z5391 u86 86),Z1515,Z1515⟩,⟨(R u113 Z2535 113),(R Z6714 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3253 127),(R Z7482 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z88,Z3508,Z7604,Z88⟩,⟨(R u20 Z924 20),Z4426,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u102 Z1900 102),Z5982,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2793 102),Z7057,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3719,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1174,Z4706,Z1174,Z1174⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z6212 u82 82),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨Z2992,(R (R (R (R Z7205 u24 24) u82 82) u88 88) u98 98),Z2992,Z2992⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3881,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1401,(R Z5086 u86 86),Z1401,Z1401⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z6412 u98 98),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3185,(R (R (R Z7315 u24 24) u88 88) u108 108),Z3185,Z3185⟩⟩,⟨⟨Z717,Z4184,Z717,Z717⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5510 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2551 49),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3269 63),(R (R Z7506 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3563,(R Z7672 u104 104),(R (R Z163 u12 12) u36 36)⟩,⟨(R u20 Z979 20),Z4472,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),(R Z6064 u98 98),(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u127 Z2850 127),(R (R Z7092 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z377 u24 24),Z3761,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1283 u90 90),Z4760,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2229,Z6272,Z2229,Z2229⟩,⟨(R u127 Z3051 127),(R (R Z7222 u82 82) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z3990,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1469,Z5168,Z1469,Z1469⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6530,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3213,Z7349,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z741 15),(R Z4296 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1653 u88 88),(R Z5574 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2624 113),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3316,(R (R (R (R Z7524 u24 24) u88 88) u98 98) u104 104),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3395,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u65 Z19 65)⟩,⟨(R u15 Z767 15),Z4356,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1783,Z5741,Z1783,Z1783⟩,⟨(R u49 Z2712 49),(R (R Z6957 u24 24) u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3617,Z7722,(R u65 Z238 65)⟩,⟨Z1069,Z4542,Z1069,Z1069⟩,⟨Z2038,Z6126,Z2038,Z2038⟩,⟨Z2912,(R (R Z7132 u98 98) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z434 65),Z3827,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,(R Z4823 u90 90),Z1307,Z1307⟩,⟨Z2318,(R (R Z6366 u24 24) u88 88),Z2318,Z2318⟩,⟨Z3108,(R Z7259 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z660 79),Z4042,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1503,(R Z5348 u86 86),Z1503,Z1503⟩,⟨(R u49 Z2520 49),(R Z6648 u104 104),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3238 63),(R Z7429 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3458,(R Z7568 u98 98),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4404 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u104 104),(R Z5886 u82 82),(R (R u100 (R Z1867 u98 98) 100) u104 104),(R (R u100 (R Z1867 u98 98) 100) u104 104)⟩,⟨Z2768,(R (R (R Z7039 u24 24) u82 82) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u102 Z286 102),Z3665,(R Z7767 u98 98),(R u102 Z286 102)⟩,⟨(R Z1098 u24 24),Z4676,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u106 Z2112 106),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2958 113),(R (R Z7183 u82 82) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z484 u42 42),Z3861,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1376,Z4901,Z1376,Z1376⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6390 u24 24) u88 88),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3151 127),(R Z7290 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z703,Z4146,Z703,Z703⟩,⟨Z1519,(R Z5405 u86 86),Z1519,Z1519⟩,⟨(R u113 Z2539 113),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3257 127),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z113,Z3524,(R Z7626 u108 108),Z113⟩,⟨Z960,Z4448,Z960,Z960⟩,⟨(R u102 Z1907 102),Z6008,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u63 Z2808 63),Z7073,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3732,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1180 u88 88),Z4714,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z6223 u82 82),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R u106 Z3003 106),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z551 79),Z3886,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u20 Z1409 20),(R Z5109 u90 90),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u102 Z2389 102),Z6428,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3196,(R (R Z7319 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨Z721,(R (R Z4258 u86 86) u90 90),Z721,Z721⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5530 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2593 u82 82) u98 98),(R (R Z6804 u24 24) u88 88),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨(R u63 Z3273 63),(R (R Z7510 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3574,(R Z7688 u98 98),(R u76 Z178 76)⟩,⟨(R u20 Z986 20),Z4494,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1977,Z6079,Z1977,Z1977⟩,⟨Z2860,Z7096,Z2860,Z2860⟩⟩,⟨⟨Z390,Z3765,Z390,Z390⟩,⟨Z1290,(R Z4784 u86 86),Z1290,Z1290⟩,⟨(R Z2240 u108 108),(R Z6311 u98 98),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3062 127),(R Z7232 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z3998,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1479,Z5191,Z1479,Z1479⟩,⟨Z2465,(R (R Z6544 u98 98) u104 104),Z2465,Z2465⟩,⟨Z3218,(R Z7391 u108 108),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z745 79),(R Z4304 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1657 u88 88),(R Z5582 u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2635 113),(R Z6911 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3322,(R (R (R Z7529 u24 24) u88 88) u98 98),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3405,(R (R Z7555 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z787 79),Z4364,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1788 u36 36),Z5749,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2731 113),Z6976,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z250,Z3632,Z7729,Z250⟩,⟨(R Z1074 u86 86),Z4550,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6144 u104 104),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u49 Z2921 49),Z7146,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3831,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1314,Z4836,Z1314,Z1314⟩,⟨Z2330,(R (R (R Z6373 u24 24) u88 88) u104 104),Z2330,Z2330⟩,⟨(R Z3118 u108 108),(R Z7266 u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z679,(R Z4125 u86 86),Z679,Z679⟩,⟨Z1507,(R Z5359 u86 86),Z1507,Z1507⟩,⟨(R u113 Z2527 113),Z6667,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3242 63),(R Z7444 u98 98),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,Z7577,(R u1 Z42 1)⟩,⟨(R u20 Z875 20),(R Z4412 u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1885,Z5959,Z1885,Z1885⟩,⟨(R Z2777 u38 38),(R (R Z7043 u82 82) u98 98),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z300,Z3686,(R Z7790 u108 108),Z300⟩,⟨Z1141,Z4684,Z1141,Z1141⟩,⟨(R u106 Z2119 106),(R Z6191 u82 82),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z2972,(R Z7193 u82 82),Z2972,Z2972⟩⟩,⟨⟨(R u106 Z492 106),Z3868,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1390,(R Z5075 u86 86),Z1390,Z1390⟩,⟨(R u102 Z2376 102),(R (R Z6395 u24 24) u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3162 127),(R (R Z7307 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z708,Z4168,Z708,Z708⟩,⟨Z1536,(R Z5413 u86 86),Z1536,Z1536⟩,⟨(R u49 Z2543 49),Z6778,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3261 127),(R (R Z7498 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3538,(R Z7646 u98 98),(R u65 Z118 65)⟩,⟨(R Z965 u84 84),Z4456,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1917,Z6030,Z1917,Z1917⟩,⟨(R u63 Z2826 63),(R (R Z7083 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z349,Z3741,Z349,Z349⟩,⟨Z1248,Z4722,Z1248,Z1248⟩,⟨Z2193,(R (R Z6238 u24 24) u88 88),Z2193,Z2193⟩,⟨Z3018,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z593 76),(R Z3919 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1427,(R Z5114 u90 90),Z1427,Z1427⟩,⟨(R u106 Z2393 106),Z6448,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3200,Z7331,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z728 15),(R Z4266 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1606,(R Z5539 u90 90),Z1606,Z1606⟩,⟨(R u49 Z2606 49),Z6838,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u127 Z3293 127),(R (R Z7514 u24 24) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3579,Z7699,(R u1 Z200 1)⟩,⟨(R (R u20 Z995 20) u24 24),Z4506,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1989,(R Z6103 u82 82),Z1989,Z1989⟩,⟨(R Z2882 u24 24),Z7101,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3774,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1294,(R Z4788 u86 86),Z1294,Z1294⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),Z6335,(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨Z3083,(R Z7239 u82 82),Z3083,Z3083⟩⟩,⟨⟨(R u15 Z622 15),Z4006,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1483,(R Z5324 u86 86),Z1483,Z1483⟩,⟨Z2478,(R Z6563 u98 98),Z2478,Z2478⟩,⟨Z3222,(R (R Z7400 u24 24) u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z749 79),(R Z4312 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5600,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2668 u36 36),Z6935,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3327,(R (R Z7535 u24 24) u88 88),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3417,(R (R (R Z7559 u24 24) u88 88) u108 108),(R u65 Z28 65)⟩,⟨(R u79 (R u76 Z791 76) 79),(R Z4374 u90 90),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u100 Z1798 100),Z5832,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2739 113),Z6988,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3639,(R Z7740 u98 98),(R Z270 u38 38)⟩,⟨Z1083,Z4634,Z1083,Z1083⟩,⟨Z2083,Z6164,Z2083,Z2083⟩,⟨(R u113 Z2940 113),(R Z7163 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3843,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1361,Z4857,Z1361,Z1361⟩,⟨Z2344,(R (R Z6378 u24 24) u88 88),Z2344,Z2344⟩,⟨(R Z3122 u108 108),(R (R Z7277 u82 82) u104 104),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z689,Z4130,Z689,Z689⟩,⟨Z1511,(R Z5369 u86 86),Z1511,Z1511⟩,⟨(R u113 Z2531 113),(R Z6679 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3249 127),(R Z7472 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3493,(R Z7588 u98 98),(R u65 Z62 65)⟩,⟨Z889,(R Z4418 u90 90),Z889,Z889⟩,⟨(R Z1894 u38 38),Z5968,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2782 102),(R (R Z7048 u82 82) u108 108),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u15 Z317 15),Z3697,(R (R Z7824 u104 104) u108 108),(R u15 Z317 15)⟩,⟨(R Z1154 u24 24),Z4696,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2169 106),(R Z6200 u82 82),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z2988 u42 42),(R (R Z7197 u82 82) u108 108),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u106 Z503 106),Z3876,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1395,(R Z5082 u86 86),Z1395,Z1395⟩,⟨(R u106 Z2381 106),(R (R Z6400 u24 24) u88 88),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3166 127),(R (R Z7311 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z713,Z4176,Z713,Z713⟩,⟨(R Z1549 u90 90),(R Z5417 u86 86),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2547 49),(R (R Z6795 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3265 63),(R (R (R Z7502 u24 24) u88 88) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3543,Z7661,(R u65 Z129 65)⟩,⟨(R u20 Z972 20),Z4464,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u102 Z1960 102),(R (R Z6046 u24 24) u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2841 127),(R (R Z7087 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z366,Z3756,Z366,Z366⟩,⟨Z1273,Z4732,Z1273,Z1273⟩,⟨Z2204,Z6252,Z2204,Z2204⟩,⟨(R u63 Z3037 63),(R (R Z7217 u82 82) u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z603 76),Z3978,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1447,Z5144,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6500,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3208,Z7337,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z734 15),(R Z4284 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1630 u24 24),(R Z5562 u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2619,Z6892,Z2619,Z2619⟩,⟨(R u127 Z3297 127),(R (R Z7518 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z218,Z3593,Z7706,Z218⟩,⟨Z1026,Z4522,Z1026,Z1026⟩,⟨Z2015,Z6112,Z2015,Z2015⟩,⟨Z2886,Z7109,Z2886,Z2886⟩⟩,⟨⟨(R u1 Z408 1),Z3794,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1298,(R Z4796 u86 86),Z1298,Z1298⟩,⟨Z2300,(R (R Z6354 u24 24) u88 88),Z2300,Z2300⟩,⟨Z3091,(R Z7247 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z645 79),Z4026,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1494,(R (R Z5332 u86 86) u90 90),Z1494,Z1494⟩,⟨(R Z2503 u108 108),(R Z6576 u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3226,(R (R (R Z7404 u24 24) u88 88) u104 104),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z753 79),Z4322,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5630,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2684,(R (R Z6946 u24 24) u88 88),Z2684,Z2684⟩,⟨Z3359,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34873 ok34873)
