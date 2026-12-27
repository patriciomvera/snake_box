import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s29861 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539291) (lf 90117) (lf 90117)) (node (lf 6509830173) (lf 7600923335263932383260) (lf 6509830173) (lf 6509830173)) (node (lf 12322848423038629232654) (lf 105012488142856) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9224480056519836713138) (lf 9002902895471056437256) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268778629) (lf 864770297789153296) (lf 10268778629) (lf 10268778629)) (node (lf 1071961176664227982) (lf 981902372551442472) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1794139) (lf 1004400584578973734) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 9002902902068126203924) (lf 16980599027) (lf 16980599027))) (node (node (lf 7748434236364146507923) (lf 15033172035) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 8265123229802647207990) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892581) (lf 1098983324787834936) (lf 1892581) (lf 1892581)) (node (lf 17249018049) (lf 9002839868166017318962) (lf 17249018049) (lf 17249018049))) (node (node (lf 1946378259) (lf 83566373699608) (lf 1946378259) (lf 1946378259)) (node (lf 1614019) (lf 8265123242996786741326) (lf 1614019) (lf 1614019)) (node (lf 8255283307) (lf 12818677848) (lf 8255283307) (lf 8255283307)) (lf 3359023))) (node (node (node (lf 7158066364012550996100) (lf 3309923) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368227) (lf 117658213859356) (lf 1368227) (lf 1368227)) (node (lf 1679505) (lf 122607894986764) (lf 1679505) (lf 1679505)) (node (lf 2023543) (lf 882796790993436684) (lf 2023543) (lf 2023543))) (node (node (lf 15944059559941) (lf 4496719912) (lf 15944059559941) (lf 15944059559941)) (node (lf 63225878470707) (lf 7896134300734210031662) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956933029609626) (lf 1098969576328912934) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245789) (lf 801732000385220646) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85772108734610) (lf 8264825971336519286800) (lf 85772108734610) (lf 85772108734610)) (node (lf 136901614297241) (lf 7896134310629814681664) (lf 136901614297241) (lf 136901614297241)) (node (lf 860261) (lf 1044942872669577284) (lf 860261) (lf 860261)) (node (lf 3211529) (lf 8117450199120411656248) (lf 3211529) (lf 3211529))) (node (node (lf 8043618171440365453450) (lf 7084369463003828371480) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12027664488512300269574) (lf 138555109113976) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1957999) (lf 1099005867393450088) (lf 1957999) (lf 1957999)) (lf 3391803))) (node (node (node (lf 1006706695) (lf 3457393) (lf 1006706695) (lf 1006706695)) (node (lf 10847144912193109417990) (lf 864791188308672552) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410953375891) (lf 127550328922124) (lf 120410953375891) (lf 120410953375891)) (node (lf 2039929) (lf 1099005860212703244) (lf 2039929) (lf 2039929))) (node (node (lf 13892722831) (lf 131952334995508) (lf 13892722831) (lf 13892722831)) (node (lf 7852204085) (lf 1008911876090232884) (lf 7852204085) (lf 7852204085)) (node (lf 139103322218701) (lf 1004403883919212594) (lf 139103322218701) (lf 139103322218701)) (node (lf 115457138689183988937637950) (lf 9002902911963730853926) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429642899) (lf 7084387473004291375120) (lf 14429642899) (lf 14429642899)) (node (lf 1581243) (lf 13826097230) (lf 1581243) (lf 1581243)) (node (lf 7986798663) (lf 1044943972181205062) (lf 7986798663) (lf 7986798663)) (node (lf 3227925) (lf 8560280143281303289912) (lf 3227925) (lf 3227925))) (node (node (lf 14832345237) (lf 113259898847256) (lf 14832345237) (lf 14832345237)) (node (lf 15637979273) (lf 74773166129160) (lf 15637979273) (lf 15637979273)) (node (lf 8855513644349823500462) (lf 666607518889443336) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3293509))) (node (node (node (lf 13355901063) (lf 3187075) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999369) (lf 1135012667535654952) (lf 57728185999369) (lf 57728185999369)) (node (lf 103367511432038939215151126) (lf 909808494965243924) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956283577) (lf 7231925398996240449556) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1187977) (lf 1080969471201927232) (lf 1187977) (lf 1187977)) (node (lf 135802102669479) (lf 1008926169741606964) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827023) (lf 1099000916571226162) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 945857082320945194) (lf 2105473) (lf 2105473))) (node (node (lf 84628054252200188107210760) (lf 113259361976336) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564855) (lf 1008926176989413466) (lf 1564855) (lf 1564855)) (node (lf 62129454227497) (lf 1099000918181838922) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227941) (lf 1044956066809086040) (lf 3227941) (lf 3227941))) (node (node (lf 1564833) (lf 819740897712603164) (lf 1564833) (lf 1564833)) (node (lf 129207314800843) (lf 1004410478170505224) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679219) (lf 6789203534629336137736) (lf 7852679219) (lf 7852679219)) (lf 3490127)))) (node (node (node (node (lf 548883) (lf 3342685) (lf 548883) (lf 548883)) (node (lf 4362346513) (lf 8855301932278463594524) (lf 4362346513) (lf 4362346513)) (node (lf 13893198023) (lf 1098953083654496264) (lf 13893198023) (lf 13893198023)) (node (lf 68727597867061) (lf 8560280116893024223240) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1006739467) (lf 963859940119330832) (lf 1006739467) (lf 1006739467)) (node (lf 12953444497) (lf 1135030259721961512) (lf 12953444497) (lf 12953444497)) (node (lf 50033349713947) (lf 1004410480183771174) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846315707) (lf 9003056024455457079316) (lf 16846315707) (lf 16846315707))) (node (node (lf 29139004465171) (lf 16107724912) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953542185) (lf 13691732026) (lf 35737953542185) (lf 35737953542185)) (node (lf 1876131) (lf 891820484734795844) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 882803390747803698) (lf 3187075) (lf 3187075))) (node (node (lf 6107127827) (lf 10200875032) (lf 6107127827) (lf 6107127827)) (node (lf 1613893) (lf 131955757547606) (lf 1613893) (lf 1613893)) (node (lf 7449960491) (lf 134155384815704) (lf 7449960491) (lf 7449960491)) (lf 3506479))) (node (node (node (lf 73733) (lf 3228009) (lf 73733) (lf 73733)) (node (lf 160535408869380) (lf 136349911810076) (lf 160535408869380) (lf 160535408869380)) (node (lf 1080987069697327248) (lf 108858027065356) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 7986896983) (lf 828760191729549324) (lf 7986896983) (lf 7986896983))) (node (node (lf 1206980094170578948) (lf 138546787147816) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 133603213631667) (lf 123156980039726) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332555816989) (lf 107764957872170) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050845) (lf 7748461264554416341030) (lf 17249050845) (lf 17249050845))) (node (node (lf 1237015) (lf 8264843985735028801552) (lf 1237015) (lf 1237015)) (node (lf 1116998273120780440) (lf 119859653066816) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7852564549) (lf 122608700719172) (lf 7852564549) (lf 7852564549)) (node (lf 3326217) (lf 891813887195267128) (lf 3326217) (lf 3326217))) (node (node (lf 51129237069837) (lf 918839887300919320) (lf 51129237069837) (lf 51129237069837)) (node (lf 14430101703) (lf 9150666042126304673878) (lf 14430101703) (lf 14430101703)) (node (lf 7584210991) (lf 747672307484426248) (lf 7584210991) (lf 7584210991)) (lf 3350935))) (node (node (node (lf 2617368583) (lf 3539315) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981531652258) (lf 1135007169977434152) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 981902380672499858) (lf 134148203995148) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528305946681) (lf 7231871355800711905300) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13892706439) (lf 1008906383028650038) (lf 13892706439) (lf 13892706439)) (node (lf 31339772796967) (lf 119860458373172) (lf 31339772796967) (lf 31339772796967)) (node (lf 1135030266232520860) (lf 891810589130145842) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105567) (lf 1044926379995103270) (lf 2105567) (lf 2105567))) (node (node (lf 7896026202252887867526) (lf 105562780467216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1581213) (lf 1117005970976735310) (lf 1581213) (lf 1581213)) (node (lf 15638257863) (lf 1098987168514957382) (lf 15638257863) (lf 15638257863)) (node (lf 3424537) (lf 9003056044246666379320) (lf 3424537) (lf 3424537))) (node (node (lf 270351) (lf 123155503644696) (lf 270351) (lf 270351)) (node (lf 58829979639883) (lf 860278797419986952) (lf 58829979639883) (lf 58829979639883)) (node (lf 13577380161132323242088) (lf 6789149491433807593480) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3227975))) (node (node (node (lf 13745036271623) (lf 3416479) (lf 13745036271623) (lf 13745036271623)) (node (lf 1342104577880973322) (lf 123158993305640) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 999917328870719638) (lf 81370236518420) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445854497302812360888) (lf 801722104780570644) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5570207763) (lf 1671363) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 105565330604086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106390194929471084095537184) (lf 1004410481391730744) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067521) (lf 1098979471933243434) (lf 8658067521) (lf 8658067521))) (node (node (lf 101715094462601) (lf 123154966773776) (lf 101715094462601) (lf 101715094462601)) (node (lf 1441222253865320504) (lf 1135030265090900064) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 13282160193960349040680) (lf 1004423677276291154) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162407) (lf 134148204101720) (lf 3162407) (lf 3162407))) (node (node (lf 1564827) (lf 927827290380107804) (lf 1564827) (lf 1564827)) (node (lf 8634004080183119200394) (lf 909832137216704520) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255332403) (lf 7231952413996934955016) (lf 8255332403) (lf 8255332403)) (lf 3293523)))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 10805813393) (lf 13691486236) (lf 10805813393) (lf 10805813393)) (node (lf 13893165199) (lf 122605478772748) (lf 13893165199) (lf 13893165199)) (node (lf 139104933028083) (lf 747678904554258444) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 2885804043) (lf 864780748853870616) (lf 2885804043) (lf 2885804043)) (node (lf 16174817425) (lf 918839888777314350) (lf 16174817425) (lf 16174817425)) (node (lf 121510733439179) (lf 1004418176765280294) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 882796790993469478) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 83417800140907063963435012) (lf 1080987066810892384) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279119913) (lf 131953878499386) (lf 66524279119913) (lf 66524279119913)) (node (lf 1990891) (lf 945863686705791044) (lf 1990891) (lf 1990891)) (node (lf 3252619) (lf 1098976173398622258) (lf 3252619) (lf 3252619))) (node (node (lf 10537361547) (lf 95667712540696) (lf 10537361547) (lf 10537361547)) (node (lf 1459221259480481796) (lf 131956025983066) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250187) (lf 122610311331932) (lf 16846250187) (lf 16846250187)) (lf 3375413))) (node (node (node (lf 4630618117) (lf 3195245) (lf 4630618117) (lf 4630618117)) (node (lf 30239724216359) (lf 1008901980485435432) (lf 30239724216359) (lf 30239724216359)) (node (lf 63227757748243) (lf 115461539381260) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130791) (lf 882806686598234124) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140973575) (lf 100066497314868) (lf 1140973575) (lf 1140973575)) (node (lf 1089973376418857106) (lf 864791188308672564) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1567305453124927516) (lf 122609640030250) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1056887) (lf 828753598149492774) (lf 1056887) (lf 1056887))) (node (node (lf 5838675991) (lf 864770297587630096) (lf 5838675991) (lf 5838675991)) (node (lf 11584834533905444192282) (lf 138551351017536) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15638241477) (lf 909835982755938374) (lf 15638241477) (lf 15638241477)) (node (lf 3326221) (lf 9002920936257845018680) (lf 3326221) (lf 3326221))) (node (node (lf 10478164982626875818004) (lf 8043645190834743672856) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1630405) (lf 122606687084582) (lf 1630405) (lf 1630405)) (node (lf 16175194343) (lf 1098953083653816328) (lf 16175194343) (lf 16175194343)) (lf 3473729))) (node (node (node (lf 79187223900077411688054791) (lf 3309941) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 3825541159) (lf 1008908577555300392) (lf 3825541159) (lf 3825541159)) (node (lf 1761367) (lf 122605478952980) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950812216) (lf 747678909252026388) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9346855575561) (lf 112163072270400) (lf 9346855575561) (lf 9346855575561)) (node (lf 93694038668630720082395158) (lf 1008919572671742004) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1826911) (lf 97862910935090) (lf 1826911) (lf 1826911)) (node (lf 2056415) (lf 1044926380263669798) (lf 2056415) (lf 2056415))) (node (node (lf 48930482233365) (lf 8855301925681393827856) (lf 48930482233365) (lf 48930482233365)) (node (lf 138551351525532) (lf 16107798640) (lf 138551351525532) (lf 138551351525532)) (node (lf 16577781959) (lf 122609103208522) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 909834882774548548) (lf 3490077) (lf 3490077))) (node (node (lf 778267) (lf 8043744270026546003992) (lf 778267) (lf 778267)) (node (lf 12175328513094792527882) (lf 860285394489851912) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194345) (lf 8560036922513145774088) (lf 16175194345) (lf 16175194345)) (lf 3162443))) (node (node (node (lf 22541666230281) (lf 3408255) (lf 22541666230281) (lf 22541666230281)) (node (lf 10994736881380318601226) (lf 1008919572671741992) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 66526963769431) (lf 1044916484390510612) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058410180968632) (lf 828743701202665492) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10403094675) (lf 13826023502) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 1008918478931623990) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1153045214564941984) (lf 101160975851576) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969249) (lf 1099005860212703274) (lf 8657969249) (lf 8657969249))) (node (node (lf 101715631349897) (lf 8265105194513416765456) (lf 101715631349897) (lf 101715631349897)) (node (lf 17248559289) (lf 119860592590926) (lf 17248559289) (lf 17248559289)) (node (lf 16175145191) (lf 122609640243282) (lf 16175145191) (lf 16175145191)) (lf 3424553)) (node (node (lf 1826967) (lf 1008892084880736284) (lf 1826967) (lf 1826967)) (node (lf 14832738507) (lf 1004418174752014344) (lf 14832738507) (lf 14832738507)) (node (lf 16846332147) (lf 828737104132898824) (lf 16846332147) (lf 16846332147)) (lf 3211609)))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 1335431) (lf 1335431)) (node (lf 12953329817) (lf 1135019266753396764) (lf 12953329817) (lf 12953329817)) (node (lf 1974479) (lf 12818137100) (lf 1974479) (lf 1974479)) (node (lf 138555110105330) (lf 1044916484389896204) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 13624270987) (lf 85766403588124) (lf 13624270987) (lf 13624270987)) (node (lf 63225610018867) (lf 13691633710) (lf 63225610018867) (lf 63225610018867)) (node (lf 138003407855771) (lf 1044957720237375526) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658419804) (lf 6789203551122010554406) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10182836931263069331460) (lf 7084234350616960499728) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 66524816023577) (lf 963882483328925760) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876069) (lf 122608700555332) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 7305793459875714990136) (lf 3326211) (lf 3326211))) (node (node (lf 14698111123) (lf 10200973336) (lf 14698111123) (lf 14698111123)) (node (lf 1026932878448541828) (lf 136354475212896) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1639371844329750628) (lf 127550597431391) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3424567))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 13690634280) (lf 56628540203047) (lf 56628540203047)) (node (lf 12470512451469747699730) (lf 14965997580) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880247) (lf 1044936275599491084) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301723143) (lf 113260637044788) (lf 5301723143) (lf 5301723143)) (node (lf 3557187605) (lf 112162668757044) (lf 3557187605) (lf 3557187605)) (node (lf 123709890977949) (lf 127556167467050) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007679) (lf 8560172046994641551398) (lf 1007679) (lf 1007679))) (node (node (lf 10268893319) (lf 1134986279256391696) (lf 10268893319) (lf 10268893319)) (node (lf 12550824091) (lf 9298140903429819285568) (lf 12550824091) (lf 12550824091)) (node (lf 7449944167) (lf 108858027212870) (lf 7449944167) (lf 7449944167)) (node (lf 3457297) (lf 990893079266000952) (lf 3457297) (lf 3457297))) (node (node (lf 14832345243) (lf 13691453464) (lf 14832345243) (lf 14832345243)) (node (lf 1630345) (lf 14965997631) (lf 1630345) (lf 1630345)) (node (lf 16040943791) (lf 6789068426640514777096) (lf 16040943791) (lf 16040943791)) (lf 3178821))) (node (node (node (lf 13355786375) (lf 3424633) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241161) (lf 12885426216) (lf 57727112241161) (lf 57727112241161)) (node (lf 65426915254343) (lf 882786897200971796) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775554793) (lf 882786895388819476) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1224996691971784716) (lf 963875884313002048) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 101717107957927) (lf 16107044916) (lf 101717107957927) (lf 101717107957927)) (node (lf 778319) (lf 1044957721042681906) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 1044932977064558634) (lf 2023615) (lf 2023615))) (node (node (lf 48932092846089) (lf 963882480107700240) (lf 48932092846089) (lf 48932092846089)) (node (lf 516151) (lf 1008923977966157910) (lf 516151) (lf 516151)) (node (lf 1908841) (lf 1044957722653294666) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 1098986069003436100) (lf 3490079) (lf 3490079))) (node (node (lf 86441664369572614215221262) (lf 8265123213309972791320) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129206509478091) (lf 860288693024784392) (lf 129206509478091) (lf 129206509478091)) (node (lf 2105585) (lf 828737101985300488) (lf 2105585) (lf 2105585)) (lf 3293515))) (node (node (node (lf 9740061028098481635332) (lf 734170311808974864) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11142328850567594819598) (lf 15033172008) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1549304248956297302) (lf 1099000914557960212) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8389615675) (lf 8560172037099036901396) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161207443) (lf 14362632278) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813337) (lf 119858981978166) (lf 31339772813337) (lf 31339772813337)) (node (lf 942183) (lf 1044940129259290680) (lf 942183) (lf 942183)) (node (lf 17249050865) (lf 828760193877082162) (lf 17249050865) (lf 17249050865))) (node (node (lf 828746454143238280) (lf 918820096091324440) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 565315) (lf 138552290541646) (lf 565315) (lf 565315)) (node (lf 16712016101) (lf 122610311200856) (lf 16712016101) (lf 16712016101)) (lf 3195179)) (node (node (lf 1318945) (lf 864776894657495068) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 1004423672310235144) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 9002839845076273135624) (lf 16577880243) (lf 16577880243)) (lf 3359067))))) (node (node (node (node (node (lf 90119) (lf 3178845) (lf 90119) (lf 90119)) (node (lf 2214797329) (lf 105563585773596) (lf 2214797329) (lf 2214797329)) (node (lf 12322920488879339945998) (lf 74774039224328) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2007157) (lf 1044909887320686600) (lf 2007157) (lf 2007157))) (node (node (lf 10268844169) (lf 112161125957648) (lf 10268844169) (lf 10268844169)) (node (lf 1581231) (lf 1008923970718318632) (lf 1581231) (lf 1581231)) (node (lf 51133398278219) (lf 860288695038050342) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 81371108933652) (lf 16980599019) (lf 16980599019))) (node (node (lf 1220629) (lf 15033983072) (lf 1220629) (lf 1220629)) (node (lf 31339772715033) (lf 8855446061760190873654) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925349) (lf 1098979471933562936) (lf 1925349) (lf 1925349)) (node (lf 17248821441) (lf 7305793456577180106802) (lf 17248821441) (lf 17248821441))) (node (node (lf 3959660571) (lf 837753097467265048) (lf 3959660571) (lf 3959660571)) (node (lf 1630403) (lf 9298167932724164952142) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 7248535640) (lf 7315742795) (lf 7315742795)) (lf 3408175))) (node (node (node (lf 1089541) (lf 3342691) (lf 1089541) (lf 1089541)) (node (lf 1466531) (lf 119857237147676) (lf 1466531) (lf 1466531)) (node (lf 1974497) (lf 107764957872140) (lf 1974497) (lf 1974497)) (node (lf 8121147507) (lf 1044926379994693644) (lf 8121147507) (lf 8121147507))) (node (node (lf 9887580933094851559428) (lf 1335336) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 63225878437907) (lf 8265069182209072152622) (lf 63225878437907) (lf 63225878437907)) (node (lf 9224371956382669815962) (lf 1099000915765919782) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599029) (lf 9002812839971183280166) (lf 16980599029) (lf 16980599029))) (node (node (lf 83572884127876) (lf 702640709391581200) (lf 83572884127876) (lf 83572884127876)) (node (lf 136902151184537) (lf 8043708263219759530048) (lf 136902151184537) (lf 136902151184537)) (node (lf 7852630117) (lf 1044957722250641476) (lf 7852630117) (lf 7852630117)) (node (lf 3227913) (lf 8560172056890246201400) (lf 3227913) (lf 3227913))) (node (node (lf 1286173) (lf 100065759117336) (lf 1286173) (lf 1286173)) (node (lf 12027736546106338197510) (lf 8265123247394833252438) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211051) (lf 134148204101727) (lf 7584211051) (lf 7584211051)) (lf 3440955))) (node (node (node (lf 1543577607) (lf 3482023) (lf 1543577607) (lf 1543577607)) (node (lf 100617059360903) (lf 12214255656) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605092909203) (lf 127558314950668) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528440295513) (lf 747678904822841364) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 11745222795) (lf 138549404860468) (lf 11745222795) (lf 11745222795)) (node (lf 7852171285) (lf 1116998268757737524) (lf 7852171285) (lf 7852171285)) (node (lf 139103053652125) (lf 882810542271004722) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105595) (lf 9002920926362240368678) (lf 2105595) (lf 2105595))) (node (node (lf 12282159239) (lf 102264245534736) (lf 12282159239) (lf 12282159239)) (node (lf 1532061) (lf 963883583645859918) (lf 1532061) (lf 1532061)) (node (lf 6912794663) (lf 1044957722384859206) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 990893080339775544) (lf 3277077) (lf 3277077))) (node (node (lf 990879889489084564) (lf 7896134288639582126104) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1908873) (lf 122604673400840) (lf 1908873) (lf 1908873)) (node (lf 1974385) (lf 9002677715489687502856) (lf 1974385) (lf 1974385)) (lf 3342661))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 10920940896786378440712) (lf 113263388508200) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 135804116164759) (lf 1004413777510744084) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641238713) (lf 7305712375291212873748) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1204243) (lf 1116998271643877440) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 918836590779252790) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843297) (lf 882806686598291512) (lf 1843297) (lf 1843297)) (node (lf 8658067577) (lf 101160975794218) (lf 8658067577) (lf 8658067577))) (node (node (lf 84628054252200188107194376) (lf 7896134284241535614992) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564847) (lf 1135026966556016730) (lf 1564847) (lf 1564847)) (node (lf 66528037642281) (lf 115455096979538) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260709) (lf 1098999263142838360) (lf 3260709) (lf 3260709))) (node (node (lf 1826977) (lf 837755296490520604) (lf 1826977) (lf 1826977)) (node (lf 120410416439435) (lf 891817738707189768) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986896979) (lf 7231925392399170682888) (lf 7986896979) (lf 7986896979)) (lf 3539279)))) (node (node (node (node (lf 9518817189505810874372) (lf 3318163) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 6509830161) (lf 9150449837458353291292) (lf 6509830161) (lf 6509830161)) (node (lf 16040714443) (lf 1099000913752653832) (lf 16040714443) (lf 16040714443)) (node (lf 13724936103172250681444) (lf 1044909887589253128) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1812045835) (lf 1008895936393117712) (lf 1812045835) (lf 1812045835)) (node (lf 1581201) (lf 819750793317351470) (lf 1581201) (lf 1581201)) (node (lf 104575551798932480008470554) (lf 1004411579695415334) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250203) (lf 1098959680724369428) (lf 16846250203) (lf 16846250203))) (node (node (lf 15944596496389) (lf 16644333688) (lf 15944596496389) (lf 15944596496389)) (node (lf 35737953542169) (lf 8265069188806141919290) (lf 35737953542169) (lf 35737953542169)) (node (lf 1925351) (lf 1004411581708681284) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 9002893911361545863218) (lf 3195139) (lf 3195139))) (node (node (lf 3959644171) (lf 1008889885857480728) (lf 3959644171) (lf 3959644171)) (node (lf 178127595151426) (lf 136353804124246) (lf 178127595151426) (lf 178127595151426)) (node (lf 8255266891) (lf 1044956066809110620) (lf 8255266891) (lf 8255266891)) (lf 3522863))) (node (node (node (lf 4630585349) (lf 3309929) (lf 4630585349) (lf 4630585349)) (node (lf 1315106070263562244) (lf 138548935098396) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 1728595) (lf 122608834625548) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 882803388063301644) (lf 7986798647) (lf 7986798647))) (node (node (lf 1206980094371930116) (lf 927848737299611694) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 837769598262853778) (lf 131953073193006) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 68725718605853) (lf 107758515421226) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980549853) (lf 828753596807315494) (lf 16980549853) (lf 16980549853))) (node (node (lf 1677910035) (lf 8855139796094808195088) (lf 1677910035) (lf 1677910035)) (node (lf 136351858475160) (lf 123158187999296) (lf 136351858475160) (lf 136351858475160)) (node (lf 958565) (lf 1098986074036666436) (lf 958565) (lf 958565)) (node (lf 3178765) (lf 8117459206319666413624) (lf 3178765) (lf 3178765))) (node (node (lf 18143888187405) (lf 7600923333064909127704) (lf 18143888187405) (lf 18143888187405)) (node (lf 15503909063) (lf 9150666047623862812768) (lf 15503909063) (lf 15503909063)) (node (lf 7449927727) (lf 828737101985054728) (lf 7449927727) (lf 7449927727)) (lf 3375425))) (node (node (node (lf 4764852231) (lf 3178869) (lf 4764852231) (lf 4764852231)) (node (lf 1035923583015338118) (lf 864793387331960872) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1089988771729391762) (lf 134155384815628) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 70926621024345) (lf 747678907909849108) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 13892968591) (lf 1080963977066709046) (lf 13892968591) (lf 13892968591)) (node (lf 31339772796951) (lf 123158993305652) (lf 31339772796951) (lf 31339772796951)) (node (lf 9298167940976811278492) (lf 1004411580500721714) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2105535) (lf 91266713583654) (lf 2105535) (lf 2105535))) (node (node (lf 1253401) (lf 7896071233846752313360) (lf 1253401) (lf 1253401)) (node (lf 2072769) (lf 14362968150) (lf 2072769) (lf 2072769)) (node (lf 15638257831) (lf 1099000917913403462) (lf 15638257831) (lf 15638257831)) (node (lf 3490073) (lf 1098979471933669432) (lf 3490073) (lf 3490073))) (node (node (lf 778273) (lf 131951596797976) (lf 778273) (lf 778273)) (node (lf 50033081278475) (lf 1004393985495842824) (lf 50033081278475) (lf 50033081278475)) (node (lf 1657395039200723052) (lf 7231871349203642138632) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3260743))) (node (node (node (lf 22541129293831) (lf 3506557) (lf 22541129293831) (lf 22541129293831)) (node (lf 1342130966965370923) (lf 136353133035560) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1108007568553951382) (lf 122605479329812) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315284664) (lf 9002812830075578630164) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570256915) (lf 117661435715670) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925158) (lf 8043645207327418089526) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12987084341976450695200) (lf 1004411580903374904) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034801) (lf 107758045659178) (lf 8658034801) (lf 8658034801))) (node (node (lf 88520954912905) (lf 131951059927056) (lf 88520954912905) (lf 88520954912905)) (node (lf 11806492703664705568800) (lf 1117024662674407536) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196222757368004648) (lf 1044950569250971730) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3211559) (lf 1099005860212736104) (lf 3211559) (lf 3211559))) (node (node (lf 1826971) (lf 10469310492) (lf 1826971) (lf 1826971)) (node (lf 8634058123378647646346) (lf 909801897895477256) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7718199347) (lf 7305739390291907379208) (lf 7718199347) (lf 7718199347)) (lf 3342675)))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 1335429) (lf 1335429)) (node (lf 12953329821) (lf 963882480913006620) (lf 12953329821) (lf 12953329821)) (node (lf 8781650092016033906830) (lf 105014500835340) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028069) (lf 801722100888010764) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5033287691) (lf 112161126023192) (lf 5033287691) (lf 5033287691)) (node (lf 131954281660560) (lf 105564793733166) (lf 131954281660560) (lf 131954281660560)) (node (lf 138003542139091) (lf 122606687289382) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 909818389160345638) (lf 2072701) (lf 2072701))) (node (node (lf 10182728842672787832836) (lf 1117015863829921888) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279119897) (lf 138550948364346) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990851) (lf 945863680263340100) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 1044932977333436466) (lf 3285391) (lf 3285391))) (node (node (lf 12550643867) (lf 819738698689445912) (lf 12550643867) (lf 12550643867)) (node (lf 1459221259480481796) (lf 136354072559706) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 137454927306954) (lf 1098999263142862940) (lf 137454927306954) (lf 137454927306954)) (lf 3424565))) (node (node (node (lf 172037) (lf 3244397) (lf 172037) (lf 172037)) (node (lf 25841275035655) (lf 1135002771930857512) (lf 25841275035655) (lf 25841275035655)) (node (lf 63228026183699) (lf 122609640030220) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130775) (lf 891813885987192844) (lf 16712130775) (lf 16712130775))) (node (node (lf 3154255887) (lf 100060054863924) (lf 3154255887) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 12214255668) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1567320846287716380) (lf 12818513962) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1056863) (lf 9002839861568947552294) (lf 1056863) (lf 1056863))) (node (node (lf 3691175955) (lf 112159850037264) (lf 3691175955) (lf 3691175955)) (node (lf 11585104751532957909034) (lf 8043744292016778559552) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16443547845) (lf 1004413780866187334) (lf 16443547845) (lf 16443547845)) (node (lf 3375377) (lf 945857082723811384) (lf 3375377) (lf 3375377))) (node (node (lf 10478164982626875817996) (lf 8265006119719660945432) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15637995717) (lf 107764958093380) (lf 15637995717) (lf 15637995717)) (node (lf 16175194319) (lf 6124985639985762959368) (lf 16175194319) (lf 16175194319)) (lf 3506497))) (node (node (node (lf 9597689991) (lf 3342709) (lf 9597689991) (lf 9597689991)) (node (lf 2751782921) (lf 1135009369000722472) (lf 2751782921) (lf 2751782921)) (node (lf 48934106587207) (lf 1004400583371014164) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643491687329514818043960) (lf 9002758786880050085908) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 18143082815497) (lf 927847087293972544) (lf 18143082815497) (lf 18143082815497)) (node (lf 93696104730989123407855654) (lf 14362001460) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 794719) (lf 122607492595762) (lf 794719) (lf 794719)) (node (lf 2056383) (lf 9003056034351061729318) (lf 2056383) (lf 2056383))) (node (node (lf 31337759285257) (lf 9298023783451228373008) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 16644669560) (lf 1564735) (lf 1564735)) (node (lf 16577781927) (lf 990902975072010314) (lf 16577781927) (lf 16577781927)) (node (lf 3522845) (lf 1098986069003272260) (lf 3522845) (lf 3522845))) (node (node (lf 188431) (lf 8265105198911463276568) (lf 188431) (lf 188431)) (node (lf 12175328519691862294538) (lf 801715506838388744) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1974511) (lf 747672312182259720) (lf 1974511) (lf 1974511)) (lf 3195211))) (node (node (node (lf 79790579942186610048679940) (lf 3473791) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1433647) (lf 1135020364117164072) (lf 1433647) (lf 1433647)) (node (lf 53332287348761) (lf 1044957719029415956) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056315) (lf 8560117993903508357140) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 1008919577168183374) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 113261912113206) (lf 1515577) (lf 1515577)) (node (lf 843877) (lf 105015709204536) (lf 843877) (lf 843877)) (node (lf 8657969217) (lf 7231952437086679138354) (lf 8657969217) (lf 8657969217))) (node (node (lf 6789122479188201341064) (lf 9150566924451595370512) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1581217) (lf 123159127523406) (lf 1581217) (lf 1581217)) (node (lf 16712016103) (lf 1099000918718709842) (lf 16712016103) (lf 16712016103)) (lf 3457321)) (node (node (lf 1564815) (lf 1134992876326158364) (lf 1564815) (lf 1564815)) (node (lf 121509793849541) (lf 74773166751752) (lf 121509793849541) (lf 121509793849541)) (node (lf 16443662547) (lf 8117396129536604045320) (lf 16443662547) (lf 16443662547)) (lf 3227993)))) (node (node (node (node (lf 1204363) (lf 3162467) (lf 1204363) (lf 1204363)) (node (lf 15100813465) (lf 113260167282716) (lf 15100813465) (lf 15100813465)) (node (lf 1695889) (lf 105015306240012) (lf 1695889) (lf 1695889)) (node (lf 136355885498596) (lf 1098959680723648524) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 13624369291) (lf 89620667072540) (lf 13624369291) (lf 13624369291)) (node (lf 32439150206995) (lf 1008918478394753070) (lf 32439150206995) (lf 32439150206995)) (node (lf 9224371956933029675210) (lf 105014501408806) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227619436) (lf 7231925408891845099558) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 86321931657363) (lf 83572547584016) (lf 86321931657363) (lf 86321931657363)) (node (lf 66524279021593) (lf 1008918479602712640) (lf 66524279021593) (lf 66524279021593)) (node (lf 7315726437) (lf 990899676537126980) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 7453367412465659838520) (lf 3350935) (lf 3350935))) (node (node (lf 12550627467) (lf 963853888912785432) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 138553498501216) (lf 1630279) (lf 1630279)) (node (lf 1639378441600868458) (lf 127558314983528) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3473719))) (node (node (node (lf 13221666949) (lf 3375473) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912193109426215) (lf 426024) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 12470512453668770955282) (lf 120952655151116) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577781975) (lf 101162317971468) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301985295) (lf 548916) (lf 5301985295) (lf 5301985295)) (node (lf 7852171315) (lf 12482723892) (lf 7852171315) (lf 7852171315)) (node (lf 139103053766861) (lf 127558314950698) (lf 139103053766861) (lf 139103053766861)) (node (lf 974959) (lf 882796793678037030) (lf 974959) (lf 974959))) (node (node (lf 12282175639) (lf 9664102416) (lf 12282175639) (lf 12282175639)) (node (lf 16845856947) (lf 8855446067257749012544) (lf 16845856947) (lf 16845856947)) (node (lf 7047274567) (lf 122608834773062) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 1044936275599753272) (lf 3490065) (lf 3490065))) (node (node (lf 10805813397) (lf 963882480644571160) (lf 10805813397) (lf 10805813397)) (node (lf 15637995657) (lf 127558314950719) (lf 15637995657) (lf 15637995657)) (node (lf 16040911055) (lf 7231790284410349322248) (lf 16040911055) (lf 16040911055)) (lf 3195205))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 3825541129) (lf 981890277923356712) (lf 3825541129) (lf 3825541129)) (node (lf 48934106488855) (lf 1004410478975811604) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775554745) (lf 1044916484390076436) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1224996691971784712) (lf 1008911880586788928) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 101717107957911) (lf 16643981364) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843423) (lf 122607492759602) (lf 1843423) (lf 1843423)) (node (lf 1958111) (lf 1098976173398310954) (lf 1958111) (lf 1958111))) (node (node (lf 84626873552489231146975240) (lf 1008918476381487120) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 516143) (lf 1080981572004216918) (lf 516143) (lf 516143)) (node (lf 66528037642343) (lf 111057922941002) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522847) (lf 9003056051943247773766) (lf 3522847) (lf 3522847))) (node (node (lf 1319067) (lf 8855446045267516456984) (lf 1319067) (lf 1319067)) (node (lf 129207314784459) (lf 1004403881100640264) (lf 129207314784459) (lf 129207314784459)) (node (lf 1990771) (lf 882780298319052808) (lf 1990771) (lf 1990771)) (lf 3342667))) (node (node (node (lf 9740061028098951421956) (lf 89619861766160) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11745419407) (lf 16107044904) (lf 11745419407) (lf 11745419407)) (node (lf 1549291054346977304) (lf 105014500868134) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 8255332411) (lf 882786898073387028) (lf 8255332411) (lf 8255332411))) (node (node (lf 12013756563) (lf 14362001475) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136309) (lf 123157516910646) (lf 66524279136309) (lf 66524279136309)) (node (lf 843843) (lf 1044957721445335096) (lf 843843) (lf 843843)) (node (lf 17249050849) (lf 8117396152626348228658) (lf 17249050849) (lf 17249050849))) (node (node (lf 828750302635278472) (lf 85772107743256) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 581699) (lf 8043744299713359953998) (lf 581699) (lf 581699)) (node (lf 16712081641) (lf 127556167467096) (lf 16712081641) (lf 16712081641)) (lf 3244331)) (node (node (lf 2214830105) (lf 10469408796) (lf 2214830105) (lf 2214830105)) (node (lf 61028197556295) (lf 1044940126038065160) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315731) (lf 8560172030501967134728) (lf 16846315731) (lf 16846315731)) (lf 3391835))))) (node (node (node (node (node (lf 155655) (lf 3244381) (lf 155655) (lf 155655)) (node (lf 4362346521) (lf 8043645193033766928412) (lf 4362346521) (lf 4362346521)) (node (lf 12322920488879339913230) (lf 122604674187272) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727597867123) (lf 74774039166984) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 684626317392527492) (lf 10939924496) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1433745) (lf 1080987063388209192) (lf 1433745) (lf 1433745)) (node (lf 51133398278171) (lf 1004403883113906214) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599003) (lf 1098959680724205588) (lf 16980599003) (lf 16980599003))) (node (node (lf 15944596496403) (lf 16107462768) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524279136297) (lf 105565599039546) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990885) (lf 1099000916973879352) (lf 1990885) (lf 1990885)) (node (lf 9482761497348356702400) (lf 882803389405626418) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 6107144219) (lf 864774695634141208) (lf 6107144219) (lf 6107144219)) (node (lf 1663171) (lf 119861129461846) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 14966161496) (lf 7315742763) (lf 7315742763)) (lf 3440943))) (node (node (node (lf 872488965) (lf 3178857) (lf 872488965) (lf 872488965)) (node (lf 3557105669) (lf 123155772080156) (lf 3557105669) (lf 3557105669)) (node (lf 1843345) (lf 107758515421196) (lf 1843345) (lf 1843345)) (node (lf 8121147479) (lf 1098969576328445964) (lf 8121147479) (lf 8121147479))) (node (node (lf 1206973497100812292) (lf 123156241842216) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11289920813158069854226) (lf 9150512897748741242926) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1810525) (lf 101159298072618) (lf 1810525) (lf 1810525)) (node (lf 16980599005) (lf 7231952430489609371686) (lf 16980599005) (lf 16980599005))) (node (node (lf 85771907383428) (lf 7084252365015470014480) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565532897432) (lf 9298086860234290741312) (lf 105565532897432) (lf 105565532897432)) (node (lf 7315693637) (lf 107764958199876) (lf 7315693637) (lf 7315693637)) (node (lf 3260681) (lf 882806689282687032) (lf 3260681) (lf 3260681))) (node (node (lf 15944730714125) (lf 9150404799263056248856) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027736550504384708614) (lf 8855419057754612645974) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584211047) (lf 134155384815724) (lf 7584211047) (lf 7584211047)) (lf 3506491))) (node (node (node (lf 2617319431) (lf 3506545) (lf 2617319431) (lf 2617319431)) (node (lf 127005875364007) (lf 1008906378532012072) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605361344659) (lf 7248535564) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528306077785) (lf 6567788569145960087572) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13892706443) (lf 864791194952532022) (lf 13892706443) (lf 13892706443)) (node (lf 11363716797751741530132) (lf 113263388508212) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1135030266232520908) (lf 882803389875388466) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2105591) (lf 945847188461338662) (lf 2105591) (lf 2105591))) (node (node (lf 14429642887) (lf 918839886764048400) (lf 14429642887) (lf 14429642887)) (node (lf 2072763) (lf 981897982155374670) (lf 2072763) (lf 2072763)) (node (lf 16040927463) (lf 108858899685446) (lf 16040927463) (lf 16040927463)) (node (lf 3293461) (lf 9003002001051137835064) (lf 3293461) (lf 3293461))) (node (node (lf 270363) (lf 117657945423896) (lf 270363) (lf 270363)) (node (lf 127556637982856) (lf 666607518017028104) (lf 127556637982856) (lf 127556637982856)) (node (lf 62129856946281) (lf 747672307753074696) (lf 62129856946281) (lf 62129856946281)) (lf 3162439))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 32438747488267) (lf 1671208) (lf 32438747488267) (lf 32438747488267)) (node (lf 135804116066455) (lf 1004418175557320724) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956185273) (lf 801722103438393364) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1543675923) (lf 113263389204558) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418983) (lf 102266795671606) (lf 135801968418983) (lf 135801968418983)) (node (lf 70925010313305) (lf 882810542673657912) (lf 70925010313305) (lf 70925010313305)) (node (lf 8658067569) (lf 1044936275599491114) (lf 8658067569) (lf 8658067569))) (node (node (lf 84122774184073) (lf 117657408552976) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581121) (lf 1080987069562355808) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860044900) (lf 122609640079442) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309861) (lf 127550597431384) (lf 3309861) (lf 3309861))) (node (node (lf 1269911) (lf 864776894657396764) (lf 1269911) (lf 1269911)) (node (lf 8634058124478226456770) (lf 891787499385962504) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7986896947) (lf 7305712368694143107080) (lf 7986896947) (lf 7986896947)) (lf 3162451)))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 6510092321) (lf 9298023790048298139676) (lf 6510092321) (lf 6510092321)) (node (lf 13893197967) (lf 105013292728332) (lf 13893197967) (lf 13893197967)) (node (lf 13724918087124272316468) (lf 9003056017858387312648) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 2885787659) (lf 1116982327450206224) (lf 2885787659) (lf 2885787659)) (node (lf 1974465) (lf 11677368366) (lf 1974465) (lf 1974465)) (node (lf 104576584825608357357961242) (lf 1004413778718703654) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 801731996492840998) (lf 16846250171) (lf 16846250171))) (node (node (lf 29139004497941) (lf 1135024764781297750) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524816023605) (lf 119859250413626) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990887) (lf 909834883244310596) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 9002902918560800620594) (lf 3219847) (lf 3219847))) (node (node (lf 6107389979) (lf 1116976278524985368) (lf 6107389979) (lf 6107389979)) (node (lf 178125514752004) (lf 138552827412566) (lf 178125514752004) (lf 178125514752004)) (node (lf 7181262891) (lf 1044957723861254236) (lf 7181262891) (lf 7181262891)) (lf 3162419))) (node (node (node (lf 1409392645) (lf 3342697) (lf 1409392645) (lf 1409392645)) (node (lf 160535408967684) (lf 864786790262095912) (lf 160535408967684) (lf 160535408967684)) (node (lf 63228026216531) (lf 111057050353676) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986667575) (lf 1044932977064558604) (lf 7986667575) (lf 7986667575))) (node (node (lf 1171471) (lf 11678277678) (lf 1171471) (lf 1171471)) (node (lf 1089973376620322978) (lf 138550143057966) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725987057693) (lf 122608700391466) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606975708) (lf 8117396146029278461990) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1677910023) (lf 819734300642836496) (lf 1677910023) (lf 1677910023)) (node (lf 136352328261784) (lf 131954281152576) (lf 136352328261784) (lf 136352328261784)) (node (lf 827461) (lf 1098986069003329604) (lf 827461) (lf 827461)) (node (lf 3244301) (lf 9002902921859335503928) (lf 3244301) (lf 3244301))) (node (node (lf 51129237020685) (lf 105563317338136) (lf 51129237020685) (lf 51129237020685)) (node (lf 14430036103) (lf 9298240000213807661152) (lf 14430036103) (lf 14430036103)) (node (lf 7449731119) (lf 882780298318807048) (lf 7449731119) (lf 7449731119)) (lf 3408193))) (node (node (node (lf 4764917767) (lf 3195253) (lf 4764917767) (lf 4764917767)) (node (lf 1035927981061849222) (lf 112162668757032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1089990970752647314) (lf 860278798225293332) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66527500640313) (lf 8117315071340380995604) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7600842263877932630150) (lf 1116992774085738550) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65424767508531) (lf 138552156323892) (lf 65424767508531) (lf 65424767508531)) (node (lf 1135028616763637916) (lf 1004418177570586674) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2056439) (lf 1098969576328855590) (lf 2056439) (lf 2056439))) (node (node (lf 48929945346069) (lf 8043645186436697161744) (lf 48929945346069) (lf 48929945346069)) (node (lf 16980123805) (lf 14631403610) (lf 16980123805) (lf 16980123805)) (node (lf 16040911047) (lf 1004418179181199434) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 891820484265033796) (lf 3391773) (lf 3391773))) (node (node (lf 221207) (lf 136349643374616) (lf 221207) (lf 221207)) (node (lf 12175328519692063694914) (lf 105012487602184) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1657395039200723048) (lf 747672310840082440) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3293511))) (node (node (node (lf 13745036271621) (lf 3359103) (lf 13745036271621) (lf 13745036271621)) (node (lf 1342130966160039946) (lf 138552156323880) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1108007568553853078) (lf 1004423673115541524) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1121531563521933496) (lf 7231952420594004721684) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5570453523) (lf 123158993854560) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 9150449851752004452406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450662432) (lf 1004413779926663224) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658034785) (lf 120952453791786) (lf 8658034785) (lf 8658034785))) (node (node (lf 101715631349909) (lf 136349106503696) (lf 101715631349909) (lf 101715631349909)) (node (lf 1441222253865320480) (lf 1135043459230433400) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 13282196226605860028456) (lf 1044957723190165586) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3309863)) (node (node (lf 1237135) (lf 963856087935942684) (lf 1237135) (lf 1237135)) (node (lf 8634058124478159274122) (lf 1004413776705437704) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 111830139851395719213236274) (lf 7453313342881852227592) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3490135)))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 1138823) (lf 1138823)) (node (lf 15100813469) (lf 981896879422521372) (lf 15100813469) (lf 15100813469)) (node (lf 1695949) (lf 91265840758796) (lf 1695949) (lf 1695949)) (node (lf 1135043461982863588) (lf 828743699054886924) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 2885902347) (lf 112163273506840) (lf 2885902347) (lf 2885902347)) (node (lf 1466419) (lf 8043645202929371578414) (lf 1466419) (lf 1466419)) (node (lf 138003407855819) (lf 1004423674323501094) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084845) (lf 1044926379994726438) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10182836929063844724740) (lf 1117024659922944112) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35737953443865) (lf 927853686309896256) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990819) (lf 1004418178778546244) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 9003056040948131495986) (lf 3293443) (lf 3293443))) (node (node (lf 14698127515) (lf 864774695634239512) (lf 14698127515) (lf 14698127515)) (node (lf 15369609413) (lf 138553095848026) (lf 15369609413) (lf 15369609413)) (node (lf 68727060930667) (lf 1099000919389798492) (lf 68727060930667) (lf 68727060930667)) (lf 3359031))) (node (node (node (lf 4630683653) (lf 3309933) (lf 4630683653) (lf 4630683653)) (node (lf 56628003282983) (lf 100059182432296) (lf 56628003282983) (lf 56628003282983)) (node (lf 12470512453668972421186) (lf 12818513932) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130743) (lf 101160975794188) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301739535) (lf 105564055535668) (lf 5301739535) (lf 5301739535)) (node (lf 3825639475) (lf 1116992771199516724) (lf 3825639475) (lf 3825639475)) (node (lf 1567320846489067548) (lf 14965997610) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 1007727) (lf 882796792335859750) (lf 1007727) (lf 1007727))) (node (node (lf 5838921751) (lf 9664004112) (lf 5838921751) (lf 5838921751)) (node (lf 11585104751532957909018) (lf 8265105220901695832128) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 134155989721284) (lf 945864779774967878) (lf 134155989721284) (lf 134155989721284)) (node (lf 3408145) (lf 8117513249515194957880) (lf 3408145) (lf 3408145))) (node (node (lf 10537361557) (lf 9150449835259330035736) (lf 10537361557) (lf 10537361557)) (node (lf 13356277897) (lf 122608834625599) (lf 13356277897) (lf 13356277897)) (node (lf 16175194287) (lf 666607514460258312) (lf 16175194287) (lf 16175194287)) (lf 3522881))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (node (lf 7046766631) (lf 112163071459368) (lf 7046766631) (lf 7046766631)) (node (lf 65426915254355) (lf 1004403881905946644) (lf 65426915254355) (lf 65426915254355)) (node (lf 113643749955258445145505848) (lf 801722100888190996) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10035172900632860393480) (lf 927847081589628992) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93696104730989123407855638) (lf 14630469684) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778331) (lf 1004423675128807474) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 1098969576329019430) (lf 2023663) (lf 2023663))) (node (node (lf 48929945329673) (lf 927853683088670736) (lf 48929945329673) (lf 48929945329673)) (node (lf 532543) (lf 16913105020) (lf 532543) (lf 532543)) (node (lf 15503777959) (lf 1004423676739420234) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 1044942872938086468) (lf 3359007) (lf 3359007))) (node (node (lf 778263) (lf 8855401009271242670104) (lf 778263) (lf 778263)) (node (lf 99740291233317385788735498) (lf 1004400582565707784) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17248952553) (lf 9002758780282980319240) (lf 17248952553) (lf 17248952553)) (lf 3244363))) (node (node (node (lf 9739988966106397196292) (lf 3506559) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 25841409253391) (lf 14362001448) (lf 25841409253391) (lf 25841409253391)) (node (lf 66526426882073) (lf 81371108990996) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389615731) (lf 828743702544842772) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161191059) (lf 1117005968225271886) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558581) (lf 8265069186607118663734) (lf 35737953558581) (lf 35737953558581)) (node (lf 876645) (lf 122607895248952) (lf 876645) (lf 876645)) (node (lf 8657838145) (lf 7305739413381651562546) (lf 8657838145) (lf 8657838145))) (node (node (lf 720660063086346376) (lf 702645107438092312) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 2105537) (lf 131955220676686) (lf 2105537) (lf 2105537)) (node (lf 136905372803301) (lf 120959097602136) (lf 136905372803301) (lf 136905372803301)) (lf 3506473)) (node (node (lf 1826959) (lf 95667980976156) (lf 1826959) (lf 1826959)) (node (lf 14832738501) (lf 122604674023432) (lf 14832738501) (lf 14832738501)) (node (lf 16443662515) (lf 8560117987306438590472) (lf 16443662515) (lf 16443662515)) (lf 3277145)))) (node (node (node (node (lf 1335435) (lf 3195235) (lf 1335435) (lf 1335435)) (node (lf 15101075617) (lf 7896134290838605381660) (lf 15101075617) (lf 15101075617)) (node (lf 1843405) (lf 122607492284428) (lf 1843405) (lf 1843405)) (node (lf 138554908754148) (lf 801731996492808204) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 111061010333835) (lf 10940022812) (lf 111061010333835) (lf 111061010333835)) (node (lf 63225878454323) (lf 1117004869451841582) (lf 63225878454323) (lf 63225878454323)) (node (lf 8191345281055680184474) (lf 122606687453222) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025499227619420) (lf 8117369124431514189862) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 86321931657349) (lf 7895891089861657165840) (lf 86321931657349) (lf 86321931657349)) (node (lf 106115288719513) (lf 1117004870659801152) (lf 106115288719513) (lf 106115288719513)) (node (lf 7852597349) (lf 1004423676336767044) (lf 7852597349) (lf 7852597349)) (node (lf 3457287) (lf 7748515317645549535288) (lf 3457287) (lf 3457287))) (node (node (lf 14698111115) (lf 1008889885857579032) (lf 14698111115) (lf 14698111115)) (node (lf 47834057990151) (lf 136355548954736) (lf 47834057990151) (lf 47834057990151)) (node (lf 1639378441399517284) (lf 1099005865245966440) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3522871))) (node (node (node (lf 107762072748165) (lf 3408241) (lf 107762072748165) (lf 107762072748165)) (node (lf 10847144907794660253702) (lf 123151745187880) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 102158438020456222074355730) (lf 122610311200780) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781943) (lf 1098979471933243404) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956875) (lf 117658683621428) (lf 9731956875) (lf 9731956875)) (node (lf 64324987412501) (lf 112163071459380) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733389981) (lf 14966161450) (lf 121510733389981) (lf 121510733389981)) (node (lf 909407) (lf 9002893904764476096550) (lf 909407) (lf 909407))) (node (node (lf 14429659287) (lf 100065222246416) (lf 14429659287) (lf 14429659287)) (node (lf 16845856923) (lf 9298167925027583557696) (lf 16845856923) (lf 16845856923)) (node (lf 7047274535) (lf 990900776048754758) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 101162318233656) (lf 3522833) (lf 3522833))) (node (node (lf 121506840682645) (lf 1008918476918358040) (lf 121506840682645) (lf 121506840682645)) (node (lf 1908933) (lf 134155384815679) (lf 1908933) (lf 1908933)) (node (lf 16040911023) (lf 666607517547266056) (lf 16040911023) (lf 16040911023)) (lf 3227973))) (node (node (node (lf 13355835527) (lf 3506553) (lf 13355835527) (lf 13355835527)) (node (lf 7046897705) (lf 1008911876090232872) (lf 7046897705) (lf 7046897705)) (node (lf 65426781003847) (lf 891794096455729172) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775456441) (lf 1098959680723828756) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1224996691971768328) (lf 1008911876090257472) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135802102669491) (lf 16912449588) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827035) (lf 1098976173398417458) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 882806686598234154) (lf 1958079) (lf 1958079))) (node (node (lf 84628054144109948558278664) (lf 1080976070419546128) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1581247) (lf 1117010369023246422) (lf 1581247) (lf 1581247)) (node (lf 62129454243881) (lf 122609103372362) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178789) (lf 1098987168515063878) (lf 3178789) (lf 3178789))) (node (node (lf 1319063) (lf 9150666008041444212760) (lf 1319063) (lf 1319063)) (node (lf 120410282221707) (lf 882810539452432392) (lf 120410282221707) (lf 120410282221707)) (node (lf 8255348851) (lf 1044909887320309768) (lf 8255348851) (lf 8255348851)) (lf 3359055))) (node (node (node (lf 84122371432583) (lf 819744752043212816) (lf 84122371432583) (lf 84122371432583)) (node (lf 16040452263) (lf 16643981352) (lf 16040452263) (lf 16040452263)) (node (lf 1549304248486510616) (lf 122606686912550) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 8255266875) (lf 9002893894868871446548) (lf 8255266875) (lf 8255266875))) (node (node (lf 14161240211) (lf 14631067738) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558569) (lf 131953610063926) (lf 35737953558569) (lf 35737953558569)) (node (lf 942187) (lf 122607895412792) (lf 942187) (lf 942187)) (node (lf 17249018097) (lf 8560118010396182773810) (lf 17249018097) (lf 17249018097))) (node (node (lf 828750302635262088) (lf 7895909108658213191704) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 614467) (lf 8265105228598277226574) (lf 614467) (lf 614467)) (node (lf 1117024664621465828) (lf 127550328922200) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3309867)) (node (node (lf 2214830097) (lf 100066027552796) (lf 2214830097) (lf 2214830097)) (node (lf 43435743043599) (lf 1044909887320743944) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315699) (lf 882780301003620360) (lf 16846315699) (lf 16846315699)) (lf 3440987))))) (node (node (node (node (node (lf 155659) (lf 3277149) (lf 155659) (lf 155659)) (node (lf 6509830169) (lf 8265006121918684200988) (lf 6509830169) (lf 6509830169)) (node (lf 100949364644899552838074382) (lf 1098983321566609416) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727329415221) (lf 1098953083654438920) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1138699) (lf 13087408144) (lf 1138699) (lf 1138699)) (node (lf 1974447) (lf 1117015860944044072) (lf 1974447) (lf 1974447)) (node (lf 67626072694859) (lf 882796792805621798) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846315739) (lf 1044916484659019796) (lf 16846315739) (lf 16846315739))) (node (node (lf 29138736029715) (lf 16107044931) (lf 29138736029715) (lf 29138736029715)) (node (lf 66524279136281) (lf 8043645209526441345082) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876163) (lf 891820491177246788) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 8560172053591711318066) (lf 3162371) (lf 3162371))) (node (node (lf 3959644179) (lf 112160386908184) (lf 3959644179) (lf 3959644179)) (node (lf 1728707) (lf 123159664394326) (lf 1728707) (lf 1728707)) (node (lf 7449960523) (lf 134153237332056) (lf 7449960523) (lf 7449960523)) (lf 3457327))) (node (node (node (lf 1409359877) (lf 3211625) (lf 1409359877) (lf 1409359877)) (node (lf 6778429481) (lf 131951865233436) (lf 6778429481) (lf 6778429481)) (node (lf 1974417) (lf 122608700391436) (lf 1974417) (lf 1974417)) (node (lf 8121147447) (lf 101158828195852) (lf 8121147447) (lf 8121147447))) (node (node (lf 1206980094371930122) (lf 123151745310760) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 11289920815357093109778) (lf 117659421818926) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 68725987057755) (lf 122607894986794) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050869) (lf 7305739406784581795878) (lf 17249050869) (lf 17249050869))) (node (node (lf 85772108734596) (lf 85771570872336) (lf 85772108734596) (lf 85772108734596)) (node (lf 136352328261814) (lf 117660629778496) (lf 136352328261814) (lf 136352328261814)) (node (lf 893029) (lf 107759388057668) (lf 893029) (lf 893029)) (node (lf 3293449) (lf 9002893914660080746552) (lf 3293449) (lf 3293449))) (node (node (lf 51129237069845) (lf 102264782405656) (lf 51129237069845) (lf 51129237069845)) (node (lf 98531217821735768159698950) (lf 8855446079352376918102) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211023) (lf 666607512983797768) (lf 7584211023) (lf 7584211023)) (lf 3522875))) (node (node (node (lf 4764803079) (lf 3539313) (lf 4764803079) (lf 4764803079)) (node (lf 819750800901554310) (lf 1116992771199516712) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1089990970954113218) (lf 134153237331980) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528306077753) (lf 6789149498030877360148) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745222791) (lf 12215148598) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 1671220) (lf 1499191) (lf 1499191)) (node (lf 1008927827197264028) (lf 1004410480989077554) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2105583) (lf 9002956955159259398182) (lf 2105583) (lf 2105583))) (node (node (lf 14429905047) (lf 7600923328666862616592) (lf 14429905047) (lf 14429905047)) (node (lf 16980074653) (lf 1008919579919646798) (lf 16980074653) (lf 16980074653)) (node (lf 16577798375) (lf 122608834936902) (lf 16577798375) (lf 16577798375)) (node (lf 3326229) (lf 1044936275868319800) (lf 3326229) (lf 3326229))) (node (node (lf 270359) (lf 119856968712216) (lf 270359) (lf 270359)) (node (lf 1663051) (lf 1004384089891045384) (lf 1663051) (lf 1663051)) (node (lf 70926084186217) (lf 6567788562548890320904) (lf 70926084186217) (lf 70926084186217)) (lf 3211591))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 58827831894059) (lf 119860458373160) (lf 58827831894059) (lf 58827831894059)) (node (lf 1108007568553951430) (lf 105013293285396) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315284712) (lf 8560090972305744085012) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3422724115) (lf 1671331) (lf 3422724115) (lf 3422724115)) (node (lf 135801968320663) (lf 918839889314185270) (lf 135801968320663) (lf 135801968320663)) (node (lf 12986944728738600517664) (lf 882806688410271800) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8658067553) (lf 101162317971498) (lf 8658067553) (lf 8658067553))) (node (node (lf 101715094462613) (lf 119856431841296) (lf 101715094462613) (lf 101715094462613)) (node (lf 1441187619047669792) (lf 1117015866581385312) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 108807751488355205487820840) (lf 990907373118521426) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326245) (lf 1099005860212703320) (lf 3326245) (lf 3326245))) (node (node (lf 1269903) (lf 112160655343644) (lf 1269903) (lf 1269903)) (node (lf 8043708269824413548682) (lf 1004411577682149384) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8255332435) (lf 9002812823478508863496) (lf 8255332435) (lf 8255332435)) (lf 3277139)))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 1138821) (lf 1138821)) (node (lf 10805813401) (lf 927853683893977116) (lf 10805813401) (lf 10805813401)) (node (lf 16040714439) (lf 81370235961356) (lf 16040714439) (lf 16040714439)) (node (lf 13724936101522781798452) (lf 1098953083654602760) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5033271307) (lf 89620398637080) (lf 5033271307) (lf 5033271307)) (node (lf 1974417) (lf 102266258800686) (lf 1974417) (lf 1974417)) (node (lf 104576584825608357357895706) (lf 945860936248999974) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 828753594659717158) (lf 16846119099) (lf 16846119099))) (node (node (lf 29138736029701) (lf 1008926169741606979) (lf 29138736029701) (lf 29138736029701)) (node (lf 31339638497305) (lf 123157785346106) (lf 31339638497305) (lf 31339638497305)) (node (lf 1892515) (lf 1004413780731969604) (lf 1892515) (lf 1892515)) (node (lf 3227907) (lf 990889780731117618) (lf 3227907) (lf 3227907))) (node (node (lf 10537361555) (lf 1134990677302902808) (lf 10537361555) (lf 10537361555)) (node (lf 1459221259480481796) (lf 123159932829786) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943819) (lf 120953527591004) (lf 16040943819) (lf 16040943819)) (lf 3309875))) (node (node (node (lf 106501) (lf 3178861) (lf 106501) (lf 106501)) (node (lf 1368103) (lf 11677319208) (lf 1368103) (lf 1368103)) (node (lf 50033618214931) (lf 122609103093772) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130803) (lf 1098976173398310924) (lf 16712130803) (lf 16712130803))) (node (node (lf 1140973579) (lf 13087653934) (lf 1140973579) (lf 1140973579)) (node (lf 1089971177395601554) (lf 837769590141796404) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1567320846489067610) (lf 122608834625578) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1056891) (lf 8560118003799113007142) (lf 1056891) (lf 1056891))) (node (node (lf 3691192343) (lf 837748699420753936) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 136352327729216) (lf 1531963) (lf 1531963)) (node (lf 16443580645) (lf 1099000917779185732) (lf 16443580645) (lf 16443580645)) (node (lf 3293453) (lf 909828285704781880) (lf 3293453) (lf 3293453))) (node (node (lf 10477894764999764770828) (lf 7896071238244798824472) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8486466157489704943750) (lf 12818571276) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194347) (lf 1044909887320064008) (lf 16175194347) (lf 16175194347)) (lf 3440961))) (node (node (node (lf 4765048839) (lf 3277173) (lf 4765048839) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 12482723880) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8929206034056095482002) (lf 1004393986301149204) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950943288) (lf 8560036929110215540756) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1187857) (lf 12483584058) (lf 1187857) (lf 1187857)) (node (lf 65424767508503) (lf 13825065012) (lf 65424767508503) (lf 65424767508503)) (node (lf 1135030266232406172) (lf 105015306551346) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2056431) (lf 8560280133385698639910) (lf 2056431) (lf 2056431))) (node (node (lf 48929945346057) (lf 8265006115321614434320) (lf 48929945346057) (lf 48929945346057)) (node (lf 2072733) (lf 15034056800) (lf 2072733) (lf 2072733)) (node (lf 16040911015) (lf 111057050468426) (lf 16040911015) (lf 16040911015)) (node (lf 3473693) (lf 9002902928456405270596) (lf 3473693) (lf 3473693))) (node (node (lf 221199) (lf 138548666662936) (lf 221199) (lf 221199)) (node (lf 12175256455500754599946) (lf 122604673646600) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194345) (lf 8117315064743311228936) (lf 16175194345) (lf 16175194345)) (lf 3342663))) (node (node (node (lf 22541129293829) (lf 3383707) (lf 22541129293829) (lf 22541129293829)) (node (lf 1342130966965346314) (lf 13825065000) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 9076798001593970114710) (lf 1044940126843371540) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315186360) (lf 7305739396888977145876) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10134659219) (lf 13825761358) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 13691699254) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17248821469) (lf 1004418177973239864) (lf 17248821469) (lf 17248821469)) (node (lf 8658034753) (lf 7248478250) (lf 8658034753) (lf 8658034753))) (node (node (lf 101715094446217) (lf 138548129792016) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581241) (lf 117661569302606) (lf 1581241) (lf 1581241)) (node (lf 136905372803303) (lf 115455969452114) (lf 136905372803303) (lf 136905372803303)) (lf 3326247)) (node (node (lf 1564823) (lf 981870486713860124) (lf 1564823) (lf 1564823)) (node (lf 13758980293) (lf 945830694914506760) (lf 13758980293) (lf 13758980293)) (node (lf 16577896691) (lf 7748461248061741924360) (lf 16577896691) (lf 16577896691)) (lf 3178841)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 10805780625) (lf 1008918477186793500) (lf 10805780625) (lf 10805780625)) (node (lf 1843407) (lf 122606686879756) (lf 1843407) (lf 1843407)) (node (lf 1135043461982863588) (lf 882786895388639244) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5033517067) (lf 1008895936929988632) (lf 5033517067) (lf 5033517067)) (node (lf 32439284441139) (lf 927853685101936686) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410684874907) (lf 1044940128051331110) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366109) (lf 1098969576328478758) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10182836931262867980292) (lf 5756068777307456864272) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524816023593) (lf 13691781184) (lf 66524816023593) (lf 66524816023593)) (node (lf 8929278100447367282850) (lf 107758515585092) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 1098976173398786098) (lf 3318163) (lf 3318163))) (node (node (lf 12550627475) (lf 112160387006488) (lf 12550627475) (lf 12550627475)) (node (lf 13758931077) (lf 131956428636256) (lf 13758931077) (lf 13758931077)) (node (lf 68727060930661) (lf 127556167499880) (lf 68727060930661) (lf 68727060930661)) (lf 3408183))) (node (node (node (lf 565253) (lf 3342701) (lf 565253) (lf 565253)) (node (lf 30239724199943) (lf 105557411659816) (lf 30239724199943) (lf 30239724199943)) (node (lf 12470404365078690807826) (lf 6376062988) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880279) (lf 990893079265738764) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301723147) (lf 13691543604) (lf 5301723147) (lf 5301723147)) (node (lf 31339638579221) (lf 864793387331960884) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709890977997) (lf 122610311200810) (lf 123709890977997) (lf 123709890977997)) (node (lf 1007711) (lf 8117450189224807006246) (lf 1007711) (lf 1007711))) (node (node (lf 10268893331) (lf 1008885487810969616) (lf 10268893331) (lf 10268893331)) (node (lf 11585104751532957843482) (lf 8855419045659984740416) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1892455) (lf 1004418178912763974) (lf 1892455) (lf 1892455)) (node (lf 3440913) (lf 9002956965054864048184) (lf 3440913) (lf 3440913))) (node (node (lf 121506572230805) (lf 9298023787849274884120) (lf 121506572230805) (lf 121506572230805)) (node (lf 1908935) (lf 122609640030271) (lf 1908935) (lf 1908935)) (node (lf 16040943823) (lf 6567707497755597504520) (lf 16040943823) (lf 16040943823)) (lf 3547567))) (node (node (node (lf 11208302727) (lf 3375481) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999399) (lf 927847081589604392) (lf 57728185999399) (lf 57728185999399)) (node (lf 48934106587159) (lf 882810540257738772) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955257345633878072) (lf 828743699055067156) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1224988445433233416) (lf 12886237248) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93696104730989123407757334) (lf 15033172020) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778327) (lf 1044940128856637490) (lf 778327) (lf 778327)) (node (lf 2023647) (lf 828760191729549354) (lf 2023647) (lf 2023647))) (node (node (lf 48932092846101) (lf 13691387920) (lf 48932092846101) (lf 48932092846101)) (node (lf 516155) (lf 981902380201885782) (lf 516155) (lf 516155)) (node (lf 9076870068535266164902) (lf 1044946171204460618) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473695) (lf 9003056050843736145988) (lf 3473695) (lf 3473695))) (node (node (lf 778255) (lf 9298122867041077215256) (lf 778255) (lf 778255)) (node (lf 120410416455883) (lf 828737102455177224) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974505) (lf 801715503818424328) (lf 1974505) (lf 1974505)) (lf 3260747))) (node (node (node (lf 9740061023700435124228) (lf 3539327) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11142328850567594852366) (lf 14630469672) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 66526963769369) (lf 122605479493652) (lf 66526963769369) (lf 66526963769369)) (node (lf 8389615707) (lf 9002839851673342902292) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013723795) (lf 1135020366734786638) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813353) (lf 117659958689846) (lf 31339772813353) (lf 31339772813353)) (node (lf 876647) (lf 1004423675531460664) (lf 876647) (lf 876647)) (node (lf 17249050873) (lf 7748461271151486107698) (lf 17249050873) (lf 17249050873))) (node (node (lf 828750302635278484) (lf 7084252369413516525592) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953526433) (lf 136353267253326) (lf 12953526433) (lf 12953526433)) (node (lf 16175145189) (lf 120952655151192) (lf 16175145189) (lf 16175145189)) (lf 3162411)) (node (node (lf 8191210140627507527822) (lf 819740897712701468) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120960038027460) (lf 990866691188293640) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577880275) (lf 828737105475076104) (lf 16577880275) (lf 16577880275)) (lf 3293529)))) (node (node (node (node (lf 1335443) (lf 3228003) (lf 1335443) (lf 1335443)) (node (lf 8265006124671490523280) (lf 8265069172313467502620) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1974477) (lf 105015708942348) (lf 1974477) (lf 1974477)) (node (lf 138555110105316) (lf 828753594659684364) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 15944059559947) (lf 1008892084880957468) (lf 15944059559947) (lf 15944059559947)) (node (lf 32439284424723) (lf 113261375242286) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956933029675162) (lf 1098983323579875366) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227553884) (lf 8560090982201348735014) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 702645114753925252) (lf 8043465042451602014224) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 136902151184567) (lf 113262583201856) (lf 136902151184567) (lf 136902151184567)) (node (lf 7047258181) (lf 1044942878508122180) (lf 7047258181) (lf 7047258181)) (node (lf 3178761) (lf 882806687940509752) (lf 3178761) (lf 3178761))) (node (node (lf 14698373275) (lf 1116976278525083672) (lf 14698373275) (lf 14698373275)) (node (lf 12027736550504854511682) (lf 138554572243056) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1639378441600868452) (lf 1099005860212703327) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3359035))) (node (node (node (lf 1105927) (lf 3441009) (lf 1105927) (lf 1105927)) (node (lf 10847144912192706764806) (lf 138546787024936) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 133605361377491) (lf 127556167467020) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577650871) (lf 1044942872669356044) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956871) (lf 123156241842228) (lf 9731956871) (lf 9731956871)) (node (lf 3825639445) (lf 12885426228) (lf 3825639445) (lf 3825639445)) (node (lf 139103053766813) (lf 134155384815658) (lf 139103053766813) (lf 139103053766813)) (node (lf 909375) (lf 891803992932794406) (lf 909375) (lf 909375))) (node (node (lf 12282159251) (lf 7896026197850478526480) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998078618) (lf 9298239982621621616704) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7449927751) (lf 1004423676470984774) (lf 7449927751) (lf 7449927751)) (node (lf 3178773) (lf 1098979471933505592) (lf 3178773) (lf 3178773))) (node (node (lf 14832378013) (lf 1117004867975446552) (lf 14832378013) (lf 14832378013)) (node (lf 1613961) (lf 105012487356424) (lf 1613961) (lf 1613961)) (node (lf 16040714415) (lf 8559955857719852957704) (lf 16040714415) (lf 16040714415)) (lf 3260741))) (node (node (node (lf 11208417415) (lf 3539321) (lf 11208417415) (lf 11208417415)) (node (lf 7046766601) (lf 1116998268757737512) (lf 7046766601) (lf 7046766601)) (node (lf 47834326425623) (lf 1004411578487455764) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956283625) (lf 6789203541226405904404) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1187983) (lf 1080969474624847936) (lf 1187983) (lf 1187983)) (node (lf 101717107859607) (lf 1008923970718318644) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827031) (lf 1098976173398679602) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 891813885987192874) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 84628054252200188107210772) (lf 1117004867438575632) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564859) (lf 1135024767532761174) (lf 1564859) (lf 1564859)) (node (lf 66528037642341) (lf 1098989367538212938) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195173) (lf 1098993765584830546) (lf 3195173) (lf 3195173))) (node (node (lf 1319055) (lf 85765396955164) (lf 1319055) (lf 1319055)) (node (lf 129206375243915) (lf 882780300131205128) (lf 129206375243915) (lf 129206375243915)) (node (lf 7852679251) (lf 1098953083654062088) (lf 7852679251) (lf 7852679251)) (lf 3457359))) (node (node (node (lf 10268778631) (lf 864780748316999696) (lf 10268778631) (lf 10268778631)) (node (lf 16040452239) (lf 16912449576) (lf 16040452239) (lf 16040452239)) (node (lf 1549304248956297240) (lf 860285396503117862) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 8255135803) (lf 8560181044298291658772) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161436819) (lf 15033720928) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558553) (lf 138550679928886) (lf 35737953558553) (lf 35737953558553)) (node (lf 13060808272824844976194) (lf 1098979471933300792) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 17249018081) (lf 828760195219259442) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269787) (lf 8264843990133075312664) (lf 1269787) (lf 1269787)) (node (lf 680003) (lf 9298122896727891165262) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 127558314950744) (lf 1925227) (lf 1925227)) (lf 3326251)) (node (node (lf 4362346525) (lf 102265050841116) (lf 4362346525) (lf 4362346525)) (node (lf 12322920488879339946054) (lf 1044957718224109576) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16309182643) (lf 9002893888271801679880) (lf 16309182643) (lf 16309182643)) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p29861 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x83c0b95067870e03d42255065870e112a831c53b008e15ac03c882b90561c9e4058726a0c3085c0bd505f8442152c1244faf8b9a1e067d78780a0bb02cc13c505b8dc6182434e5059933e3e6a82bc51f0ad541560468268a0a716f42dc8516a0a3114c23e4f9b811a09ba207c3c5081e0eba561cf7507892ad628f8390934302347cd499f9f4a1caa4c9c9a11326267c55883191569267e17f83071585264e4d0899f13260c044ca504f8d9a1b0c337504d8dca1a72825c13d08d541261af85f10bea0cfa7cdc37d0b1a3e6c821504780620e4a822c1db03ca05d2821c09704dd0e4e29283929fb714942c28379011a00c47ed47c190161f02820c1db03ca05ea81fc0e900660b0c7e2903d9f8204523a2c80b0e8940ee2ea85d10dbd40e6111813901ee093428682aea06f1aac30c50358f861d1e3d4874695db155457650338b520d6c0598276907b219c434883c86db1b9c1aa820d06d940c6374836aa05f134c37884eaa05b149c2c2808d1fd609b4815cfa50eb91cfe2f080e7022a0a943c6873ea053400c37b86dea04f0e0c27084df075d409632e86650dbd408e04b826c8f1b21843c6502184b6094c752417d8a56149c7ac417982f207740be501f81fe113a16ac35905a9407638487baa03711cc4dc4f6d86aa3db21c7c02b071d40661c1805d01960eba80bc2d915d9405623989cea0270d543788fef1ff240463d5900f90de1e02806c80f201721a43a65009827a05ea803c6f109a6169c20290058b9a3ebc3ee50038d061a0428b50018b1e1702125c22104952bb61108aec9fff16441f483e5003a1a1c28b4ffd8a5e198c2be4ffb8b5217327fcc5a9046209e27f9c4d3041a3db42758ff18f66205640b88149fdf0d6417e8f6c9fdb04ec10c831d02f53fa633f818d06693f662ff80ff055d3f5e27f8fed0b39045e15e80e7022d3cce290822a9067150c02783a48fa3094c3e2c2290e4301dc388c75f0e13218c39045078a0e3cec2988f1f0a5e3cf47eb8e348a0f3fbc6f8825f0052141c79785191e7a160c11487610e2220cc384859c8e2f052c03c47099fde37c412f80290a321f1479e82290ec21c44396875d0e121f442838f2f0e2e3cfc71a86971e721a4c2c1837d011e0f4c054848103463fa23e2c7171fe51dde2ac83c48ce3018c1e2466d8ce21b1433645078eee141c28187c506f20dec78f8f2907de10241f447c58eee3fbc6f885190a0e140c7998f1f07de0fa412f82290eba1c243e28fd89fab3f743b04f338e2e0e247f947779fde37c428c8e35004a3ccc78f837907221ddc79e4fd184be08a23bbc7b90e12206c3e287771fde37c47998f1f06f23b8c043801b0e2e3cfc2c28ff11df23f647ea4f339fde37c471a80251dc6006c38b8f3f0a323cf412f858504521d743b087090e22206c4198ff71e723f44799837f0bbe13fc29d83b11e513f4628385051fa13fde34b859c9feb3eac3dc4ff38ab214d27f8c5090a0a09bc19782b09fdf1c5c2ac83bf0a693fb6417886110353fae017822c9fd30fd42664fe78b0616627f2c37907253f8e2c285989fc30e3c2ce8fdf8f7a3f7642a88328e2f1c5c2998f1f006e0de479e85190a121404114825504be3aac6f8805704963b8c139858507221ee43848e350eee02341364fcf9f9e1dda7ecc3f908123ca429d804707451c5e3b287170f8214cc78f803706f214641c84fd7805e3cfc28c85090a0a0de41c485351fb23f5c7e28ef91ce203cc158832f1dc602342c28fdb84de1ddc38487b907253f661bc85190eca1c5c3e083929faf14642978f3f057608b27eac2950a321424283850119e6178427f853b0a7a3ca47558063075e09347e9c63f028e0bb27e8c49108993f3e43087b89f9b1f44430875c87170de41c54fcb82d605940fb4fc98bfa1a3c1584fc781d2045a7e2c52b058608b27e1c63f028e11aa39ac69d01b6219c43487349f831d8c3a1c8390e853efe3e888610e553ef632c865f0dbd3eee0d680aa9f7304c431281610caa167e3a5881710b9049e342849e8243049c00881208b37152c16f805f049913d62cf84f50b353ede2c1859c9f6b145c2e085f10dbd3e9e07880ef03ed1da62b58fa70ed13ece27085bf08252d761118b5c8edf10544f4471b8e361dba3e6c80b0f993e4e7c987769f631b042e6886d1f5f21bc41d4fad90c21f421ccc38107313eae38487c49f531f147d3c86110493e3e1c08f8e9f4b21843bb4fa3803604927d0c36f06593e7e0008f9d8b0a09b23f3c13d03ed1c4e38987e6904f14ec1d1470d8e1a209a3e3c70d0f8d3e6e1e88f998fb21df27cbc59d1f2b1f447c9c861105d3e4637285cc8ed7218c3b54f8f8a660e627c6c0f302491f6638b87d89f171dac43187789f131bac3284f8790c21da23bdc8550ef53e1629e856a9f0703d40924f8181ba3dfe409873990861ce27bec141028a008209fc143027e00827bdc139026e00827bcc0b301b52bb6031824c948f0d541b6461f81e60aba30cc61f0a0a18624d2c9a5061a0bd41848a46934b269457682f714bd269617d8311148126864d28f7906260bec4d04f79934a2bb417c89b4934b0c3417a830b13493dde4b6896908e225927bac415075d2d7607985f5055d26fe4df8b6708e62d727b9c20f027605ea7b8c05b00be07da1c6c37907193dbe0148033005e369a7b6c20d06d5) (ReplayFast.packedGroup 6 0x445e8078732a22b04fc17751138176101234fc1ff095a408a315c181036116ae33c818306ae12b4373820109a62034407879f2016212419b8335036206cc34f869d156a02342c285e101ce16644178fa50f1a1d6c13682a50c5616ac40e511182760bb2887c3c721a7169c869510d8166442e52390dd01b144262d49107a1ca441686585caa20706342475101838205e486ad0d502e943fe0ef81ed02e943f609d82eea1f7152c87cc057049543de2a5824aa1eb065425050f38b4e100a878c0b50b4e036c12f85cca1df149c876d0b121d73f542ce50e983a6056a873c19f0d1e1282872c1ff21c71bcc52350e1816a291c86fc0db21bb1cec3d950db8dea291a86cd00d0365408e37a9022a1af05e486ac13b064d434e05a8402a1a321042e650cf830606ca866c6850941432e3da8846a193430427650c78e961eca862c5a70b99430e27590c1902a211285fc7dd0e6542f62d68278a177152c83750b981b63f842e6474f8e721d3a852c7130f7d426633b848ca0f307b40bd505d9092203a81cd0b520633dfc06d5023948e1ecc40a84ea9fff3f943e0875680ab014c02a81f69fef1c543ab4ff383a6036a7c0cf8121693fbe0ec881e9fc31cf442348518a5221427e2c3a908d93eee05a80da9f731e9c40c4f7981fe17fc1584f75801a005c0924ab58d3a148c34f4877870a41e243ac3791fc121ce11090a48fa300a43e8487188ea3ee2437c221213121b60168fba90d3148c7fb486786aa3fca431c02b156921861ad905c90b704ec81c485586aa40c21c9c37907250e3e1bc838e909f1634811482786f6209a421c0331f89205e37a8fee90170e147ff4117806a045a13bc35b04ed0f561be83d48fff08247bc44eb89a613aa1cfc37b073d0e961bd83a485af0d6416b427986b609e21e8c37d07a10b4e1ac82d285a30d64168433386ae0cca1b5c35506d50da61aa836886cf0d541b347b787063dd221cc37f08710e861bd83a087470dec1d143a786f60e9a21ac37f086910f61bf843c886f0dfc21b448b89aa122a247c4d5091d100e26c84028e3b1edc38e47b58f6e1ed23d3c7b70f4d1e763db879c8f171edc3c5473d8f6e1cf20ecc81703b11d4640b87508fc3205c3f047a9902e1ffa39dc8170e751d2e40b874a80171ea400547678f521d9a398c7a90e611ca63d487288e2b202c38a47f790161fda397c80b0e5d1fa640587e880a3210c0284841908621023efc8430fbd1e1e42187868ee7210c3b9479390b61e4a424c86910cd1fee43487fa8f4321a43d0481d90de207238cc86f0e311fe643787f88fbb21bc3ee479f90de1e7a3cac86f0f2920e641c884e900f20e440347f590721fd2402c85510091f5642a87d48e5b215439647f190c61fc23adc8610eb51c1e43087068fcb21843f246c190e61b02411c8770d81208643886c0903f21d4360481d90da1b022f6c8490bd913fe40f84fe9037207427f475b903613fa3acc82309fd1d5e41084fe83b31d640ec47558eae076238ec75b03b11c663aa81d880a31c74028400b8e32002a38ac71500151c3e387800a8e171c2c00547078e0e002a3a6c20109a613ac40788690e9a060c0d888670cf21a74406886f0f3e0af419a50b780760e62198c35706610cd61ab8334866f0d5c19b448d89aa1232230c4d708c1100626c8400880f136420343ff89b20ffa202c4d908090f3e1be83ce87a70df41e943cd86fa0f3221dc37f087513a626984e889cf134c273508f841a423a093c4dd024d41d626d9074a0df0884837504b89be412a839c38720e5405e2aa9016a16b082c81750b38dea3db2821c58d2085407e2ff901ea163149c7f54fc984463f227f4c3571fd120ce1bd883285030d8c140441389c2104a24dc4dd09350fb61c283ec87cf0e141f343e5870a0f9230fc2230c3d0bae1b082ea85df0d8417742f186c20bc2223c387088d0cfe1af833e849b0884126424984420922127c221049d0aae11182aa855f088c157444f870e113a224c3870891091e110824688df137c237446d89be11b2235c4df08d50ba61b082e885db0d8417642b384460aca156c22305590ac611182b0875f0e0c1d743e9870a0fa21f5c38507d511361c3844c88cf137c233446989be11a2278c4db09e1128e26e84a2893f137424f449d89ba1272250c4dd094142561c19094a1230c84848506d870e41b27e1c4df1f853f661118fd89fa70d847e9459b8442166a857c03b1f1d42b643488670d3942ae0e08120a153057c853c8110e93216c3a450a595da09342a583c4a14700d47f250a18a5e15f484fc50d0c2d1dc642d87708fdb205c3f6479990b61e6284ec05b03ed21463068fe50f82214284dc0e70721426602d90930495425e10d817a8ce3015c338509580c615541d75093818e030c010509186c218d409d82eca11f134c37a84e888970e1c225508d827a41f2845c1ff2113060c0d84753840220640d887b70ea513b626984ec8b5f16c42d78516a10f0d8409d82e8a10b204442cc85b10b1420e2a5857ca103015c01c8084a0ff1b1436686ac87230de401a8115206a0e42225c5ff089541f626f863b075611b283dc21b02ed112e07f844aa0f30f1420483aea0ef136c10d86fb09e141d610d84f08eff1ea43bf507381ea1132838c017010941be02b824ca0db137426f8446a0d7154c2a786dea0d3)) (q (ReplayFast.packedGroup 6 0xd8c91f8501049145be8b7856aa4af44dc2b452558b0a1d6a929c2b91e6549461b0835d1325493e383875d0455493622889bf08e211d44de523fa47e15b2921c51d057a490a925c4390e261f2a924c52122723cca923c711045149163e3870a98ff039c15c8c7ea4871784911524188a60e7a91fc36106c60e640068246a47b0d841b1855500c6093a91dc36106c6417a91cc57b0ccd48de29890b6a46b023c919c7650e5e02a2918c453171548be29d839ea45b025c2c683d2a457023c0545229838606b4512522786f614ec3ad52238c8a1832909c5f30c2948361af8361241703fc2ff82b2a413323c05252078f0e1d5264fc5f50559326e8a080a8992f02340544c8f8e5a1d82641c64515b531fe08a8fc11e6531ee3208328989b14ec609c04707492f262f580ed08711cfe07a81228adb0d7c1b0835d241215b463f82ad1fb2464c90385f5191e31345588a35193e40fc0a58315242515b690486cb06c21b641ae856d193e0aec5588a350e7e320c18b866b15b51cfe1b0920906ba15b464f82bb0bc2482c192832702962f240b78c4d00661cfa5e4c641179200a490f4aaf8c1a20e43b1456da4160d841ae8aaf05720ad46268c83064a0c9c0a5816f0c82198c5e48c9700524834114836306ba15b2557c36124120d8c545835f155e482c6098c9b18f600bc858826704ca1d943b0872f1fba0d7c1ae859d0152486e34981a306a1484e1928c82a423483c193520b8a4e326a904d21124264824290852b241548261b0835d24260c9490d816f189a488c019814b241204543a18763045948962f0860ca4470d7c1b080e301ce0aac63f521b86c20d7490983252422190490481ef06be07845e481750052464c63f921b192e198c64f92218a56178490fc60d10a61d9c116521d87ea42da90dc02906c20d74909832502964844320920906c6148412f8f330adb1d943af87270e1a01ec2b6914f819e453a90cca3b05fa2afa90bc5d70525484e641920906ba484c90881ef0d96078436c866f078605ea90ac5f320e5484e90982fd06062652909c98105fe28da908d20906c20d7456d832719060c041828a36a41f1b2c36c8666a41348249038c7f06be0d841ae82b50572320c6268325064e05bc5e4920d149d481e1af8361240d483612f82bb2417325c3318c9ea4130d7c1b0829718fe481e15691930bea31341618c9ea40b0d841b1920380ae091a900c5a90b95475623a91d4a3ff0d5c33c881ca3fb04d4316829705ea0b5442a87950f5547ee379910b8412442a8fcc03723ef0e2c8fad11b045111be221846e8bf317f42fc51f38d8a11b28bcc55922f20f1289ec0bb227947c609e8174a317073c06d512d894e19dc3738201231644b28cec20b016a467427651ef8052096c29582c100f21c4411551ed808a00ac03c901d071947ae103815f0e92204427651e9833e1a3c24f518d8dce463205fc6ff0cd502f605e80bf0041479e37f91daa3cb43741b551e38306478633c8334a3bf18f417851dd8dce129c27551db842a13c28a8c20b22a1476610584eca3af18b409a82d6a3ab04c43128460a3a71e643d148218f4220828e8c7670eb1473e2568a7ea39b169c2e551cb89562e6a86cd0d909d14726183812f238f189c16b51c5a38a3d1c3248f6aa38b19143268f4aa38711d45c350c58ac643128e0c14708dd447e103911ea37f081c0b051bd8c4a19428ddc477137d46e607e80f903ed46de376820708ee447a8dac2050dd20c2c1b551b3832a0f6c2505185826a46128d8c1bb1f4d46be01d8122a1b7083486d51038cfe440a8d6c5f50c35447640e911ca35702d40fe912d23533dfc06c51a78e2610ea8a3d14701b1469610584d301b61ccc39c871910260534276519fa33e066415551a3808a08fa8cfcfd9233e0ab28d0c201225945de8bb81b09f930ac47e485ff093d467e2fe849ea33b100c8cdc7df102546660e78334a32f0a5c7f45195852e0cd28c4c1352311464e07982aaa323051c236518f827a11b28c6c4e92317417434e518989ae0d5c316829705aa461e3ce8822954b02d40598aa4a30b18b416a518387ba06742505181802e047a8bfc71d0fc545f609a862d1fdd45ee3a881b0a2f3019c06d50bfa17e036a3a7c0db0e9e06c28bbc7510f4945d67f491738f421e0a3a6c4ad0e9945c609e8fc4a2df1c3440d5133880a100c29d913307a545b60c38334a2d702948b4c7310f85459e137804522cb1c543be462b821218aa8b1c70d0f75458601c80550041457e02a8084a2bb1d243d7836aa2b704ec0bb51598a06144430d51578a5e186a3fdc7fb101d455686e90b2a2a7080c03880daa2a302d406c514f8b860a4a8a6d11b1fc9063e0c781910041452e2f99066a29307dc1718280a28f1ce43aa50a780e204c4853511d9076172a853c161223a036a0b1c4ed214e058a8a2c5330c35450e2ce91418e6220da89fc6370dbd44f62d684028bf317e436f513b8b5a09da89cc56b226f1c343af51358f66205427651338fb21d5a898c7070eba08b2897c6d5050144b6256912b8dce13aa894c81310821ce4406900f016616a47fd886104b2036a19bc1830cf20cda3f3c4df0fcd449e42487aca24b047408d8020a24708348115121a192172a88fc4ed214e0582418c70d1061441e3799106a23b1d2439b511b8ece1f0a88ccf7f09d9) (ReplayFast.packedGroup 6 0x366c621904700621f0c39889d30de2028c10089d109d52d0e2e18d9b188600c49464847908e107c4b14b35964e448c5c34b2189be137450ec4a71709275e26f8b8c935f40d408947f188f61fc43dd497d9a86094c84a8c9892c7137c5a5484789b613844b18429108e137c26e8b84908f258c26d84df108e2d624b8d2991ad9211e4be84e112c6020c5ff8971019e0bcc26f8c4316861bc426f85a70b9a211442388150f6a275c27591dd09522d7c4d7834d1425275e37885a70b9a21143f08025039208048038403008e023c03a80a30e5a1c8a4b8c4df16b5258e4b184df1711258e17984df09c20dbc4b886f1166a2c841068f6d0f661ec440a8841143a258c14289d70b99287626e84e109be2dec85a91dd09522dfc1a78a1c966b1bc41b782f30b4e173442387b5135d25c61b784db09be2cd427084db09be2df417992a9084225c2954c6f30b4e0824550d0d106d5275e26f84e10b52169c55049d38de242d44e8d0c10b991c3e396870e904319fc410919693871bcc1b449af89be42cc593497d89be136c4e984dd13a20bcc4e189d5051a26bc37a88670952129c4be834f13ad270e26f84db13a61bc427089c30b4e0bcc2e688470f6a42cc1b789aea1a343443d852a7841a1bd433b84a710aa4a96893869c80f7491c03d52a380ae4a8601c816f253f0384042529d81ea113a56fc47515bd4a6e26f84dd252d4a662f9906ca52f03d42245295870e407a949c2c3045530ae6159095182d4a46515928f894e288a946c5832517149461845e98bd219e41535289a10a1942943c6fd0cdd488e28e92228fd31d143f4811508ea10e2942c54b24cd48fe047923e8f431e8419a4db785760b0c6db5283887200141d2527f8856129493f52818d0a126a93fc49b09062d3293ec75d045149ee4dc8477169d49e63228564a4ef44dc1145275811e0292939c37f01d6022c3835271898a133c937c19509450f46047858307a149b629d8047074549ae3f4877ca4d316147cd526785b209328d1c53d2345499629d856aa4c70b64157503da07a42c28e0c63f2381307e01b822c983700bc0148dac977f0a641b0835d04aa094c192832702de198c5fd42658a5a00dc60d8265056a307c5df91f6983314b401b8228977f0a641b0835d04a60c940b78bbe84cb30641af836115662aec14f8264a41b0d7c1ae81c1241949862f9849120e530366068c22a4bb0a943c6875c981b30340498c1b1832039c15c8264a49f1c643d5426585320d7c1b0836315662aec54682650a5a00dc1bc8231046e493a21dc0ed087548363558350887717ac21d4fc782aa01e242fc7b510bd311e377836a80930244024800a9803140c600471b8e361f0a049c295012614b42958cb898633f947ef8598975f3f9485284388127497c606809318460a6401b8251057e08ac3b28745241a30c4074811502ae30d2049cc2324be49746068037241a2ebc61887a9188e0b0c04988428f530d7c1b08c9e86a7198c19340938bbe03a41bf829906a61d743b287630fca1d1441c843908763f1c08a860d0c1e11d431281310cee12ac0c281fb0dc61954438885d008a1ea40ec87070126123a92fc35f06c2464a92ec35f06c2464c6068c2324ba00dc14c8255229a3cca92ec35f06c20b0c15685f5188d496e1b1835d052549662c28868a47f120c1e94fd59faa166291ec0a909563eda7d7c08d0eba1d943b08fa50e5e3f7413680a50b3216742d486e51f5e21825eecbdd005600946114bdd97ba00c45df523b8a7615a214cc299083e0d8c1ae8421052548163be872f192d404e05d90128adb17cc83242998ada48ec14c501da03a3f928a7c08d1951365e0158fe5203a01da68fcfcf1fc90a6691f82991a0f14842968d1e853348fc14c856c98f704c48de859f8b3e057a61fc04700f1264e3238ada865319044c9832919c93006288861697d3052c63d4bcd801a005c0914bb386c20d74908429985322ecc92c8bcd17d20aec66b4be9a4b20d841b182bb24b92f3615d8cc2976748f41b1835d1766341c68f853b240a2f74023825f005208ac3b2875f0e4e1c3403b914f0ad12ece14c925f17662f34600803724b52f365d985e10bca097c9028be90b0a2f325d9cd97240a2fec61f8bb32161497e92f925919ad497e92c925e8bcb00dc8a6822a85330d7c1b083630532179492f9261002e0acc2868248a4c30d841b18246a4bf0d841b18cc324bb091c01b805717a2496e12f8bb3045149661af836106c60ab4155850d002e093a65cc35f06c234ac64f8cc28bcb0d7c1b08d9d193e335a14cc36106c6179468f8d9706f248145fd8c3f071e1ee43e1876721620a6412485370eb6161465c51f5824a3ffe1a7861c97c7023405245e58bca2f8c9028bdc97c72f8c600d20518012f8e7ff803717c63eac8eac7b91fc92fa67ff837923aa206c3e38be3a47a0d841b182470492481401f80150a162f8c5f483e907f2209a7ffc03706f247542c18ae305323ffa8ead23d06c20d8c29b853b049e015c5f14ae3806e4534116429986be0d8414e829915c5179612f923d0bca47e46834bb38eca1f041c745e586f60d4c01491d5176634942f28ca8a3ab00a41bd91f510c5179629d80470b0a08a43ae87650ebe3eac3ad87270e1a209c1d285eb0bd2179403c85690ad6169c8ea86eb0fda207a91fc56d06c2))) (q (q (ReplayFast.packedGroup 6 0x160c22b84550fc61f7c91f871d0d821f5c07585e7234d11761be84d108a611745dc8d8509da146c2c1880d0fba20742f391328867023c1be92991af235a46c88bf91a7e146c2c18025008e14ec22983a50f9e1f243e687d507a61d5c219800a92e34a640f181eb18da318c0e18c6518ee146c2c1923f0fb63eb43bf8767105e3edc3498c5124d200bc114832f04ba25c41a849af8a423faa4b8c36f18a920060188fe50f721f0c3de8fad0e6212d67ee84b489cb14dc8138d3e898703cc15844b5811e160c1e9808f24790a9e2968c1e822f325c8b483928147136c26f85e8809335fc25a8d8d0092045c69192991ada4b0c02492991ada045c69180a318e642bc26f84dd170a120c1f78d588147045c69182a7014512d608b8d2300920d3626d84dd0d560fd42624117896a045c1a644b58a4a366a17fca5905fe290a203c04f0a860e8a1a6cfe500924a646b680a309b6137c6bf834d170e114c6a1840718e605541dc8bfe880f1b5c364834d09b6137c0518d7f23862e6433784e116e6012494c8d6d06fe1ee426e8b8f170e10bc05b84530f7e201c0a581210346101c34984b51b1a130c5a7440789b6012456b80a30296048427084df1a8642545b984dd171e4a646b686db03ea2e6c0e08d8d09060a0455485ad080e1f8c3da91b506de2caa1a6cd7f0f721f9402492991ada028c5dd86c909be134436b84dd09c211cc23b8b6f170a2e2c337834d171a26bc2728c73100225c466c85eb08711396103837f01d2053405b871d103247721a6c2f3014611cc26f84dd170a13845b782070fca012494c8d6d06fe2eec2688ad312e210e405b85eb19b22004639814d021a2884355834d1b1a2c9c24284e5249e0daa400c0490146052c26f8b5d01e620024b8c049253235b4051814b09be038c07480ed18e633645ae880182460b6401c8c9914ea094c5ff42a7877e2ffc0aa8d7e8093012469183bf100235640248d230146052c36484db09be1b5c6bf866707de0a9a400cbff100236340518d7f2152055424189709003012469180a30296137c1fa924d1695012602481178062310a024cda10a523f943df88390092177c08b8801058618324d7c18d1976366c7ed8c429003028c6d080490bbe14a47f287b90fca045c07489af08711ff68428654822f028c26d84df022e35fc2f4c47723850a9e92691bb16b1045e6398da10092177c2948fe50f7e20e4051814b0c16045c8558d8c822f1a5c6cd4049a15236842948fe50f7e20e43dc878d0f86028c5dd84df09a213746b68387203e336495d85e10e8e14a41bc82bd022e039c307860d03f606142f482a7054a12ac246812f0ffa20043cc87a70e3a47240248336a153137c26e92bf170926be23a8d7e92fb04c410384730dce42a42744871863621c2051c0a31a4626bc6c692c51ada25f46ac84831b36160c01b83930f723eb41e9809719754b164d78d8d1b36028c69184df09ba0e1c80f8cd9253631cc01a80e707261f0c3a38113035a310a95ac059204d26be26d84dd256a13240d180a31a46310c0188d9b09be0e4c3e18747038231cc4d781131ada038c22452b58146348c621803112fa35646cd85250b061a4c43a4971a56a31ca05ccb4f22462c5a051c4db09ba028c1fa84c7038202e2051c9711ada028c6d08d9b12fa356436886c909ba36343568483257b1a5c5ca4971a53602e605c81f103c64af2051c9711afe028c961c4530762350a960c1e303d6137408181ad0386120c51152bf89b613745c786c90dae35fc333847117254af61df8174a5774a6c63952b989be137427083e707ca006c288844e92fb137c26e897d1ada138495c83ed0036112295cc97d1ada1444836497d92fa310a946c4db09ba28ac5ca84a9173533ee1978350968720d43e0904692fb00bc05c928d18e6366c2938cbb011a161405184df09c22d0c0d181c101523634398872f106e1d942ce886904521a4c6d0861919f605bc6bf8bff08a625f267dc6c90dae19ba5a1ccbb251a31cc6cd80a319f6348c1d88b431afd33ee1bf85850a4e411c7ed87c30f7a0cbc3b38fdd21621674349835106de33ec16082b51b42336495bc0f3255f17d4158528d9b364a344d792a71a454ab61f992aca54f0fbc95649af805a03a41bf89af208d4a360d68d8d0346136c26e84c7035a0fc46c650358d26132222fc45f08ba0ff41fd8fee817302e481a92af0c06136c36486d7251a19bc17989c9254e0dbc4d652b5a53635b2959c4db09ba131205cc0b913714ab626e84e107ce0f940078503073102e695692b318e6366c1f883f51ab2310c691802d0a4a3f943de8fdd1f6d02de05b80b90e0d4ace4e792ad09860482926c6c909b61b5c92652af81461b2426d86d71afe199c4e68471139149366bf866724994ab69568d8d09ba4abc26d89c8a563449c34d52af894e271a956c9cf069e36347b6c4db09ba3db2955c4df09ba4a52946c0a309b627244e684711afd47b60798122a277094c8f6503589ba271a7b6c9c7139212a44bd4b7f9392129c4e74b5f8bea18725a1c4531a85258e05d913a908f136c26e81c10d561322051c84703e2137c0f189c512c6028c69183bf02f5258e6c684df09ba2e1426d8b8711f712a45108b21069e275a051c0a31ab20fc44b140a3894a137426f8b8509b62e1c2708b6f11f60f2c5a18b890b4e) (ReplayFast.packedGroup 6 0x33c570c7c30e622f8a272c58509b613843b287610e5e3f745f184e50b31047e046882f106a3e94397826d192e09cc0d1824b023e2f2c0b78c84921f2ed403b802f009214844878c970e621cbc3e1876504522ffc12e82551fca0fbc557490f80ee2ed42c2802f0092148426d84dd07e20fbc65385990b3a32c43ae87651f4a1f04934832f1fca34742f39259095612b4697890f256e1d6c570829d198d32c62c2802f0a4208a48588bff04ba09542ae8aaf06f23f943dc8fa50eb649a433a829d0c0e060c19a82c50f261e8a653c02f0a4220d441b87c10ece08a45ff825d04aa3f945574c518b3a307e2558bed895a2e3a5e7c36f05252ed603b8c51197a012429084dd09c22fb495c83e707ca32c400a857f0a16140c288837f204e32bc29d8bb50eba1d843ad8fdd0bbe2f3c2ce4bed80920fbc0178521195a45345dac02f0a4208a412e8bb5194d2f3e349861d197d2ed6017852104522ffc12a8bcf254631f25b8c057253d1d3e92b82288e2f03cc08f445da2c63f92075c1fd0e9d01de60f807708ba1c5c0758583011e0df401780490a364a6c5f6822904ba095465d80490d92137c36b84e101c22ed4333816f16e233d46778c85212a2e2c2298cea99772ffc28d929b09b6137c26e84e117e2302c5e585df212a2f9c0e0853b09921a4c7eb4c1f80ee211c22e4bed89b613743b287610e5e307a5dac03920e2048a557cbe119d24a8c64440eb805e1c5c42380492536136c26e81c1155e2fb45ff87650f8203ac5da4aafa5363534024851b155e31ce0e0816f02412abe6b085df009233b412e864705822abc1144c1f9fba02a42ce81a3206908f629e804504b208f238bc02f183e301402487170f861d9c5ffc5211fa11c5e60f8c051aba012412f852124fa2ffc047837d0a421c1c11480e30eca1c9c38b803b1fca34a238bcbff0e2e048a60fc039183e005c631c1c10249310e0b78122983f01249508cfd253635c460f814b1b0a19341df83b91a52351c28f8fe50f7e1fd48284c1f80724a7a5ffc4df09c2011c0228bbd9a8e425464e4bbb82de02125dacd4d1a1e2fb41bf886291f7083437a836b1fe2423a22ec07718c623ec62d80310092147c7f28c77011e1ef47ee84db09ba11740d184c90d263eda22ecc5b0062012428f845c91f70fd44ec81f103c60efc0ba88fa93b3136c26e89bf8d56131247dcc6b00921b2426d84df0dae31e43338645137d10b6355861c81d70fd4263407783c607ac0758077038610b22c5c4df09c214f429d8c4f212a317a216cc7918da012436484db0dae31ac33386450b162e642548a2880ef03ac21680770d921b5c33386d10d92136c26e8b931732129c3568ba080ef10b4075807713b24a6c26d84df09ba2ed447d8d88976b012436886c909ba19146b284830d5a4af46c24b7196e2191c3228cf496e336243268d0493b301246b08b7113b219146a84b718d921b5c33349d99aa24a6c6a684df076248c46994971a2fe100a400c4fd09ee4a0a217c42f0fbf0e74383472d816a082c88c80da8bcf137c270853d0a76322484a8d0a80ef10b407580490d921b5c33380771a1e34bc68c86450b16120c94d8d148b1713745c940778dae03ac3648667085a012428f80311fca1f0c3dd87670e1a01dc39686470c8a33d42c5853d0fbe2fd412c804517ea012428f83f70bcd1f7e01c816f04aa3ccc15d91ed19a5162e26f84e1192642542c543c989be138464990951a7501de02480770a7a14ec414407780923624018851f1fca1ee47d68d610fbe1eec38687c30e523eac1bc86d70d92199c396864b0c86193468289711002143403b839b0eb60f24651858ba5460f122c3c0e121010f261cd84db09ba20cc203847108ea0f244ec816f078901de5de8f87009213444148d4b0eb616342c3858b10461e2c81383b9007e302c12c856900ee40cc11e49719b12136c26f84dd11f735cc2418b8f08e22e12414c4df09c2328c84a8d4a8e5b1cb46b0929b09ba35cc2418b929003137c26e929c8fbf137c26e84fd0bb648fc94e8d728e5b00c428f84db09ba3f943df88390e5a2e4c5cc84a70952182c5d08a290bb617842ef834709863332396c51f09be13741c3901f01ea113c2ed860b0c1a1a5c15d8cda885b03ac21645e789b613846cb856909cb033c2e18428885b10b401880251a3a0efc5fc442d9b2a4a6c6b485df0092139428e8d55011e0df436484df0dae13746c885830cce35e43228b8b172610bc2298759085a002a272c4df09c214f429d8433992a425469f442d89ca34fa075c04912e203ac21985e71a3a0fdc21644e589be138484a8c95077201145fc442d8062012428f92991ad2023c1be84df09ba13845a58b4d16823f94216842f07921ee4383875b007e0e7427247239f5a47522f3c4330da20fdc2f3851f24fe4a644008d708bcf4a64368927f1a2912d6018845d8152115639887c31fc910ce6aa84db09ba0fdc5a68b4f094e12a45aa834f142103ae94c804909b6137c26e90af077e0ec4210841f01d635346a88d551a66114c5c388fb170903ae94c843301d635c46b28bf11a6e146c01280470a76097c22a87c908ba0e9222ac7d508a91176391882900f2115e23a856a88ab1cb425a40eb811e136c26f84d109ba13842418b8f16e22e144b38b91041602d42d386f108ba2ed46a38d3b080a)) (q (ReplayFast.packedGroup 6 0x1ddc2c583c90a3e00d47f287bb0e1a1f0c3b387b909e61f34051847508a615946b485c318663eb41bd84db09c2038421483f11a9a35c41e8808f21620e74083870681471f343bb858b0792147c01a8fe50f761c3403381510f723eac27983a50096147c27984db09be028c5c385650de213ac40987391696108406d89648f9b162c28f80351fca1efc3fa810309be078c0f584dd094a028c3e68479170a12a40e18a208f9b129408183c909b6078c0f5847308a648a4619477787920e6c3bb458b87920e6c2ac83c50b164a6468a458b8b1634641e484df08a609c61388ad28f1f17d430b458b8ab201dc6134489a52228921fdc3fb1925121e90c8ab287f7305c3c78c890a3e0f242ac858b191a2ec427984db09be134426e84e100ee00b47f287b90f7e3eac3f2883907f632441c3901f253232049218ca287f703a42298b8716962e145b783a50872108420f8489090e0ff41fd804d0bc625945c4820b0de23fba3c7cc1703e2078c0f5855900ee040c3c78c9503860efc0d68bcb02ea05544bd478f869a1b2436b85590cce1e3c1fa8b528b1715643e68c9d0a364ab463e8c9d0b0a305c03b802d0b1632223e6c559182e01dc64a8c7d0f9a322428f80351fca1f0c60b8731035a325a3e6c103192a07c40f181eb182e070c0d683bf07de2f2c0ba815512f11e3e651864519251d1616c828884e31b2436b855905860afc15c82711946341467082d90cce0a261b7832684e30ae415f83c909ba13843a283bf191233a4663805705b2499c95585f5055e0ab4123850b1a2a004400d832f04e60fb41448cad1a1e052c04b858d06de09c4193877d0c821fdc828428980ae0b64042824705120c923a2c3bf1a3113ee3e687648793156463b84fb0791179e0148bfe89fb0b6419344fb89f6320c0aa825f0206078c0f881751311069e0fe81ad034e451a27dc4dd09c213ec285850d0772322c02b8521077e342c01b8ca71fca1ee43e18fa50ece13f412e8c63045a0ae465f82d9048e0abc139801b195e0fb44278d3289fb0ee41df8d0b006e14848fb44fba56a322c2ac84fb0bce31da27dc4fb197e1d1463192b50d921b5c2ac84fd1a161e3c414866913251e3e36486d70a6619bc8d644fd89f632fc3a28c6304ba14849558cbb06fe4ad401b822b0eca1f0461590471a8d13ee95a8c8b00ae07c436b829509f60bb412644fba56a322c83790f9194e00cc15c852104e6322c6158caf011a08b43ae8fa50f1a09b427e878e89e7156429b853d0a7613ec64192b509e631da3a2d2b50e8913ce29e853b09f6320c27985371916179e15c82bf197e179c63144fb84be14f429d84fb197e13cc2ac82b918ed13ee66c80670a7614f40f886c903c61b5c2ac84fb18c605ec3378159197913ee66c80670a7614f40f886c903c61b5c2ac8cb1020605540ba84fb1052199c322898c89f717d429e853b255632ec65880e919b2055401384fb0a6e137c2708ceb212a409c642803f0e3e30ac383808d18f933ae6458cdb85b20abc00b9266997f137c2708cbe99b314ec29e83c898a3097c115478f858e0b6466580e7054913ce29d853d079214ec29e84f318a220a23a2cc8b0bcf015c93344f38a7614f42799299197513ce26d84df09e62b5c2398ad289e7179c3c7853d0a76320c27985590052097c11587650e8a1c9c03c800519b51e3e66c853b0a7a13e429b8559076a322c837805724ce0b1c66580ed054a1e3c3a28cdb98ee00cc08a45e78bce14ec29e855918ee13cc27c84db01d200d41c88fe50f721f9421c847315ad336629e853b18c6156412e83c90c9a1b5c364866f14f932fe6659095190132f632689cc9977137c2708c91212a34da658c53d0a76329e2ac8c76990b409c01f80789907137c2708be7212a2f2a628c6030a7614f436486d70ab2314263bc0771855318e26f84e119d642546424c518cce320c1e44c2b89be13846154c119f0e1c7a5dec25504be2f2a56fc7290f9d266e4cd8adf1339266e238847713352ed603b8c10968703cc6314aaf84163e02487c51b24a91f46185915d02bd162e43a869307e24aca272c3791686496208fc02520c501de03b8049176a047c63b858b09ca4a6c6b8458b89be138429e853b177913962c5802f0a42137427084e50afe0f943e88c0517fe1d943e0838f121d1f4626e84e10a42162c272857f07ca0fb400d800f005e1f4411487650f823f94487c3ef1a511f4612e8c4319f9162e01785210e561d741148bff04ba09546028cfd193a05bc84080cf17c513961bf8fa50eb63e6c2f585df065e336c95b8da4823f2ed403b8049023e13942c5802f0a421374270890f07e20f9c1f280150a161f442e182870496313c12a874e8fa3136c2708429019e0384142824b178e313c02287d0921f31941bf858b0b0a1484557875b121e17ac6294aaf98da1614017852109b61374395882f18a2325a487c37f0b161614046802f0a4213742708fa50eb649a413685db065e09cc15880e30036005c38383ed0a16409c62f804f0496313a272c11f176a01dc024838509be137480f92b918a613941f78c5a89cb162c017852106f23f942c287b90f863e943ad876724d20a74858411f976a161403b802f0092148426d84dd09c2243c1f383e5001e005400d850b0a0613941148bff04ba095408f90b7155e16642e184291fca) (ReplayFast.packedGroup 6 0xcca3fec3190ff91c3e0ca84bd0941194638780a88b3f167c328482189aa2082781c14705e1398e513810d15b136de36386d50ccd20861ac88208ea71d4c2754da1840e080c49b421186b218b48c391d6818308440604d9b895a23ea6cbc14108991c2e09789928e131c243854d8d8942126c0cc90649aff1bc42764d7188e62e2203dc02900f535b67d28f9a8d2b1a5440e45dd8bba1d6a6b2c543074d067e0cf81970899358601485e7008e1c826aec14705dd35662c28d590b39115e22b88329ab320bc41b8fa50ece3e7c1144d519c8a0aec7294cb181f632c2647c02f17c6323c1144d4d821a056a6a1cdb71b860ae46f34bab9f9a0f4a5d4c2c315c51d36373874c93bb2eac4ee84731751348e02f824c9a1f3de41784b6b89761ab25adcb6b08e22d6a67ec19f067d018e031824a99db0dac42f865499d72cb43238b9699b32cb447d8b96997b182494484ec996b18245cf4cb186720ac2656c6792311329e37186090ca11c6e38d8b208c8f08343234c998f7232367d583a48ffb081423b86478dea44d485940ab8c8e3da2053c7fd09d900060558001014d20fe42c883e990b03dc15740a381ce028a641c8570ca1320600b82b280e700a40394c7f805e40f263dc47518f5058e103816290eb149443a45138c6e144a4a5c20912950996049826498fb00cc63f4c778de64422628c2092219162e105858a95c714b45714c2f8a423142610c02f04512c8628f90a293af2c844eb4c1b8a4a3eda60bc4a923952ffe105902297730d6c7fc4bb78a5a0e2a5d8c25923452ebe01b8c1a88df18dc2374ba5897a46ca5abc21b20112a061bc904690c70de443143fb87f63262511c08d1f39284e2948fe4941f12441f545138a2a144c7be8021075a11b24eccfa7024926ee31f91908a8f15142a386de9327189c16a498d89d6466c2024979832a127a4b3c68712cd25ce0f281dd0385259e0ca843f097a127a4a6c58f07d9017602e81f692970d9c8088860927f16147d7491f923e0aec15c8e80923f398c1618f0c923b247478a82c31ccd247615d82b91d11219e7a782bb1e0501ce129924700e509961328c22900341ac126813921391f7e2fc82b08183138406081f682bf08140af477783fe082410289168d73280c55f810d1359192e14b82c48b6f16dc28b458b816646a485a44d18dea219a245c0b50b4e101222ec21d0e0613c2217c6c70d9e1ab21fec6f70ccd09c62d389d2823308040d840b7816a02dc39580a481471784152408787920dec0f181eb09ba13842ac80a32532046461c8d6500ee00b4081834d038635e40d6827108ba0ff46a883e7010e02a450a8a0f085e1caa1fec483142909c62ac80771af24b041f78d508233028c94c811904e20d346b4427182320f24051855908a60ff4138810300ee0fd461e42718ab20f24051811908a60ff41fa8559176a028c08c838909be09c40f884df03c605d45fc815513890ff64ec90af176a07c426f81e3077e05d45fc8155137504661e480a309b6137c0f181eb0ab212941fe8453023242bc0e1845d16b2137c26e84a916ad117626f8a128233114c25284df03c607ac22e8a210386040c03b811909060fbc617445d88a6136c26f811909522e1a1fec4a501464a640f181eb0ab230cc03b810303860efc08181f103c605d45f881551ed9046626f84dd08a62e12051c559014601dc61c81190ab2028c5da929b00ee162c28f83c9183a30cc2f580ed08a600dc5d741a788a62f2208cc55901462ed403b858b07f62d7416c8c390a3e13cc610803704ba193422e905681470464051858b0a3e069c1ce8cd2834f028c1fd877700ae162c28f80351fca1ee47d284dd09c24aac2fa8d6501d20e4415f8cf505b2499c12382af0a1609cc00d83ed196a213c6a8411981460fec3bb805700ce162c1e4851f006a3f943df87f50f861d1c3dc8fab020603843258453023211fc320864d034e1d1494c8ccd073b039c15c8390834f07c40f1817719de0214008839c82330fec2c580350792147c7f287c30e8e028c229811908b611c40d341198232044c07180e7073a33342fa82af057e0b6467741a78b160f2428f80351fca1eec38684f30aca1bc405187770f723eac08184dd0402069c0e7804b104e0ff405a848b0952259a245c4eb0fbe20343fc848a834f0804033810309a2069c275880d10261fe439c80db0fbe061424686b90e311f7e0f881e309ba247c4b9817706460bcc433894c834f12a426884dd2532259c5db81a68c97040c1e484f309be13741d2847d08f60014026804b0c96190c326811304021f7c2548b57083e2a042b18ba48fbf07c426f81e310ce13ac40888130f321ce416b80db123a24fc4a587cd863a05da242ca7508e229e21cec4df09ba17cc22740a387f61ddc26f84dd0296028c2f9844f00222dc2051c58b0792147c01a8fe50f761c343dc87e51f563e9427980a31aca03a4242839d073e0e9421b84391002169c001804b0bd632d4136826f22ea09e2242c14b09e615942b4864106363e8467a439d8146359407487770b160e741e4851f006a3f943dc837b1af203a45dc80670206136c0f181eb09ba13840708c39038606b450d8a23144a249c05b84850de246921cec5c30eee162c1e4851f006a3f943dc8fad06f6136c27080e1187210a41f88d511b0a0f4404787de8147)))) (q (q (q (ReplayFast.packedGroup 6 0xa4a982c199004115be2b786de8d171a1c3458516a5fb14a497e530389b2134c5b947d7879e06b43eb880709614bde97b84348e471f1c91743d580621c8c1e7409789b2135404b858d07a94c0637e86330ccd4bfe7d5922f1a710f3e26c84d5079d4bee26a84d325f54bf67f290a5086b135426b85df08694bee34b84aea5f33eac1d052ef89ae134c0aa847b25de4bde3f287eea5eb1fd43e543cd89b213542c183cca45f136426b922ea5e71fd423d43cf811e0f3a978c035071a4294977c4d509ae03a421b507d87020e5483e52ed9f563132975c047074102567d2809504de061c38342a58bd60a92830c637231d01f603e9060a5d3160c1e952e78f9e1d9c2f34fc18dfe41d205dc0bb1f814b9630886130b6d3dc61b086350dbd21c6101807110e1093e7b8824e9cc30b0c15d8e60a5c718ec23652e18bf20ab290fc52b243d4b7e2fd85f70dbd4b765aa8ac70c122d4a96dc54b049917be2f885ef0dbd42f6331903699eb02ec85e4cf399ea33cc0fb52d98b5a08c443052d78c6218bc28b52cd84124b3296ac13b043618d4848832102ee4adc05f52d3864243f2968c57b250d4b3e1048071259b479406d50c7a18e2772964c57325911a0634286810d9a0ff43098d970756400a965c6f123b10f8e1f18412a59315e480152c78dee1ab2962c5630dd602cc961cffb0f022ee25abc6330646463c1dc8b56a58318441fe4d7b853209546bd52bf8c6611b27c0cf8114f9449682281c28323047408d8363212607dc0c89124a5770884140512fa25e0bc282ec209148d3f062d6913d257609e2115d1e501b10446019822b1f820442687c7c1176d20fe2f984468f2f169c70441c7907e17320e2c1c7038a1e5a16ac7af0f561e643cf905d05a915d60a389bb1f86018c687456f8aea15bc80152bd82760cb295dc7e10f114ace0438048a20b1bcc8828368a55b2b6455f893b25522b3a950c6f10dce2cfa59ec6ed16792496101892496771bac59d470b860e1c2a889c5ad22254a760158a12985f00a461751498a4e30826aec63f1ab9018e2aa806288df05042374ba58d162e9222fc4d908bd02de04480b692e313644b847e981d21fa27dcc36322912b0e7dc8ac2881f3ee420751a3a34635fa948cf3b04aa3aaa88dd11b21612b865708fe4a513095475952839d5a09547a049cd8bd227345cc527f875226ea6b8cd71172d49f65958a0309522ca292bc563173149560b0924fa18e0d9a8e4c0572391068604d8497034149364fe823113e9491e02792448bcb14b42f252439c92095473c4e419c4a09547204241809e09026e7cdcf04be094c767523d8a9e09226b8cd711395430e37890c30b9548c64c48a7d08ee29e2390c521008e1c826e9d23104b609446e952319bee094c7584ecb9c0609546e64e059c0a094c765522994aa134453450cba1963b441298e0aa197097c12a8dd29c13438c86591909b9f373c12a8e08a433094c71151f784b6094c75951d59b5209546d7439181d20e428e5d11b176d46ee2908f6a9ba3472c8dd825d04a237428ddd1bb1be9472e12d825f04a63aba7aac5210a4e14b47aa51c98a9e092a8e1c54f04fa092a8ddc2551b9146ce12a92488147028c74b460f8bc2183a8d3cddd04aa3712039c04500e5450e6f882531d553dee12f82531d291c8601487210455242e7bd817a91f3242c47f847111f144362ff910c967316140469143014925fe4bf8b38a3471bc44e850d18de64344872504789522d322cfc3070b3d2ce659c9046974f0834102889682330614254811896072e9c8c28b02a33714b48fc51918de6172a890c6f1224140d6597903513592e2e10686f509da3fc486d49cd971611cc4e6503da196438a2f4c5e9207a27227dcc38307020f124bfcb39040a07fc4bf448d8cee0614255848c866f46847dc8336a30f1e4c3254cbd8dda32f28bfc1e503da02747bd47978f2e264a8bbc3570c4e0bec14b88230f3a1e9c8bac99320bb073419a46538c12194c8da505ba0ba416a329c85f0ca545a642f8ca68f433de48e0423f809e08fa3cbc7a10f2d41f683e8516a2c712e487a515d8e8e20b259ec6ef16792a8e05a80b31545249610281fb1249451e2538a04a26b083427640a78dda189423880a6a21b03fc2264d65809e3592884c6e7131942a69238078967b1b8c59e49dd8de60daa4eac9dd215227544ed50a988ee11d45d349d588e22752851c54d075d42762fa82ae96771bb43778b3a9ea70aec7344ced8dde33b2782c017075d1f1601487c496730834100820712ed28367a982bb1e091ac650684a916710e1e1c386b0a08f26cc0fd8a06881f103c2a683c48dbb12ac5b046db8dba1b3c36d86c7208d423e19f8350a10b163c1f4508181f60ce41555057852e4612823d06b049d40f623889c4a06b11dc5955027852e0cc2811c18503b12b262538ac8a03f04344fe501185723c4a7fcc23123ad170628685110b81167e09786270b3d050e17682eb0286092a3d2c7a506693fae110822305d53f5e8ff867910ca1a722a2c5450af916ee8f1818322ed16de2dd85b69fa313241fb4387870e0e0c2334fcd82760c848304f7d8cfe063424646b19efa11b232bc5f30c35194e32b86b10ca53ede18488549f5f06540e14fa1840224927cfc4bb09413e063048a7e9b2f11b46cb84669e9f182451d4f338cf2) (ReplayFast.packedGroup 6 0xfdc47448af87060e1405980b5115d3ece0658fb2915f23c47d988aea0474abc7bc80fb024d3ebe190915a891f083c7d7418d831a123a7b2cf27057e39f27a7cfcb03853c0e0cd809c9d5b080425487529ccb026c1f64e618be618726cace85057639926c8c6c30c01361e37b866e9b0312ec0934cf7828233da6bdc5f3089935e636a86c70cdd35d630886130a2d02ae0558f6490371c0440d4d698aa218cc1d74d61950200c48b54c438072310a6aac63505e134fe24884ca9a57191475e4b19963611c458c43ab87060eac0a0846b0886145a692c53d1d5926b645989ac9a3b3de47e94d11827a33de319846a99cb152c6674cd59fea2eda558c305156120f68608ffa8d331a6441e85c8999f04ec6914cc38c7e3c0a65cc491221932de902926899671a3419f4ca9852e465c8e99184994f056461f4431808e0dfc7d5870708623132133c267212920ae415856a992b09cc5114c6da5be1132633d2f30f95315e3228186987b1aac61ac5330c39308e2f98bf9892211323d0c0b503fe0d5426c89dd25521ecc81187a0977f18d496947a18f6221043d987e10e761bcc10491cd0b4e02d428d840301b2160c04f859d1f2a4ba22e7c7a11fa515be37b85cf0add2a2e28185110c3928fe12f8d6086a730d4659808d151600bc9198d81053207bc0f981e103d20d841ae8a3f2292361c1288d7b06a633ca545cd81186a149c3698a8b06ba0d7c0d183510d961ab45fc8d750d2607bc0f981e103d20d840d690ed0b3a319c41b91930ece333c8a482b5177e33ca51fca3f21612fe62c28cb295170d741af81a306a21aac6c38d810a4628fc61a8cb30b0a1a4c8764a3f86be0d8451f4a858d260d4251fc2c30576319c8c98cce88cb137c89f433183060cc20e4c27b0495037623283ae81af035c0e480dc93a30d64097871c932707840f78174930b02d48fd47fb816a42fc245448f89d61fec24748b3930a22cc4e44985869225ec1a58341139e26643a689a6927f0f6c6c648dd89162702459c41d13712286280850d0c39227e20a89c0912b0c5c8594893846202cc2d4886110af445c06d481b863e1e7631a866e8f3716a43cac6f113a24b2a3c8cf4f147d1d6644a889300411d3e2b18262854b03b415247419cc23c2c15c8e7c8e1714b42908f2288ab115400045ed93722d2c23a8b528653142c281857c853f143c284857c84cf3f0c57642359376018c6ae4233861a182416240938c6a0bb2004c009012632a46118d2524d23e943ae90b122920ae415d82b518ae34ac5df8ce48013024c1af835d184600bc00482b905760ad462b8d2b19ca2efc6548d250a4e45243b287610e5e3f7411983510d260cca119cca9005e068c64b400980120a646548c231a4a453c858902d0eba08cc11b823111421c1a119cc231a4a42c43ae8ca9205a453c14c836111661c1c1198a3480130d8c1b082990126002414f82a3151632a46118d2504ce149c858875d0eb608d451a409386be0d841ae8cc31972482c0499193055a34440178c570bb640fc161814b0652487a2b4c5271faa452229cc20504122482199c5850b390bee5088b55095a2d3a148d141192d07560468706838b30f401781c517f207541e1829083ab07145fc81d5077e34720eacc3d005e14b411487650f822a046c841c5987a00bc17d8d950a5607540e28d55066608a43b287c10a723f9468e4539805e08a43ae84dd09c20fbc1f292b90afe35a41bf875b077a13cc0244333805e0a4419983bd1a390cce65b808d0a5600bc1998433a2d60e3a199c4e109be094c64a90951a7e0dec12f802f196e0234295843301a60e3c6c887b90b0a24fc43a8fa50e0e09bc42182a7022e0a6c2dd41c585f636542958c3d005e136c27083c7011e071414883bd1a3a0e3c3e18731014a033c2eb83f708510716047837d086600bc114919b0eba347438381c506650bee17d843389be1384022804708650d1e2298c4c85f730f465b808d05f6347429992991ad20dfc29c80e3038a03b46368cd500764adc2fa8125068e187229cc02f0e2a1d942f382d286670ef403b42fb805e14b48fc829104a6096c64a8cf70a96175c7fe42d3877a01220e2c0e901ce0712148c04904aa4acc6ca81d505220b0c90f86451af10a4603b8c3c83ab17842ef81c599aa4aac6b441878a42097c2f3913724c9014617d82970c4e19e4371860905aa1e540e2879110ae219442a864b194e193c34e869b0066146c25281d50f46478c7f483350666073c0e681d1030e062c2c2899322ee1e6c3ce85c50a720a4412f825500a2044c3a08fdd0b31014623b847505a601443e587c70e2615a440d42d385a6227c1a488dc85a71174169405180a21fac3ac8569886e17b2028c77f001609b402885ad073d0b4e21188e0852300cc3a741d58c1219e4371829705f61e54432869b0d3a129431388570c9e146c3c8864b0066040c16a81c510aa1ccc16386410f320b4c385899304aa14f40e9812903aa04cc8bb85c50ad20a4422e832720f626122b4c4ad022645742b4429193162a1452e821902ea0a4403380db126d071617d829703891e563ca879f22e9461e8c387a2a31b12b4100918c9fe34b2c7f889dca61f18cc233530586c616f436f50d9840243620cec19d26094c3609e930b841e05d2984c10d15ad3f163198fc490bf217c32753078646)) (q (ReplayFast.packedGroup 6 0x6411081c7059202141828eb10a4e387c85887611fba2b6c3ac829f1d5e158c460475984423a3c2e18fe2860b0bdc1828ada8593071c1108dd6810b02140e380190a2a088c2848221119a0b24146834b11960a7c45886170ac63a7c15d83111e910b26442887d0166071c466801904460884462831704120d9c3778e9912961ebc45886bb10b20aec327825f2661071e11182212572071c16480190a2a088c00f85090442004c45882c1057e0ad475191f51c890b260e3822104464ae445880190442088c74c8515003e142400982a185720aec72391f51d65071e00c82230442071c1508e991d1e387c758802f17c61cac3978fa50eca1d620e3c1c705430a8400c82230442096c43c8dc71ba20b246e9883d077a2a046e5487984ba0a8400c822304420f0c74f8e951da20efc41e8a811d710a8600c822104b609746d483c31c45071e00c822304423a647478e1f1d620a840e3483d8f721f0c7d287670eb349a414b90b085430f0c1dc83bf1d5e3a9c752853b06f62a043dc8fa5121e0a8493441c7803208847588e8f0b0a387c0178885016637246e8825f077a3a9443a92050dca4b0a00cc019210e0dbc0e3888504e6108c14941c7884a00661108223267e330c843836f05e6221400c88d911b61d6414788df0de2071c44888c9267a04c488f84ed04b220f20e3d08706de006446d8759051e237c37888850b520884111933f19862364179813b177e0bc4471862108e2158c0e386548eb3421c1b7801911b60884111933f19862364179888510fe02cc1058759177e238c3768471014e13b412c90308eb3236c43f820b110a02cc46c82f311224cf48534019a10e0dbc44280190442088c99f8cc305e61d645df888910f202cc99293311225222699f82210446421c1b780190eb204ec1788621177e330c1798259111221e643c888a9113082443c891311f233b243cc8f917151d66110822319860bcc44288c906ce1ecc39d875910f2094c3ff4759910a1d6403887fe8eb3222c44484731715006699f908706de0bcc442828f268a0cb44648d5506ce04a43d8884100322e2c44b891124aa09644554019a68a4cfc11082231986006200ec12706a1006600f8019003a004c210875911da11cc4755345851e0884111933f19860064284850f00262efc14f808308360ebc210839907894d0e25689d2a10f421c99fc8850462231a8d3c2551ce5421e1118221257202146ebc28f053e375a042c2230442421c0098019010a374428492b9267d3dee7bd91a6a4ab081492a532f86de0c92943c57b0c664a1a969ce8f04aa3b92960ce1f04aa38e20f4c1e925a5355611182211aa94a8618b932e915716a44554ff1841a3fc289ac6f5226903762a880dc9f3f1a147cf407d827201f229cc20d0a71464631792c0a1b71bd49505093870209cc44290928ea708043a9421189ae0842390c25f0e412e9e03880d491e716a470448e7840240ba464cba711b6081c44848a584460884523836921b6081417988a51192225a456c031192d221647388ad110a23cc14188da91930bf484388c891e7239c4569191110a23cc142888b04120a1c48886f321c61ecc3d8873b108243c44525341850e10a2442c8ad050a221299fc50f266924162b185cc91df04f495f4885910a235c14188ac910b4cfc482888521b61ec442087b30e761bd410688a321e222b48c888eea67f0a1c456505d8dd2417299ec8db112211cc46c533b816a4b32874d0e922a54ce675882551e8d23f647f889d095223f2473c41d11cd4cde10489dca3ab0c5c2b18aa0a26f44dc8ea52cf9c3e094c6d5479784121e5a95dc315259d464606585bf257517262d391908b1316242ca85c882b7080c038815aa66b175c2be531d85ee4c72999c5090a2a1872998c6ef25994cbe2b1932aa65b37143368635064915be1c0856ea6570834994c5a715413fe62398ff8a64f14f429082550ad5155e3188556a54b1ba49528368882307b420892bea64b1bd496653238576487a990c02b10e94c7e1918350a63b1e6482b531b840207fc0fe894ea473128c24e8685099d2a863798aa0a18f0814863815e9baf03846e84dc58dfa48e2164cdd70592371298cc63505dd1c263848078a62f08144ee53139f52499285fc6291899046608681189cab395415d8e5c9ff304c40af4909861e0c6c56d4903841640c2478c189213123a637f84f0915f0bdc7fc4887861213421c0c381217d0e1689491a087071ba4966438191d2107c98988e912120e1448184a507020e0c1e2842100ce221c10590b510261ce406d80ad115d0e169898385120522ae37985cc870b156447484a5262e221c4e985a904e222ac1c288f0915710544555317884223a298ac20300e2224a989c41d11d11636047858d04dd4c460fe85baa5e7107426652d383d61b7a95cc63505d510f626b84d5087944c6017808f22614746293858323a208b2919cef905763cfa90cc0290a4e3f54114520b9a3e288a4bec4a712f9481629285991fbe0e3a8fcc6cd0d8619aa8e9c13b0642425a8d4c205062a277211fc543047d45de0599175841603628b5c20b235213aa85cc6eb016a169c2b190b8a2bb0b84126515b8416430a8a7c131227f11cc88f513784be4862876c5a7224116ae8d0874d0b55430609e8468870b16fc1c183850196104a85fc381070a) (ReplayFast.packedGroup 6 0x2bfc08181f10dae42cc3d787ab0e921e7c7fc8fe9139e0a5417682f1212223942388ba089070d3c5cd42338346129426d84df03c607ac34984a7170e0d0c1a481c3161e2b5c595810311d632a457d8233045e4a6c26f84db170e120c67788f708a6318a241c4df09c24254117929b0206136c5958ad7118e239447e8d371856120c69992a714f232bc6858d47044a045a47ec4df09b62e1c2708b7308a630cc03b8421083e15644b492a9172d1e8e6668453199508ce0f884db0dae0bc414a8fe90f461e7c3c987ab046646d45cc8bbf13912396081822f05b22394959807711f3312c15d8c1c91cb2394331861891ef07d40f881e303d633ca475c4db061229e2463c8c7069e23aa16ac62d05ea0a5c16a836a91eb35cc15d8ccc91cb23946c448eb89b6137446cc8d9169d239615d8cd291c7406c5a548df826247aa46dc8d71432129c50a48d996aa129c5a648d7895212b45b148bf917e2b32469c2c31ae523464678c790576314a467c2c305723382463c4dd118e23368238a108793011402383c8919734ec1d88d189193177c2f08d152556331a463c4db169d23161908635177e19bc2a590f9049605e47b98f7491870ac417846538626194a460c2c31ea5220e03189ba8283220c0a084688f1f14bc331878e917f2b2456548bda57a0bc245cce3d057638a245bc2c31cbd22d63428b6a91631cac64b48af8c6619aa451c5e700521d743b2875f1f0e1c9c3868bb1058e228a3e8c1310fa120d637885cc8fc702cc444478b824e0fb239ec20b01661bc426985a90fc61f743c5873d107640cc13c80db01b248042e68045004a161428d82590b3a20bc41a8fa51f0e1c9c3979269176201e464b818313a122961998f952459228e2b58be900f1227600c88a2913714bc30e405d80c2017244bc5790ae6028a448c5170385223e0c781c2911b15ec996488ba30e465a064c0c9004105860e981609113082c81c488388ce26ec31b82ae80cb0194010433d867a0d4243fc6d50d8e19a243ec03b0e7d009e0138fc690f70c348b4885487030e046ba468b87021a2a0cec3810339063e1c0818e90f30e04964468187021a02437c38125ad06461c08190907b0e0488a481787024b923c0c3811215192e1c0917e8b6f0e042db40bd870202f22d7c38120a5145e1c09160889f0e044374411870216ba168c38120510b261c09002838f0e047da413f870204fa010c3810041028e1c08516810b266c56d401f82621bd489f4019803202141b780a3058e007c19381c726660d1446741c78442198c1fd86610cb60bcc0e39333069e22720e3c32f0532068c1a886a30dbe168446b888503fe0d9c4a587af0f561e648078cf504f2074c168829710f6106c45c401f81460b1c042836f064e028c163808506de0bcc00c8885038e007c227932f116a226c0ff83670f5e1eac3cc900f23ae33d445e88b9051f18cc8b8401f838e02141b782f300320a3c00f82210026049445a889b1ca2394c7088e4303fe42c41b3875d0ec21ecc7d28fdd0ea249a492c908a851f007c00981250591071e051808500320d3c147844f038d0a3e163932f041e0dbc1798299110a145400f88b511861ba41b487af0f561e6480791d719ea22f445c8d11089a065420887e6838f021405182c7265e0dbc00c822304420b240e08fc111fe235c0e38ea105763b520e3c019059207040da808501460b1c9978167041e0d3c0d18299110a088c11088170f5e1eac3c98799201e22bc67a81c710f21a5c4eb890d11ee10440fb41c7814602141798019044238943258e97044a32da051c1c7010a028c19088c68147071c0428019044608849978cc31aaa04a40518ea10542394415c88bd111e0a3c41e45098bc24c8a051c2210032007c00980a30a12048c7084509803208841118e1d038e02149978d550252330c08182b90f0222f4147888e8147071c0428019265e145428480a310fa19841508fff0a2a142430e8d5503ba079411082231986145400f86a30d56419424f84f111fa3a7415c8e4c90fb006400f8013089e048c164487985763a72227c22304420b0c15c8ea28593088c1108d508543007c00981228147071c042932f1aaa04a411082231986007c00988bd111e0a3c09180a2851f221400c808506de22d4179820506ce1eac8078cf511720884331828f24aa097c764428f88e6105c45f40a3803202140e3888506de22d4179888f040a0d9c3d5900f19ea22e41108223265e330c320802f21621d743c68fad07a2028c15292210a2a007c1108ec71d86113c1eb88b6814742c43b2872f005e221411182211d1a028c5f185a91295071e04282f3038e0dbc47182a113860d9c48a8209051e2232150c08506de0bcc00c888504e61eac8078cf511ea106c1648292838f071c15047818446088470e8e110f02389241ec22304423a847288ed50f03039c3c088428147088c110852721621d743b0878d1fba3f8c74680a31c851e062f0925c8593106416447598572390a182c2b915c50a86042836f110a09cc14982f300320a84164c41f110a220c46888e50b5a252a150c08506de221413984190525071e212841b051e02141b78019110a2cec0e388a50f56403c2108cf511c9071e042836f0032221446f88d319ea1e048624085838e006428a8223003e14241108013059202141828e990542))) (q (q (ReplayFast.packedGroup 6 0x11cc30540878c8201dc36486d70092199c279808711ee00a4924411583c607c4388810302e62f6c0fa81eb022a055c6794115805201dc0fa81f103c607ac1c88ce905a61c943a18cf3090633bc074811489071b2426d84df0dae4a6424142d380522d7c6318c3f04be0b4a1c8c0770a5a0e446779299255634143688cc08e2307d40f881e303d631546798233038a07c436484db09be078c36b817b139a211c33546d18a521e320a9c15902a5182e03b89988a93177c48743fba1ee0a1c84143c98a1a186a1dac07717c2214460543b389be13745ea929517e108fe38d823e80ef15241d98077076e0ed462f82c31a9501de03b83c907f5152603b8710876701dc1da8233038a0ecc85586d087670fec03b83b307930ed436484db09be1b5c33389cc876701dc11981c521560fec1e4807707660ef41da8d2f0586316a1d9c45307360ed450c823309b6137c36b84e1071227341e28b6f170e37142ac8d710b4e274c268896505162c9a03bc233038a07c40f183c902ea0704081814b07f62b241da89d709b6137426486930e8a0ecc3c780f3024a00342a4860b1a9601dc625460b8c16177c5f8913b197515266138d0b00ef152403b460b8a562edc3df88390c1619140248549250a2f9c89d8c8a8f1f0f241da88291336331c89d8cbe876708cc0e281c1020620a401d812501e6307466583b300ed1d1626e84db046607140f881e3079205d40e084c707f62b241fa839b078a08cc0e281f103c605d40e081030e8a0e6c26e84db046607142648693076a20a426f8ce11336331c3d187d10a564a745c28b8714421efc0c288391d5a1bb4305474589ba136c11981c503e2078c0ba81c109921a4c0a589d701e604940069285076a1d146028d2911a632723a2cbaf0e8a328c5e58c911912011c94e845310ea1ee427b8c8c8e8b1d145f08d1516be2b7c4864745976e466c3dc82531f5624421fdc3c913ae20a411981c519a60fec63581c101e6049461c800d007601dc94288ea8e2308cc85581c487931c441e483b513ae1d144688bb507762dac62f8c4f009e150c3c78c5b006e32641c6478f877a2ed23a2c9d7046631cc0e2471193ae08cc0e28c73079231ac1da86d1176a114c1dd8c5e87930f0c1fd83b50d921b5c33383c911fd0fee1da82c31b110f2636483b50dae199c46789d711ca1d141fd43b58e220ed441592b3009209542908233038a1aac42388290a6618742fa8cd307922f52388c3b510564acc024878f04aa2e4c5f08c271a3234a40aa91490e222d7a1dac82b2566012412a929917420ed46138d151a3223e428092b51a52342c8a484fb121923e65d08829076a23e466343b58466071441580492566095429084f30d56211c94c8829206e14cc1da86410c3a15ac2fa8825199a334c48a8fab12192e8641592b300922e4e12a919a905708cc0e290bd13ad1e3e11981c50d56211c4eb8829176a1e3c629434d84660d340e243c980920f2427981f109b6137c0f18bb502ea009c2f4882a96d7015c9424b5f805201141298078959310ac94c929b0da1275e50c89d71a0a0b0c62a8233038a1b5c3648829198207c433581c101e607ac0fa81e3159233ca4ebca191052330411981c513ae012495986ab04aa2d7c299919b19d1275e50c8829198214bc47cc5f5046610b40e2482985720a5450c8233038a20a462a8bb5217a2342414c82911f123d60069180905308cc0e290ab057608cc0e28847143234146c48295253623d40a5816f1336312c11981c5108e36944eb9237105234ba4ebc233038a20a41fa8d2e90532a0489d87b913ae20a247cc07704660714423829511f12b2e29791570a1a4cd2564c1f109b6137c0f18ac8943308cc0e28a1915961aac15f82b5176a314c2978b5e95970afc1608c7894330bcc36b8a290d9228643358a29056a2b2a5b1c03902492b2e1798233038a07c426d84df03c60b0467080f303822b264e68125007205ea514c233108e071250cc2c11b112856338824c8f1b0af484d42a58f1a0a922a4c4df09c215224ebc7e5034d15262a483ae82a707d40f881e303d6054a4cdcc0b05762f524a5c4f324f1245662f82b9199524465fa8bcb17e22436229883291d734646498bf511a7094c8cd46d189ba137c468929511a63192307c52b0576183a119c8eb0da208cc95988e584aa0122463c281052508ce11988ea82a733cc5fa815318d508ce46383c30da208cc0fa81f103c607ac472817b02422434488830f19e5231e36886630a5e186c36888c70a1a107c7fe49138bae420a488c4db09be2734331815718aa05645e3415782aa055c5ed490d84663db2485c045004d23ae11984db09ba23aa47fc4db09be12162428a7c91fb28945108471145123de1178bbc91d727ac53c84a914ed1b4636486d1094a1ab4119928d0466136c26e88eb251e2892475c4db09ba307a472c23309b6137456b8ad5095227ea43dc03323651f462ed85df0bc241b466644838cd6273216ac2050fa108ce25286c909b6137c0f181eb0dae13741198b8f170a0d0c1a4834f03862c3456a8b29172a040c10691fd15f229dc1848fb70f5e1d247fc89c705aa2e4c1909091256e19aa16ac20d08e2189443d4233894a136c0f181eb0466120c1a783430692070c5898add16620b541848a7e85ab2cc426f8b8d15ba1bd433f820d05aa) (ReplayFast.packedGroup 6 0x267418a8a3c93f327e4505830d195e29aa505ca5506222c724fcca39195e2af22ffccaf13f20c44505431994fa296418c8988833f17fc0cf8f78907b3fac41e4ce98c6e119a423c8f70702211a670c0fb02ad0bfe17f898885fb0c5417e89a299a711c45a74a5f80ba2906666864714be29045258a6100a228da666ca45151228f4543805114a1179637492b110a90d361a685e4999723bc09e83bb02f5119623281c4998f0cec1564cc18e36092a65fc577014532f619d8516997713848ab4caf86120c5c56d4ca380c6374264ececb04be094c7644c998dde0da2649c29904a20a641298bd8992340846f44c8d9e76097c6f84c8b84b609446e64c89a3d2112c6024c79845e0924119c299046531ce1b086350ade0ff48c886a30c2610445de4c6d8cee4a92635c37d23a1220e4418cc28d371ba434d9127236906760ce849c98cb473c4f54c0d83ca027409f426584ca3032631c361027e00840ab80fb05e125f65938b2b135a2cc44be8b2896ff2dfc4e349b5962e2e2c5a748cd919a2d3a222c909088a0c2418889b4888b111456d4c5f9d4a0954791499584a23b4a222c31b062e2652093c445024d316e0989254934b0d7c0ab405d934a017262ac061027a0eba629d27b16a5313e280909e95632a245c58a6080bb017456d83171561312e4c38a6914d61ff452a4c39969e134458b4c33840624a2617c9d922211a360f681df02ed144e0c1875288df166c0ba43ab8a260eac23746898d1a1a2444b4c2b94a219e45444bad8dda1b8c5d64c2789c2186a60fc185160d1b1e36a86c70cd53076344833e98171b346054c11895a451a605c59313b130163478cfc97eb1c043644bf1800a0eba5f4c4f320c92f9e73189ca97c334747e14bdb9452049a5eac01b01992f2e38d824694531a945144bc78d9a0cec1764bc391c62d3a4cdc99b1ce92ef637b84de9777082c65e4bb58466093231dc2e1038905067ec814088cb119431d80a297573c2415c8e7a974326b4593847316552e66493894912d2366c4b74b6b982201e256fc207123121fe1c0887e95930fc421440aba38a02aa51ac34d20c928a635481c49433083c0e149d98c7a18e405149d78b2207124cdc2b91dfd252e32d8661038917a610785e8871b17bc0804149871a06ec0da8148922b154c8ae49118d9a1b0c33441498292055a47fc20f0fcd23e6079882891ef21bc0f848eb82e205a40ab48e58a663982468c91b1276043449348cfa0b22f8a465c1e703da0402464c6f705930b24356409b8136055a448c19d093d126e345849a90f714ac019929290a7149c2958e8a90a34bd423c484d8fea11e2423c6d90d9619aa416c583175520ae04d809909b520a61c882ae900316441f64499893207a23efc68b094101de04780768fa3365416182b91e21065e0cd819700411e8e335862f055d1e3e80c80628f1b0d8409d81568e8b0c8431a86f71b0e19ac2b98579070207c42dc88c48e871bec26084f08e4b086c09e81768e43424c140471b80be016c0ab40ff81fe17fc93147118a3a3e121cec52d07391b7e00d81228daf07fc1858d4c8da30fa41f38591093d1b26319866e86030ee4236405d934a28d456d8301146d0016002805c8c1700148af45f9800a22422b7c0050add17be00292e08bd300147a745e5800a31b22a3c0052609145e00287de832300140c844f3800a4b7a270c0050bdd093e002824e89bf00147b844dd800a276226dc0051f95120e0028800876b00142a343b3800a40ea1c8c0050bf10e3600291b0869b00148dc42d3800a145a168c0051f71015600280548467001483541f7800a40920f8c00505a107ae0028fbc838f00140e341e3800a3e9a0e2c0050dbd055e00281f682a7083c4b98176822b262453c847314e9044601c8bba810f21bc335400583d60012024c2310175001602483bf000901260248d1880ef42c401792088093021c69788c9000a019c03b82330d92136c26f86d709c2044402486670a3a19144e6860d17322ddc42680830e1a3ddc4a580b51111021e1a680871452316a088c3c30009021e03b834d1a32137c94c8d15000a021c1dd8d0b08a62b4a043c34d1a320124959808704aa23fa043c04909e64acc03b864110f50016002808717ea0bcc0f881e302f6055a002c08704b601dc11981c5000a04542f283f51a31001636b808705e61b24169866b03e2078c0bd825b00ee08cc0e284db09be13744e684c71b12068c295838d02a631ac8f7800502210e3611981c103890b4e043825b022a0d348cd8d18822b021c0ac82f303e2078c0bd860a810f021c5fa802900ee0454169852d1fca30e488d8d8485a701dc11981c509b6138468c88cb077a0fd4024842904be30bc29085c303eb1d7c386923a822b2fd403b80cf022a346446583bd0e42012208acbf5005204543b287c10719045603b82a6810f045404381f518160b4c320866300924acc99383b5105907d60f886c909b6137c0f186d70c0607d40ba89cd0bd2199c1c885e10bbe0eca1c8c603077a0e420fac52b00ee4a6c5f885df03ea183442983b58ece01dc5e190b118090e465f080370769021e08a808705a701dc56d81f580ee136c26f8ad708e22b4a0b9c5050af9021e3208077010e198c01483bd02e607ac464921e83d701dc571417380ee2b8c697415780ee136c26f8ad715a6)) (q (ReplayFast.packedGroup 6 0x128a3c8cf810f222b6a7dbc15717d202643684fb5974a259c0514fa787e2133a7ccc0f30a2d3e4e7c98fe29f2b005c0668ce09e9f16147a74f859262191c49b4f8380624a2a7b8c0311edb16149454c0d83da3032490c1fd1241245e1058201122d26a658e8b1b08ee26a2533cf2304be37a24f3ca6914aa279c53384a909a13d4e95c82fc9e9f149c7ea822c9e0737e41618db889e729d44c4847514f9111e27984469d970b0415a8de69d933bcc15d8f26949b28e452689e714da1d345344c5b980a132a543c9bb18b502765438a5d061a28f2032c09d0c960192763d19b1e3d3a3e74782531bb11a8635081ea88c7118c51a4ec399c20aba758c03b09b93a9e5218a5905ea28ea73dcc550789398e01d87809cc300ec7c14e558d56133a701c1e103de05ea6d4c1df20f136566ca8daa9b4b42dc0bc4d9b84a2372a6cac25f1c7134ee5718f1e869b0d340ab4c8b9916450a67bc531210532362df8cf69887323412e8c4299ef032c140463d9aba07b480c863d05dd33d6299841f073133ae4ec82ea80eb00ac03a4cd98a3e14947a34c898a5e15f24e7c9bb139d0ace67082b298e701c410190b8909b1efc322884c98b7348c2364c4384b6380a189c31314f92e667a582c3057639d430f8efe96ff26241858a58911b15e44464a1d8e3643da4e7caed1a464afa47dc6ab11c9223632f865911191a862f886a1113523767e18aed08ce11a42a98d22911b07c4270889a86db1ed41b64145846a091c0318249028a4b8a333c5a92241179667082b08aaf0abc7ec8cf6803f007c1b0832488b3395415c82c31db5007e19683b9003e26ec192401f81c20ee444e83c3003e4644192863507fa184c22c8c730525116631a8e62803f03841798067003e155c22c841d082e108c6cd4459864a18d40708d0518860bcc0338cf501c22e8429c8355022a34142b6860300ce107c20a8d711b5236546e689dd094a134c0df87af0f661eac8f487710fc24abc333897312f20bc4339822f0bca098c2e2881d111a11cc22c88dd123522364b2933b16dd199e29c8d7113ba1ecc40a8dcd1b2a39ec68a455785e6019c2ab841d1d4d155e179806719ea03841798067083e10544e78ceb0dca155c50e89c88aaf191c2ab8b27026226b22e5c66109c239822abd11f12321cb44d545358e763eea259c351180a132200fc3250c6a03846828c4307720f0c17980671b6e0c0c69d888d0cce0a4c370855711f633d40708ba10a7235c44ee87b11082019c00f83c3077e14d47aa83b9113a10546ca8da9094a0fdc0df848107b6028c4be8c890bb6112c1a8891f0e8224740d1837b0a760e2c3dc87bf100e12cc3ad85a30b2a172a4bed1e91b4906fe0df8b7e91f7019c17980e1003e0a4c6828c43064a1f4416c828111f6032c21448fb81c20a4c033801f0fa2112c14081df03ce33ac20a88fb093e070c5cc8eb10d7225f247dc0e1082a0a4c03384a511f633641408eb1015a222459549cf939e2cc462d8b8c837f11cc0df4e7b9cf6468499d896e9cf7365473d8d149d633fc499d8b729cc716bc7314c6384aa394415c8ea097f32fe46314eaf92ca246c23a896c9d5b00e40de81b70c153a9e5a589b918b62c5a024ca7915f62aa40248b729d3b3c0c0104e7ba3422de2731c55703e13986348894a9c9b07b41404e4585b60ce40ab48fb92ca25a448d847311f52fe600d8bf902ad17965d085390bca375e5cd90151719373637886e5173528765c38c5b165506fe50e8b8c837306fc0dc815690e31bac438401f95a62b5c55f801f1331302e36a8c0a9b8f0ac42e0851699c303dc670412383c6048a365c6d90d9619ba4c7cf4905763bf24c5c6ff0df618623cec6ff0f3926062398aa692eb262c4c08974930739cc15c8efc930326044c1874d131d155e12285569b0b148489c8228932f36144cb4bf985e2066c9574a0f8d46187224cca0f0a222fe21a6c4990699371618a8998932f265c18a8abc934b42742fa80fb81f603dc4d282ac9b532e842688d949b4b25e41a84d959ae225a46ca8b729b37255c5a88b1716823656379933a9b132afc4cc83151475308e611849100362a2c1f64d85861e0c244d44d758c3a275e2e084e08b1f163c4eb480ba10a202a400c801129a137a224c491089135ce2c288ce888b4c9c29092768633111418c4d558d460c0a6a8c4df1769352e30981f09a8f1d240ad4d3b9b6e1bfc336830309be0c9269bc309061e26b268ec0371a39202e40581c49a671bfc2144d2f8c7a43e2694cfd31972470268ec02f0066385a181c6cd0d86199a0b9c50d02e50bfe52c864714f10bf617f82fd15d20c0c4d64d1995e2224c54d4d15944a2884239897a91f7252447d896899d318549098ce89a172d4c532856316a13416008907099fb158c4af4cf5962e2d3c5a5801f137133ce76c82b91cb5331e4278f9924591d161b0874491bf11cc46f48c38276230a2c4c6e50b11064610781908f1f15543c74bad8a4e0cca340c8790d01045e01881168bfb17f466340dd8dd62eb2030c06101b9113624883f30a060fac00d8505089908ce117823299df135c8be4ced8dca1a62219c02b08650df61be913096331bac86245758c7e15d2573c20f224908c65488a5504622b9a535ce4905723a6a505cb19163926764ce89b315820c3c52e499d933a0c2c184898a933b) (ReplayFast.packedGroup 6 0x1841de821702f604ec6d49009208205e421384dd001e0a2c1f285730af2109c10b8da9208240240bd813b00fa04dc0bc84dd001e0a2c1f282850046004c96d855914ca374c24d86590cbe15b40cf89d7038e202c91c889b0afe23344d98693224621d41188eb68937085c0bc8da9084e05ec26e82850516299409d80230026003c80490410296033c24d83c707d2144451a86d1094a2a4224dc17d0d8e47e46e98593108e0d4419784870e510f960b9832900ba28d41f492392035018620d8421084a007403e8da9042e05ec09d9009208205e475884dd10e639ec1e2800f05163744285850d0aa20fa451a9239119a131c46b805d0cda361c450401d80c20ef4070828b00c2085c00e81e71d6241120dfcd4304be247200ec21701be055c09c82850f1a091c193813700c2109c212842108360ec400e81bf1fb2429c7fd9191094623340f4401d842e055c09c82850f1a091c19381370fce109c1f2849b0ada19840cf801d119a373c51c449b85e60c0c19f8f0f094a3ffa1f2c2171d62033c24d8351183a30d41f2449b842e1e34193815702720a1412381370fce0bcc21380cf23221bdc51a83e5033e00744668dcf24510f966a1891d147e247a19cccc323be0eba0f4cdcf14c9078e7bd9137219616144678b39065e2a120cfc6ab13ae2a6c2664061883610842128083042e033c142828b01be0ce47e68061076e085c041828505160ce47e68427019e01843328b5b0cc605f432e918f0ae615e4179819f03c613742e0800f0026202c0f484cf0936406a0f4c87911864b1a0cfc14b019e301c563406185e618fc03091f11a221f9c26e819f00463d5436e86931f4e2992030c63f078a0bcc03081671eea055c6b490a321021b746aa86f703d101861e28175208a2fc409b80610a161434287854d146a316c1f28bdb15350ce60418217050a109c193813b0f1a05d40788f7511060ce41e2817321ee455c83382f3196222f436286cd1c3e133c4be868e9c3f1ab4461c4a518710ce609d8063075e14342a891df0672230a441cfc3033e220a62dc16718b501d602280748e5332447478fe50b0a1f0c46787291b562d7c70f4ffb899e1aa41a28dc69bf7097412d8dfa890f121c18482f715d13ef604792e89f4f44dc8658b391ef53d8e5c58a589183230478b82b91d1505f6296817c980f1d046a18c07123d3b3e0b991568d1f4b747de45c1946a17045f443c98a020f22251c68f09453b0e3428d8c894747a47d384a298b700f4325463b84fa18ea5adcce116b5301e023807497a3426c408407580ea00ac80e4b5b9d8617044144a9b86a20abc6024a919366448c58a823101762a4254bc2511d7126ce50b8b65163626cc54d4a0b96b6282c1b487b110823b3c7fd932b152d14265e88509180d1b761a88c5b180a1b746e789e697f32fe4941401da3d20072787c32306064b1c1a84ecf96ce2c645a34e0190822c626f2cde505763802706cf0f05763d8a608ce0d058636fa5fcc2511d9d28f609d8174936716a4868497786c22fe234ac5c50d29253e29c8976820314e44d98203129d03260f68101019124860fd8920946f28dc8918a3c936714e44bb89b28d6330443584141937605025ddc62517752b7e2538b2892ef082c56f4829a0d620a23bbc77712ed316e62d8350a263134c26b84d916f944b687c8fb92405297e2428a5e91b70e0443785468aab15c42aa83c48dbb1b7446d8a1681ab08248f280d491970a044658720997b0f0c0bc48a38a42228a36dc1211eea444436d48d7a3363c8236ec8d70db906663618cbc824f066409348a384b2228a1d5c505075533be1ac8cee997b1b3c65e40ab85e602aa893c5a30b4a1d6a80ad01515ad1f7e3ef850520cd267e0468c97133e09b2892cc0d05d92fc682283c523e22fc248bc207122d44860b2807f032306441494fc78d8a3f1a651cca30789104e1db8412a23716fc2144fa184163e8288ac3c5082e0eba862d093052539ee73d817a9b4b0efc6d250bd8c9605ea853cce10555427e038911ea1371e648c246dd8dba2da2818d019212a0a026a3c6f306d64aec3d781d31a8d36c613d82f09b4f369c1618db09f672bb47d99030a1170ec44dd47dfa52e06543ef49d993b20c9a843c33906a142161b09210a0f3498c2869266a0e306ec0da8054a0db0b7419d81c4a0d70d7c155433d86a20d7c19e437186e21c1219ec157067a07126f1cdff0576378a5adcb5b16c9416628683aea0a71b148254bd59eea13745ea812499a72d4c6698b4a93b3276445e47dfa0ce4a5c28687dea08f29fc53c8a590d3e27aa2c6c75d1f4a16326e5c25f04aa372a81dce0d04a63b4a81cc25f04aa37526d9c2551b6540c60318247247a016c20940c9818a032245ec8bd064d06f61b0827b05be06de0de81b702ad1b7e00786dea053378c1298e9aa04b372c12a8dfa9a5734ac75c501b919a30e280acadd094e2b52632cc6514f1400e6888fc3064d11ae09e846b08cb1b142324fff957e134456b4ff9832a12727eacdff04a63af2232c6cd0daa119231fc671048d06fe30f82af026e05d20d0c1bf0c7d03f607e81a09f9703841494fc78d9a1b5436c846481f703ec15746398c3646b431c82f08c7f2bec5c38b0f19522e3a1a6c1470c7e0d348e04fbd94222d545a6912d169d3ee6280850b0a1a130c6174f818d16))))) (q (q (q (q (ReplayFast.packedGroup 6 0x252c13f82928193006444e85f115161a4404184bd0926032421441f383e608bc14c8aed041e41141e284830be230d2224c4491579247628d90628cc7083c44e808100fe05a40dc888e88932b34952867915710e36107817702f2015433681ed1af23ebc1a78349071a07ce450906e826f0c2417a8a4480ab01543318cbc80ab07cc98581790b360c8c00c8293041e01547d783431326429c32e930d0af222744b98e4d0d9e16bc30083bd026e22742248c5a918f16fc72641f380aa083c7d790bb03e61b1c1a4838d8032231a0f9c019113a020403f818f041e05a492d815680ab0064346832300aa032c1494055841e079c0f990ff00aa006444e808106863ebc3468323123a00840f683bb257e19942b98579019a09fc0fb868b07192476061829291af25a489189488f033f9c0478c9a85a7227416987808f472d743d148cf84ba317a461c019065922ce6fc82bb1bc122ae0178be2910700bc222c2550889026e1108ce101363a742f2409b84423384171809b00410ace126850d0565202e4f5810d14751fb6001803f04da09cc12546dda5e61322347c6c505ba20a2306c5df0c191a0e8278d791aa1119623284668acf149c2844537981a302c17744578a6e3a8c22b825304aa1a3c6f3445788ae3c2c01b8f170a4e45342b3445788ae0ec478644578a6e3a8c1de8f150a7a3c5c29385670ebe1c343b287270eba3eac78883bf1bce115c5af45678ace3c5460c86828acf30642f38f0b077e379a29bc5371bce159c71745378a6e1a3e1e18f148c7f343c3be45678a6e1a3c78a45379e2e159c6f385370bce1d747d2863f1c5d159e78b85371db609cc717802f0acd1b467e78a228acf1484511877d0f823f9444145378da23c5429b85c30ace379c07083bf05263c2c8cd825d06de3c022b3c5370da23c5466f8cdd1c5e1b742f3875d1f56097c014852106f614ec0238a3f030e211c9368c4d01a6034437585a70c4a11d40988461108a207c8e685810eb619d403a44618fda076493984608a6f1b4478a85371bce07d436e45378da23c544058f0104ba148487c85371c5e30843af870d0ace1934788480b90161b4478a8f17115638ba0fac52104be07d42f348ab9db61614144856904be379a405c6d11e2a1484110814b0032018c78688471bce43e490185010a16154c617880b063a39ac78b82930066170c76d85851862220e1df8f0a908f148412f804700c9202e0b791108e530cd48b988608dbb018c78646d19c5e43ec6f3868f80523c5c36880630d1e3c34780825b22921d943938ca71e211b4678b863f0efa1f045db86828d1f1a3c1b792168d1f3c5c293868f011a3b6a347c0cf08661a0a31fc2730c7d1a0e1de8f0a8c7f288c76d45ef864e47042e7cf791985170638d92da8adb357403185ce8a9310241e245458d06164a06cc0d922ea040229cc53906d5121e2438ea68a3b0a1c87b4509808a094c03242c98a16140c8ac82c8888f22cc5a88b4116a6255c6398a64871b111c1c644cf805e48d461044cd992e4504199446388c6055a263d28304ba2fe2251c5050a02336a24dcfd923d2467a22ac37f0a91014e2f282b10036014a1f2c22f053208846a54235863e08d21e4d31318990d7e37890c916310bfe18f801e85d33fac17585f501450a7e4cb8a55130e0c2c51c428986de007a137c58504dd09965718f20842f3d4c18c41e38d8e151207cc30f237d037e81e88aa817b05e410d8e62810712e48ed407d838a0b742f74073a0ca419c07c817680cb00a4854405380a60332030c6c51b21012660582f0803b0aec74d401981c20064213821703de01840f18019003a012403081a3019e1084857800917ba341c22a826480c3020c00c8e0300320a64117835d00921b641af8361232622f432080650296033c1de817d00c1019600c836106ba2ecc907805d19f2340428e801905322f640a580cf00e5012600c81ef042e03840ba401988360064213807d003a0a141a790a11136197c4eb401981060074142807d076e0ef4210842508360d2405e85731f9a09241448ae7023a046c0da80df14ca006403283c7050a109c58b804915322bbc5a0901316a10a267e6801d06860d2410b814b019e12940e0817921fe0bcc853817d180e3ffa05ec01d06860d3c1a4828500fa156410b8427053e4404573811d023606d405e8a1d0f1a1f9c1448a5f00ba322c5a88dcd141501f6070807c849f059c1e4407d80fa085c210841b049e0ba433690af1cf60f14280850d0aa2008a174c49b049f01f400e8ae7094a05e419182f30842109461c407d803a0f942108425042e0bfc804807d216e3dcc8208501050a0a2c127805d1ba21214283407d803a109410b82ff20123dcc03e88730516374402e82e887cb05e417fc01d07ca0bfa24dc01d07cb059c10b80df079306d40ab42ff842e0a2c86a42e9890a0bfa118d19b1bc5067e1748d2f222101d629390eb22910076070801c80c3002401b8075053100762138217003a07bc03083bd033e078e0bd81c78cc60f247fe419f9326085c0f7817b001200dc92f82990296033c0be819f0c8201d603a8508833f0d841ae832680c30384030801d019e10841d88d0717ba0a64117835d03c62992030c217003a07bc0bd899306ba10841e290af21090076070801c804719b46c3861c803b007421284210836) (ReplayFast.packedGroup 6 0x2a4c517801913220c542128aa90c8e0a142ba842515522a4c1b28019064a03845178991062a109c5558473154e051420d8a9f265615646e84575850a15d40318a93084e28bc00c8991062a2aac98b87b3102a1bcc102842513762aa44c084ec8aeb2a4c2138285145e00644c8831515564c5c3d987e1102a1bcc1028425155213b42688473094a2a9c93f8cc3137615d47e18a9f073644342d383ff078e439a603c9c926122892517c285145d2fee1848dc497f30084220889090ff21fc47b4bf18d962842249c493158d2a4e1458a9297db2b6465a8b9c95270a1454946f99d9e1be41b14be98d4607125eec52721d608a245bc8b701922f6e15c8456916f0aec45b4bd983060cd25e5ca6f14f629644c28934952f2f2c96048cf98be233c54b4bd584a209747684bcb84a209747114a0b9c22095470c40098012282a475c00911d50ace00482b28183002406041238012048a169c00905a5198e00486628137002404d482b801220aa5dac00920e1118e004846288cb0024232468380121a0a029c00900a5170600485c080fb002403e4bb380123912127c009049d2e560048eb08c77002431d4b5f8012429a5adc00920d92cf60048cc0869b00241a641b7801206da235c00908d52ce60048bd4963300247cc4acd80123eda28ac0090a29172e00485ca911b00244464abd80122fa22f2c0090bc92ae60048eac9537002467041b9801206e22c7c0090b1d2a460048d5094530024514414980120522542c0091769252e004894a94bf00245e548ff801223fa47bc00911ed1c6e004871a800b0024002460b8012182a2fcc0090bf115be004856e8bd300242f445178012145a270c00909c1137600484dc8fcf00243f344db8012136a1dac00907690ece00483b2872300241c841f7801207da0f8c00903e107ae00481ea838b00240e241578012055a52ac27d239112262448c1717da2e5251ac4ad0402468480690ce943b0ad415f8e66824f006c8ac861b024e0fb2492c2c10191234e0048dc700363e52429c00f1f451ea601c8f8c8eef22743a24717a1220c8431a86ff25aa19ac3ce82a911351b661bb816d06591b2e4dc810d158d13ce0ea88b0890700246ba4475865e3e6a1f9c1ad10a50e662928d1f109d0d8e0048cba86c3313461f847524c90d7613e90f686a700ec38b43058a7a120a14cc5b5223507be1078213064907862298a1c801300241de83bf03de07841b1835d0532006470181750526107c8578bb285331b6400483b103de11b41a983bd077e0a6451a86cb24a233e45ec825909e507ee0fd89250eed007e1f9839880130d844698a5517f600241ae830518de497c00f8cd719f20ad45714305801229541b08ba91b3a1ea41828cd694ab00245c9829891a700244698298803f05bc00f4a398032485a1b0c5d706c228e4649919b001128e61b1835d1f950d861b0932f0032496a51ac361265d28769258c1294170ed4337494fa34e391a388c2590e2124ce4e589c1135a4cac4e4492192ba33f4499490586b6481c5dc47e98b5209e2306c6eb120912667ed811726222f8a1fed07f07f90396046852506f216140d581a5004a21d4945838f08661b943dc80d11f4a288c2d485cd108a0764072804303a910b62fa842c889b148c3068842873311341cc800f00221262306c76310721d9401982c30bbe1fa430643ab8a220eaa47cd25f11f120b6293882c8d4314947f3468fa41a1a821f1c6d50d1d072602d81c8818b03141f1419b83360cfa080c10109c6253a369c20112410666369819893af0834271897f00323e824d9cfeb224914562998c26875714541d549198a1e3ee2350c6a1206d1b068cd8e3087030e04963435986b21b8c31386c081fb03f41fb41fb83f607f40ff89188daf081492786d6911f083c447499781b63f8441a40d98416446406c498785863d5a429c02d1fca1f0c3a384b5000e044a064c0c91cfa466c4c38e890786214c6e14987819239f48cd89b304be09746e18e77130e0a241b78690930f032473e89971d16149470d8fe50f723e944c34997819200dc73e485384a6096c72988531ced264e7d684c909024ba2064c3bd0192265a416c08f229220b42c184cf095601d2064ce8b1d12264c73b80671d0a05641d880c884c30984326815920c5264e505851b132526ce7458e5d0b0a275c4d98dc30b864862505c3b11d01275e4eb89b304be370a4d9c3bf1cfa0f0c74485c3006e148474589b31861275e2eb8e8890a7214c74585d71cba386c046852706de0f0c6e189d7052614c406784331cf9214e72e8e8b04e60f0c6e18e1b10a6288c3be83bd0f820e3c73e49d780c6152c124857d139e0c8418f8e85052610942108bc29367161472e4997877e370a4c9c2f30f8b097c023802900ca08a43e2818703ea080c3ae86eb18f64bb24c3c273144639724bec2b508ad1da60239245189916e684a82ea8a8b16e42a2469180320a4a241c2590ed22ec206ecb3d051a0372224c34b15b90a8e33d82a322d907ce0a0844a8193370c4238e8080ab0e3419182f300aa083c7d783430032180c330834f03e60324985930d15ce04e425284831c9a231c20783f5085212e42248493969a2c245778ca91695120e1c6818f80324c1a064c01924b6006444e808100fe063c107888f071a0d3c1a18faf193e198419186630192)) (q (ReplayFast.packedGroup 6 0x1074562429781fe136426a84d3054e342485783ef07ea107420a8b812262439c4dd92b716162bd4664829715a10a9e15383a7086a1f3c3b383cd1a4d10d6221860e879b0a9c30782a701fe175c2938c2104b6094c6738c870a963ff21d3c2a71a4248bc3e787671a4e0e9c2f38bde874f348491787cf0ece146c01783a71842321c12e92a319cd025e04b8caa854f03fc85783ef077a0efc15387cf0f921d9c3ea83cf1aae179c5f542a7a45e110c5fe411181fe044460782a7184a42bc62283ef07620ef46168c29188213ec1e642a7886a30a41538c370222303c07f84d709a60edc1dc8c411782218c3df87f508f2190430c834f024110d666a82a70222303c21a8443182a161c5e042a7986e052c26b84d308f61fd43df8bb682230a9c612811117820ee461483c31882124e2498b2082230a9c61284d709a604446148c3702aa11ec3fa87bf10c60edc62042a7877e0ec45e08c2902230e2c61b40ff81fe0a9c0888bc0854f0efc153411181fe0a9c1de8c4104be03fc15383bd188204446228523186e0ec43228c2924ca3ea4221438b89ae134c0aa8c6708850a9e07f8c25022214a415380ff188a30ec97d88070f7e0e2a307c3c317bd0a9e07f8111184a183c6078035186e0a9c620864907862f02324c4d709a64a740aa87f08c1f03fc61b80ff0222135c269860f17824a743df87f5152611ea307c0ff022200dc15383c3188113ee39187d2886b136426b8d6481ff03fc21a8d27006221446a28d8302220a9c5098d990f720f0c7d58958886b04441d883bd077e35146cc8d8318ae300a07fc11109b2135c26980ff07620ef41df8649086a13ec32284790fde1fcc7d58fad100a48bc1e892fb0c1d13ee26c84d71a822ff402383a10f9e1f2c3e48767100e1f541e892fb09f510d626c84d7086a1f2c38986f91a811c4e26b84d30c8a48bc23c92f71a6910d626b84d30e261fd421a84790c8a35aa324cd391afa2fcc973922e8c1f34c400f8d3c89f713ec2f38d8a89f7007c2f38d5681ff044429184d909ae13ec1e183b70c1e345c5ef8d09008e0e843e787cb0ece1c4c3fa802509ae134c23c84350c92344c673822d1842094c15d8c8701fe3312307c4fb076e044429184d509a600c4426839307aa1efc403860f1a621f5c48a92fb082e34f42488b608c1f00c41c987bd1fba1ee47d581110a460f5442684fb0786136426b83a1073e110c00184f717d612d443a886903461a4c5fb87d7122a105c69f44fb8222148c26c84d509ae134c27d8d2100622134428839307aa35043dc87bd1aae3eac7ee839f09ee21a46c5849107e22a3448a44fb822213ec018885107260a9c97f87b889f7044426b84d309f62f7c1dc8d090c1e345a27dc1110bce135c26987650fee13ec68b4a9987620edc6904a93829642aa547c49307252a3620b8b6092b3110c601491589b22d02428c84d022214a41ea803109b213541db8a13122a1efc6cc8d57100e4bec20488511b152456088852907aa00c426c84d514260a9c3df8d831a9e201c97d84091aee214624883f116892136088803125fa35bc1c987b91f56213469a83b71ad60a9c6b1484da45e110c6b583c317dd1f5e26c84d3083a1c9620a8b728df30e840238bfc8c1f1914428922e854f135c26982a68bdf13542698beb0fae2fda27dc64508f1124e7fa922e854f213450941119b4604441538d2d0926352466a844289270a9c69681112336097c1db8d9e8887136426b92ea854f0a9c1de8d9e854f044426c85e70eba3eac93683b11a91044660480e11812044415384431892149c2498d9307e20f546af4493a3963124293914904aa09746508d0305124a8c0a583f3019104466048111054f0f0c6cf4111981231241df8d2d03ae1acc26b91cb22920a9c12a825d1942340c02b811106de03241f482b9259a115c4ac901702810e9e29d84d909ae0954027822909f60e9a221c3bf1a590fa626c8b1509a6105c58d43019e7a3b8c71a81171e3d0b4e1a48292832313f413e81f681331a5c3074083a33637a2039c6f90c31001620e820f06920d0c00280830972065436286c30dfe105c8b1849f1ef201cc04c83e90a16064408d811d05a6113c45e4191800a065425c8a1880e700140ca84b901061b0c24f86ff0692108c20e820f02ae1e3447f8139064e01cc286850502e625cc2f490b7222900161078493027a00140dc815709e206d482286c5060100162f78493113a1414002851108d5001610781e7092604f431b846d000a0d2400c8423113a064424984430692108c00c930d010243122f7c493041e17bc0e0907320a613c22f7c493027a0d0c1a4930d0e4a01fc18083b9122a18cc2f74a2f877e05e238bc20f0032046c08e8a8c89270d2400c8423041e1c5c7e08a2f023604742498a8da18a093a249c41d08460d2438b8fc113f228bc54683431ee6124a546c019113a4482517c349113a27d403f8081111d27d686b930a8e2f0d3c0e084a506860d2420e8a2f20f60bcc4fa8717092528be1a784a5083a0d2409d8a2f0276108c0e08343083a0e341798492945f01744fa422b841208aa4fad2dd169a2d546368b1693232afc5938b29160a32a45744981827a0c048044575828a2644149857513022aa22bac34906960d042ba4991883e2a624c0c41d153115d65468aad151e1d344fa4145850a) (ReplayFast.packedGroup 6 0xe1c7cd41cd857e24920d8c21b0f19058e807879f23321fa2093c6130c2216bc5de40f784161bb403884770636468c8db81630d7e074c0e691a4819b3f7c5d6407d8bea0d14158801100fa10342108f8e80fb17d41a282b101ee005c00d82ad1ef23f0c1a58cb10d4e1a8c111807d0daa470c17780cd081e455c2b781c6819b038414480cd11d501f62fa83450562006c1568f791f861aac81192b706961a9c351822309be072c0d8807d0c360b24172842d024e10541f5442d9eaa0fdc4fc85070bda29940a584c7152e233c1f9894e824f1aac35385f50562408c093440d8d4e17d41a282ad0d4614cc20684df0c3510361de840d0bea0d141588011055a14cc353834f044616bc2db88d30c363e3c40d8745083a087a208cf391e7a38d44168f2e881b17d41a282b1002233d2119c2330495049e00d83ed1002140c09340cd80fa09fc14985b30199102e7bf92ca88132274208435984e622142d7401380260d621f4c0131209039600980e487cf004c23043d580261a521e7c0131fdd0f36009911c874f004c7d843a1802627421c5c0131fad0e1e00991fe869b004c3aa41d98026076214bc0130e310856009871c8427004c41141d78026207a0e8c0131039072e3538be8836307ac1b14111a17611ba07fc71b049903167a282bb1df5030629784e10145004e14b8012812f105c5a0401389aa134c1c384d909a61c9400980c11caa03fa009c0130362106426c84d3168d004e009841b2605004e0098097018207441d340978182134c0e88a168027025c0608111002600c407f84d30a4a06c42148a1716ca256c1c983d50f723eac06292f1035a359c6a985f3092a125c205840d06ea0dcc23181c4818b135c2698b590752030406281cb18c23174205840d06960d041ba828306e6110c526834d1a31025e06080c50d7a135c26981b108522d6450b8b6507d20ea40e881d7012e31720ebc1110d7a06b469e8097812e43420e8c0c503a204420d8c1b107ae4c0a0e8cc75035a363a0d8c01307120fda060d303082a4c0c062801307121af426a81cb03ae1acc26b84d3036225cc5b08b59032a03040e1895b04260fa452387b30f621cec420841907522d948bc85cc836303fc4df9303083212940d18013022203fc30186bd0d6e135c26984bf03622d645b28b69075207446ad8ced0a3e0f520e8c111002600c426c84d70a4a0e4c1ea87b9096a085469841b1897e4c0c20c84a50346031408880130062136426b8409092206c429283930f723eac25a8003074231749788d348363031400980ff0c061af435b86b309a631d46a28493172e1a645cd40c5852e134c5a780c500260e241fb838b097a0e9c1c584bb094a0a5c08180ff0c061adc26c81d103961acc26981b10ea221ac34e841517050e2e26a84d3052e0e1e26c8b81082a2d8214bc41709b20a5a062c0c5071603fc4c5838720ea04821c3c0ff071603144c591da818b13642698b73079a03fc26a84d3081203141c3921523822c021c3c3cd09a60f5c4dd8af0818b1024206840b079a040c009838901fe134c1f39215092a125c06283e107ae23b421683cf0c6607ac1c380390a9110b626988ed079a03fc8c784db1f8e14bc2a443cf89a62d9c07f860303961acc1e789bc87cf10241c583cd09aa134c23384690d9a079424f8b8e879b135426b84d322622d641eb8ba287170e2c20b84d709a62e1c1c5840901fe49841e643cf98a6167a1e6d30f206d0e2e1f8891484c306ec0ab421580064be204bc111002600c45474013812e105400984d3169d025e98180138222025c009826109b2135420b841d042a2d12130cc5909b2098420b8297883a2d02130d30301fe134c20a8a17035a395468d42158972065410a81c28027025c1308013094a0e2c252897301fe0ec414b9131082a10b214bc533052d0e2e130897309b2135426b8215038606541d8841723b647cc5bd429788d24afc32b4013812e098407f853307160fd47c783b1001e004c1e68297079e10d4216841709720f9a21ac465261e3002216c4d709a62d621e7c6ab01fd0a5e07f86ab01fe136426a84d7079e185460085f108ca49c49378296879f136426a84d7261e0f3c14b84c4879f03fc0ca88a11f010f361fa80ff1f1e00446bd84bf11c90e2e1df8bf7076234f422187cf0ece179c1de8d8a854f3efc9154261822209841f783f5054e0e2c1d381ad1aa60f3c3e987c708860ec469e43a789b2134c20e8415143d0e2e15383ef18c20f3c3e987c708860ec462e42a7854e0efc5e242a787ea0fbc1df85ee84c3284408883bd076203fc29983bf054e3dbc130838b17fa2f94917842d0f9e2f4c3b382b92162300a1c5c0ff0a660e2c6be8d39245e097c21687cf19a21d9c929438b81fe4bbc1c588fb1a690a9e1de83b1077e04447b78261035a35dc5fb838b1a79098607f8603178a31a462e8c710a4209843e24297882e2dea04bc111052e025c1d883b917be179c54c409787621d747d680971a1a10241dc8bdf15321364269825f054e107453842a787621d747d680971a1a102415387e51f4a32ac1d383cd24d2349a1e6c0ff065e4adc662829d053610f43558c231a250e9e1d8875d1f5a025c6868cab011a2a641dc8bdf04be10243b2872f1f4a009426c84d31a4e16141378b4717ba325c197845d24350a9e26c84d315a2))) (q (q (ReplayFast.packedGroup 6 0x9ec47581970565098e19082fe84c317d403e861c845b069c8528bb6843b04ec64241f5843210b434689a4832f01fc0408196836f4c6417e418982421ae401540e193ae4c6c503405f824200aa029cccf212d012e0c38df100960f0c79d404b830e37c40708ee3009638d479e8585005e061c6f883bf25163c7a025c5211c6a3b8c046802f030e37c42e1804b1e7a171402982550aba0efc78f8d3b06f20e4c25a87b90f863e94487873124d2288c14e867b115621848b98bd880a7017c763404b8096105c0c48f1f0096061c6f883c307723cf466c8f3b1e5207d429d8ee31e3e06dc7f287b91f4a0de40c38df120860e64487832f04e6176c149821d1a76014c14e8ef883eb012c0c48f1f03ea14940db8fe50f7a3f743dd870d0f723eac1bc81871be233c420b83c307723b8c79d8f290b0a0ccc29d85c70b8a1d6c077856b045a098c13086ff0e06248499d8b1c84c7061c6f880572521098679d8187252208bc34180bb12422a7499d8283163908b679d8827080e2d2401f8eab0dfe1a0a0fac525036e3f943de8fdd1fc63b8a0dbc0311c69012e0c38df107863cf479d83b91e5214ec1df8f1f0a3e10a41fc82ad1a763b1c5db92910f721eec3de80571f561c347ee8827073e012c0db85c70ac607d44ad8b67259a1a0c3808b1a83eb2edc3de8fdd0f823cec28f864703ea2eb477141f59e7617142e381871be2015c2838cf10d2616543ab85db0cea18a430381d11e7e203430b92cb0d061c044a241b792ba2d942b28bbb09e906260c383bf1be1061e0c38f3b077a3cf478f8ec704a634ec71a802507261ef47ee87c30e621ee47d58fa5030e3cec29383b71e52011c0c481b7074613dc2a0853f264216647c886e510760e1c9348ee2836f02ec5118ee283133eb41bc80250b06023c93a86a118360f4491583d30e0e034c2d38f9102120624255917b1089061e6788f3d036e171c2e281f507623ca471a80250a76011c1bd851b0bce28fc0c388470eba03440698fab189a189409883e710ba075c8de85810bb906de0db81f58ab2019c6218ec6836f0ec40fa8f2881df188c33a86050dc60744641405f87ea0fbc208402180be008496d40619236272c4d692a9138100860a38ce5004201840db805f0ab243dc139814515b2266449d8a3b15a621c456d406180be1472010c05f0a3a008402f859b0a96093417380bf0a96017c126814721ee09cc67281b7025205145698ad713322b6451d893b0de211cc84f4021877a017c96d805f06ba14bc02f80210cbe0fea010c2e70a960884060858f181a00841e1803c8043152c02f824d05ce43dc13e81b70b3607741108287004214bc644865f03d60f94345846f181a00ec34783f704ca23a445f402180be152c87b82870b36339412682e305ce00840b9866b00c221f402f90f70b3609cc0db80a395c63b74792902d1c610086010854b00be09340a390670b36017c67285870a9609345d7817d05c60b1c0db822c8043152c02f90f7050e09f4077859b044214c401d8cf7014600848fc859307be42da116c22d15c61d7477982a51e3906de2a5805f049a0b8c87b859b04fa01cc0db88b680e7152c110888d00e506de2a58ccf179a43dc14384bf036e152c96d8121039206f485582a10dbe04fc2cd8147050608bc2ac8261083a479c84183190bda141a130c03b0242068c1308115174234dc13192a900e2227c5e142618602267469b8f62837b06d413041b78bae2f3487b8285126a246c1878bcd21ee0a1448d854b039212fc96d8121020615641418949069e1bcc4b781bd218e194c16a81d3025225b44b281b71f8a26ec8f389610736401c4b441bd979a43dc142891b04fa152c96d82a1024206f426289651d5e11cc31a888d017e25a2262c34317c106f65e690f7050a0a0c4a4891b25b604842ac859b037a0cb48f3896908e64cac4b28fc512c1098e14282630eea1dcc3a5873b0f62131448d931705062522262c103266e26b40ad82031fe512fe5e690f7050a08bc081855914f6272c4b58d37040601c413187750e961cec87444b987de0f12013c2c3039a009a24ccbb30bc9124e0e2833b0a2d119e160897c873b0e740644347876e119a14dc20b132d0a461488fe283e7149c2674027804e0efc6fc402780560ef41d88f491e5a3cfc023815504be31f401384570e3e3eac1a381f31e6d00ae73a829b1b72149c01583bd076239cc7378e7118ae1f1214dce15005e0efc1dc83c3053639d47368f551cde39cc5db822f06f214ec3dc87c30f7a2b8c7d287311fba395c7f18fdb022e243c5118be30b8a19ec0c1829d0e5110ce35384e085370efc7368e47172639ca015ce6d0056395c2498e74805739b4296802b06f2385472b8e75011a466c1c98ae308661ee40358fa503aa49a4071832f05364abc72f449395c603247368037116e0a545db87c30f7a1cc47ee8bad0d2e126470a447b8396313a23cc65b0396184430985ae88df19642c780c088d3073478144659fa60ebc2a885b884230bdc1084463a22e3eea230c32123a60f0c3ce444384320c8c6658bf4887b4a247a444359d32095477e442d843204ec3e641e18a760782019c64500660b0c43d92490ec613e441c92228483150c120440da61e17cc6cb43eb8cd2244431a8c7885df3d444278eea8593385c15c8e2a855b0de41bd8f4c8447) (ReplayFast.packedGroup 6 0x8ac0ce851f06ca30e425282fb11b2093e08d848e84572d3c0ce8b530032255c104851f188e1ecc40a86ef14ca08ac5a892a1049e3fc485a8b410c06334c252907f22e108ae1158aef033a2d4c00c89570412147c62387ab201e299420c8b4125b20a1c2ba422b833a00644ab851f14ca08ac5a88b4f16a600644ab8209188e1ecc3f088150dde10645a091d919a626ec1cd8287222615d2115cb4f16a64a847f88b4124fe334a0cec365003229942c0819d064218d42308bbf25a20a4c1c68c3904fa233417d868517790676532858106ca006457785650d2606745a790b30f5e1e642b8859f14ca160457785650d2606745a790b30f56403c00c895716824b649a08574833b160400c89570412108c20b850f16a22d0437989dd016a4aa43d0933b0f6608ac099813500de1f8404f819c8acb2bbc53285810032255c1048b550dd20dac3d787b30f321f842b885650846105c5a88b412552122c99d82590736159a2b2cb55169e16bc03385648b67046c57345af8032255c1048a650b022d54374836b0f661cec1b285910b3f106464682928b23255c7dd8b408ae32bbc11785708b030c24563457195da159e8eb88ef1695159600c895704121a7c508811b041e0d0c9868faf16122b1c5a591fd15dd155610d91f08aa309ec3c680fe86c717441b1453f843242f2148c7010521077e0f381df0d1a182a14dc0b50b4e0a6a296c11b16c50e3608d838c8a3f299418b8b52802b003400a824310790d3606d8739069914462d386f12339134e08d930a80ab046c02a43cf833e480a1cec03909a64a7a132c1830cf20f3a11fc53d0a763b02055c0ab07863daa055c23f1e96156412e80aa847f0f0c7b582651daa0efc1dc8f5d05123d647b48255029605bc1ce80c908ae2edc11f87b9058e3eac7ec890d1ebd099644e92a3077e3d64144814b04ca0e7422b40ab815619b453e44c78a4e46ea1d5c397075641f2257c1bd11e9127658b8b530ffa2d3a227c25d04b636ba092c0f3235e046c09243b386de00aa15bc42f212641dc09d83c302ea07e42ac8273028a0bcc2eb828105b20adc20a92ad014e3ddc3e8435d856e1054956835d11fa3ddc98d80a686bb28347068fe50f7e201c25789d70c8e029c4a442b799a626d2053c5410a7e029c5ce8b2f26562dda0c8c2d90bfa064214cc8b705820ada148c86f0cdd093e18b856323aa0dac35d885e83d30c6402e81b1a08236a40d841b790c2459c13b419d89f2122a0b3ce1d04aa38b20a9c11b041e070c573815303ce198a0b2c1b7063104e60388a78823b14f428f411b8692083c08e811b0686059c0ce81e9113a06f40f28165027204ec667864b15da170443985010aa107a60f39093089e246452f419d8e2e05bc0b3811b023a093c2278501083e42dc2aa41678532170c0e081a3036a0d3c0f4819d0af6059c6889301250e23940b78f55175e107c5328f7b226e0a4486541678af61bf408d820f113a131c0b38979229636dc55e41678af6106437e86cf209e107c0b38acc833b06d41a181c1023607a47e48299000a227424e852d090a067426383b312f21b342c88687117a0d746e843b3a0ca17ec28885050bee27641d98dd0898f1f7c7fc419d823a22745da84c70fbe0672296c1b50686070408d81e91f92083c66187e7064e36a426390f50d9a260224ec1b50686070408d81e91f92047414c852d041e159424e8cc3064e402224ec11d02360a6429681b5068607040f48fc90aca12741a78005113a1f7c83284950a2214142fb89d919d60ecc02e8dd1148115960b7819f0acd12760da81c103d20a641a7889d029612744bc85910d0e0d742b241e98532107c0f444c7836a046c107889d105617e20f4c2990bae0d3c0e08005098e23640f444c782de23642638a648533006408d811d000a0a4c8498281053200640e0811b023a083c44e8415052606d48498281037a0b9c3c685e90b4216f43258c5507de12e42ac8571126a29642438bcb14f6020c0698aa08ae3068c6e9848719224b3c08b8e8e8adf1214025456780ba012a2b2c619193a1e447038f690ace3b322a8c4b9216d150e01284cc8a832e5c5b992a9165514fe5938b6f25522e22055d1c50156012a296c5b50e410abe24c82ae89eb0c5427a452988ce48ca287c005142103de2b180f6801318c400443ab8c6e0eaa1d1c50f0745148629986568137026c07d451f808a228a28ec16918b5141e36a86da89f705bc89644f986f61da21eac5c707a913d61028d4689b7119c76444d997aa4ce226bc30b0dad085e1798216833f04ec0cf44d587ea3692127c16d049d124e41482e50925134e5da88f4887b10f412e8994899f00ac12e82511c9d0ade0648457056e22da262c2210a1a093428885f5185d12fe23388b8867f22740cb833e860b146c1824411869225d21f3ca1102420f9a1fdc15500550f9e365802a878305e41e0866c87cb0cb4193821b147908ce35186a7150a18ec11943df811625c21e9c4c120ed0e8e280850b048a33aa1cfc6f70d46184c46d43998d9a2f1c58c82ec82f704847ba80f30f52216c83c817a86bb15c465f40c18ba20302180c6fd1a650bfe2ef845308710b9e0b3816d02ad0b56280850d0c62008a062c46701890ace6dc82ad857209846f040ef81de1d6a152c67923290a860c1919484cb0b6403f8171048e)) (q (ReplayFast.packedGroup 6 0x75602886f106ca26b40ea82f3063e237c57b8a75262a08aa0eac365135a00ac0ea8473022a34dc56941d580560d944d6864125962044406880f10261d24807900b0e7207548a98a3b14ea0be4098815d050615d42d486670f360c1443041d5839e074c0ae80d181a206ba0d4c12106ca06a44d64105869204d409082fb06ca26b408281a9944a2b5c086836f005634dc53c410ba25228ea082c0b905f60d9409a89ad0692033c1a08121020a025c0288365135a27ac03881a90536042a0d4c7010ab206a2085c41514350416108805106ca26b4082844902160d2c57f410b86ca26b408682f9265e00aa082c6f10c8212b48d08811101a203c40c87490f3e402c424821106da060c33c874d21120cdc51a91e3156a413445d8ab30216041491283a1109602c40ea436d95762b9408682f9025e056c5274211863e2f8205cc349026a24ec108831f017234dc49a421192760d944d6893d05f24cbc05c41a98d92206c997413580a204d4380834106960a0c1a489eb13fe15d451589fb0cf216a4372844314422314926821113f904d602881a906820d2c1418b1312de060c2ba80b303fa29fc3808443118a2e3457f813507d106a602886e506820a0c2ba82fb03522c3c4a18a4f04160e120d4c2fb035229e43a68a3a83530a0c2ba805105f606a405981fd0cf2060c2d486e50e020db43a68443170e23146778afa86db07f402886e5070a2b5a0d4c9690e9a24ea028c3ad00a20db40d48fc1096e025a0d4c3b3173e15c40d4436d835229ec56c836d075501460d480510696123a028cb9d07662e7c5f6861915b206a453d8311075a1204028831d1e963ba471e8527011a16142cc8f83012e20bc7938fad25d20fbc798405195b206a457e805109d50eb61d683b3869606a21d6c1a906da289c4838b9f075a147c5cb43ad83520db436e845c87572f9c0908d37076506a6201896b06da289c0fe81a9165a2b6453d830906ce1ecc39d850f062b105404b41a988062cb453d8315139616045cf81a9043610020d4c581173e29ec201896b06da289c0fe8b2d15b20c241b387b30fc21eac18a89cb06aa2e5c2c884a91722025c342864707ba06a406882970756159c1d643ab86da289c201896b172e12a45c8809715b229ec5968309094a07f41b387b30fc2205418a89cb173a125c1d58b8887bb100c4b5836d144e07f45968ad914f60c241b387b30e760f722c8cb2d172e29ec4438ad88b0329ec5968ad90612160417d84d1172d16061b68a27095a0bec5cb4571972e0db451389070a3f16ac275c3411621125e5cb84710b01123e1b68bed0c3204845f380c888031d0c04b436d8a3e0db420043dda2a20eb620a8b7486db100c4b583dd139600145cb820b06da129437384eb10321ed408d820f06ca0eb45ce8faf090e21521d6c40312d60f744e58005172e082c1b684a50dce13ac40c87b507590f761a48b2d08060f721b6c36d08030d24596436d869e00145cb811b06da123c5c8436d973e100c4b5820b23ba0db440c43dd862a29ea1d6c89514f50eae1d583f7080625ac20a8b75016a423409e83c7080244f41cd857511de11b436283dd0102134c1d643dda182110424b813d08da1b3436288ef07ba423444e8bf9212601fc47f83ad878a289c64484ad116a2e7a1d5d08d027a22741cb83951f6a1a2c513918317f212b41d583ad173e0f6c2b84581a26a2e5a2b8c4bb250210fc7cf81e50d0a11b436286ad228a0fda2b3c6f7080625ac05a8567080a16845de81c515fa18cc09a8b888acf0e6c22d88ef171115960908be70055147e1a78b9e862b0d944b58071165a0c5404b8209083a2e5c85987b30e761054287c96b1f762dd224ec0b3174d111e08d906886ef0ddc210c9490807108404b43778bae2cb42ac809705f62cac1de8415163e169c05a8271106a129442287e108060f1c1fb42fb883a025a17bc6af0d6a173211acb5b11f1087e08d8f8c836321f408d8e60828b248c49b84ad127103de1bb821e8183175406040cf8da6245c61940b982422344015409794ca06744dc8ac71a6e025c5a782070172033c4ab8071051a0a0c5a885750de203dc449914f16a62bbc11a8b4a819f0a2c05cc09714ca06745638d37162e02e4213814508362d445a790b30f661f845a090132226191c577839b1376238a05cca65033a2b1c69b8097169e2c5c85987b30e7626e41038957017201c42528591019e2d447f884f5093a238c0818bf112e63f12067c19d1372025c5a7820714ca2b1c69b8b1721661ecc39d895700e20bda04bca65033a26e40678b17084a255c04b842316a1025e0388205012d033e0d88423033a26e41018a6500e22b1c69b8b51019e105c5a085a71f761cdc39d8749108a0bec5aa834f14220f9c6a6831f025e2bba17dca651f221564141881b0aea4c545774097a3521ecc39d8fbb012d0bde20c8590836310944ab40cf819e067420b8446833b067458b81b105ee2d545a786e7051a0a0c2ba801912ae2d3c1058a6516a244a41a491a114210bde0ce834b162d06c60ce8b1703620d2c5aa422b850615d20d8c42316a2067458b84171682169c53286e505062b1c2ba81b116a62d5c230834116962bbc58482f7195906c600c8957000a28440fe92c521722bbc033831d0361067600c8957033a147c115842316a2342c95480968457) (ReplayFast.packedGroup 6 0x24e6c48d3716fd01ce0dd8122802b175c76785d7002a018614580b8802b005432f852f052601841a7809280c301cc2d080150526109404e897f00c203642ac82fd0aca2a840c440938836120a039c6590cbe13840e5889a80c3036432c80150ae614bc1308142807b032c209401580c215cc03980d9050a196432f809d002a0f0c1de80a705d626cc04981c904fa00f40ee8413215613c421440a78a5e098200ac57300e6196406c852f002a0e5c13089b2802b197c297865904e622142b9810500e6036400a809d07ee0f0c855803d0506303429b89b3039209f4548833b03720d42039c273110a196432f80d90a5e11bc2c7827d05d101861398885013a14bc14280730d1207ac1ac85bf2092064c0908283013a0bf41e1806080e70f0c053827d00e5029e141852f0cb209cc4428573020a0a1404e8c8d04c2029c14083590be60d4410b8061179a0d1c0a440a784e622142b9827f1119018606c85590056012c00d815500c1027605386a70d460ed404e83631911029e04e889d014d0276083811b113a036432c83c31b52043c0f580f9256e4444093809d0501049e00c857b024d043e2bd8019021e049e14980190171043e06c85730af619641e19041020e046c00c852f05060d642fa81098d9e22741498105211d041e06c8cbc820b18441ac81f081b3175c0e340c18bae0ca2053c52f189e3004060857c814708240ff892a810b02d42d3900521e5017605a80d88037006c04b405b822e376200dc3bd1bd236ac018801b07e237dc6f68525011e160c20e8a81096a21d43dc81a30d26264a00dcdf700960ef46f48df31b5600c45eb852f0a4a0e4c1fb87b90f860f1c2eb8fa51f561cc41db8415083a37ac44e801b210637244868407106637bc228845b229600ac0bc81ad10da0fcc4ea84b5016a080c2d383de803715cc32f846f200232546ec400f80b60d2c00785790659003e007834b1471003e04b827d00b60d2c11085050a06225c19382e1145214c41db83f70a620f0c5d7841500b6152c1a582210a0a140c44b832705c22a1c19683d3118615dc25182f30a320d3c349855906ba120473283ed0aa2003c00d816d056d016e02e8021069615dc04280a321ee016c34884ae81470d142828085098615dc1108503112e01741a5834f014602747e98285069e1564025809709823ddc47e931b082a029a051c3450a0a0214261805d00420d3c83f82ed013b3dd496d408580ba14c428c854b0d2600ac04280a3049a347413e809d05320b9451482c31e9638f47748f45035a133204ec09d0109028e0428243068a005c1558299013b017413985310145021602e857704421414281889706960d1487b905f0ada005c1588299052600642128085009501761a58345069e175c1e185050a06088444b831900ba07a40bc81030986041483f84a5013a2b6c51b8b3b062e17fc55b851315810276252809d14fa0c24597409d86222cec186809d1496144c4f241058a0a140c11082ed2222008444b831881af008417640cf819e0d3c06b40cf81722cac4b480cf161e2e6c82e87ab0f3e1ecc39d80d704122b5c082820f0236041c57d82a5232e05fc5c781c3097a025a083d09102760c8414a844723c2019c8c5410593922b5c05c8b2b12d2033c5878b9b20ba1eac3cf87b30e76035c0d1820912020144084810f020e041415e91e11e66073c8fd80db00d213ca082c109021e41743d688490f561e7c3d9873b0cf2068c37982090d361a742cb8595057247847998fe9031612c440188091f4a1cc43b3826d0152127411440d7819e02e41a88051113a25a405c8b2b019e2c3c51290e50f5e1e643d9873b0f561e7c3d8884115ae025c0828afb01ae0a5484889c9021a042627a8a7881af28944b480510172033c58780d7012e1bdc44e8b2b21ca1ebc3cc87b30e761eac3cf87b110822b5c0828afb013e1f840c18901066a3fa433986b50cf619f45c784df116a205c0938b731546441c17b851b226504160c186f304120a948cb8b9b171e12ec0988a7921e22dca06bcad7165643943d5879f0f661d443d78799030625a4104889d130a06cc0d78b73094a04344e481051736035c0988afa81af43943d5879f15ae1ecc3a88183041206bc08689c902121cec4809091052a0cd4198867d01ad04c637b82f50542415c3398b870d5a18cc097c817039504160c191e3054a0a5408240d78de647ec62880d7015e02c4136802922c904168488afa819f033c05c8b2b15ae0c2c082812f026201443798969029614e43d7874914f2056c0868343144904be0678b8724fe014405c8b2b0de625a40a585390f661f84320854116e61e5c05a933b0916146c95d83c8820b033c57d812f01722cac4b48ad70686289409c84d681f31a2482740cf817225a444e80cf016a0c545b940cf9656082402889c90686289456b90e30f661f8439d87af0f321e4c37986412216036c0508097019e2bec17a84150a822dcc3cb848b0a360e6c83188ef04b2475c5c340cf80ce2b5c4e489010c821d14848832117360a540bc8a7902060c240c382c5044e097c23f860721a2449c3f740b981720bec1b28135135a0d2402881050352033c4fd8a211a2a04c496588110e9227ac03880f8819f04d417d834906ca26b406780b9020a06a4028812103aa0434569847325961bc440591290455)))) (q (q (q (ReplayFast.packedGroup 6 0x8c1eb82eb227a22944b143d7a1ca1eac80787b30e7643443ff811d10c1079630886130812014406781ff094a01841ac8575068e0d3c349842124fa2c7c39e90d309160f1c1cd81e51d8507fe03086110c260d6420480510aea0d1c2d0834f0c821a4c0ff82fb01c2033c89184070e7a1bc44e988e721862c7c869848b0a3644a42c19265106216720ffc061069e0ba45018bff05f62892097c061157e0d3c4fd81ff06621a8c30886130dee1a4c17d8ad7070201445ff90e5012e129425487b30f561ec456a87e1201e21041cf81c5025e16841ac8acf1c1220d42ba90d30a362294819439f8c6624fc1ae4381883e025a146d01f13450186146806085eb269c08689fe841b11cc22882f52246129410686f5148e1ecc3f08611069e25ec2548097138e36341e383d707b627041cf913d0ae90bd689184a500fa114410686f5148e1ecc3f087af0f320d3c84884470952025c1c08b0d05ea2be21c0c61107023632223c9ff13fa0bd617a905687030f1c37b807d2122184430983d707b60d741cf8381070607142ba854d0b6244f425c805105d62bcc5378067112506e60dc83f6846b08d458c44318c8a1c421ccc6c3073100f62df803c8037036400d43ad82360eb2055c0ab1c1d10a607987a2881705bc33144018a0a13121ccc6cf07310fce76588b287a70f4c2c3438f82361002002c5b305e612f408d930d094a134c09d800513ea0d0c20f80cf13222ffc20341118786046c4fa8005041e046c190857b01f6063c08883c309a616cc463838f07e50db608d8178850b102c8ba40e186da275c14280e0881b09f424940ffa0de410407f4245848a06a21c6c903259503761c6811b01ba05e21b1c5f1141d079631992bf06c6079496384a10819109e1a489de811f29ec52387b30f621cec3f0884114de0b54891915121a617240128a7f011e129c15392e8821329ec084831113e227a44f290db21c104262138a61050e29cc08490e4884f109c1868a5714ba02d42568888884f439434f87b314e214d4145421586b602cc10a44259d0e09547284423877e0fda201c27d03510a161048284825f227409741c78806071a051c4030145049e44e812680bb100c02e40f9880603e20efc40303bd0a4644e8290819f100c067441b913a14fa209c403179d03de20180f6828b100c0a2439f913a0e7a180c4030601038620180e0810f22740434197913a065a169c40305a507ee20181fa870322741c044078806235a200c89d111d02f644e80bc8093227402443f3913a14721f4c89d11910406201810087bf22744bb43dd913a22421e9c89d09f50f2620192ac8783227423543b588062ce21d9c4031f090eb62018ab88757100c6824393913a1a221c7c40315910e1644e88f68707227444b436d88064c6a1b2c89d10f10d8e44e868086bb22744374347913a16da19dc4031b4107c644e81f0827f227409f433588062202198c40312750ca6201892c8623100c491430d880624c2182c40312810be6201892e85db100c4a342eb88062582174c403124d0b562018934857b100c4b742b7880624f2152c40312d90a8620189648537100c4a8429388062552145c403126d0a1e2018938850b100c4944261880610a2126c40312a5091e92c8dce84430b0c793400f802a003a0a4c525029106be1ab81ae8327374400a91f7032637e210fc04b139a10742f640a7814e266a066c0f5007214b439f4037806e1a5c06642179902091a108cf4b05763bfa101c309061a29f20eed05b225504d609a872a81df1654077419d87e2025a072c08d0a4a039425a40cd819a0e4a06ec41f033a107c20c834f051a108c21380670786080c0258211137226a414380dd16da257c552838281bb03743fe81dd12b508461e182030096108c37e86c91785080e14685d30bb20c6417e904f09bd07a610591551f75077699d8b4683ab01f430c41cb9e4a32dc76e418d94ba063452d41c99f26288a0e3c931224624da092c03b024906ce24590d10142165c8314109a1ba3eea083c0f30925006607d820f020e05b410c81db00320ef416a904f215e0fbc299889d021221fc2a28292821300ec7c6908e820f03ec0b683bd0cd903ee0b380fb020e0c8c08483bd03660c0c963811b007613740f3908e8367041c0848019023600ec29990af0cc2137420a8b390366187413f84e08213041c19180fb02ce0ef41df904502120c0c96385b3211d042608386610cb6015429983bf208a0c8c07d8019031e06cc450861d021213820d9c89d08f1041e517810700760e3426e4107877e36a207dc107052a059c7e08019113a06cc7d781c707820bcc19180fb16be126c7ec850d0a0a0d0c68888c900a2033c244912313ae40bc59a8bd115d1071e7d789a4804f009c01541c38a56131a0d9c3bf21fd059e1fa8096825b282c15c8166825704ac0968714835f060c0ec41a988060a4a0c9c2511ba9062e0188ae082af055c0de908705e1061e1fb809682b70484603802a82932a041c78daa82871aec306405b9bee37a402d8daa82731e7431a8015017d04d62c1853b06f6146c3ad804706f63eb4383843111e24ba2098c6190d4e1452093c68b1121048e10f91ec821f00ec5a141078076087a082c11b263d03e606c86cf0ba218041ac8bce81af3e2c51140b981ae0baa053c2bf056a39a204ec44f1b29) (ReplayFast.packedGroup 6 0x443465c848100c5013600f801b1e4a01dc0d18e31019a00ac76e808d035a3c840d281ab005e338c215837f01d2026c1f88f1b00ea08bc05290b104420ae43558ef301d60cbc13789a11ae61df41fc80b71f761c5413387331e32013414b40eb86a24abc0fa83aa814b02343ae87651f4a3eb43978a2307a202942d6846310c101d61bf85850e163c8c75288cf0a7a308403a85690eba171c2e28fa508aa1d6c7cd85e30715026e01580e91e4a068c7188edd011a06b4790802f01360eac02583b9089a3c6479384530d5603ac7528a5502c61fac0d384371de6120424984ef0995058e074837f0b0a0234017877f0ece002c7cd90b10fda0cbc15c850d05623bca075c37f248e243204dc02b01d23c9438581a31c623b742c281ad1e42052c81f8f270d5631fc04d82b9119e3bcc61081f50eba0d447d284748137068c718802b035a3c8404080570056052c81f8f2708021aac0748e311dba02341dc8f190096077c2298c7f05723bcc04d81f504360d44265832f090209bc9358436819b025c00f801b1e4a01dc06683f11e36160c25281030e16068c7188edd02c63a944678c21191e1d747d28f9b1446060c13a80ea82c700e40b140cd80721c2c79281a31c623c8476e80cd119e058e5b8841502d60ed413d84dc819b161461080750eba1a5c2558fa50fca3c9c7cd832f019a4adc78e843b1de501de00f8e31003e006c03b8f21005e3c943858edd0b0a325c266899f0e5e1a4c34b82730eca3c9c8a488cf114243e203bc02f1e4a01dc76e858502c60fc40e5899f1e360cbc13981f307a6233a0b1c3ad142101de01584a5005e3c943858f2300ee1f6c41b809707e23c6c2c181f30f023ef4915859d04aa19dc39787652162210c15c904d10ca3b740e58163133d01de015802f0e8e1dfc3b390b104420ae47798edd24d20cbc95780e30756052c08940639f7a3c6a02dc003104d00ce161802a803f0efc00dcdf700b637a40f285331b5637642c2808d003609cc7ce902d0efa1f64159805b1bd214cc857921d03620fbc6f98def247e37b200dcdd903ca016c6f4801b005600ec85783ef083e06a4169841b0241006e0f2801b1bea00cc301819300c637ac29d822f00b637a46d580771bda0fbc10b8a23017608344d7875d0eca1d847d5872f1fba087c6f9801f009649046f7421783ca006c6fa853b06f616146d5852700b637a43be8fa50ef61cbc41784ff043e176c61e8df280ef079400d8df50066180c0c980631bd614ec1178dab041a26bc03b858c841b016c6f48533055901de2c2802f135e40b403b8c6b21de3d3c3b280b30cf6171c39787e903d642b43c141e59b5600cc02d8de91bf20794015846910861d747d2828d1bea37446ec902d24d209cc19780631bd60dec29d8455121e37bc2ed85e11bc2085c845844a83cb016c6f4803b1bf236ac0198527077a07946fa8dd1135e1d740918de11bb217842c2902d04e6018c9138dea806736ac1468df50a4e016c6f49149041a1d7c38680331f1e37e4025864524ca0ec46f5421f8b0a016c6f4886903d637e4857802a806745243b2872f1bb2016c6f4803b005600cc0f58df280670a346fa805b1bd200ec01591490ebe1c34293803300b637a429986ab076213546f592650c8233a410f428d80b60ef46f4420d80b637a41fa83ef1be620b46f640339bf200cc02541eb835a00b464b41e582460fca02dcdf70712016a041c6790e69016e02d8df9003607946e8808280b707ac6ec8de91b5613940468a811fb6016c6b087b903063e9451180b301d507ae5d48de883cb36ac0f581e483ff18fc51141eb845e37a401885251fca1ee43e18fa50e62376451188ab115a02cc3f481fd10ad07966d58de91ee237620f0ca550925050e0a18654838b097c75c41b7808601148e34181804619b2095cc8d035102562d480b306b6082c6bf838d0cce1e6c142880d103201a4036900f206621842c2808d025602540c088b082570e8414b8bb102561db20c0c0b303010626022815a8303060c0c081b6826704cc384415b8b0a023401280790e121c7c7d2875b054609ba097d2c706ca3552093c8ef07721552076c0230dee016645a809680471aac35186f70046018426f848700c21a8c01186f7069e0bec30981c50c6618c44a584df025e1844301804b02b6016408190671eea049c0768b2915d2222c1a28b0481db184c351802312961bdc0e28631069e018409784df0c660bec03e804b02b6016430890671eea049c1ae857f03d606247a08efb1e863cd428d80ed0bd607946f981e11e5635a420c84d1019d0796025816b007213740f28f2119ea00620f2c5eb06fe2edc11687b91e561d6c3c78d24824f127c0938039208106261a7812f0d461bdc011894b038a18cc17d804b119a079420f80cf068a083202cc34f00c204bc35186f70046137c4a581c50c660bec03e804b02b618c40bc802b031220fc15c8efb1dee23340f284531dea01643db41e5970e2e142548a2083131a8c37b8023038a1844309839f012d056e090818902b6345401590b3021a0a343d789c50f32415c1a282f480470bec3098611068e07fc0308359081201442ba85a10daa0d3c34980e1019e1bc40f28023148e23cc06f82e90f661eac28d80b323f61cec80780db0a8609da011c4a921ca434463b87b30f56156428d87e1201e)) (q (ReplayFast.packedGroup 6 0x164a08bc3f50789044e2338210821707340198f4a81eb1404285854b0a9e154c148847a81e30a6404440e78112242418940e38e9a022617d808880d302d42d386f304120d543d987ab0f621cec3f088411f7610148e680690a76165c2ca916f0ad619d441281d11f5618a41d24089866202240b18449011215d41a480e7016601442d48ad70de2277c0718789108a21845dc860d0b9a096412b89f715b60c7c00340e795ae082c02886f102164682071cad7102a46844fd409b86b64b2c3cd8811101a0f5442c8f8881130a0c55f80e30136129456b8a3b01ce27ec1a79015049e2fec4cc807103d2022456740e795ae1a7c2548add01da2b52071c051157e2b6c51d8563195e0c54110409b95ae0a0c04d40a7a09e00548fc409b97fe2afa045c06b0135022620a8ac68107008c45a40758cf2060c1ab8075059e0b340ec87a480eb19e41ab821300ea1e9c16591e2800f001c00d407583fa0992026cc8d025d00e611e804516d500d60d780350df641d4144806308ba0d3c01a86fb20ea04841f24035a0ee00e401a8061012500e620e834f07cd00d61a7841d07ce0d2c18c402f8b4e02d4677862d02fe075c25087e1221d007e2d49342800f001c01c83c31c7600ac033801f176e1f0c3b387b91f4a466c4218ae31dce136405580a7011a00bc197834102c209a2017c07d193e4abc17183ab00ea10b41a8400780ce007c5db87c30ece00e4015800710862b8c1e18e391e92260c77285851fb600bc19783ab255d001e02880350ac60ee40268067003e00e40158bb70f7a1ee47d287c30e621d9c421808315c60ae43df87f50096329476f8ed7000e0504086905108963b82026c0390056019c00f8ae305722edc3e18767108600d412a87b91f563e947198e3d1c5217d47138585005e0eac158832f20860132017c07d0bea019c00f8bb70f723e9401c81f5043a058c03a802e806b019c8cd801e800f00d42928fe50f861cc43a38067096a0004003808b0112044c0a8814d0699020e7ee8525006a16147ed8fe303d6045c5f1859d0b8e06ac073808280730e74033801f00fe05ac5db87bf0fea046c01c80f5024614b442984dd01e2038c17490370296012c320802300c211fc27184b285d3025c211841507860ba4011904f15160f741f642e9a2b21e2c30c40e38a5a038c01c812301ea019c00f8bb70f721f940258ae323360ba479b8457045a2f24796845107761e3c21e42e980ce007c5db87b90fca012c15d8ef70bbe0bfc21c8ef508a20eec3c7843481eb03d429642b387b60f84075420f854a063459741c7930e39e20dbc11b143106ce088836c835f130404b418d8412437c1b3418984fa09ec8378631067906060db809a82c309cc0b140d18ea2060c06881ae81ff06243f440df840a0dac3d7874902c24b3203ac20f023605da004c29b01ba01d407f80e101be1bc40d9802300c61a9435481810d8e129400485590af20e140e38bff04e2274c52b86b50b5228b42a28345078e0f840c68a4a8367037407f8c6500ea298406e80ff2246037a07fc075083a29b42308fc10dfe086c01186a503021b1c00483c301fe36a4140816281bf0a6c0708a5d13e22a2401180630d52060433585590af20d7406f90d11462169c2a28a7107b229a203ac0dd05f60a6c37286930366279403a82b307f20b4e4f289f101c2023c08441b381ba0bec070829b0c82052c0d9869f061a0b4c18a8a5685a7468440988410e7212b437285a7016a46ac138898d1f764734050891c8367037417d80e10d26190414d814b0516297403a90e505661ecc1fc85a7130a1e5c3f081b302110ace3b7869f082a29c203ac2fb01ba01d453442ada4ae0142095c38102550a8e1c0840282130e04084424587020912047c381011d00661c0801881f70e0407d429d87022c0a051c381014501461c08050819f0e04067429b870229ea146c38117cd063e1c0818e84eb0e04169426f870224ca02ac38100a9078e1c081e284c30e041b8422187020f220b9c38102e5087e1c090da842f0e046b8420d87021c120f9c38113b507961c0829a83bf0e0450441cb87022cda0d4c38111c1069e1c08b3e82c70e040d440d395021ef47ee87c30e621ee47d2852309ca062c9348c970666034c2dd412f8702104a075c38104c1039e05980af1f39033694b906120e502ee01183fc816f40e481d40b18306307a052d0310789026e05880da80ef173c7e140758d3e2842031c023025d016e70e82b91c21013e2328aec806f03841b68100805f09cc1418cfb04d500461f88e371c760fbc71886c1005e004404e80151c7a00dc7134011845e0fbc7188bb70f7a3f743dc8fab1f4a2b8c1bc83f11c6e38ec1e383b90786015c7198e390a76389c5d68037121e1a4c71e85db009a0cbc14e8e2909864abc0758011071e0eaa026c58504d609bc05d805a805f1b0401783c3259d00be54b86c0803f006c1e1801f00363c943858f2300ee38c401780cd005606b40d58edd011a16140268063144609cc03a8ef301ce0ae4858875d0eca1d847d6872f1fba026c78d927507a23f9c052837d009e1fea04dcf1d1e420ee42488f1906f614ec38a875b009e17847528f27240634a441f4075803e3c9403b8e31009a3c74066802b1dba16140d680631f360cbc7bc40639e3a3c843be8fa50fb21d7485882b91de6) (ReplayFast.packedGroup 6 0x2df48c28af480d700543638385000215641e380cf00d6014434f8f910b4e286a055c59305660fc41f480cf0912448a01ec03d077a0f0c14180010126040c00a85790ab22ebc05580eb060200d409c80bf010e18bc2bf808909b602bc17e8b9913724a2c102932914c613d414940af814e0374820908e815700f414180cb191a0ef41e18093175e000400a86c7014e15cc2bc808909b602ac96d8d23037a12bc8208009211e0c2434981f1070a18bc2bf8875173102ae31a9111053e02e201ec2830002005436380a7012603cc01e80ab0196323420b840d0dee02bc17181bd06a20aa41c183e111b2448c06740af812603cc15592db06863dd2055c0eb060204e4214403d807a05041808390812702241e181790126005423480ab015e26e2049c3c302f2156420a841d00c2024c025801b015e09ba058c01902f102be0ac83fa81570734025408b838608a2042cdb1037901c68698a7080df02344cf84b509ee16142c48dfd04be3612035c05116620af45bc86f30109018e18b874e80bb0a0c519405981560b0c6e04027839a009a016cdfb14cd0096646833880170a6c00086470766122c538400194b2050c01284210416002c0288b31094e477440688130fba1ce400080971406082c20a8b1f016a122c1388fbb22a60e6c2ac8067135a045c0a940018286108409e8025001601441058b3123ba20343fc87dd091a10ac0008b27261e0e6c1d4848b163d00060a1842100020094005805104162cc48ee880d0ff212343ee809708a6122c0b0400b80a21084000813d05f6025c02c8b2900162e945d0802d082a259c3998b1f07061f74869848b078e0e6c38789bb064a413a02cc0251662050c2108025043e296402c88130e7220343ee820b2252280c2568b29012e082c20a8b1f1f76434c245827100ce0f1c663839b0ab20cdc08b90e7160901668d08a02805b025c2108a59082a2c7c05a915313590096210813d004a025c01186f7116a2ca2012c13d069e050c17d8089068a120493e8a03160a01440c286f1216a1d4c40686b90f3e1ddc8cb8ae88003108417d8001069e03840a18025140612a4273880f20160224315834510261ce440687f90fba061404b8415160a014458f83570cfe440c7be86f10916117c0164025800204f401186f7004a017405a805916450176012813d00020bec1a780e100461bdc0a18a5900c6017445a80ea80bb072c5028b230de24b2c89483450eee14444068089160e02c45758cc70f3e409a012c001027a050c52c802500ba018e07681cb136201c41c6405d80461bdc02c81cb25960d141478777102202245838b33263a2baa012c13d0002050c52c80b3004a03b454a8777191a018c0ce8fb2804b074c01186f700b2072c4d886f100e206bc88f400185f600940708143043e000435884e908421324409873900ba0ddc0f28f6080bb3eec18a8b1e805b4544396827109160f2c05084f8804b108404b802500a2050c09e8a5902d64b2c4098739043e02d4396915300ce00144db40258002050c56f8a59027a01440a18001004a025c01680b5082a2c8a016d2cb10261ce41c6915300ce00144d8402580a2050c10f80970286296409e820b2596204c39c808b101a1fe40d18415004a02b40e781d3015e02d484c81ab005a26ac06e840b000900b696588110e92082c038815d155e00b40748650804b4b2c4098739101a1fe43ee820b03460e348b5915300ce01bc00289ab0a2243b4138848b079604d49154005800a0372005c4bd049d0006210816302a2296403881430002087c17d800b00ba0c544d5400b82a2050c005800100ce00940ef8285016a075a012c195036d002e00081430016069c1268285016a0c54592400b8286000421084ad043e45ac0e790d88003058c0a1821f0002054421080250902025c20a800b03be0764500400b812e050c10f82fb000203840a8842109da203c8058a5900d609cc012809f03d606a40d385ab095a0224315800b0e2a1f0c3be82691dde3bb454083f102ce0bba0f5c0010842027c04b841502a20bec07080250902050c10f8a5903d62c942d3919d21da1e542c18fbd0ac23e5a0f5c4150286087c17d80e109da204c420880f1092402c0a88a59084201ac25681e50f2a0bdc13885a511aa46342d18ab5011218ac3038ff683cb097c52c400182a2019c2408143043e0bec52c81a3032a06dc0f58101066a07941268343060a0d5c33c8097082a0004176872b09da169c8768fab1f5a20348d181d10b2e16547de87dd0aba1d6c85f83fe83d701c44d641d98416169c8ce90ed054e3ef20dbc13d05f6037402a811b036e059c0d98321000a36dc87f828101d615247d941d7862a28020d7c30f011105460a8842082d7105459241518286087c04b872d02c1050e09e82fb019d04f617d8b2b00a20bec52c86f1027a052c10390351afe2044409885910822cbc2b1831b028504f6597842100a229642b189ad012e0544501813d166212b40b5413d8416014452c85630de20bec0d78471164e04f420a8b1f217202d4138808500ce401c252927d078e0e6c940843f08820fdc866846d072e0e5482291f520fd06be105835f02c106ae20a88d482a3025c2b1834f166205440b5c27102c3105458f4151894a129c1278b28801f003c48940d781ae09020a6c5a71f2105062bc838306b2))) (q (q (ReplayFast.packedGroup 6 0x9cc0c6806c80af01140b8816f00d23ebc044805b00ae01c6119861880bb33cc02e82550eb101be2128c63202101b6511877d0e5e22aa031c07f046609ec475840b032e0d4202dc04502e205bc7d7822700c2058c13983bf1a3a05a417980010296019c3a088c11fca11643dc87bf0b0a3e947c387f5144609b4048807f00da32643d7877100b608bc031805080b70b1c139805b004a090448f406d8fa211fc37a80d5054901a6044822700c2058c13983bf008a05bc68e82f300020c9c034874111821f4422c85850c82052c0338fe50f721efc7d287f5144609ac136847f08fa024437a90b301aa1ebc3cc9057056d01a60308045077e0c9c02a8081004619840b1816902de05c41a88189032e04ac19f8c05196623ac36780c311960fb4034883f024e1322034c17111d20fdc075406181120114033836f000e097415a82bf00c2073400a81f51ccd018602283bf01120dbc033800704ba094415a808100c2048c15a8467002a3a7a030c37514aa0f0c08383cf1db23c1c7168f1304e607fa02fc05f0586282c72d8e7f01ae393a02fced31de2390406b8f5a80bb3a3412a8ed8808b0e740448067008a0afc1448006808b02241d580670512001c12e8309056a0734000801506ea133c0f08e66807b18e4193401f86ce270c051400b80160d2402289890016007c02e805f14fa11dc141803d0ae9017e380831f0c6a0044337405d80ba0184005405d808a262453e847701ce0cac0254045803e0bec005834913e1007e17d80450346319417d8045003e2a24143829b216a206402f8a53030622a44c4833b0016017404a8215029e1f8a02fc3410015007e17d800b003e017c145401f93120bec0058a790536038c11591a11026210439c880d201e12b437285a9003e1f8c8bb80b32066480413c851b0a7a49a43bc876b0e1a2ec42b583070c4e11dc04d405f81c602e2005c097083a0114823898903462994022805f00de2ac420a83b30536000437980df00da2e2c453820521c61ec442087b30fc20d540058a7100e21e5c4c2814d0b4e48ac2cb80690a76024a037c05f034601ba038c29b00e20a2a037ca65008a262491886410536000410290e30f62210420a807515120a2c453806f14e101d614d82050de6023c16a81e914dd017e4c4800106160222022c989006a0114044834b00020d3c1858c4b01da279a022c34b069e2624044800106160a6c01a833b13ba1ecc3a88045065a017c4f586f70106046453b405f806a033a022c34b068a26240448001061600d419d829b13ba1ecc1a78007008a0a2c4f88a51021a03440a7804a808b2624044834b00020c2c003834f053601140aa810d1fe20c42022c34b069e262404480010616017a01ec29b0622226404a403180ea0d2c380866d1af2138461a87010cde18841418079008a00f404684d90b0a15d40338f55119e00c425a818b15023db443a81fd0166036c3dc85a90dca1ccc7d2822280f31c0402b868280eb1c041418dd107d6206c07a8248808b0dbc54b402f82c6004e04c834905f615d414d834b00ea02d4022831113e622644f0802f14fa004c1a089e28027189c10585a901661bc41ad8679070e004c1d383cd04261ccc3c3855f0ab61e9c8bb80ab01b500be022809906920a6c17d834b00ea0c4410585750b5227cc50880b513c21bc410c835b0e020d04221818f01f6004420a866f13c6109c05389ed13d2188433c88211eaa021c4f784a5005d011617d8099069602d403a857500c2080414d86f10b520d2453e80af069202fc14d85a90166031425691a101c6456c2c587e3101a1654050804500f2403c38f8d6d04ed031614d80b304021bc42d4835b115229243138239046e03144068813201e1e7c0e88739108209dc17b917701b648042af815a818b0a6c63290b4817f080414d85a9017e02cc43087850f12403c3cc88150e7620ec96591a122ee036c41a864d0c8622a4524809f01420b5c0c08132817f0a6c37885a9015f0a1c0a283290c4e02bc406838701730d0417c40758aea01d405ac31d006d01d6145829b069227c405985a906820224522829b15121b9414581fd14a230ac66680752312110c54140afa05e0a6a055c0ff206502661a582fb06821042049c0ef0e55021e2d480b30b16274c3f1910903ba047a037c069029901ae72782531b7d00f6969825d04a23a5201bc13b043205dc7f6819f06921ea2010c01102e60ef4565811b073a05f404481a3175e07041a483430632130c25f84db018a3f9425a87bf011a20e476b8ee901323b9a008c015012600dc13a81bb038223a41a4800101121b1c0088021191a03aa010c1b5037609d408d801504f617040de8147004100461de8093006e07041db83f7069200040dd88e9023604042bc8015069e09d40da8343014e00f43708a470f62210436286c701120f0c5d781a302fa15cc3208bcd002209ec4e792db037a008616880210a520c2408a401184e60a040f6846d02ca012c0088dd7042e04540378e8e807b1b1c044811b0cd622bc58c84df0c5e14a406282fd17860e7c0d04037802a15cc36383b700c2058c01b92bf139e393201bc3bd0af200541e180a705f601840b1803700021b1c2b98559007a10540558383010e0e143708a470f5e1ec43cc884100d60fdc25291230966000414a808906a20aa409b829d2652) (ReplayFast.packedGroup 6 0x166003825d04be006a02bca231dc9014e0048f25056a3c2201dc0090532005402b40379dba288c79240278012119c4c7401d801218648a286a7069e141c270400d8386022400480070462466c284801d00190026029803b011200241b7802706920a0c1a08353006e464a01dc03b00a717d40048c350046451201dc05300120ef40b1806305ba0b6c16c8059007603cc08790930e4210bc0ab8db70db10166029816300c60b641638273011200241de80071ede016405b808b0eca1c9c02f806080b3001c029816300c60b6416d82c704e60004179808900120ef4161801700160a6c87f8175050207e42d080591541018e00082f300123f641938325210217f407d8167093e07bc10d92c709121344067405f800e3dbc1de81c301161d743b2875f1f563e1c393870d00ce0ec4031823f0476375202cc2c3000e3dbc00483bd01161d743af8fa51f0e1c3402f8059144601a432284451c8501a66de823d1c95019e766823d1c0d018e08e83611d81018606480071ece30444858ed280b30b0c00380591ca210c4741405f800e369c5d88e1080a702240048125004d00ce7f68a5e8057001c12e825b1bba40b47054021800e027412f8f47205a3b9200bc007002d007e00f82530389007e0039024802f01ac12f8db2801b001c7ab8dff023a3af2004c01701e6001c00483e303320dbc0b1800d0c3e3f64840932f064e143482582e7203209fc0fb83c4801b00241b78163002e03cc0cc800705b60b64646800d02360d0c0de832d098601dc13f850d03ee0292006c01700120dbc0b1800105e6022408182950242007c0b683210f5e1e4c162800d02e6130c24c834504fe08d4130841d25b9003600b800906de058c16c8c8d0246003400383c500420d14261807720b10086179808902060a541b78001003e1ebc3c982c502420c840b682d905b6058c13980f307c6001c3c8835102ae44dc8658f7b065e09fc82a82351f4a098441784ef048d002600b80f3000e00241ba834105060d2495b84c32326145c01b850d0a0a078c00588f504963742004c017011200040048b5d0c3e1434282802100224cd2010c17d000e19b450a82031ba20182004c1630002005c00380f3004209ec206824505c60b9437081bd024205ec02981f9148e1ebc3c980090022003c1064009802e0484091800d0112040c14a8009041a0d140154009800219b4004860306120b12010c00700be00840908da90065017e003805f0789016e003801b175e018402d92cf1ba6034c7474061800e006c005919b02961424752405f800e374431e800b00670a0436a90fc8057001c5f08351081e21dc5148186802f00cc03e8619005600cc1b7800701b20f1480b804d02c617d4330865b00be42742fe8557002e151c1d7405f806600ac330836f000e03641e29017009a058c139800105e601f4190800b226e432c7bd8a230efa1f0454092431142017c1a18b5b03f60a342d08dcb1541017e95780771e0900ae0198015000e05e42fa8cb100fa180c0158373001600c41418193189e2cf2015c033002a001c0bc80890002002c04e802b005901760038e3f1b5a0474710402b800e0d54184801b0056097c7a380e51dc9016e0038c912042366a019c05b006602241b7805f0ab2058c000827306aa01748cd82530322018202fc03306de016c0448007078a405c02e919b04be094c02f406180c2384472881ff1c8501861618e251daa039474b405f800e02dc5d48e4e80bb058c139800700b2369c54087b91f4a288c6da82c31bbd016e019808900b605f41b7805f00c2002c0a580650a1200fc942805c80c3022402d8007078a071c80b811d00b9017e1b7808900b6097c1298163038e064402ecebd0586392202dc0071b760b0c6ff40338066466c571800708d20734085825f00560b0c71e8cff01ca3ba2019c089039a00cc7b240559b5a37f45118dda805b001c01640458a42008c472403585862f6a003c3bf006a001c14d82f306de00044e187af10b21bcc0b18273001605bc0448d1d008a180c00a80631eaa08a43ae8f8700aa29f419382c703aa22f4310864f0ab608ec8cd8a6a80ab001c1b78163006a002c0228063002a05bc044864104c6008c02a8351032e23ac13f894b0bfa466c03482b900bd01160038035001605bc68e817d04521d747c3805d008a0f0c8cd805a808b0a6c179836f0002270c3d7879904c6011202ec007006a002c0b7805d0111011600582951fb23444521918514e9001e0338007011200d40308035008a004e0a580090506004a034cf071c56220c74d4061808a052c01782030506000202fce171cf2220c724405da3361d0202dc03514fa0a6c04481c70e82156c1b78163064e13f413982c7047634ac75a4057943a260a028c0e102110116005803580c200d40008067000e0c24044403580ae0184022805b064e0b7416384fd00fe0204044816304e605a40b7817105e60004646805d08162a6c5d9828107be0abc1a8801f00ee16848518173006a10bc3d98051220a017c07084a5102a40bc156405d82c6016c27e8c8d015a0bcc000806700a2270c0c6820f0f623804175405b852a0bcc000806704c63f64801908111d602b402889c3031a1ebc15b909b0541015e044806102c601140b4816f05e6019c034805b002a015c096912f015a01bc000816300ba)) (q (ReplayFast.packedGroup 5 0x4bc13980d9007a00240028105180a0e4c0fb819b129a3f42002c5730af2199432e8009010607c407c83b70199000e0978273002e00340448003044a089c00380050046198432d83c5083a105400c827b04fa2bb4133894b06420b7c00f83430372163c24a85ca803f0dbc07b833c8033001c7bd801f2196482c89b4005825e09cc0448009000e00140128671078a10544398d6906420b7c0428120802f00340018397072a0ef43208089044a089c179800706de04bc00082730032001401186610c3a13841518f7b219644dc00b8c9d0392161451189c3133e1df43d9810d035a1cbc3fb8815115642d423f40198012006499781210dbe18d409f8084801b0034044836f025e0c9c1968273027600ac06c8111007a05b401f800f04f609f4170833d083a098201fc089001a04bc139802b01b200f4060817306de0cb4088832702760b1c0018225044e0024003804d225e22f4661803f03ce030c366908f20ce1a4c6c083ed00823f943dc87bd1f0e3f74021825304823792021c009000e010c7028ebf1d8a08b4750404398360ccc74940418012001c81482bb1fa900f600480350e82116446080c9057607fc709402b86de0cb4193813b025e0034004800700560f1420a803d007f44bc0638338807b090c038402b86de0cb4003800d083a0c9c09d812f04e6000c0448005023605b41e28415004a09ec13e824505c2099c2a8802b04c20cf2015c345145203f2012c0071ef6007c86581ff226d00361ca83bd000602241b7812f064e0cb409d803d004a00160048007037d000e0448009000e002c14d919b0296000c0c79091064609cc00080050de600ac5d7803f1eaa10741e28229082a2bb43ae800d00ba3e94011805105a601ec284809f1d223e7475d402b800e002c0028009077a059c07d83950176076c84783630605000e8cd80890056000c01fc00b0296002400380d902fa378c0328047076e219a001c00b029600bc1418001053629f437582f306d21eac003802b175e0c9c09d835504e6466c04480091eaa08a43ae87651f4a1cbc02a806500f6000c01f80410086082414b817f00920b9c1e2841504f60ce2024c007175e00245d582c91f3a02a40d28e5880570e541de800b029600bc1418327027609cc53e8089007a00ac012c11b004900f619386190d4e0d8c31d803c805700240e18035019218240154025872a0ef409d8009000e05b45ca8f7504f6009425c80488057002422c8d5911810086003809d0056008400d405f8012119c77482bb1dad015e02c8227000e2ebc016809d00623f9400081630f720c241398fa500ad00ce0039041043200ca02bc0571e8d) (q (ReplayFast.packedGroup 4 0x15c571802c800f004c00540018006000402c80050012001c044803b02060034007801704e60a0c18c8019002a044c25f84db00be1b440a44019882a006200bc059011200ec0038275194623d487b400f80060014000808900b200ec081800d0012001c08d9041002e0a0c7ba88731fa60e8c09d83991586003c84740198012001c1e28671009d005e0198162801b089c003819305760b0402d4001800a000c005919b029600bc13982830002022410180531c6245248158036800b000c00383bd072e0014058800b00b23744018816304e609ec010803b00e60482002c3bd0006001c00280591ba20ef4044803b004e00748a2861904fa10ca002c00b029600bc14180010112080c002827d0262002c004800701e206c408d88530096237405e8484800b002c0a5802f04e629f41ca8005008a456420e83c10add0016003801b00520224005814b05360ef400480f1004e044c02f808b036200e42ad875d1d6611547544003802e0034044836f025e09cc00180d90cba19942bc8573007a001499780190b3609ec13e863b037a07c41c98350803300149978089025e000c06c8009006a003432e855906de00041798cc305e204a40f682810b421074080836715421ebc3a482171716057c0f94005882a0034001841d06de001c0d98089002e) (ReplayFast.packedGroup 0 0x97000600140008011000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29861 : (runProg 6 (evenMask 217) (s29861,get4 s29861 0) p29861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [44, 47] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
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
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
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
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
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
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h38 h42 h84 h86 h88 h90 h94 h100 h104 h106 h108
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s29861 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z762 15),Z5140,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1999 u40 40),(R Z6022 u118 118),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2961,Z6855,Z2961,Z2961⟩⟩,⟨⟨(R u100 Z182 100),Z4007,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1181 u85 85),(R Z5298 u84 84),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2295,Z6244,Z2295,Z2295⟩,⟨(R u127 Z3151 127),Z7144,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z455,(R (R Z4659 u42 42) u106 106),Z455,Z455⟩,⟨Z1401,Z5643,Z1401,Z1401⟩,⟨(R u113 Z2525 113),Z6490,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3297 127),Z7577,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4923 u84 84) u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5828,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2705 49),(R (R Z6682 u108 108) u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3773,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5172 u42 42) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z6056 u70 70),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨Z3018,(R Z6922 u70 70),Z3018,Z3018⟩⟩,⟨⟨Z258,(R (R Z4199 u84 84) u90 90),Z258,Z258⟩,⟨Z1248,Z5482,Z1248,Z1248⟩,⟨Z2345,Z6291,Z2345,Z2345⟩,⟨Z3209,(R Z7330 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4747,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1430,Z5726,Z1430,Z1430⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6559,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3352,Z7648,Z3352,Z3352⟩⟩,⟨⟨Z669,Z4980,Z669,Z669⟩,⟨(R Z1787 u36 36),(R (R Z5852 u42 42) u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2806,Z6708,Z2806,Z2806⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3829,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z943 u17 17),(R Z5236 u84 84),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z2122,(R Z6091 u70 70),Z2122,Z2122⟩,⟨Z3071,(R Z7035 u70 70),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z335 79),(R Z4410 u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u18 Z1303 18),(R Z5538 u90 90),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2388,Z6404,Z2388,Z2388⟩,⟨(R u63 Z3247 63),Z7369,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4838,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R (R Z5789 u38 38) u42 42) u106 106),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u49 Z2608 49),Z6591,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3415,Z7682,Z3415,Z3415⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z5029 u42 42) u106 106),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u100 Z1860 100),(R Z5955 u70 70),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2855,(R Z6746 u118 118),Z2855,Z2855⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z990,(R Z5267 u84 84),Z990,Z990⟩,⟨Z2212,Z6139,Z2212,Z2212⟩,⟨Z3110,Z7097,Z3110,Z3110⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4543,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1376,(R Z5577 u90 90),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6448,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,(R Z7428 u85 85),Z3264,Z3264⟩⟩,⟨⟨Z590,(R (R Z4876 u42 42) u106 106),Z590,Z590⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5807 u38 38),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2660,Z6628,Z2660,Z2660⟩,⟨Z3491,(R Z7843 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z745 79),(R Z5060 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1911,Z5992,Z1911,Z1911⟩,⟨(R u49 Z2921 49),Z6806,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3749,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u15 Z766 15),Z5145,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2004 104),Z6027,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2978,Z6878,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z195 1),Z4026,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1216 88),(R Z5309 u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2313,Z6256,Z2313,Z2313⟩,⟨(R u127 Z3163 127),Z7171,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z465,(R (R Z4664 u42 42) u106 106),Z465,Z465⟩,⟨Z1405,(R (R (R Z5673 u38 38) u42 42) u106 106),Z1405,Z1405⟩,⟨(R u113 Z2529 113),Z6535,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,(R Z7595 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z631 15),(R (R (R Z4930 u42 42) u84 84) u106 106),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1712,(R (R Z5840 u42 42) u106 106),Z1712,Z1712⟩,⟨(R u49 Z2713 49),(R Z6688 u108 108),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3795,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R Z5176 u42 42) u106 106),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R u104 Z2080 104),(R Z6067 u70 70),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u63 Z3030 63),(R Z6959 u70 70),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4251 u84 84),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1274,(R (R Z5490 u42 42) u106 106),Z1274,Z1274⟩,⟨Z2352,(R Z6310 u85 85),Z2352,Z2352⟩,⟨(R u94 Z3219 94),Z7337,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z512,Z4764,Z512,Z512⟩,⟨(R Z1443 u90 90),(R (R Z5733 u42 42) u106 106),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2549 49),(R Z6564 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3359,(R Z7655 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z680,(R Z5003 u38 38),Z680,Z680⟩,⟨(R u100 Z1796 100),Z5860,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z2815 63),(R Z6715 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3841,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z965 u84 84),(R Z5246 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2131 u106 106),(R Z6099 u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3087,Z7058,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z344 79),Z4454,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1343,(R (R Z5554 u38 38) u90 90),Z1343,Z1343⟩,⟨(R Z2397 u106 106),Z6415,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3251 127),(R Z7389 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z562,(R (R Z4852 u42 42) u106 106),Z562,Z562⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5794 u38 38),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2623 113),Z6599,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3434,Z7686,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5038 u42 42) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1885,Z5966,Z1885,Z1885⟩,⟨(R Z2881 u24 24),Z6767,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3645⟩⟩,⟨⟨⟨Z146,Z3875,Z146,Z146⟩,⟨(R (R Z1044 u17 17) u22 22),(R (R Z5281 u38 38) u84 84),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R Z2237 u108 108),(R Z6151 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3119,(R Z7105 u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4596 u38 38) u42 42) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1388,(R (R Z5601 u42 42) u106 106),Z1388,Z1388⟩,⟨Z2477,Z6456,Z2477,Z2477⟩,⟨(R u63 Z3268 63),(R Z7433 u85 85),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z599,(R (R Z4885 u42 42) u106 106),Z599,Z599⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5813 u38 38),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R Z2670 u36 36),Z6660,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3498,(R (R Z7848 u108 108) u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z749 79),(R Z5065 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1920,Z5998,Z1920,Z1920⟩,⟨(R u49 Z2930 49),Z6819,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z786 79),(R (R (R Z5158 u38 38) u42 42) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2010 104),(R Z6032 u70 70),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2992,(R Z6885 u70 70),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z206 1),Z4078,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1228 88),(R Z5455 u38 38),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2326,Z6272,Z2326,Z2326⟩,⟨Z3175,(R Z7297 u85 85),Z3175,Z3175⟩⟩,⟨⟨Z480,Z4710,Z480,Z480⟩,⟨Z1409,(R (R Z5690 u42 42) u106 106),Z1409,Z1409⟩,⟨(R u113 Z2534 113),Z6546,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3322,(R Z7626 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4959 u42 42) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5844 u42 42) u106 106),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2743 113),(R Z6696 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3811,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z922,(R Z5218 u84 84),Z922,Z922⟩,⟨Z2099,(R Z6078 u70 70),Z2099,Z2099⟩,⟨(R u127 Z3049 127),(R Z6972 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4370 u90 90),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1286 u90 90),(R Z5510 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6328 u85 85),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3233 63),(R Z7341 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4773 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1468 u30 30),(R (R Z5737 u42 42) u106 106),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2570 113),Z6571,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3380,Z7666,Z3380,Z3380⟩⟩,⟨⟨(R Z694 u30 30),Z5007,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5890,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u127 Z2837 127),(R Z6730 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3617⟩⟩,⟨⟨⟨Z113,Z3848,Z113,Z113⟩,⟨(R u18 Z972 18),(R Z5254 u84 84),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2189,(R Z6112 u85 85),Z2189,Z2189⟩,⟨Z3094,(R Z7066 u118 118),Z3094,Z3094⟩⟩,⟨⟨Z354,(R Z4518 u38 38),Z354,Z354⟩,⟨Z1362,(R Z5562 u90 90),Z1362,Z1362⟩,⟨Z2401,(R Z6431 u108 108),Z2401,Z2401⟩,⟨(R u127 Z3255 127),(R Z7395 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z578,Z4856,Z578,Z578⟩,⟨(R u94 (R Z1549 u90 90) 94),(R (R (R Z5799 u38 38) u42 42) u106 106),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2634 113),(R Z6612 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3456,(R Z7743 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z734 15),Z5042,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1894 u38 38),Z5978,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u88 Z2892 88),Z6776,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3661⟩⟩,⟨⟨⟨Z158,Z3882,Z158,Z158⟩,⟨(R Z1049 u17 17),(R Z5288 u84 84),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z2248,Z6159,Z2248,Z2248⟩,⟨(R Z3123 u108 108),(R Z7113 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4624 u42 42) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1393,(R Z5621 u38 38),Z1393,Z1393⟩,⟨(R Z2503 u108 108),(R Z6473 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3272 63),(R Z7487 u85 85),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z608,Z4890,Z608,Z608⟩,⟨(R u94 Z1645 94),(R (R Z5818 u42 42) u106 106),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u100 Z2679 100),(R Z6668 u118 118),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3510⟩,⟨⟨(R u79 Z753 79),(R Z5069 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z1952 104),Z6008,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u113 Z2943 113),(R Z6824 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z790 79),(R Z5164 u38 38),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z6042 u70 70) u85 85),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6898 u70 70),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4123 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1239,(R (R (R Z5474 u38 38) u42 42) u106 106),Z1239,Z1239⟩,⟨Z2340,Z6284,Z2340,Z2340⟩,⟨Z3198,Z7320,Z3198,Z3198⟩⟩,⟨⟨(R Z485 u42 42),Z4740,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1413,(R Z5719 u38 38),Z1413,Z1413⟩,⟨Z2541,(R Z6552 u108 108),Z2541,Z2541⟩,⟨Z3327,Z7643,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4972 u42 42) u90 90) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1763 u106 106),(R (R Z5848 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6703 u118 118),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z935,(R (R (R Z5226 u38 38) u84 84) u90 90),Z935,Z935⟩,⟨(R Z2107 u42 42),(R (R Z6084 u70 70) u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3057 127),(R Z6979 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4390 u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u18 Z1296 18),(R (R Z5523 u38 38) u90 90),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2378,(R Z6338 u85 85),Z2378,Z2378⟩,⟨(R u63 Z3240 63),Z7359,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4783 u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 Z1479 94),Z5746,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2595 49),(R Z6583 u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3395,(R Z7678 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u94 Z707 94),(R (R (R Z5022 u38 38) u42 42) u106 106),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5934 u108 108),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u127 Z2847 127),Z6736,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z980,(R (R (R Z5261 u42 42) u84 84) u106 106),Z980,Z980⟩,⟨Z2197,Z6131,Z2197,Z2197⟩,⟨Z3099,(R Z7072 u85 85),Z3099,Z3099⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4530,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1369,(R (R (R Z5569 u42 42) u90 90) u106 106),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6440,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7420 u85 85),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z585,(R Z4870 u38 38),Z585,Z585⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5803 u38 38),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2647,Z6620,Z2647,Z2647⟩,⟨Z3465,(R Z7768 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z741 15),Z5047,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1900,Z5982,Z1900,Z1900⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6781 u85 85),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3668⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3974,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1154 u24 24),(R (R (R Z5294 u42 42) u84 84) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6168,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u63 Z3128 63),Z7134,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4650 u42 42) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1397,(R (R Z5633 u42 42) u106 106),Z1397,Z1397⟩,⟨(R u49 Z2515 49),Z6482,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3292 127),(R Z7573 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4912 u38 38),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5822 u42 42) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2687 100),(R Z6676 u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3519⟩,⟨⟨Z758,(R Z5104 u90 90),Z758,Z758⟩,⟨Z1977,Z6016,Z1977,Z1977⟩,⟨(R u113 Z2953 113),Z6828,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3742,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z763 15),(R (R Z5141 u42 42) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2001 u40 40),(R Z6023 u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2965,(R Z6875 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u100 Z185 100),(R Z4014 u38 38),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5299 u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2300,Z6246,Z2300,Z2300⟩,⟨(R u127 Z3152 127),(R (R Z7165 u108 108) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z459,(R (R Z4660 u42 42) u106 106),Z459,Z459⟩,⟨Z1402,Z5647,Z1402,Z1402⟩,⟨(R u113 Z2526 113),Z6491,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3300 127),Z7588,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4925 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5834,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2706 49),(R (R Z6683 u108 108) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3538⟩⟩,⟨⟨⟨Z35,Z3774,Z35,Z35⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5173 u42 42) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6062 u70 70),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u63 Z3019 63),(R Z6929 u70 70),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4226 u42 42) u84 84) u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1254,Z5484,Z1254,Z1254⟩,⟨Z2347,Z6292,Z2347,Z2347⟩,⟨(R u94 Z3210 94),Z7331,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4751 u84 84),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1439,Z5727,Z1439,Z1439⟩,⟨(R u49 Z2546 49),Z6560,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3353,Z7649,Z3353,Z3353⟩⟩,⟨⟨Z671,(R (R Z4984 u42 42) u106 106),Z671,Z671⟩,⟨(R Z1788 u36 36),Z5853,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2808 63),(R Z6711 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3830,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z960,(R (R (R Z5240 u42 42) u84 84) u106 106),Z960,Z960⟩,⟨Z2125,(R Z6092 u70 70),Z2125,Z2125⟩,⟨Z3079,(R Z7053 u85 85),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z340 79),(R Z4418 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u18 Z1308 18),(R Z5540 u90 90),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2394,Z6410,Z2394,Z2394⟩,⟨(R u127 Z3248 127),Z7376,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4842 u42 42) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z5790 u38 38),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u49 Z2610 49),Z6592,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3417,(R Z7683 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R Z719 u70 70),Z5030,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5956 u70 70),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2859,Z6747,Z2859,Z2859⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z995 u24 24),(R (R Z5277 u38 38) u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2231,Z6140,Z2231,Z2231⟩,⟨Z3112,Z7098,Z3112,Z3112⟩⟩,⟨⟨Z406,Z4546,Z406,Z406⟩,⟨Z1381,(R Z5589 u38 38),Z1381,Z1381⟩,⟨Z2454,Z6453,Z2454,Z2454⟩,⟨(R u63 Z3265 63),(R (R Z7429 u85 85) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z591,Z4877,Z591,Z591⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5810 u38 38),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2665,(R Z6655 u108 108),Z2665,Z2665⟩,⟨Z3493,(R Z7845 u108 108),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z746 79),(R Z5061 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1912,Z5994,Z1912,Z1912⟩,⟨(R u49 Z2926 49),Z6808,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3756,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z767 15),Z5146,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2006 104),Z6028,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2986 u42 42),(R Z6881 u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z199 1),Z4034,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5418 u90 90),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2317,Z6260,Z2317,Z2317⟩,⟨(R u127 Z3164 127),(R Z7172 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z470,(R (R Z4666 u42 42) u106 106),Z470,Z470⟩,⟨Z1406,Z5683,Z1406,Z1406⟩,⟨(R u113 Z2530 113),Z6536,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3319,Z7596,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z632 15),(R Z4933 u84 84),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5841 u42 42) u106 106),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2717 49),Z6691,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u18 (R Z888 u17 17) 18),(R (R Z5177 u42 42) u106 106),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z2083,(R Z6068 u70 70),Z2083,Z2083⟩,⟨(R u63 Z3036 63),(R Z6961 u70 70),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4340,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1282 u90 90),(R (R Z5491 u42 42) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2358,(R Z6311 u85 85),Z2358,Z2358⟩,⟨(R u94 Z3222 94),(R Z7338 u108 108),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z513 15),Z4765,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5734 u42 42) u106 106),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6566,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3372,Z7656,Z3372,Z3372⟩⟩,⟨⟨Z682,Z5004,Z682,Z682⟩,⟨(R u100 Z1799 100),Z5869,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2824 63),(R Z6719 u70 70),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3842,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z966 u84 84),(R Z5247 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2133 u106 106),(R Z6100 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3088,(R Z7063 u108 108),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z346 79),Z4458,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1344,(R (R Z5555 u38 38) u90 90),Z1344,Z1344⟩,⟨Z2398,Z6416,Z2398,Z2398⟩,⟨(R u127 Z3252 127),(R (R Z7390 u108 108) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z565,Z4853,Z565,Z565⟩,⟨(R u94 (R u86 Z1541 86) 94),(R (R (R Z5796 u38 38) u42 42) u106 106),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2624 113),Z6600,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3437,(R Z7687 u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5039 u42 42) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1886,Z5968,Z1886,Z1886⟩,⟨(R (R Z2883 u24 24) u40 40),Z6769,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3647⟩⟩,⟨⟨⟨Z147,Z3878,Z147,Z147⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R Z5283 u38 38) u84 84),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R Z2238 u108 108),(R Z6152 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3120 u108 108),Z7106,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4598 u38 38),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1389,Z5603,Z1389,Z1389⟩,⟨(R Z2478 u40 40),Z6460,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3269 63),(R (R Z7448 u85 85) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z602,(R (R Z4886 u42 42) u106 106),Z602,Z602⟩,⟨(R Z1629 u30 30),(R Z5814 u38 38),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2671 u36 36),Z6663,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3500,(R Z7852 u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5066 u42 42) u84 84) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1922,Z5999,Z1922,Z1922⟩,⟨(R u49 Z2932 49),Z6820,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z787 79),(R Z5159 u38 38),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2029,(R Z6038 u70 70),Z2029,Z2029⟩,⟨Z3002,(R Z6888 u70 70),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z207 1),(R Z4086 u38 38),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5457 u42 42) u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2327,(R Z6276 u108 108),Z2327,Z2327⟩,⟨Z3177,(R Z7299 u85 85),Z3177,Z3177⟩⟩,⟨⟨(R Z481 u42 42),Z4714,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1410,(R (R Z5692 u42 42) u106 106),Z1410,Z1410⟩,⟨(R u113 Z2537 113),Z6547,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,(R Z7630 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z647 79),(R Z4966 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5845 u42 42) u106 106),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R (R Z2750 u85 85) u118 118),Z6699,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3566⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3813,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z923,(R Z5221 u84 84),Z923,Z923⟩,⟨Z2102,(R Z6080 u70 70),Z2102,Z2102⟩,⟨(R u127 Z3050 127),(R Z6973 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4371 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1287,(R (R (R Z5514 u42 42) u90 90) u106 106),Z1287,Z1287⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z6330 u85 85) u108 108),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3235 63),Z7342,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4775 u38 38) u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1469 u30 30),Z5738,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2575 113),Z6572,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3392,(R Z7673 u108 108),Z3392,Z3392⟩⟩,⟨⟨(R Z695 u30 30),Z5008,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u100 Z1847 100),Z5915,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u127 Z2840 127),Z6732,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3849,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u18 Z973 18),(R Z5257 u84 84),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2191,Z6120,Z2191,Z2191⟩,⟨Z3095,Z7067,Z3095,Z3095⟩⟩,⟨⟨Z364,Z4522,Z364,Z364⟩,⟨Z1363,(R (R (R Z5566 u42 42) u90 90) u106 106),Z1363,Z1363⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6432 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3256 127),Z7396,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z579,Z4858,Z579,Z579⟩,⟨Z1553,(R (R (R Z5800 u38 38) u42 42) u106 106),Z1553,Z1553⟩,⟨(R u113 Z2635 113),Z6615,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3458,(R Z7762 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z735 15),Z5043,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1896 u38 38),Z5979,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6777 u118 118),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3663⟩⟩,⟨⟨⟨Z162,Z3884,Z162,Z162⟩,⟨Z1129,(R Z5291 u84 84),Z1129,Z1129⟩,⟨Z2249,Z6160,Z2249,Z2249⟩,⟨Z3124,Z7115,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z440 65),Z4634,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,(R (R Z5625 u42 42) u106 106),Z1394,Z1394⟩,⟨(R u49 Z2509 49),(R Z6474 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3273 63),Z7568,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z612,Z4896,Z612,Z612⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z5819 u42 42) u106 106),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u100 Z2681 100),Z6672,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3512⟩,⟨⟨(R u79 Z754 79),(R Z5072 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1955,(R Z6011 u108 108),Z1955,Z1955⟩,⟨(R u113 Z2946 113),Z6825,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3765,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z791 79),(R (R Z5165 u42 42) u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z6050 u70 70),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6900 u70 70),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4134 u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1241,(R Z5477 u38 38),Z1241,Z1241⟩,⟨Z2342,(R Z6286 u118 118),Z2342,Z2342⟩,⟨(R Z3199 u30 30),Z7322,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z486,(R (R Z4744 u42 42) u106 106),Z486,Z486⟩,⟨Z1414,(R Z5721 u38 38),Z1414,Z1414⟩,⟨(R u49 Z2542 49),Z6555,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3328,Z7644,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z658 79),(R Z4973 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1765,(R (R Z5849 u42 42) u106 106),Z1765,Z1765⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6704 u118 118),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z939 u17 17),(R (R (R (R Z5228 u42 42) u84 84) u90 90) u106 106),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R Z2108 u42 42),(R Z6087 u70 70),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3061 127),(R (R Z6980 u70 70) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4395 u42 42) u90 90) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u18 Z1297 18),(R (R (R Z5525 u42 42) u90 90) u106 106),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2382,(R Z6340 u85 85),Z2382,Z2382⟩,⟨(R u63 Z3241 63),(R Z7360 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z544 79),(R (R (R Z4819 u42 42) u90 90) u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 Z1480 94),Z5747,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2597 49),(R Z6584 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3397,(R Z7679 u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u94 Z709 94),(R Z5023 u38 38),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u100 Z1854 100),Z5942,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2849 127),Z6738,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u18 Z984 18),(R Z5263 u84 84),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2198,Z6132,Z2198,Z2198⟩,⟨Z3101,(R Z7079 u85 85),Z3101,Z3101⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4538,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1370,(R (R (R Z5570 u42 42) u90 90) u106 106),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6444 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3260 127),(R Z7422 u85 85),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z586,(R Z4872 u38 38),Z586,Z586⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5804 u38 38),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2652,(R Z6623 u118 118),Z2652,Z2652⟩,⟨Z3467,Z7795,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z742 79),Z5051,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1905,Z5984,Z1905,Z1905⟩,⟨Z2912,(R Z6783 u85 85),Z2912,Z2912⟩,Z3670⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z3994 u90 90),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u88 Z1161 88),(R (R (R Z5295 u42 42) u84 84) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6234 u85 85),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u63 Z3137 63),(R Z7135 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4651 u42 42) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1398,(R (R Z5634 u42 42) u106 106),Z1398,Z1398⟩,⟨(R u49 Z2516 49),Z6484,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3293 127),Z7574,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4914 u42 42) u106 106),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5823,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2690 100),(R Z6678 u108 108),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3521⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5108 u42 42) u90 90) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1989,Z6018,Z1989,Z1989⟩,⟨(R u113 Z2955 113),Z6845,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3745,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z764 15),Z5143,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2002 u40 40),(R Z6024 u118 118),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2966,(R (R Z6876 u108 108) u118 118),Z2966,Z2966⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4022 u42 42) u106 106),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5307 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2302,Z6248,Z2302,Z2302⟩,⟨(R u127 Z3153 127),(R Z7166 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z460,(R (R Z4662 u42 42) u106 106),Z460,Z460⟩,⟨Z1403,(R (R Z5656 u42 42) u106 106),Z1403,Z1403⟩,⟨(R u113 Z2527 113),Z6492,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3316,(R Z7592 u108 108),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z622 15),(R Z4926 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5838 u42 42) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2707 49),(R (R Z6684 u108 108) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u18 Z878 18),(R (R Z5174 u42 42) u106 106),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6063 u70 70),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u63 Z3024 63),(R Z6931 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4238 u84 84),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1259 u17 17),Z5486,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2348,(R Z6301 u85 85),Z2348,Z2348⟩,⟨(R u94 Z3213 94),Z7333,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4757,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5731,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u49 Z2547 49),(R Z6562 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3355,(R Z7650 u118 118),Z3355,Z3355⟩⟩,⟨⟨Z676,Z4989,Z676,Z676⟩,⟨(R Z1789 u36 36),Z5854,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2811 63),(R Z6712 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3831,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z961,(R Z5243 u84 84),Z961,Z961⟩,⟨Z2128,(R (R Z6095 u70 70) u118 118),Z2128,Z2128⟩,⟨Z3085,Z7055,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z341 79),Z4426,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1311 u30 30),(R (R Z5551 u38 38) u90 90),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2395 u106 106),Z6411,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3249 127),(R Z7386 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4850 u38 38),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5791 u38 38),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2621 113),(R Z6595 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3418,Z7684,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5036 u42 42) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5959,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2860,(R Z6764 u85 85),Z2860,Z2860⟩,Z3642⟩⟩,⟨⟨⟨Z139,Z3873,Z139,Z139⟩,⟨Z1037,(R (R (R (R Z5278 u38 38) u42 42) u84 84) u106 106),Z1037,Z1037⟩,⟨Z2235,Z6148,Z2235,Z2235⟩,⟨Z3115,(R Z7102 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z408 1),(R Z4590 u38 38),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1382,(R (R Z5591 u42 42) u106 106),Z1382,Z1382⟩,⟨Z2466,Z6454,Z2466,Z2466⟩,⟨(R u63 Z3266 63),(R Z7431 u85 85),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z593,(R (R Z4883 u42 42) u106 106),Z593,Z593⟩,⟨Z1606,(R Z5811 u38 38),Z1606,Z1606⟩,⟨(R Z2668 u36 36),(R Z6656 u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3495,(R (R Z7846 u108 108) u118 118),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z747 79),(R Z5062 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1918,Z5995,Z1918,Z1918⟩,⟨(R u49 Z2927 49),Z6809,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z768 15),Z5147,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2007 104),(R Z6030 u70 70),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2989 u42 42),Z6882,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z200 1),Z4042,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R (R Z5424 u42 42) u90 90) u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2318,Z6264,Z2318,Z2318⟩,⟨(R u127 Z3165 127),(R Z7294 u85 85),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z471,Z4690,Z471,Z471⟩,⟨Z1407,(R (R Z5688 u42 42) u106 106),Z1407,Z1407⟩,⟨(R u113 Z2531 113),Z6539,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,Z7604,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z634 15),(R Z4935 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5842 u42 42) u106 106),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2719 49),Z6692,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R Z5211 u84 84),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z2095,(R Z6071 u70 70),Z2095,Z2095⟩,⟨(R u63 Z3037 63),(R Z6968 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z300,(R (R Z4342 u42 42) u106 106),Z300,Z300⟩,⟨(R Z1283 u90 90),(R (R Z5493 u42 42) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2364,(R Z6312 u85 85),Z2364,Z2364⟩,⟨(R Z3224 u118 118),Z7339,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4771 u84 84),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5735 u42 42) u106 106),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6567,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3375,Z7659,Z3375,Z3375⟩⟩,⟨⟨Z689,(R (R Z5005 u42 42) u106 106),Z689,Z689⟩,⟨(R u100 Z1800 100),Z5870,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z2826 63),(R Z6721 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3843,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z967 u84 84),(R (R Z5249 u38 38) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2134 u106 106),Z6106,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3091,Z7064,Z3091,Z3091⟩⟩,⟨⟨Z349,Z4462,Z349,Z349⟩,⟨Z1345,(R (R Z5558 u38 38) u90 90),Z1345,Z1345⟩,⟨(R Z2399 u106 106),Z6428,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3253 127),(R Z7391 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z569,Z4854,Z569,Z569⟩,⟨(R u94 Z1542 94),(R (R (R Z5797 u38 38) u42 42) u106 106),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2632 113),Z6608,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3452,(R Z7736 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5040 u42 42) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1892 u38 38),(R Z5970 u85 85),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6774 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3649⟩⟩,⟨⟨⟨Z152,Z3880,Z152,Z152⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5284 u38 38) u84 84),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z2240 u108 108),Z6156,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3121 u108 108),Z7108,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4606 u38 38),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1390,Z5606,Z1390,Z1390⟩,⟨(R Z2479 u40 40),Z6464,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3270 63),(R (R Z7479 u85 85) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z603,(R (R Z4887 u42 42) u106 106),Z603,Z603⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5816 u38 38),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2673 u36 36),Z6664,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3505⟩,⟨⟨(R u79 Z751 79),(R Z5067 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1923,Z6000,Z1923,Z1923⟩,⟨Z2935,Z6821,Z2935,Z2935⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z788 79),(R Z5160 u38 38),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z6039 u70 70),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R Z3012 u106 106),(R Z6889 u70 70),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4088 u38 38),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1235,Z5459,Z1235,Z1235⟩,⟨Z2338,Z6280,Z2338,Z2338⟩,⟨Z3182,(R Z7304 u85 85),Z3182,Z3182⟩⟩,⟨⟨(R Z483 u42 42),Z4722,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1411,(R Z5717 u38 38),Z1411,Z1411⟩,⟨(R u113 Z2538 113),Z6548,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,Z7631,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z648 79),(R Z4968 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u100 Z1750 100),(R (R Z5846 u42 42) u106 106),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2755,Z6700,Z2755,Z2755⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z924,(R (R Z5222 u84 84) u90 90),Z924,Z924⟩,⟨(R Z2104 u42 42),(R (R Z6082 u70 70) u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3051 127),(R (R Z6977 u70 70) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4378 u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u18 Z1290 18),(R Z5519 u90 90),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z6332 u85 85) u108 108),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3238 63),(R Z7357 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4777 u42 42) u84 84) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1470 u30 30),Z5739,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6579,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3393,Z7674,Z3393,Z3393⟩⟩,⟨⟨(R u94 Z703 94),Z5010,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u100 Z1848 100),Z5918,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2841 127),(R Z6733 u85 85),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u18 Z974 18),(R (R Z5259 u38 38) u84 84),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2192,Z6124,Z2192,Z2192⟩,⟨Z3096,(R Z7069 u85 85),Z3096,Z3096⟩⟩,⟨⟨(R Z374 u24 24),Z4523,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1364,(R (R (R Z5567 u42 42) u90 90) u106 106),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6436,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),(R Z7397 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z580,(R Z4868 u38 38),Z580,Z580⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5801 u38 38) u42 42) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2636 113),Z6616,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3460,(R Z7766 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z737 15),Z5044,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1897,Z5980,Z1897,Z1897⟩,⟨(R u88 Z2903 88),Z6778,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3665⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3885,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1141,(R (R (R Z5292 u42 42) u84 84) u106 106),Z1141,Z1141⟩,⟨Z2252,(R Z6163 u118 118),Z2252,Z2252⟩,⟨(R u63 Z3125 63),(R Z7116 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4642,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1395,Z5628,Z1395,Z1395⟩,⟨(R u49 Z2510 49),(R Z6476 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3274 63),Z7569,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4904 u84 84),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5820 u42 42) u106 106),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2684,(R Z6674 u108 108),Z2684,Z2684⟩,Z3514⟩,⟨⟨(R u79 Z755 79),(R (R Z5095 u42 42) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z1961 104),(R Z6012 u108 108),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u113 Z2947 113),Z6826,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3767,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z794 79),Z5166,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z6052 u70 70),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6919 u70 70),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z4162 u42 42) u106 106),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1242,(R Z5479 u38 38),Z1242,Z1242⟩,⟨Z2343,(R Z6288 u118 118),Z2343,Z2343⟩,⟨(R Z3200 u30 30),Z7328,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z496,Z4745,Z496,Z496⟩,⟨Z1426,(R Z5723 u38 38),Z1426,Z1426⟩,⟨(R u49 Z2543 49),Z6556,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3345,Z7646,Z3345,Z3345⟩⟩,⟨⟨(R u79 Z659 79),(R Z4975 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1783,(R (R Z5850 u42 42) u106 106),Z1783,Z1783⟩,⟨(R (R Z2778 u22 22) u38 38),Z6706,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3579⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3827,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R Z940 u17 17),(R (R Z5231 u84 84) u90 90),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2109,(R Z6088 u70 70),Z2109,Z2109⟩,⟨(R u127 Z3062 127),(R Z6981 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4398 u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1298,(R (R Z5533 u38 38) u90 90),Z1298,Z1298⟩,⟨Z2383,(R (R Z6344 u85 85) u118 118),Z2383,Z2383⟩,⟨(R u63 Z3244 63),Z7361,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4831 u42 42) u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 Z1483 94),Z5749,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2598 49),Z6587,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3399,(R (R Z7680 u108 108) u118 118),Z3399,Z3399⟩⟩,⟨⟨Z710,(R Z5025 u38 38),Z710,Z710⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5950,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u127 Z2850 127),(R Z6743 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3863,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u18 Z985 18),(R Z5264 u84 84),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2203,Z6135,Z2203,Z2203⟩,⟨Z3106,(R Z7081 u85 85),Z3106,Z3106⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4539,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1371,(R (R (R Z5571 u42 42) u90 90) u106 106),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6445,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),(R Z7424 u85 85),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z587,(R Z4873 u38 38),Z587,Z587⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5805 u38 38),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2654,(R Z6624 u118 118),Z2654,Z2654⟩,⟨Z3488,(R Z7796 u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z743 79),Z5054,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1906,Z5990,Z1906,Z1906⟩,⟨(R u49 Z2917 49),(R Z6790 u85 85),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3680⟩⟩,⟨⟨⟨Z172,Z3998,Z172,Z172⟩,⟨(R u88 Z1162 88),(R (R (R Z5296 u42 42) u84 84) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6236 u85 85),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u63 Z3139 63),Z7136,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4654 u42 42) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1399,(R (R Z5635 u42 42) u106 106),Z1399,Z1399⟩,⟨(R u49 Z2518 49),(R Z6488 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3295 127),Z7575,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z617 u108 108),Z4915,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5824,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2695 u84 84),(R Z6679 u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3524⟩,⟨⟨(R u15 Z760 15),(R (R Z5120 u42 42) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1990,Z6019,Z1990,Z1990⟩,⟨(R u113 Z2956 113),(R Z6846 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3746,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z765 15),Z5144,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2003,Z6026,Z2003,Z2003⟩,⟨Z2972,(R Z6877 u108 108),Z2972,Z2972⟩⟩,⟨⟨Z194,(R (R Z4024 u42 42) u106 106),Z194,Z194⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5308 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2312,Z6255,Z2312,Z2312⟩,⟨(R u127 Z3162 127),(R Z7170 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z462,(R (R Z4663 u42 42) u106 106),Z462,Z462⟩,⟨Z1404,Z5658,Z1404,Z1404⟩,⟨(R u113 Z2528 113),Z6534,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,Z7594,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4928 u38 38) u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5839 u42 42) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2712 49),(R Z6686 u108 108),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u18 Z879 18),(R (R Z5175 u42 42) u106 106),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6064 u70 70),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u63 Z3025 63),(R (R Z6934 u70 70) u85 85),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4239 u84 84),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1260 u17 17),(R (R Z5488 u42 42) u106 106),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2351,(R Z6304 u85 85),Z2351,Z2351⟩,⟨(R u94 Z3216 94),Z7334,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z4761 u42 42) u106 106),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5732 u42 42) u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6563 u118 118),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3357,Z7651,Z3357,Z3357⟩⟩,⟨⟨Z678,(R (R Z4995 u42 42) u106 106),Z678,Z678⟩,⟨Z1791,Z5857,Z1791,Z1791⟩,⟨(R u63 Z2814 63),(R Z6713 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3832,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z964 u84 84),(R Z5245 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2130 u106 106),(R Z6098 u70 70),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3086,Z7056,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4442 u42 42) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1341,(R (R (R (R Z5552 u38 38) u42 42) u90 90) u106 106),Z1341,Z1341⟩,⟨(R Z2396 u106 106),Z6412,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3250 127),Z7387,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4851,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1536 94),(R Z5792 u38 38),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2622 113),(R Z6596 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3420,(R Z7685 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5037 u42 42) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1871,Z5960,Z1871,Z1871⟩,⟨Z2870,Z6766,Z2870,Z2870⟩,Z3644⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨Z1038,(R (R Z5280 u38 38) u84 84),Z1038,Z1038⟩,⟨(R Z2236 u108 108),(R Z6150 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3118 u108 108),Z7104,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4594 u38 38) u42 42) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1387,(R Z5599 u38 38),Z1387,Z1387⟩,⟨(R Z2476 u40 40),Z6455,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3267 63),(R (R Z7432 u85 85) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z594,(R (R Z4884 u42 42) u106 106),Z594,Z594⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5812 u38 38),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2669,Z6659,Z2669,Z2669⟩,⟨Z3496,(R Z7847 u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5064 u38 38) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1919,Z5996,Z1919,Z1919⟩,⟨(R u49 Z2929 49),Z6817,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z785 79),(R Z5157 u38 38),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z2009 104),(R Z6031 u70 70),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2990 u42 42),(R Z6883 u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4066 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5447 u42 42) u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2319,Z6270,Z2319,Z2319⟩,⟨(R u127 Z3166 127),(R Z7295 u85 85),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z473,Z4695,Z473,Z473⟩,⟨Z1408,(R (R Z5689 u42 42) u106 106),Z1408,Z1408⟩,⟨(R u113 Z2533 113),Z6540,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3321,(R Z7623 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z645 79),(R Z4936 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5843 u42 42) u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2738 113),(R Z6695 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3810,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z917,(R (R (R Z5215 u42 42) u84 84) u106 106),Z917,Z917⟩,⟨Z2096,(R Z6072 u70 70),Z2096,Z2096⟩,⟨(R u127 Z3045 127),(R Z6970 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4344 u42 42) u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1285 u90 90),(R Z5509 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6316 u85 85),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3232 63),Z7340,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4772 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1447,(R (R Z5736 u42 42) u106 106),Z1447,Z1447⟩,⟨(R u113 Z2569 113),Z6568,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3378,(R Z7662 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R Z692 u30 30),Z5006,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1817,(R Z5879 u70 70),Z1817,Z1817⟩,⟨(R u127 Z2834 127),(R Z6728 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z969,(R (R (R Z5251 u42 42) u84 84) u106 106),Z969,Z969⟩,⟨Z2135,Z6108,Z2135,Z2135⟩,⟨Z3093,Z7065,Z3093,Z3093⟩⟩,⟨⟨Z353,(R (R Z4486 u42 42) u106 106),Z353,Z353⟩,⟨Z1351,(R (R (R Z5559 u42 42) u90 90) u106 106),Z1351,Z1351⟩,⟨(R Z2400 u106 106),(R Z6430 u108 108),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3254 127),Z7392,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z574,Z4855,Z574,Z574⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R (R Z5798 u38 38) u42 42) u106 106),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2633 113),(R Z6611 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3455,Z7740,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5041 u42 42) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1893 u38 38),(R Z5972 u85 85),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u104 Z2891 104),Z6775,(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3651⟩⟩,⟨⟨⟨Z153,Z3881,Z153,Z153⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R (R Z5285 u42 42) u84 84) u106 106),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2241,Z6158,Z2241,Z2241⟩,⟨(R Z3122 u108 108),Z7109,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4622 u42 42) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,(R (R (R Z5618 u38 38) u42 42) u106 106),Z1392,Z1392⟩,⟨(R u104 Z2494 104),Z6472,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3271 63),(R (R (R Z7481 u85 85) u108 108) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z605,(R (R Z4888 u42 42) u106 106),Z605,Z605⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z5817 u42 42) u106 106),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2678,(R Z6667 u118 118),Z2678,Z2678⟩,Z3506⟩,⟨⟨(R u79 Z752 79),(R Z5068 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z1951 104),Z6007,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2940 113),Z6823,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z789 79),(R Z5161 u38 38),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6040 u70 70),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R Z3013 u90 90),(R Z6891 u70 70),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z213 1),Z4106,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1236,(R Z5473 u38 38),Z1236,Z1236⟩,⟨Z2339,Z6282,Z2339,Z2339⟩,⟨Z3194,(R Z7306 u85 85),Z3194,Z3194⟩⟩,⟨⟨(R Z484 u42 42),Z4733,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1412,(R (R (R Z5718 u38 38) u42 42) u106 106),Z1412,Z1412⟩,⟨(R u113 Z2540 113),(R Z6551 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3326,(R Z7632 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4970 u38 38) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1751 100),(R (R Z5847 u42 42) u106 106),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2764,(R Z6702 u118 118),Z2764,Z2764⟩,Z3574⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3817,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z934,(R (R Z5224 u84 84) u90 90),Z934,Z934⟩,⟨(R Z2105 u42 42),(R (R Z6083 u70 70) u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3056 127),(R Z6978 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4386 u38 38) u90 90),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1291,(R Z5521 u90 90),Z1291,Z1291⟩,⟨Z2376,(R Z6336 u85 85),Z2376,Z2376⟩,⟨(R u63 Z3239 63),Z7358,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4780 u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1471 u30 30),Z5744,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2594,Z6580,Z2594,Z2594⟩,⟨Z3394,Z7677,Z3394,Z3394⟩⟩,⟨⟨Z704,Z5011,Z704,Z704⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5930,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u127 Z2846 127),Z6735,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3858,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z979,(R Z5260 u84 84),Z979,Z979⟩,⟨Z2193,Z6130,Z2193,Z2193⟩,⟨Z3097,(R Z7070 u85 85),Z3097,Z3097⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4526 u42 42) u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1366,(R (R (R Z5568 u42 42) u90 90) u106 106),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6438,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3258 127),(R Z7411 u85 85),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z581,(R (R (R Z4869 u38 38) u42 42) u106 106),Z581,Z581⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5802 u38 38),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2645,Z6619,Z2645,Z2645⟩,⟨Z3464,Z7767,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z739 15),Z5046,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1899,Z5981,Z1899,Z1899⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6780 u85 85),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3666⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3886,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1153 u24 24),(R (R (R Z5293 u42 42) u84 84) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2261,(R Z6164 u118 118),Z2261,Z2261⟩,⟨(R u63 Z3127 63),Z7117,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4646,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1396,(R (R Z5632 u42 42) u106 106),Z1396,Z1396⟩,⟨(R u49 Z2514 49),Z6480,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3291 127),Z7572,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4910,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u88 Z1649 88),(R (R Z5821 u42 42) u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u100 Z2685 100),(R Z6675 u108 108),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3517⟩,⟨⟨(R u79 Z757 79),(R Z5102 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1975 u70 70) u118 118),Z6015,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u113 Z2952 113),(R Z6827 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3769,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z810,Z5168,Z810,Z810⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z6054 u70 70),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6920 u70 70),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z249,Z4175,Z249,Z249⟩,⟨Z1247,(R (R Z5481 u42 42) u106 106),Z1247,Z1247⟩,⟨Z2344,Z6290,Z2344,Z2344⟩,⟨(R Z3201 u30 30),Z7329,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z506 u90 90),Z4746,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1427,(R (R Z5725 u42 42) u106 106),Z1427,Z1427⟩,⟨(R u49 Z2544 49),Z6558,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3351,(R Z7647 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z660 79),(R Z4977 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1786 u36 36),(R (R Z5851 u42 42) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6707,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3589⟩⟩,⟨⟨⟨Z88,Z3828,Z88,Z88⟩,⟨(R Z941 u17 17),(R (R Z5234 u84 84) u90 90),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2121,(R Z6090 u70 70),Z2121,Z2121⟩,⟨(R u127 Z3063 127),(R Z6998 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4406 u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u18 Z1302 18),(R (R (R Z5535 u42 42) u90 90) u106 106),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2384,(R Z6348 u85 85),Z2384,Z2384⟩,⟨(R u63 Z3245 63),(R Z7368 u118 118),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4832,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1499 u85 85),Z5751,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u49 Z2606 49),Z6588,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3412,(R Z7681 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u94 Z713 94),(R Z5027 u38 38),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5954 u70 70),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u127 Z2852 127),Z6745,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3864,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u18 Z986 18),(R Z5266 u84 84),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2204,Z6136,Z2204,Z2204⟩,⟨Z3108,Z7095,Z3108,Z3108⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4542,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1375,(R Z5573 u90 90),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6447,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),(R Z7425 u85 85),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z588,(R Z4874 u38 38),Z588,Z588⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5806 u38 38),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2658,Z6627,Z2658,Z2658⟩,⟨Z3489,(R Z7842 u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5059 u84 84) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1907,Z5991,Z1907,Z1907⟩,⟨(R u49 Z2920 49),(R Z6792 u85 85),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4006,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u88 Z1165 88),(R (R (R Z5297 u42 42) u84 84) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R Z2268 u36 36) u42 42),Z6242,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u63 Z3140 63),Z7142,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4658 u42 42) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1400,(R (R Z5637 u42 42) u106 106),Z1400,Z1400⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6489,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3296 127),(R Z7576 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z618,Z4917,Z618,Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5827,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,(R Z6680 u108 108),Z2700,Z2700⟩,Z3525⟩,⟨⟨(R u15 Z761 15),(R (R Z5131 u42 42) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1998 u40 40),Z6020,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2958 113),Z6847,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29861 ok29861)
