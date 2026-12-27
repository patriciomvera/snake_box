import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s36060 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 7748461254658811691028) (lf 57349)) (node (lf 221207) (lf 123158389456992) (lf 221207) (lf 221207)) (node (lf 8486466157489772093634) (lf 136347495432238) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742763) (lf 1062942977796333610) (lf 7315742763) (lf 7315742763))) (node (node (lf 40133852274697) (lf 3539321) (lf 1062939679261229092) (lf 40133852274697)) (node (lf 15637733513) (lf 123151745286160) (lf 15637733513) (lf 15637733513)) (node (lf 63227757748243) (lf 123152819290164) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986896951) (lf 1044946177043005514) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161191059) (lf 89620667023388) (lf 8707709977384637136946) (lf 14161191059)) (node (lf 33538930286643) (lf 837753097870065688) (lf 33538930286643) (lf 33538930286643)) (node (lf 104576584825608357357895706) (lf 8265105225299742343240) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980484285) (lf 8560117987306438590472) (lf 16980484285) (lf 16980484285))) (node (node (lf 720660063086346376) (lf 136352529055796) (lf 8707854098070271393852) (lf 720660063086346376)) (node (lf 138001394393267) (lf 837755300114546716) (lf 138001394393267) (lf 138001394393267)) (node (lf 876647) (lf 909832137485139980) (lf 876647) (lf 876647)) (node (lf 3277077) (lf 7748461250260765179916) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1138823) (lf 3457359) (lf 990873288056537108) (lf 1138823)) (node (lf 8191210140627507527822) (lf 963853888912556048) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12101460469257547055112) (lf 1117015860944044078) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7584194667) (lf 105015709040696) (lf 7584194667) (lf 7584194667))) (node (node (lf 2885902347) (lf 10939293712) (lf 7453250308979743342630) (lf 2885902347)) (node (lf 15772115115) (lf 1008926169741606928) (lf 15772115115) (lf 15772115115)) (node (lf 6241853461) (lf 9150485880549023481910) (lf 6241853461) (lf 6241853461)) (node (lf 66527500640313) (lf 129749620613208) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 86321931657349) (lf 89620667564060) (lf 7305757431078695960632) (lf 86321931657349)) (node (lf 31339772796967) (lf 900803495874592792) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 9298140911126400680014) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105583) (lf 1062924286098440200) (lf 2105583) (lf 2105583))) (node (node (lf 14698127515) (lf 927843788759089210) (lf 120952453791812) (lf 14698127515)) (node (lf 68723839311925) (lf 9150485866255372320796) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925283) (lf 860290892853379092) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 990868890010025996) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 8560280123490093989908) (lf 4630618117)) (node (lf 1335331) (lf 3490037776) (lf 1335331) (lf 1335331)) (node (lf 6241738821) (lf 927843783054671924) (lf 6241738821) (lf 6241738821)) (node (lf 13577380161132323242088) (lf 945860937725395004) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1140957189) (lf 117660831105040) (lf 945847186716393510) (lf 1140957189)) (node (lf 1941693) (lf 9297861658262689251352) (lf 1941693) (lf 1941693)) (node (lf 1108007568553951430) (lf 8265042167208377647162) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615707) (lf 6051198663690790535176) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893319) (lf 117658683621422) (lf 8707755016679445807160) (lf 10268893319)) (node (lf 9076653869361651826838) (lf 9298275989428408090648) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369885) (lf 860264503768612872) (lf 8389369885) (lf 8389369885)) (node (lf 8658034753) (lf 666609715228344332) (lf 8658034753) (lf 8658034753))) (node (node (lf 51131384569877) (lf 10939662400) (lf 8560280153176907939914) (lf 51131384569877)) (node (lf 516143) (lf 9298167905236374257692) (lf 516143) (lf 516143)) (node (lf 7986815079) (lf 860285396368900132) (lf 7986815079) (lf 7986815079)) (node (lf 3309867) (lf 1062926485121859596) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2617434119) (lf 3211625) (lf 828752495953510436) (lf 2617434119)) (node (lf 1876133) (lf 117653515960336) (lf 1876133) (lf 1876133)) (node (lf 13893197967) (lf 981894675969933364) (lf 13893197967) (lf 13893197967)) (node (lf 16577880243) (lf 120952655151172) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035172900632860393480) (lf 878301993096364056) (lf 8707709972986590625834) (lf 10035172900632860393480)) (node (lf 63225878454323) (lf 900803493190074392) (lf 63225878454323) (lf 63225878454323)) (node (lf 8120967257) (lf 1117005965339246656) (lf 8120967257) (lf 8120967257)) (node (lf 68727732019261) (lf 8707601867903835865096) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 48930482233353) (lf 4496818228) (lf 103359999148092) (lf 48930482233353)) (node (lf 16711622839) (lf 927827290380206108) (lf 16711622839) (lf 16711622839)) (node (lf 1843423) (lf 990866691188293640) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 6936723446222775697420) (lf 3350935) (lf 3350935))) (node (node (lf 121506840682645) (lf 113260637323342) (lf 121506840682645) (lf 121506840682645)) (node (lf 598085) (lf 1116992771199516718) (lf 598085) (lf 598085)) (node (lf 66528037642341) (lf 909832139229970470) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506487) (lf 747678906567671828) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 548869) (lf 3227975) (lf 8707691946493453205524) (lf 548869)) (node (lf 778255) (lf 1135030264486920288) (lf 778255) (lf 778255)) (node (lf 8486466157489704943750) (lf 1008916274136809518) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 97862910771250) (lf 16040960235) (lf 16040960235))) (node (node (lf 9740205143287027277828) (lf 3391869) (lf 909817290588504100) (lf 9740205143287027277828)) (node (lf 12416491657) (lf 927851479636181008) (lf 12416491657) (lf 12416491657)) (node (lf 133605361344659) (lf 138546787516468) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130791) (lf 115461539430482) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 819744752848519196) (lf 97862441009202) (lf 14161240211)) (node (lf 33538661834773) (lf 900803493190172696) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003542139083) (lf 8265123239698251857992) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056891) (lf 7453331357280361742344) (lf 1056891) (lf 1056891))) (node (node (lf 828750302635262088) (lf 138551552344116) (lf 990900775847247940) (lf 828750302635262088)) (node (lf 9224227824150620029098) (lf 927827290380304412) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106994141370981130044981282) (lf 105012756414476) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490073) (lf 8707691942095406694412) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335435) (lf 3195219) (lf 7748542319452104507412) (lf 1335435)) (node (lf 4362346525) (lf 1116976278524854288) (lf 4362346525) (lf 4362346525)) (node (lf 127556839325832) (lf 1135043453861691438) (lf 127556839325832) (lf 127556839325832)) (node (lf 16980484331) (lf 909828286174543928) (lf 16980484331) (lf 16980484331))) (node (node (lf 11476770955) (lf 89620666875920) (lf 801731999043043366) (lf 11476770955)) (node (lf 1548459) (lf 702645107840745496) (lf 1548459) (lf 1548459)) (node (lf 1531274456747098132) (lf 9150593966940080570422) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 13872496543862660726840) (lf 1062977068226936936) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 83572884127876) (lf 3490037795) (lf 8117414170323392626744) (lf 83572884127876)) (node (lf 30239992635415) (lf 8265105198911463276568) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869853) (lf 9150593984532266614870) (lf 6241869853) (lf 6241869853)) (node (lf 2056383) (lf 909801897425715208) (lf 2056383) (lf 2056383))) (node (node (lf 14698111115) (lf 109955995140131) (lf 1062970465587003460) (lf 14698111115)) (node (lf 11658900736126696767516) (lf 8265069172313467502620) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 7315726437) (lf 891794096455729172) (lf 7315726437) (lf 7315726437)) (node (lf 3260709) (lf 891789697939456012) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 747687702660694052) (lf 9463472261)) (node (lf 417827) (lf 109955994992656) (lf 417827) (lf 417827)) (node (lf 6241738765) (lf 102262098051124) (lf 6241738765) (lf 6241738765)) (node (lf 1657395039200723048) (lf 1062954528037240892) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 85771370446980) (lf 10939662352) (lf 1062940778772856870) (lf 85771370446980)) (node (lf 1062952877562298508) (lf 83567179055128) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 9076798001593970114710) (lf 8265123232001670463546) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 7305577260705321746440) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642899) (lf 123156241842222) (lf 945857082723811384) (lf 14429642899)) (node (lf 31339772813337) (lf 85766202310684) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103053766813) (lf 860280996443275272) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050873) (lf 8117234002149041668108) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127663781805736280084) (lf 138549404860480) (lf 1062964968028831826) (lf 85837127663781805736280084)) (node (lf 11806208975238779568160) (lf 4295393326) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6912794663) (lf 90166329376804) (lf 6912794663) (lf 6912794663)) (node (lf 3457327) (lf 6567779561946705330196) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208302727) (lf 3375473) (lf 8560118002699601379364) (lf 11208302727)) (node (lf 10846928735012479320070) (lf 136347495333904) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 131405532717255) (lf 963883575726948404) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980582643) (lf 129749620613188) (lf 16980582643) (lf 16980582643))) (node (node (lf 1224996691971768328) (lf 107212584779800) (lf 6936804531906789441586) (lf 1224996691971768328)) (node (lf 92487031319406406334308386) (lf 1008889885857579032) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8120901657) (lf 1135024762163740736) (lf 8120901657) (lf 8120901657)) (node (lf 14020102025499227422780) (lf 801715505026449416) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 84628054252200188107210772) (lf 117660831105076) (lf 891816086218522684) (lf 84628054252200188107210772)) (node (lf 1531963) (lf 85769423585308) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 860268902083624972) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 765688907030675468) (lf 3178761) (lf 3178761))) (node (node (lf 121506572181645) (lf 1008923975214694486) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768226848834) (lf 927843783054671918) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282196226605860044872) (lf 990896932522786854) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3440955) (lf 6936741465019331723284) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155659) (lf 3162443) (lf 846758099712180244) (lf 155659)) (node (lf 1319055) (lf 702645106632753168) (lf 1319055) (lf 1319055)) (node (lf 40136939708425) (lf 1135020364117164078) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 945860937054306354) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268778629) (lf 3539325) (lf 8117513238520078680100) (lf 10268778629)) (node (lf 1908873) (lf 1117002666804314128) (lf 1908873) (lf 1908873)) (node (lf 1089990970752647314) (lf 963870381587300406) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880247) (lf 1044950575089516626) (lf 16577880247) (lf 16577880247))) (node (node (lf 29139004465171) (lf 900809546141335580) (lf 891810588660383794) (lf 29139004465171)) (node (lf 31339638464533) (lf 1008889885857677336) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029675210) (lf 1008916275210747976) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007735) (lf 8560136001704948105224) (lf 1007735) (lf 1007735))) (node (node (lf 6107144219) (lf 900827140072210486) (lf 111056580591684) (lf 6107144219)) (node (lf 1548349) (lf 85769423683612) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 1044940126306500620) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 846753701665669132) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 8707773011286746021908) (lf 7158066364012550996100)) (node (lf 6509830169) (lf 837755296490422288) (lf 6509830169) (lf 6509830169)) (node (lf 99740291233317385788735498) (lf 963870381587218484) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 990893079467360312) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476885643) (lf 4496719888) (lf 8707691956389057855526) (lf 11476885643)) (node (lf 15906201765) (lf 702645109048705048) (lf 15906201765) (lf 15906201765)) (node (lf 48934106587207) (lf 927843783054721082) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130745) (lf 6789032397843495747592) (lf 16712130745) (lf 16712130745))) (node (node (lf 1677910035) (lf 100066497314862) (lf 945857082321043512) (lf 1677910035)) (node (lf 93696104730989123407757334) (lf 8265123213309972791320) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 794717) (lf 9298167939321234718810) (lf 794717) (lf 794717)) (node (lf 9445859000902036996286) (lf 1044909887320686600) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 15944730714125) (lf 113260637044800) (lf 990900775847395398) (lf 15944730714125)) (node (lf 16980091067) (lf 8265105201110486532124) (lf 16980091067) (lf 16980091067)) (node (lf 7315693605) (lf 105013293285396) (lf 7315693605) (lf 7315693605)) (node (lf 3211559) (lf 909804096448970764) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 765702101170208804) (lf 11074183301)) (node (lf 1466531) (lf 7516569616) (lf 1466531) (lf 1466531)) (node (lf 7315431437) (lf 113254932676660) (lf 7315431437) (lf 7315431437)) (node (lf 8255332435) (lf 111063492804676) (lf 8255332435) (lf 8255332435))) (node (node (lf 3154255887) (lf 702645107102547992) (lf 7748542329347709157414) (lf 3154255887)) (node (lf 11142328850567594852390) (lf 981868287690653720) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5973401625) (lf 963880277192015936) (lf 5973401625) (lf 5973401625)) (node (lf 16846315739) (lf 8117233999950018412552) (lf 16846315739) (lf 16846315739))) (node (node (lf 7896026202252887867526) (lf 136350381572142) (lf 1044936275599753272) (lf 7896026202252887867526)) (node (lf 66524279136281) (lf 1008892084880785436) (lf 66524279136281) (lf 66524279136281)) (node (lf 1135030266232520860) (lf 74773166587912) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3162371) (lf 6936714439023520940044) (lf 3162371) (lf 3162371))) (node (node (lf 86322065875085) (lf 1008916278633300040) (lf 1062977062656868440) (lf 86322065875085)) (node (lf 11806492703664705568800) (lf 123151745187886) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911047) (lf 945860936114782244) (lf 16040911047) (lf 16040911047)) (node (lf 3195187) (lf 7453223277486374420500) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 8560136017098110894116) (lf 11208417415)) (node (lf 15503646887) (lf 1116992771199516688) (lf 15503646887) (lf 15503646887)) (node (lf 15034073288) (lf 1135020364117164084) (lf 15034073288) (lf 15034073288)) (node (lf 16913465586) (lf 990900776048754758) (lf 16913465586) (lf 16913465586))) (node (node (lf 5570207763) (lf 963877532842246168) (lf 828760193877082162) (lf 5570207763)) (node (lf 133603213631667) (lf 6863008534118911098904) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526426767385) (lf 1117015860944044096) (lf 66526426767385) (lf 66526426767385)) (node (lf 16980599021) (lf 8707664918298619166728) (lf 16980599021) (lf 16980599021))) (node (node (lf 84122774184073) (lf 123151745310772) (lf 8560199080687033729084) (lf 84122774184073)) (node (lf 67624059232299) (lf 819740898383806492) (lf 67624059232299) (lf 67624059232299)) (node (lf 12987084341976450695200) (lf 860280996711710732) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326217) (lf 7453286323483111211020) (lf 3326217) (lf 3326217))) (node (node (lf 8117288054694580748428) (lf 1117010366271782998) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217821735768159698950) (lf 1116994970222805038) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257865) (lf 105014769516586) (lf 15638257865) (lf 15638257865)) (node (lf 3244349) (lf 7453286327881157722132) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 891794094777991188) (lf 1138821)) (node (lf 1564827) (lf 837753097467133968) (lf 1564827) (lf 1564827)) (node (lf 57730333745221) (lf 1008926169741606958) (lf 57730333745221) (lf 57730333745221)) (node (lf 15772246187) (lf 1044940128856637490) (lf 15772246187) (lf 15772246187))) (node (node (lf 900803497552822404) (lf 3441023) (lf 8707854084876131860516) (lf 900803497552822404)) (node (lf 10994520702000933650442) (lf 113257214492688) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6241804357) (lf 1135007169977516086) (lf 6241804357) (lf 6241804357)) (node (lf 9150697582724241866934) (lf 120952655151192) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3556974613) (lf 981874339434151964) (lf 1044932977064869938) (lf 3556974613)) (node (lf 11363446580124630417428) (lf 7600959361861928157208) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9224371956382669815962) (lf 1135017065582559304) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 909407) (lf 945830694041976840) (lf 909407) (lf 909407))) (node (node (lf 85232590957988797898440714) (lf 1116999922186387510) (lf 115454627168324) (lf 85232590957988797898440714)) (node (lf 33539064504349) (lf 7896107269240841109532) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892547) (lf 860278798225293332) (lf 1892547) (lf 1892547)) (node (lf 3359007) (lf 891789696731480076) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483101701) (lf 3277145) (lf 8707809040083765051412) (lf 2483101701)) (node (lf 10805813401) (lf 981870486713761808) (lf 10805813401) (lf 10805813401)) (node (lf 981897982089117834) (lf 1116992771199516724) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911055) (lf 105015977476156) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155085) (lf 10939269136) (lf 846767995316830246) (lf 1155085)) (node (lf 1548453) (lf 8043483061248158040088) (lf 1548453) (lf 1548453)) (node (lf 103367511432038939215052822) (lf 102262098100282) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712016057) (lf 630578720528236552) (lf 16712016057) (lf 16712016057))) (node (node (lf 3691175955) (lf 4496818222) (lf 1062950674377506872) (lf 3691175955)) (node (lf 135801968418967) (lf 9150593950447406153752) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510321693) (lf 105013293342740) (lf 6510321693) (lf 6510321693)) (node (lf 8658067553) (lf 6051198665889813790732) (lf 8658067553) (lf 8658067553))) (node (node (lf 18143888187405) (lf 119857706909760) (lf 8707809069770579001418) (lf 18143888187405)) (node (lf 1564735) (lf 981870488190664732) (lf 1564735) (lf 1564735)) (node (lf 15638241445) (lf 1044916484390510612) (lf 15638241445) (lf 15638241445)) (node (lf 3162411) (lf 945832893468000268) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1543577607) (lf 3228003) (lf 7748434241857140441124) (lf 1543577607)) (node (lf 1315106069256880132) (lf 102258474123280) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12322920488879339945998) (lf 7516717108) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2056435) (lf 5906137151) (lf 2056435) (lf 2056435))) (node (node (lf 13892706439) (lf 83566373658648) (lf 828755794488393770) (lf 13892706439)) (node (lf 1466419) (lf 1134990677302951960) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 1117002666804314176) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846119099) (lf 7305649318299359805448) (lf 16846119099) (lf 16846119099))) (node (node (lf 48929945346057) (lf 102265520603188) (lf 8707908139066776682552) (lf 48929945346057)) (node (lf 66524816023577) (lf 819740897712701468) (lf 66524816023577) (lf 66524816023577)) (node (lf 794719) (lf 945860934235734024) (lf 794719) (lf 794719)) (node (lf 3227907) (lf 8117306059743079727116) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230797) (lf 1135017065582231587) (lf 121506572230797) (lf 121506572230797)) (node (lf 680003) (lf 100059853537326) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 1062954526426628132) (lf 15503777959) (lf 15503777959)) (node (lf 3424565) (lf 8560027921910960783380) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3375481) (lf 945846087204765732) (lf 1122313)) (node (lf 1515687) (lf 109955995140112) (lf 1515687) (lf 1515687)) (node (lf 1835208) (lf 1135024762163740724) (lf 1835208) (lf 1835208)) (node (lf 2023543) (lf 111063492919370) (lf 2023543) (lf 2023543))) (node (node (lf 5570453523) (lf 89620399128600) (lf 7305757427780161077298) (lf 5570453523)) (node (lf 1089973376620322978) (lf 8264961083723387158552) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 67626072694811) (lf 7896134315027861192776) (lf 67626072694811) (lf 67626072694811)) (node (lf 17249050845) (lf 7453313342881852227592) (lf 17249050845) (lf 17249050845))) (node (node (lf 101715631349909) (lf 13087146036) (lf 990895278289256508) (lf 101715631349909)) (node (lf 94905178124558541550665754) (lf 7379535384781250838556) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564941984) (lf 105012756250636) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3457297) (lf 6936804511016068513804) (lf 3457297) (lf 3457297))) (node (node (lf 8117414157133615890572) (lf 119857707090010) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127008023060679) (lf 117653516058670) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712016073) (lf 105014769680426) (lf 16712016073) (lf 16712016073)) (node (lf 3408193) (lf 8707664924895688933396) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 828743701202665492) (lf 90117)) (node (lf 221199) (lf 1117015863829921888) (lf 221199) (lf 221199)) (node (lf 7896134315035445444742) (lf 138546787123246) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449960491) (lf 860288695843356722) (lf 7449960491) (lf 7449960491))) (node (node (lf 9739988966106397196292) (lf 3187075) (lf 891802892078989348) (lf 9739988966106397196292)) (node (lf 1515685) (lf 7516717072) (lf 1515685) (lf 1515685)) (node (lf 102158438020456222074355730) (lf 1117015860944044084) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986798679) (lf 1044946171204460618) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 85765396914204) (lf 891810587452407858) (lf 12013723795)) (node (lf 31339638579237) (lf 8264979098121896673304) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510733439179) (lf 963880278936961096) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980353213) (lf 8707691939896383438856) (lf 16980353213) (lf 16980353213))) (node (node (lf 828750302635278484) (lf 138546787024931) (lf 8707908141265799938108) (lf 828750302635278484)) (node (lf 102816351084699) (lf 9150422815860589019164) (lf 102816351084699) (lf 102816351084699)) (node (lf 942183) (lf 909804096918732812) (lf 942183) (lf 942183)) (node (lf 3293461) (lf 828739303156154380) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1204359) (lf 3490127) (lf 1044916484390289428) (lf 1204359)) (node (lf 1318945) (lf 981868287690473488) (lf 1318945) (lf 1318945)) (node (lf 15638012103) (lf 1135030259721961518) (lf 15638012103) (lf 15638012103)) (node (lf 68727060930661) (lf 101161445654584) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5033517067) (lf 10939293742) (lf 6936777503711955402790) (lf 5033517067)) (node (lf 15771984011) (lf 123152819290128) (lf 15771984011) (lf 15771984011)) (node (lf 5973254165) (lf 9298059833138968330294) (lf 5973254165) (lf 5973254165)) (node (lf 13872528070710259417176) (lf 1044956072647655516) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 702645114753925252) (lf 85769423708188) (lf 7453331383668640809016) (lf 702645114753925252)) (node (lf 31339772698647) (lf 9150485864056349065240) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332555816989) (lf 9298167932724164952142) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105535) (lf 891787498916200456) (lf 2105535) (lf 2105535))) (node (node (lf 12550627475) (lf 1008908582051905594) (lf 127550328864836) (lf 12550627475)) (node (lf 68723839311901) (lf 9298059818845317169180) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990851) (lf 846758100181942292) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 1044912086343778316) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3539291) (lf 8707854076080038838292) (lf 2483200005)) (node (lf 303139) (lf 100059182383120) (lf 303139) (lf 303139)) (node (lf 7315480645) (lf 963872580610506804) (lf 7315480645) (lf 7315480645)) (node (lf 13577380161132323242088) (lf 105015977639996) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1946296333) (lf 119857706909712) (lf 91265371242534) (lf 1946296333)) (node (lf 1941645) (lf 83566373748760) (lf 1941645) (lf 1941645)) (node (lf 999917328870719638) (lf 900822187572265018) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615675) (lf 6567707497755597504520) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282175639) (lf 117660831105070) (lf 909828285704781880) (lf 12282175639)) (node (lf 9076653868811560468630) (lf 85765397004316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369885) (lf 860268901815189512) (lf 8389369885) (lf 8389369885)) (node (lf 8657969249) (lf 7453151215494289850380) (lf 8657969249) (lf 8657969249))) (node (node (lf 51131384569869) (lf 13087146048) (lf 8707854105766852788298) (lf 51131384569869)) (node (lf 1564859) (lf 9298275991627431346204) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 860288694903832612) (lf 7047274567) (lf 7047274567)) (node (lf 3326251) (lf 8560280119092047478796) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4765048839) (lf 3309929) (lf 7453313358275015016484) (lf 4765048839)) (node (lf 1368103) (lf 119852807651344) (lf 1368103) (lf 1368103)) (node (lf 16040714439) (lf 1008916274136809524) (lf 16040714439) (lf 16040714439)) (node (lf 16846315731) (lf 127556167467076) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224988445433233416) (lf 83567178965016) (lf 891806189405896746) (lf 1224988445433233416)) (node (lf 32439284424723) (lf 927825091356950552) (lf 32439284424723) (lf 32439284424723)) (node (lf 6510288921) (lf 981902372551442496) (lf 6510288921) (lf 6510288921)) (node (lf 68726792364093) (lf 747672310840082440) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 48932092846089) (lf 13086752820) (lf 990895278289092668) (lf 48932092846089)) (node (lf 136901614297241) (lf 963856087936040988) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827035) (lf 1044940126038065160) (lf 1827035) (lf 1827035)) (node (lf 3416479) (lf 747674508521160716) (lf 3416479) (lf 3416479))) (node (node (lf 121506840682637) (lf 1117005970372755534) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 1135007169977434158) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 909818390569893926) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178809) (lf 7453232284685629177876) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 90119) (lf 3293511) (lf 846758098370002964) (lf 90119)) (node (lf 86441664369572614215221262) (lf 136350381572208) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1646665) (lf 109958679560238) (lf 1646665) (lf 1646665)) (node (lf 16846266603) (lf 122607492431922) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268778631) (lf 3416479) (lf 8117477209723059650596) (lf 10268778631)) (node (lf 15637717129) (lf 963880277192015888) (lf 15637717129) (lf 15637717129)) (node (lf 1089990970954113218) (lf 1135043453861691444) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130775) (lf 115455096979538) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161436819) (lf 837759151358033948) (lf 990889780730953778) (lf 14161436819)) (node (lf 29140480991253) (lf 927825091357048856) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733373595) (lf 981894677446475848) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056887) (lf 7748479262460251439112) (lf 1056887) (lf 1056887))) (node (node (lf 1269787) (lf 837769597188259894) (lf 1044943972181000260) (lf 1269787)) (node (lf 9224227824150620029082) (lf 963856087936139292) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892581) (lf 76972190007308) (lf 1892581) (lf 1892581)) (node (lf 3522841) (lf 846753700323491852) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597579) (lf 3227987) (lf 909808494495481876) (lf 1597579)) (node (lf 6509830173) (lf 1134990677302771728) (lf 6509830173) (lf 6509830173)) (node (lf 1663051) (lf 837769590141796404) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 945860937456959544) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624254603) (lf 10939121680) (lf 8707664934791293583398) (lf 13624254603)) (node (lf 1400973) (lf 702645108243398680) (lf 1400973) (lf 1400973)) (node (lf 1531272257321074708) (lf 1116992771199991862) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 113643749955258445145505848) (lf 5460866824533992112136) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85771907383428) (lf 10939170862) (lf 8707709980683172020280) (lf 85771907383428)) (node (lf 65424633258023) (lf 963853890657894424) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369947) (lf 9298167937122211463254) (lf 8389369947) (lf 8389369947)) (node (lf 2023663) (lf 8707773004689676255240) (lf 2023663) (lf 2023663))) (node (node (lf 14698373275) (lf 109962102112320) (lf 1062977062656868420) (lf 14698373275)) (node (lf 11658900734477227950108) (lf 927827292662120476) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7047258181) (lf 909832138022010900) (lf 7047258181) (lf 7047258181)) (node (lf 3309861) (lf 8560181039900245147660) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 747687704002871332) (lf 10000343173)) (node (lf 1351843) (lf 113254932529168) (lf 1351843) (lf 1351843)) (node (lf 7315480589) (lf 1116994970222805044) (lf 7315480589) (lf 7315480589)) (node (lf 1657395039200706664) (lf 1062952873400983612) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1171471) (lf 13087146000) (lf 7453376409769309945894) (lf 1171471)) (node (lf 25841409253391) (lf 900803493190025240) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510288983) (lf 9150593969139103825978) (lf 6510288983) (lf 6510288983)) (node (lf 16980599019) (lf 7453151213295266594824) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159239) (lf 123151745310766) (lf 8117513249515194957880) (lf 12282159239)) (node (lf 66524279136309) (lf 900805692213280796) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103322218653) (lf 860285394489851912) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050849) (lf 8559955859918876213260) (lf 17249050849) (lf 17249050849))) (node (node (lf 85837127663781805736280076) (lf 138551552344128) (lf 8560280157574954451026) (lf 85837127663781805736280076)) (node (lf 11806492703664705601592) (lf 109955995041838) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040927463) (lf 122606552907812) (lf 16040927463) (lf 16040927463)) (node (lf 3506479) (lf 6789140490831622602772) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355786375) (lf 3408241) (lf 8707691955289546227748) (lf 13355786375)) (node (lf 10847144907794593103878) (lf 138546787024912) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8781650092016033906830) (lf 981897974504865844) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980582629) (lf 909835989198389318) (lf 16980582629) (lf 16980582629))) (node (node (lf 1204243) (lf 900827138058944536) (lf 828760192534904882) (lf 1204243)) (node (lf 92487031301390908245950482) (lf 83570400329752) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 66526963769417) (lf 1008926169741606976) (lf 66526963769417) (lf 66526963769417)) (node (lf 114852675792889672121417788) (lf 7305712368694143107080) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 84628054252196339615170568) (lf 119859854393396) (lf 8560181066288524214332) (lf 84628054252196339615170568)) (node (lf 33539064487979) (lf 1116978477548339228) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450695256) (lf 666609717040283660) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3211529) (lf 6789203536828359393292) (lf 3211529) (lf 3211529))) (node (node (lf 121508719730837) (lf 1008923977362178134) (lf 121508719730837) (lf 121508719730837)) (node (lf 98530627489893313900199942) (lf 981886979388424238) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196226605860028488) (lf 990883183862710310) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3506491) (lf 6936777493816350752788) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548883) (lf 3244363) (lf 8117414150532183326740) (lf 548883)) (node (lf 1564833) (lf 83565970915344) (lf 1564833) (lf 1564833)) (node (lf 57730333745223) (lf 1008923970718318638) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943787) (lf 105015306551346) (lf 16040943787) (lf 16040943787))) (node (node (lf 110511187370117) (lf 3359103) (lf 990882084149723172) (lf 110511187370117)) (node (lf 1044936279761125512) (lf 1135017065582231568) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 6241853523) (lf 1008906378532094006) (lf 6241853523) (lf 6241853523)) (node (lf 16577781975) (lf 1044950569250971730) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946329107) (lf 900827138327379996) (lf 8560181060790966075442) (lf 1946329107)) (node (lf 33538661720085) (lf 83570400428056) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191345281055680184474) (lf 9150593976835685220424) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007727) (lf 8707709954294892953608) (lf 1007727) (lf 1007727))) (node (node (lf 3959644179) (lf 1008906383028650038) (lf 990902974870536260) (lf 3959644179)) (node (lf 35738222026805) (lf 1116978477548437532) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876131) (lf 1062954524816015372) (lf 1876131) (lf 1876131)) (node (lf 3473693) (lf 8117414146134136815628) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1089541) (lf 3408215) (lf 945837291514511380) (lf 1089541)) (node (lf 4362346513) (lf 85766202163216) (lf 4362346513) (lf 4362346513)) (node (lf 129207314800843) (lf 981884780365135924) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 1044940129259290680) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624369291) (lf 13086654480) (lf 846767993974652966) (lf 13624369291)) (node (lf 12684976269) (lf 7379400274593406222360) (lf 12684976269) (lf 12684976269)) (node (lf 65426781003847) (lf 963872580610555962) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775456441) (lf 6936606350433440595976) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1677910023) (lf 102265520603182) (lf 101160975892536) (lf 1677910023)) (node (lf 101717107957911) (lf 981868289167409176) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389402717) (lf 1117012562409291866) (lf 8389402717) (lf 8389402717)) (node (lf 2105473) (lf 1062924286098604040) (lf 2105473) (lf 2105473))) (node (node (lf 33537051025429) (lf 113262784528448) (lf 1044943972181147718) (lf 33537051025429)) (node (lf 139100906021021) (lf 963856089681149980) (lf 139100906021021) (lf 139100906021021)) (node (lf 6778560549) (lf 81370236518420) (lf 6778560549) (lf 6778560549)) (node (lf 3227943) (lf 8117477196528920117260) (lf 3227943) (lf 3227943)))) (node (node (node (lf 738671712145571973) (lf 3539297) (lf 6789203550022498926628) (lf 738671712145571973)) (node (lf 1351717) (lf 136347495284752) (lf 1351717) (lf 1351717)) (node (lf 7315628045) (lf 117653516058676) (lf 7315628045) (lf 7315628045)) (node (lf 8255332403) (lf 111057050353732) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301739535) (lf 702645109250031640) (lf 8707854085975643488294) (lf 5301739535)) (node (lf 11142328850567594852366) (lf 1008889885857529880) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53332287348809) (lf 981894675969933376) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846315707) (lf 8707529810309797806088) (lf 16846315707) (lf 16846315707))) (node (node (lf 1253401) (lf 136352529055790) (lf 1062950674377670712) (lf 1253401)) (node (lf 35737953542169) (lf 85769423536156) (lf 35737953542169) (lf 35737953542169)) (node (lf 1135030266232520860) (lf 891817738707189768) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3187075) (lf 738667309266403340) (lf 3187075) (lf 3187075))) (node (node (lf 103914386186389) (lf 1008916280780783688) (lf 8707908158857985982556) (lf 103914386186389)) (node (lf 565315) (lf 7516618798) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 105014367027236) (lf 16040911015) (lf 16040911015)) (node (lf 3227955) (lf 7748371182666264117268) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13355901063) (lf 3506545) (lf 8707709969688055742500) (lf 13355901063)) (node (lf 1035927981061849222) (lf 102258876825616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1687752) (lf 981902372551442484) (lf 1687752) (lf 1687752)) (node (lf 16644980964) (lf 1044943978019749958) (lf 16644980964) (lf 16644980964))) (node (node (lf 3422740499) (lf 981891931351760920) (lf 8560118010396182773810) (lf 3422740499)) (node (lf 133602945163411) (lf 819738699360550936) (lf 133602945163411) (lf 133602945163411)) (node (lf 103972048137830297584074776) (lf 1135030259721961536) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16980599005) (lf 6936804508817045258248) (lf 16980599005) (lf 16980599005))) (node (node (lf 101715094462613) (lf 123158389325876) (lf 8707773033276978577468) (lf 101715094462613)) (node (lf 32439015923739) (lf 7896026204447548293148) (lf 32439015923739) (lf 32439015923739)) (node (lf 12987084341976450662432) (lf 860285394758287372) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3375377) (lf 8117369110137863028748) (lf 3375377) (lf 3375377))) (node (node (lf 8117414157133615939732) (lf 1117010368419266646) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 118211393167559) (lf 1135009369000722478) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835899593) (lf 93464864260138) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277117) (lf 7748434233061047418900) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 909808493555908628) (lf 1204357)) (node (lf 1826971) (lf 83567178874896) (lf 1826971) (lf 1826971)) (node (lf 48933166948361) (lf 119854284357678) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444023324234301610) (lf 1062954527366152242) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1138699) (lf 3473791) (lf 8707908128071660404772) (lf 1138699)) (node (lf 10994736874783047434250) (lf 1135020364117164048) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6241804309) (lf 7896107283534492270646) (lf 6241804309) (lf 6241804309)) (node (lf 2039929) (lf 127556167467096) (lf 2039929) (lf 2039929))) (node (node (lf 3557007381) (lf 1008895937198424092) (lf 8707854092572713254962) (lf 3557007381)) (node (lf 11363464594523139899412) (lf 7896107267041817853976) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1810525) (lf 9298276015816687157320) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 74772696825864) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537361555) (lf 102265520652346) (lf 990907372917112900) (lf 10537361555)) (node (lf 68723570860085) (lf 8043681221830785957916) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892515) (lf 860280997248581652) (lf 1892515) (lf 1892515)) (node (lf 3440927) (lf 909804095509397516) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630585349) (lf 3293529) (lf 990873288056700948) (lf 4630585349)) (node (lf 15100813469) (lf 1008892084880637968) (lf 15100813469) (lf 15100813469)) (node (lf 1053955576127045770) (lf 1135007169977434164) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 131407344877774) (lf 103360468910140) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 15944059559947) (lf 13086752784) (lf 8707709970787567370278) (lf 15944059559947)) (node (lf 1351821) (lf 8264843990133075312664) (lf 1351821) (lf 1351821)) (node (lf 135804116164807) (lf 1116994970222854202) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956185273) (lf 8117197971152999383048) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5838659603) (lf 13086752814) (lf 891813887195267128) (lf 5838659603)) (node (lf 7010591510958326464662) (lf 9298167903037351002136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 105015709261880) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067521) (lf 6124985642184786214924) (lf 8658067521) (lf 8658067521))) (node (node (lf 33537319477269) (lf 119859854393408) (lf 990902974870650954) (lf 33537319477269)) (node (lf 532543) (lf 9298140883638609985564) (lf 532543) (lf 532543)) (node (lf 1941733) (lf 1062954525352886292) (lf 1941733) (lf 1941733)) (node (lf 3195179) (lf 8707809035685718540300) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 801730899531415588) (lf 2617319431)) (node (lf 10773348927598900822020) (lf 4295393296) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12322920488879339913230) (lf 136347495432244) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1990867) (lf 12818513988) (lf 1990867) (lf 1990867))) (node (node (lf 113259295359110) (lf 89620398637080) (lf 7453313361573549899818) (lf 113259295359110)) (node (lf 32439284441139) (lf 819738698689445912) (lf 32439284441139) (lf 32439284441139)) (node (lf 48934106505241) (lf 1135017065582231616) (lf 48934106505241) (lf 48934106505241)) (node (lf 9298289549712696230074) (lf 7453223270889304653832) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31337759285257) (lf 102259078152244) (lf 891816085010546748) (lf 31337759285257)) (node (lf 11511308765289750364184) (lf 837755296490618908) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 778331) (lf 945830694914506760) (lf 778331) (lf 778331)) (node (lf 3285391) (lf 8707601870102859120652) (lf 3285391) (lf 3285391))) (node (node (lf 121508719730843) (lf 1135017065582231619) (lf 121508719730843) (lf 121508719730843)) (node (lf 1630403) (lf 963870381587218478) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 1062939679261450276) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506485) (lf 8707601874500905631764) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13745036271623) (lf 3424633) (lf 90165859614756) (lf 13745036271623)) (node (lf 1368201) (lf 113254932676624) (lf 1368201) (lf 1368201)) (node (lf 1728595) (lf 1008926169741606964) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 111057050468426) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 107212585173016) (lf 7748479285549995622450) (lf 10134659219)) (node (lf 1089971177395601554) (lf 819738702581776408) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 104576584825608357357961290) (lf 8043708267617806041160) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249050813) (lf 7748461248061741924360) (lf 17249050813) (lf 17249050813))) (node (node (lf 101715094446217) (lf 136347495333923) (lf 1044938474623008828) (lf 101715094446217)) (node (lf 94905178124558541550600218) (lf 7600896313666168111132) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843877) (lf 76972189843468) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 828739301813977100) (lf 3490065) (lf 3490065))) (node (node (lf 270363) (lf 1117012567442522202) (lf 270363) (lf 270363)) (node (lf 118210990497927) (lf 119852807749678) (lf 118210990497927) (lf 118210990497927)) (node (lf 1117020816129425608) (lf 93464864423978) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3440961) (lf 6936804515414115024916) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 8117396136133673811988) (lf 155653)) (node (lf 188431) (lf 1117015865977405536) (lf 188431) (lf 188431)) (node (lf 8486430125394151096454) (lf 963880277192015918) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8255266859) (lf 97861098790962) (lf 8255266859) (lf 8255266859))) (node (node (lf 9740205138888510980100) (lf 3219847) (lf 8560181053094384680996) (lf 9740205138888510980100)) (node (lf 1351817) (lf 136347495432208) (lf 1351817) (lf 1351817)) (node (lf 120410953375891) (lf 1135030259721961524) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 1062960575552520266) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 89620667072540) (lf 909824986230325298) (lf 14161207443)) (node (lf 31339638579221) (lf 9150422813661565763608) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003542139091) (lf 9150548940839411433544) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104127525053) (lf 846751501300236296) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 828746454143238280) (lf 138549404860468) (lf 909835981346619460) (lf 828746454143238280)) (node (lf 138001260109979) (lf 9297996768450533867548) (lf 138001260109979) (lf 138001260109979)) (node (lf 942187) (lf 945860934504169484) (lf 942187) (lf 942187)) (node (lf 3408153) (lf 8117396131735627300876) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335431) (lf 3539279) (lf 1062930883168206868) (lf 1335431)) (node (lf 2214830105) (lf 1008889885857349648) (lf 2214830105) (lf 2214830105)) (node (lf 13490512009) (lf 136347495825454) (lf 13490512009) (lf 13490512009)) (node (lf 7584194661) (lf 891817741928415288) (lf 7584194661) (lf 7584194661))) (node (node (lf 9597722763) (lf 89620398407696) (lf 801731997700866086) (lf 9597722763)) (node (lf 1053944578863022218) (lf 1117015860944044048) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241689621) (lf 963870383332311094) (lf 6241689621) (lf 6241689621)) (node (lf 13872528070710259417144) (lf 1044956066809110620) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 702645114753925252) (lf 1116999920441557020) (lf 7748479288848530505784) (lf 702645114753925252)) (node (lf 65424767508519) (lf 9298059816646293913624) (lf 65424767508519) (lf 65424767508519)) (node (lf 761947) (lf 8265123247394833252438) (lf 761947) (lf 761947)) (node (lf 2056439) (lf 8560181037701221892104) (lf 2056439) (lf 2056439))) (node (node (lf 14698111123) (lf 102265521045562) (lf 129749620555844) (lf 14698111123)) (node (lf 68723570810909) (lf 7896134290838605381660) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990819) (lf 105013293121556) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 1062926485121695756) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 8707908119275567382548) (lf 4630683653)) (node (lf 319523) (lf 102258474074128) (lf 319523) (lf 319523)) (node (lf 5033730061) (lf 981886979388424244) (lf 5033730061) (lf 5033730061)) (node (lf 1657386792662171752) (lf 990896933999181884) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10537246859) (lf 123156241842192) (lf 990883183661187110) (lf 10537246859)) (node (lf 12684927117) (lf 819738698689396760) (lf 12684927117) (lf 12684927117)) (node (lf 1108007568553951382) (lf 9298059835337991585850) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255332411) (lf 6936642379230459625480) (lf 8255332411) (lf 8255332411))) (node (node (lf 14429659287) (lf 119857706909742) (lf 8117477220718175928376) (lf 14429659287)) (node (lf 1515577) (lf 819740897712652316) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 666607518017028104) (lf 139103322218715) (lf 139103322218715)) (node (lf 8657969217) (lf 7748299120674179547148) (lf 8657969217) (lf 8657969217))) (node (node (lf 85835946946058649289785356) (lf 136350381572160) (lf 8707908148962381332554) (lf 85835946946058649289785356)) (node (lf 1564855) (lf 100059182432302) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 860290893927120932) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 8707854071681992327180) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9597689991) (lf 3342697) (lf 828752497295687716) (lf 9597689991)) (node (lf 30239724199943) (lf 123151745187856) (lf 30239724199943) (lf 30239724199943)) (node (lf 13893165199) (lf 109958679560244) (lf 13893165199) (lf 13893165199)) (node (lf 16846315699) (lf 127550328922180) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224996691971784716) (lf 89620398735384) (lf 93464394498090) (lf 1224996691971784716)) (node (lf 63225878437907) (lf 963853888912785432) (lf 63225878437907) (lf 63225878437907)) (node (lf 8120901705) (lf 1008923970718318656) (lf 8120901705) (lf 8120901705)) (node (lf 14020102025499227553884) (lf 765686708007419912) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 84626873552489231146975240) (lf 109962102112308) (lf 1044938474622844988) (lf 84626873552489231146975240)) (node (lf 16711622809) (lf 981870486713958428) (lf 16711622809) (lf 16711622809)) (node (lf 1827031) (lf 1062954524547579912) (lf 1827031) (lf 1827031)) (node (lf 3482023) (lf 7305658327697637818380) (lf 3482023) (lf 3482023))) (node (node (lf 121508719763613) (lf 1135020366734786638) (lf 121508719763613) (lf 121508719763613)) (node (lf 47834058006599) (lf 102258876825646) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282160193960349040712) (lf 945860936248999974) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3277113) (lf 747678907909849108) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 155655) (lf 3342663) (lf 7453331363877431509012) (lf 155655)) (node (lf 1319067) (lf 136352529055856) (lf 1319067) (lf 1319067)) (node (lf 48933166964805) (lf 1135017065582231598) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726091) (lf 891817741525762098) (lf 15906726091) (lf 15906726091))) (node (node (lf 110511187370119) (lf 3441021) (lf 8707773020082839044132) (lf 110511187370119)) (node (lf 1515657) (lf 981894675969933328) (lf 1515657) (lf 1515657)) (node (lf 981902380672499858) (lf 837769590544482358) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130743) (lf 990907379560972370) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 89620667170844) (lf 1044932977064706098) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 963853888912883736) (lf 33538930286629) (lf 33538930286629)) (node (lf 138003407855819) (lf 9150566955237920948296) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056879) (lf 846751502642413576) (lf 1056879) (lf 1056879))) (node (node (lf 1946378259) (lf 100066497396790) (lf 1062958370958917700) (lf 1946378259)) (node (lf 9224227824150619963546) (lf 981870486714056732) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925349) (lf 990896930777956364) (lf 1925349) (lf 1925349)) (node (lf 3244315) (lf 7453331359479384997900) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335443) (lf 3391829) (lf 8117477200926966628372) (lf 1335443)) (node (lf 2214797329) (lf 85764994203664) (lf 2214797329) (lf 2214797329)) (node (lf 6107553867) (lf 100059853537332) (lf 6107553867) (lf 6107553867)) (node (lf 138554371817700) (lf 101161445818424) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11476787339) (lf 13086605328) (lf 828753595465138214) (lf 11476787339)) (node (lf 1941675) (lf 6715317487938654404632) (lf 1941675) (lf 1941675)) (node (lf 1531274456746983444) (lf 9298276005921082507318) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 13872528070709319761976) (lf 6051162634893771505672) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 85772108734596) (lf 4496719918) (lf 891813885987291192) (lf 85772108734596)) (node (lf 65424633258007) (lf 9150548914451132366872) (lf 65424633258007) (lf 65424633258007)) (node (lf 6241869853) (lf 1117010363386036310) (lf 6241869853) (lf 6241869853)) (node (lf 2023615) (lf 945830694444744712) (lf 2023615) (lf 2023615))) (node (node (lf 8043618171440365453450) (lf 109955995164736) (lf 909835982286176326) (lf 8043618171440365453450)) (node (lf 11658900736126696718364) (lf 9298086840443081441308) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7047258149) (lf 909808494965243924) (lf 7047258149) (lf 7047258149)) (node (lf 3326245) (lf 8707754992490189996044) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000375941) (lf 3473761) (lf 8707610890496253411364) (lf 10000375941)) (node (lf 1368227) (lf 119852807602192) (lf 1368227) (lf 1368227)) (node (lf 7315628101) (lf 1135009369000722484) (lf 7315628101) (lf 7315628101)) (node (lf 1990771) (lf 108864469516356) (lf 1990771) (lf 1990771))) (node (node (lf 1140973579) (lf 136352529055760) (lf 891803991590617126) (lf 1140973579)) (node (lf 61026049810471) (lf 927825091356901400) (lf 61026049810471) (lf 61026049810471)) (node (lf 5973401673) (lf 9298167921729048674362) (lf 5973401673) (lf 5973401673)) (node (lf 16980599003) (lf 7748299118475156291592) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642887) (lf 123158389325870) (lf 8707809059874974351416) (lf 14429642887)) (node (lf 35737953558553) (lf 927827290380156956) (lf 35737953558553) (lf 35737953558553)) (node (lf 138553499295962) (lf 860290892048072712) (lf 138553499295962) (lf 138553499295962)) (node (lf 17249018081) (lf 8707529812508821061644) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663780156267462668) (lf 963880284506996808) (lf 1044956066809086040) (lf 85837127663780156267462668)) (node (lf 96718788228421268288241696) (lf 113254932578350) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577798375) (lf 891817740586237988) (lf 16577798375) (lf 16577798375)) (node (lf 3522863) (lf 6936714443421567451156) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11208351879) (lf 3441009) (lf 846766894463025188) (lf 11208351879)) (node (lf 10847144912192639614982) (lf 100059853537296) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15101190345) (lf 1008919572671742004) (lf 15101190345) (lf 15101190345)) (node (lf 138555110080740) (lf 108864469663814) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 1543675923) (lf 927848735823216664) (lf 7305739413381651562546) (lf 1543675923)) (node (lf 92487031319405306755432466) (lf 1116976278525083672) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53332287234073) (lf 1117012562409111616) (lf 53332287234073) (lf 53332287234073)) (node (lf 14020088513050138345532) (lf 801715506368626696) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 84628054252200188107210760) (lf 123151745187875) (lf 909830484728037436) (lf 84628054252200188107210760)) (node (lf 67624059232307) (lf 1134992876326256668) (lf 67624059232307) (lf 67624059232307)) (node (lf 12986944728738600517664) (lf 860277698176778252) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260681) (lf 6936777489418304241676) (lf 3260681) (lf 3260681))) (node (node (lf 121508719730829) (lf 117658683834454) (lf 121508719730829) (lf 121508719730829)) (node (lf 98531217785703672605851654) (lf 1008908577555300398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915977) (lf 1062940778773078054) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522875) (lf 801722102096216084) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260747) (lf 8560136008302017871892) (lf 77978150488493595035746308)) (node (lf 1269911) (lf 83566373568528) (lf 1269911) (lf 1269911)) (node (lf 48933166964745) (lf 117655261069358) (lf 48933166964745) (lf 48933166964745)) (node (lf 16846250187) (lf 97862910935090) (lf 16846250187) (lf 16846250187))) (node (node (lf 13490004101) (lf 3383707) (lf 1044925280483475492) (lf 13490004101)) (node (lf 1400875) (lf 963883575726948368) (lf 1400875) (lf 1400875)) (node (lf 5973368901) (lf 100063074844726) (lf 5973368901) (lf 5973368901)) (node (lf 16577781943) (lf 1062964968028889170) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004497941) (lf 927831143905607708) (lf 8707755013380910923826) (lf 29139004497941)) (node (lf 11363464596172608782372) (lf 1116976278525181976) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 9224371956933029675162) (lf 9298167929425630068808) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007711) (lf 891787497708224520) (lf 1007711) (lf 1007711))) (node (node (lf 6107127827) (lf 100066497790006) (lf 1044946171204288580) (lf 6107127827)) (node (lf 35738222026781) (lf 1134992876326354972) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925351) (lf 1062926485121916940) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 8560136003903971360780) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3424599) (lf 8117513229723985657876) (lf 872488965)) (node (lf 6509830161) (lf 900805692213133328) (lf 6509830161) (lf 6509830161)) (node (lf 129206509461643) (lf 1008906378532012084) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449731119) (lf 1062954527768805432) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624500363) (lf 100066497314832) (lf 7305757421183091310630) (lf 13624500363)) (node (lf 15906349227) (lf 7600761203478323494936) (lf 15906349227) (lf 15906349227)) (node (lf 103366625961301253300994070) (lf 981886979388473402) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17249018089) (lf 630578719186059272) (lf 17249018089) (lf 17249018089))) (node (node (lf 3691192343) (lf 4295344163) (lf 990893079265837112) (lf 3691192343)) (node (lf 135802102669491) (lf 9150566928849641881624) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510321693) (lf 1117015860944175200) (lf 6510321693) (lf 6510321693)) (node (lf 8658067577) (lf 8707854069482969071624) (lf 8658067577) (lf 8658067577))) (node (node (lf 33537051025421) (lf 117658683621440) (lf 1062958370959065158) (lf 33537051025421)) (node (lf 16980091037) (lf 9150548916650155622428) (lf 16980091037) (lf 16980091037)) (node (lf 15906709733) (lf 990873288258060308) (lf 15906709733) (lf 15906709733)) (node (lf 3309863) (lf 8560199054298754662412) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3162467) (lf 6936777502612443775012) (lf 1105927)) (node (lf 1315079680977813508) (lf 138546786975760) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1495254456089477132) (lf 119852807749684) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 7718199347) (lf 115461539381316) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301985295) (lf 878287699444989976) (lf 6936777505910978658346) (lf 5301985295)) (node (lf 11142328850567594819598) (lf 83570400280600) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 66526963769431) (lf 1008916274136809536) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846250203) (lf 6789140484234552836104) (lf 16846250203) (lf 16846250203))) (node (node (lf 13745439023113) (lf 100066497314868) (lf 8560280143281303289912) (lf 13745439023113)) (node (lf 66524816023605) (lf 1116978477548290076) (lf 66524816023605) (lf 66524816023605)) (node (lf 138553297944732) (lf 909832137216704520) (lf 138553297944732) (lf 138553297944732)) (node (lf 3195139) (lf 7453223273088327909388) (lf 3195139) (lf 3195139))) (node (node (lf 121506572230805) (lf 109964249923656) (lf 121506572230805) (lf 121506572230805)) (node (lf 581699) (lf 136347495333934) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 990896932388569124) (lf 16577781959) (lf 16577781959)) (node (lf 3277107) (lf 738671708655091732) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13356032135) (lf 3539313) (lf 891802890871013412) (lf 13356032135)) (node (lf 1368229) (lf 1008908577555300368) (lf 1368229) (lf 1368229)) (node (lf 1835214) (lf 1008923970718318644) (lf 1835214) (lf 1835214)) (node (lf 16913416420) (lf 1062958376529264710) (lf 16913416420) (lf 16913416420))) (node (node (lf 3422773267) (lf 1008895936929988632) (lf 8707691962986127622194) (lf 3422773267)) (node (lf 133603213598867) (lf 7379517368183718068248) (lf 133603213598867) (lf 133603213598867)) (node (lf 1794139) (lf 136347495825472) (lf 1794139) (lf 1794139)) (node (lf 16980598973) (lf 828737102790721544) (lf 16980598973) (lf 16980598973))) (node (node (lf 101715094462601) (lf 10939662388) (lf 945859281747066940) (lf 101715094462601)) (node (lf 67623924949035) (lf 9297978754052024352796) (lf 67623924949035) (lf 67623924949035)) (node (lf 17248821469) (lf 860288693293219852) (lf 17248821469) (lf 17248821469)) (node (lf 3408145) (lf 8560090967907697573900) (lf 3408145) (lf 3408145))) (node (node (lf 8117414157133615939724) (lf 1135024766928781398) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127007486189767) (lf 109955995140142) (lf 127007486189767) (lf 127007486189767)) (node (lf 16712016101) (lf 891817740988891178) (lf 16712016101) (lf 16712016101)) (node (lf 3350935) (lf 801722103438393364) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 945837291111743508) (lf 1335429)) (node (lf 1237135) (lf 900803493189845008) (lf 1237135) (lf 1237135)) (node (lf 57729259970569) (lf 1135026961187029038) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 860290895269298232) (lf 1941613) (lf 1941613))) (node (node (lf 2885787659) (lf 3506559) (lf 6936741474914936373286) (lf 2885787659)) (node (lf 10994736881380117200906) (lf 981902372551442448) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5570600981) (lf 8265042165009354391606) (lf 5570600981) (lf 5570600981)) (node (lf 66528440295513) (lf 127550328922200) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 83417800140907063963435012) (lf 1008913529384468508) (lf 8707908135768241799218) (lf 83417800140907063963435012)) (node (lf 11363464596172608667668) (lf 8043681219631762702360) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 6510321755) (lf 8043744299713359953998) (lf 6510321755) (lf 6510321755)) (node (lf 2105595) (lf 990866690986770440) (lf 2105595) (lf 2105595))) (node (node (lf 10537361547) (lf 107214866481210) (lf 1044950569250865220) (lf 10537361547)) (node (lf 68723570860061) (lf 8265042150715703230492) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990891) (lf 860285395295158292) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 945832893065232396) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 1044916484390453268) (lf 1409392645)) (node (lf 15100813465) (lf 85769423388688) (lf 15100813465) (lf 15100813465)) (node (lf 1053962173196812426) (lf 102258876825652) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129856946281) (lf 891817742196850748) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1140957195) (lf 109964249595920) (lf 891803990382641190) (lf 1140957195)) (node (lf 1941669) (lf 702645112269930520) (lf 1941669) (lf 1941669)) (node (lf 118211661586583) (lf 1135009369000771642) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315186360) (lf 8559919828922833928200) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5838921751) (lf 109962102112302) (lf 8117459206319666413624) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 1116976278525575192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1024093) (lf 12818571332) (lf 1024093) (lf 1024093)) (node (lf 8658034801) (lf 6789068428839538032652) (lf 8658034801) (lf 8658034801))) (node (node (lf 33537050976269) (lf 123156241842240) (lf 1044946171204403274) (lf 33537050976269)) (node (lf 516155) (lf 1008892085954936860) (lf 516155) (lf 516155)) (node (lf 1876133) (lf 1062930883168428052) (lf 1876133) (lf 1876133)) (node (lf 3244331) (lf 990868890010189836) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 8560090981101837107236) (lf 4764803079)) (node (lf 10773348927598900822020) (lf 109955995041808) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893198023) (lf 138546787123252) (lf 13893198023) (lf 13893198023)) (node (lf 1990835) (lf 6376063044) (lf 1990835) (lf 1990835))) (node (node (lf 9346855575561) (lf 83567380430872) (lf 8117396148228301717546) (lf 9346855575561)) (node (lf 30240126951443) (lf 837753097467363352) (lf 30240126951443) (lf 30240126951443)) (node (lf 66526426882073) (lf 963883575726948416) (lf 66526426882073) (lf 66526426882073)) (node (lf 2072701) (lf 738665111585325064) (lf 2072701) (lf 2072701))) (node (node (lf 48929945329673) (lf 4295393315) (lf 909830483788464188) (lf 48929945329673)) (node (lf 11511308769138242404376) (lf 85766202359836) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 778327) (lf 74773166751752) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 6567788564747913576460) (lf 3293443) (lf 3293443))) (node (node (lf 88521223348365) (lf 963883583041880142) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663171) (lf 1008906378532012078) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 105014501081126) (lf 1908841) (lf 1908841)) (node (lf 3359031) (lf 6567788569145960087572) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13745036271621) (lf 3449251) (lf 990882084149559332) (lf 13745036271621)) (node (lf 1908903) (lf 117653516058640) (lf 1908903) (lf 1908903)) (node (lf 6107619411) (lf 119854284357684) (lf 6107619411) (lf 6107619411)) (node (lf 8121147447) (lf 990902981514461258) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 1116982327987077144) (lf 846774592386596914) (lf 10403094675)) (node (lf 1089973376418857106) (lf 9150404799263056248856) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 104575551798932480008470554) (lf 8265069196502723313736) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141304224653533) (lf 828737104132898824) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 101715631349897) (lf 136350381572148) (lf 1062952873400926268) (lf 101715631349897)) (node (lf 103916399648939) (lf 7896044218846057807900) (lf 103916399648939) (lf 103916399648939)) (node (lf 876645) (lf 891817738975625228) (lf 876645) (lf 876645)) (node (lf 3522833) (lf 7305739392490930634764) (lf 3522833) (lf 3522833))) (node (node (lf 270359) (lf 1135026965952036954) (lf 270359) (lf 270359)) (node (lf 127008023109831) (lf 123151745286190) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 1044940128319766570) (lf 1925227) (lf 1925227)) (node (lf 3473729) (lf 828743699860488212) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 8560117993903508357140) (lf 286725)) (node (lf 516111) (lf 1135030262339436640) (lf 516111) (lf 516111)) (node (lf 8486466154191170060422) (lf 981894675969933358) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7181262891) (lf 105015306387506) (lf 7181262891) (lf 7181262891))) (node (node (lf 9740205143286557491204) (lf 3375485) (lf 8707755005684329529380) (lf 9740205143286557491204)) (node (lf 1908901) (lf 138546787123216) (lf 1908901) (lf 1908901)) (node (lf 133605092909203) (lf 136347495825460) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130803) (lf 1062960569982378058) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013756563) (lf 85766403686428) (lf 945853783786160178) (lf 12013756563)) (node (lf 33538661834789) (lf 9297996766251510611992) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510733439131) (lf 9298122893429356281928) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513899808129212) (lf 7305757404690416893960) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 828750302635278472) (lf 138546787147828) (lf 108857557303364) (lf 828750302635278472)) (node (lf 7010609527555859234970) (lf 900805692213428252) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876611) (lf 945832893937762316) (lf 876611) (lf 876611)) (node (lf 3424537) (lf 8560117989505461846028) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1204363) (lf 3162451) (lf 891794095985967124) (lf 1204363)) (node (lf 2214830097) (lf 83570400100368) (lf 2214830097) (lf 2214830097)) (node (lf 15638012041) (lf 138546787516462) (lf 15638012041) (lf 15638012041)) (node (lf 8389533805) (lf 909832140437930040) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403029131) (lf 107212584452112) (lf 7453286337776762372134) (lf 10403029131)) (node (lf 1400997) (lf 1135030259721961488) (lf 1400997) (lf 1400997)) (node (lf 12544200349672228290580) (lf 9150548930943806783542) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 13872528070710259286072) (lf 1062970465587028060) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 85772108734610) (lf 1134996726765027356) (lf 846777890921480248) (lf 85772108734610)) (node (lf 65424767508503) (lf 9150512885654113337368) (lf 65424767508503) (lf 65424767508503)) (node (lf 8389369947) (lf 1008923971792142422) (lf 8389369947) (lf 8389369947)) (node (lf 2056431) (lf 8707754990291166740488) (lf 2056431) (lf 2056431))) (node (node (lf 12550627467) (lf 1116994973108994106) (lf 1044956066809086020) (lf 12550627467)) (node (lf 11658900736126696767540) (lf 8043708243428550230044) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 8929278100447367282850) (lf 81370236354580) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 7453376395475658784780) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 6936723459416915230756) (lf 4630814725)) (node (lf 352291) (lf 4295344144) (lf 352291) (lf 352291)) (node (lf 7315628107) (lf 1008908577555300404) (lf 7315628107) (lf 7315628107)) (node (lf 1657395039200723052) (lf 1044940129527726140) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10537246853) (lf 123158389325840) (lf 1044926379994939430) (lf 10537246853)) (node (lf 15906349197) (lf 837753097467314200) (lf 15906349197) (lf 15906349197)) (node (lf 1108007568553853078) (lf 8265105217603160948794) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255135803) (lf 666607516205088776) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159251) (lf 123151745138723) (lf 8707773031077955321912) (lf 12282159251)) (node (lf 35737953558581) (lf 837755296490569756) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709890977949) (lf 860277697908342792) (lf 123709890977949) (lf 123709890977949)) (node (lf 8657838145) (lf 666609716570521612) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127537679366701088780) (lf 136352529055808) (lf 990907372917162066) (lf 85837127537679366701088780)) (node (lf 70922862567481) (lf 102258474123310) (lf 70922862567481) (lf 70922862567481)) (node (lf 7986798631) (lf 105014366863396) (lf 7986798631) (lf 7986798631)) (node (lf 3440943) (lf 8707908114877520871436) (lf 3440943) (lf 3440943)))) (node (node (node (lf 10134560903) (lf 3285391) (lf 8117396144929766834212) (lf 10134560903)) (node (lf 56628540203047) (lf 7516618768) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714383) (lf 1135017065582231604) (lf 16040714383) (lf 16040714383)) (node (lf 16309182643) (lf 129755190755396) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224996691971784712) (lf 83567380529176) (lf 1044928579018194986) (lf 1224996691971784712)) (node (lf 92484965266054652776169490) (lf 981868287690702872) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 5973286937) (lf 1117010363385823296) (lf 5973286937) (lf 5973286937)) (node (lf 14020102025499227553852) (lf 6936777487219280986120) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 84628054144109948558278664) (lf 109964249595956) (lf 1062952873400762428) (lf 84628054144109948558278664)) (node (lf 136351858475160) (lf 1008892084880834588) (lf 136351858475160) (lf 136351858475160)) (node (lf 1827023) (lf 1062924286098661384) (lf 1827023) (lf 1827023)) (node (lf 3383707) (lf 8117315066942334484492) (lf 3383707) (lf 3383707))) (node (node (lf 103914386137229) (lf 981902379597906006) (lf 103914386137229) (lf 103914386137229)) (node (lf 56630687948871) (lf 900822184887795758) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196222757368004680) (lf 105014501244966) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359035) (lf 8707610881700160389140) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548871) (lf 3408201) (lf 7748479269057321205780) (lf 548871)) (node (lf 1319063) (lf 138549404860528) (lf 1319063) (lf 1319063)) (node (lf 57729259987013) (lf 1008919572671741998) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 909824987639660594) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490004103) (lf 3506557) (lf 945846087607533604) (lf 13490004103)) (node (lf 1908921) (lf 109958679560208) (lf 1908921) (lf 1908921)) (node (lf 1089988771729391762) (lf 900819985864589366) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880279) (lf 990907373118521426) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220629) (lf 107212853215260) (lf 1062947375842623538) (lf 1220629)) (node (lf 33538930286613) (lf 981868287690801176) (lf 33538930286613) (lf 33538930286613)) (node (lf 120410684874907) (lf 9298140907827865796680) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056863) (lf 8117414143935113560072) (lf 1056863) (lf 1056863))) (node (node (lf 3959660571) (lf 107214598045750) (lf 945866977925742660) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 1008892084880932892) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990885) (lf 990868890211549196) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 7748479264659274694668) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597587) (lf 3424597) (lf 8560199058696801173524) (lf 1597587)) (node (lf 4362346521) (lf 85765396856848) (lf 4362346521) (lf 4362346521)) (node (lf 7181295691) (lf 900819985864507444) (lf 7181295691) (lf 7181295691)) (node (lf 1957999) (lf 990896933730746424) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 10939170832) (lf 828753596807315494) (lf 13624270987)) (node (lf 11476967565) (lf 6862891440528599253016) (lf 11476967565) (lf 11476967565)) (node (lf 1761367) (lf 900822184887844922) (lf 1761367) (lf 1761367)) (node (lf 16712130793) (lf 6567671468958578475016) (lf 16712130793) (lf 16712130793))) (node (node (lf 1237015) (lf 13086654510) (lf 909828284765208632) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 9298122867041077215256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 9150593986731289870426) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958079) (lf 990866690986934280) (lf 1958079) (lf 1958079))) (node (node (lf 1286173) (lf 109964249595968) (lf 8707773038774536716358) (lf 1286173)) (node (lf 12685107357) (lf 8043744272225569259548) (lf 12685107357) (lf 12685107357)) (node (lf 7315693637) (lf 945837291984273428) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 7748542315054057996300) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3490145) (lf 6936741473815424745508) (lf 11074117765)) (node (lf 1400995) (lf 123151745138704) (lf 1400995) (lf 1400995)) (node (lf 6241689613) (lf 109955995140148) (lf 6241689613) (lf 6241689613)) (node (lf 7986896947) (lf 108858027065412) (lf 7986896947) (lf 7986896947))) (node (node (lf 1140973575) (lf 138549404860432) (lf 8117459196424061763622) (lf 1140973575)) (node (lf 11142112669538808283150) (lf 963853888912736280) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8120901719) (lf 1116994970223247418) (lf 8120901719) (lf 8120901719)) (node (lf 16980598971) (lf 666607517547266056) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429905047) (lf 10939662382) (lf 990893079266000952) (lf 14429905047)) (node (lf 66524816023607) (lf 981870486713909276) (lf 66524816023607) (lf 66524816023607)) (node (lf 123160135155868) (lf 105012487815176) (lf 123160135155868) (lf 123160135155868)) (node (lf 141304157634784) (lf 6789140486433576091660) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 85837127663781805736230924) (lf 981894683016511560) (lf 1062970465587003480) (lf 85837127663781805736230924)) (node (lf 11806492703664705601568) (lf 119852807651374) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638257863) (lf 909832139095752740) (lf 15638257863) (lf 15638257863)) (node (lf 3162419) (lf 738671707312914452) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355835527) (lf 3457393) (lf 846766895805202468) (lf 13355835527)) (node (lf 12282290311) (lf 900819985864507408) (lf 12282290311) (lf 12282290311)) (node (lf 15034073288) (lf 113257214492724) (lf 15034073288) (lf 15034073288)) (node (lf 138555110080740) (lf 108858027212870) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 3422724115) (lf 963859940656201752) (lf 7748461271151486107698) (lf 3422724115)) (node (lf 102816619585683) (lf 1134990677303001112) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526963769369) (lf 123152819290176) (lf 66526963769369) (lf 66526963769369)) (node (lf 14020102025498287898684) (lf 8560090965708674318344) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 84628054252200188107194376) (lf 123156241842228) (lf 8117477222917199183932) (lf 84628054252200188107194376)) (node (lf 33539064422427) (lf 6863008536317934354460) (lf 33539064422427) (lf 33539064422427)) (node (lf 106390194929471084095537184) (lf 860278797688422412) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3293449) (lf 801717704049704972) (lf 3293449) (lf 3293449))) (node (node (lf 6936696433977169445004) (lf 117660831318102) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98531217821732469624815622) (lf 102262098051118) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712016103) (lf 860288695306485802) (lf 16712016103) (lf 16712016103)) (node (lf 3178813) (lf 7305712375291212873748) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 8707709960891962720276) (lf 1106053)) (node (lf 1269903) (lf 819738698689216528) (lf 1269903) (lf 1269903)) (node (lf 57729259986953) (lf 1135024762163740718) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250155) (lf 990896933328093234) (lf 16846250155) (lf 16846250155))) (node (node (lf 13490135177) (lf 3408255) (lf 1062939679261392932) (lf 13490135177)) (node (lf 58827831894059) (lf 981897974504865808) (lf 58827831894059) (lf 58827831894059)) (node (lf 5973368853) (lf 1116992771199598646) (lf 5973368853) (lf 5973368853)) (node (lf 16577650871) (lf 120959097602136) (lf 16577650871) (lf 16577650871))) (node (node (lf 1946361877) (lf 963877533110681628) (lf 945853784188928050) (lf 1946361877)) (node (lf 11363464596172608782356) (lf 1134990677303099416) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 9224371956933029609626) (lf 1117002666804641864) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974959) (lf 909801896486141960) (lf 974959) (lf 974959))) (node (node (lf 6107389979) (lf 107214598438966) (lf 1062960569982206020) (lf 6107389979)) (node (lf 68723839311931) (lf 7600959364060951412764) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990887) (lf 860277698713649172) (lf 1990887) (lf 1990887)) (node (lf 3522845) (lf 8707709956493916209164) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 8560235087493820203028) (lf 1409359877)) (node (lf 6510092321) (lf 927827290380009488) (lf 6510092321) (lf 6510092321)) (node (lf 1053962173398212802) (lf 100063074762804) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943823) (lf 1062950674377728056) (lf 16040943823) (lf 16040943823))) (node (node (lf 7453250302387237781643) (lf 102265520603152) (lf 7748479278952925855782) (lf 7453250302387237781643)) (node (lf 15906201741) (lf 7895909108658213191704) (lf 15906201741) (lf 15906201741)) (node (lf 103367511432038939215151126) (lf 1008908577555349562) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249018041) (lf 7453115184498247565320) (lf 17249018041) (lf 17249018041))) (node (node (lf 5838675991) (lf 10939269166) (lf 1044936275599589432) (lf 5838675991)) (node (lf 135801968418983) (lf 1008889886931681304) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389402717) (lf 1135043453861691504) (lf 8389402717) (lf 8389402717)) (node (lf 8658067569) (lf 8707908112678497615880) (lf 8658067569) (lf 8658067569))) (node (node (lf 51131384569883) (lf 117660831105088) (lf 945866978328461386) (lf 51131384569883)) (node (lf 138551150198940) (lf 8265123215508996046876) (lf 138551150198940) (lf 138551150198940)) (node (lf 1908965) (lf 1044940126843371540) (lf 1908965) (lf 1908965)) (node (lf 3326247) (lf 8707773006888699510796) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006706695) (lf 3195235) (lf 801730898189238308) (lf 1006706695)) (node (lf 1315106070263537698) (lf 100059182432272) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1695823) (lf 123151745286196) (lf 1695823) (lf 1695823)) (node (lf 2023667) (lf 115455096930372) (lf 2023667) (lf 2023667))) (node (node (lf 13892706443) (lf 89620398587928) (lf 801734196724121642) (lf 13892706443)) (node (lf 91277957943849737030778894) (lf 1116976278525034520) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53332287348761) (lf 109958679560256) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846250171) (lf 738665110243147784) (lf 16846250171) (lf 16846250171))) (node (node (lf 31337759301641) (lf 100060054863924) (lf 8707854095871248138296) (lf 31337759301641)) (node (lf 66524279119897) (lf 1134992876326207516) (lf 66524279119897) (lf 66524279119897)) (node (lf 138553499295900) (lf 909801897895477256) (lf 138553499295900) (lf 138553499295900)) (node (lf 3219847) (lf 738667310608580620) (lf 3219847) (lf 3219847))) (node (node (lf 103914386186381) (lf 1117002671837872200) (lf 103914386186381) (lf 103914386186381)) (node (lf 614467) (lf 138546787024942) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 1044940127917113380) (lf 16577781927) (lf 16577781927)) (node (lf 3375413) (lf 8117306064141126238228) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 909817289648930852) (lf 7305658333200028598407)) (node (lf 12416508069) (lf 1116994970222805008) (lf 12416508069) (lf 12416508069)) (node (lf 15034073288) (lf 117655261069364) (lf 15034073288) (lf 15034073288)) (node (lf 16913465572) (lf 945866978798223434) (lf 16913465572) (lf 16913465572))) (node (node (lf 5570256915) (lf 1008913529116033048) (lf 846774591044419634) (lf 5570256915)) (node (lf 837769598262853778) (lf 7896026202248525037592) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133398278219) (lf 1135043453861691456) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050861) (lf 7305739390291907379208) (lf 17249050861) (lf 17249050861))) (node (node (lf 88520954912905) (lf 7516741684) (lf 8707809062073997606972) (lf 88520954912905)) (node (lf 67623924883483) (lf 837755296893321244) (lf 67623924883483) (lf 67623924883483)) (node (lf 15101304993) (lf 860290892316508172) (lf 15101304993) (lf 15101304993)) (node (lf 3440913) (lf 8707664920497642422284) (lf 3440913) (lf 3440913))) (node (node (lf 8117414155484147122316) (lf 1008926176385433690) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 113812943986823) (lf 113254932676654) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638241481) (lf 909820589593149482) (lf 15638241481) (lf 15638241481)) (node (lf 3375425) (lf 8560090972305744085012) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3408207) (lf 81369766592532) (lf 1597573)) (node (lf 1564823) (lf 927825091356721168) (lf 1564823) (lf 1564823)) (node (lf 57730333745161) (lf 123152819290158) (lf 57730333745161) (lf 57730333745161)) (node (lf 68727060930667) (lf 101159633674296) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5033271307) (lf 3539327) (lf 765703200681836582) (lf 5033271307)) (node (lf 12550758539) (lf 1008923970718318608) (lf 12550758539) (lf 12550758539)) (node (lf 6241853509) (lf 900819988549009462) (lf 6241853509) (lf 6241853509)) (node (lf 66528440295481) (lf 129755190755416) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 86321931657363) (lf 85769423446044) (lf 846777889579302968) (lf 86321931657363)) (node (lf 1499191) (lf 8265042148516679974936) (lf 1499191) (lf 1499191)) (node (lf 6510321755) (lf 981897975981359182) (lf 6510321755) (lf 6510321755)) (node (lf 2105591) (lf 1044909887320522760) (lf 2105591) (lf 2105591))) (node (node (lf 12550643867) (lf 900827140340645946) (lf 1062964968028782660) (lf 12550643867)) (node (lf 35738221977629) (lf 900805694897848348) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925315) (lf 828743701672427540) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 76971720081420) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 1062930883168370708) (lf 2483134469)) (node (lf 123156108116120) (lf 1134992876326060048) (lf 123156108116120) (lf 123156108116120)) (node (lf 8634058124478159274122) (lf 900822184887795764) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926084186217) (lf 909830485197799484) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 15944059559941) (lf 113260637044752) (lf 909818389160558630) (lf 15944059559941)) (node (lf 1548429) (lf 9150287705672744402968) (lf 1548429) (lf 1548429)) (node (lf 135804116066455) (lf 7896107285733515526202) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 8707493781512778776584) (lf 2056315) (lf 2056315))) (node (node (lf 10268893331) (lf 109964249595950) (lf 8560181064089500958776) (lf 10268893331)) (node (lf 9076653869361651925142) (lf 1134990677303492632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761885) (lf 127556167467103) (lf 761885) (lf 761885)) (node (lf 8658034785) (lf 6936642381429482881036) (lf 8658034785) (lf 8658034785))) (node (node (lf 51129237020685) (lf 123158389325888) (lf 1062960569982320714) (lf 51129237020685)) (node (lf 516151) (lf 9150593952646429409308) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 860280998322323492) (lf 1892455) (lf 1892455)) (node (lf 3260715) (lf 1044912086343942156) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2617368583) (lf 3178857) (lf 6936804524210208047140) (lf 2617368583)) (node (lf 1351813) (lf 113254932578320) (lf 1351813) (lf 1351813)) (node (lf 16040714443) (lf 963880277192015924) (lf 16040714443) (lf 16040714443)) (node (lf 16577880275) (lf 120959097602116) (lf 16577880275) (lf 16577880275))) (node (node (lf 18143082815497) (lf 107212584681496) (lf 8707691958588081111082) (lf 18143082815497)) (node (lf 32439150206995) (lf 83567179104280) (lf 32439150206995) (lf 32439150206995)) (node (lf 6510288969) (lf 1008919572671742016) (lf 6510288969) (lf 6510288969)) (node (lf 68727732019293) (lf 8560027915313891016712) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 48932092846101) (lf 10939269172) (lf 945859281344299068) (lf 48932092846101)) (node (lf 12416639129) (lf 900805692213329948) (lf 12416639129) (lf 12416639129)) (node (lf 778319) (lf 990896930509520904) (lf 778319) (lf 778319)) (node (lf 3326211) (lf 6789149493632830849036) (lf 3326211) (lf 3326211))) (node (node (lf 103914654638229) (lf 981897979403911246) (lf 103914654638229) (lf 103914654638229)) (node (lf 1728707) (lf 100063074762798) (lf 1728707) (lf 1728707)) (node (lf 66528037642343) (lf 91265841004582) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424567) (lf 6936723450620822208532) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40133315338245) (lf 3506553) (lf 1044925280483311652) (lf 40133315338245)) (node (lf 12416508041) (lf 119852807749648) (lf 12416508041) (lf 12416508041)) (node (lf 7718264915) (lf 1117012562409111604) (lf 7718264915) (lf 7718264915)) (node (lf 7986896983) (lf 990902975072010314) (lf 7986896983) (lf 7986896983))) (node (node (lf 12013707411) (lf 1116999920173121560) (lf 8560136024794692288562) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 9297978751853001097240) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357961242) (lf 8043744296414825070664) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980484317) (lf 8117396129536604045320) (lf 16980484317) (lf 16980484317))) (node (node (lf 6789122479188201341064) (lf 136347495456820) (lf 8560280145480326545468) (lf 6789122479188201341064)) (node (lf 103916399648923) (lf 8264979100320919928860) (lf 103916399648923) (lf 103916399648923)) (node (lf 942181) (lf 909804095509356556) (lf 942181) (lf 942181)) (node (lf 3227925) (lf 7453313345080875483148) (lf 3227925) (lf 3227925))) (node (node (lf 270351) (lf 123156241973344) (lf 270351) (lf 270351)) (node (lf 118211393151111) (lf 7516717102) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742795) (lf 1062954526829281322) (lf 7315742795) (lf 7315742795)) (node (lf 3506497) (lf 7453313349478921994260) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p36060 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x316a56dcafd15da2b6c1a78adea5131c9438e86bca50f1cdc3745285828a1312941c449088a46a2940c20d042a060293fc3c30cb219741c4527d848e028c14e527b841a08540c34783908a1e0a93cc7030ce149de226844f1d7d49d62ca85970db549ce08d81c88f7b13842b74779846a1d0c2ac8633078203441b48847109a225443887990f8a224c3bc886f24e20b5407280e70c8e192414a85c500b6027401a86010b520a743e087bd108a21dc3ae88590f6600542c4826d02721a04105871b03161afc1c652718c660f0406882d2a4df1cdc36086270a561bac323926d9112222c435526b8e760f32934c5590e8615c23b0c0c50ec201b401852678b621804123809d04ba0a6c3dc87a28d77494c3a487308d671acc35d8730a4cb028c14d47cf91061f3a0c4c5a70cd218b20c2c185041e0622197c3bf065d48fe1dd923e85e700c490282f3067d498e0558438a4c306840ce8438a4bf1fdc92ec8950f89496e2ac8571038e4966424879191161e4292bc145030d4956402881ca4a71b2c36485a6a4a3184431d524f815610ea926c20301c9492e36685490e0d49260c88500a48f18cc3245245815610f2921c559046e48fc2b892418ffe213e428884ea47f08dc1e8523d8d8e065c1bc523b8ac60f0c36c8730a473199c08582fa83f3195c2d386890ce507de0fb820d03f1096e2d6825aa46f172403183eea46b479c919c085110b1e943b5c8850ed548c602480c8a45f01340f3812aa4571114915522d88ae11ca915c2c31f05095e121825684bb090c01f825ca45308e40c151dda45216ec8ee9152a45344cc2dd9153088611448a180ab1f05477689991dd20061134228914f1f06489e0f4920f809a03228eed13323ba110c8a151dda26616442c6843d093a12948a785032291414613a90aea0931a5c0a7833e927b029c49e4dcb8486097212cc041048e16cc12c493d80420064052809910c305dc0b88220900f1a5c0a784c48f6308ac105856f0f32225442347818f52219c3c047af8d5e1ad439847638f12214443f412d8d9a1452093c12d0036049a3abc3dd0c3202d421d42098dae0e2203fc0fd01f60882003c00700fe0aec01d8039241d081e2f392290f5d01fe01d8039006a3d4c01d8035244d001e10380d100fe01f406980cb04120aec003803b007200dc7e78dc71b9600cc3b190510f761d5c3d8880724562184824907507b648843b0c1d103ba031411080fb1279001e01c803b057641fc0038760927b0934064803103a24772003c03b007200dc7e780790066001c83a83db08460a3c49e8b4b1596077406291f9a406061a8eec1dd23b91ede12891f88ec309f482440098ec21eda003c009000e00042e4826b07da48563da880b908a202a104c03b007200d47a980d10411204638d86491126201644a88688ecf220c40847538ea62012104c03b006a082482887bb0eae1ec490a87672457001c00085c504d548a6441885ea44b0b0c84b47b991061ee2907c2c32101081e0d78207241e00ec01c80371f9e00cc910c0c9243f009c095520f807200d4103803b1ea5081e15d8206a0a3001c001860105353da60a2822090c3002400087d58b860fb2103c2070fa920ae3ab88608fab00ec01a876784ea3d8a3adc75b0fa912ae3ab8806840f081c01d80390956487c3b1c2ab20a1180e4098877105512ae15d803b006a08261538f68840f034403f8209040e00ec01b80070006000490785c504d61ebc3d887530eae217c3dd8829053615f42c286010c06181430385e50bce1cf4323886910d61d9c3b1883d112620b438d867b0d3a12aa907c0d100fe483c90f9225007600e400380030002488416190810c020a6c3dd87570f6209ac2e4907508462fd41cf8bcaa44b00ec01c907ea41f0aec0d7920f2449489e15e8fa4a44b0a1c01a803700663dd490e8f4aa4471cdc3245219910a1ec2907c0d1007600e400380030002486413587b10eae1eec14c836b241e488490f520f86d60aec01a920ea43300ec01c8007000600042c0829b0f761d5c3d882690642486483f828f20c1488615f906ca43300d415d9218a41f0a1c15c8f948957483c255521f807600e401a8f52a43b03fc095521b8f6222143dd5219850e0a0c7c3521791061eba3f1c7af11061f8a90ac2871f45484e3e9921190ee1ef2907c2090406002400284830a521402906c0e924172134904c8710ef1481e0a4814d006148160a581470061480e0a0813f0061480636681a10a2947fe06880e6879f0eec1e747658c661d0c2ad80d1046a15c4423884d0ece1d9441e877910de1404072844b0c8d325e05682a48cef03fc17d46718cee163c3384afd95fa325c1ab834b15e5325e57e8c9706922c5257ec355068e0d4c57e51fd89c613842658b2ca3f747ec249849f226147ee8998499229147e607f865d05f547de107821503e947d68fa9135088a45128fac449089e44ba8f9c2390286061a8f8c19d034210f28f7d1ef228e114489751ef8896111489c51ed88a245728f5c211042e07d27c9cf931f2e113c8c04f9388a211347c951e9881e107420c8f22a3cf090c12c51e58e461c7414f838ca3c71c8c38e819f071547861a9835511fd477e03691dd80e208828edc35f028606128ecc04d025540d624a849f2069475e8eb8fc1089e473a8ebc451089a3ef28eac2370799) (ReplayFast.packedGroup 6 0x4c2e4378648a613072c92c857087cb18c41f2845aa60f200443a5305a5fe15ca3c4c7890ffd4c0e23e84fea60315c497fc84f10e54bf693280e6a5f720743b952f98c6a0b523c9d2090f254b3e10e8186a58b219c42452bda5ea4ac690580e6a53f04dc0b4529b834231fa94cc75f108d4a2e03280670441483690692f4a507082c42d526b81ca191c932c77d10e9496e1f984c6a493042c33382fca487005c011812aa46b219c377477987861de23b0c04d0ec147561ee92bc913f091c958489d87ba4a2a179c3c505e506262dd81888f6315643d847658a3e1d9244dc4e1258922661229298912f105c94f48958456496a445c03924691ef639f87bc91130eec92148838ab64b3a43ec44b250521de1e0929a90e30eec93548518c0e4992422c55b24911f561ea87d484b7090c12d42e784920b9a12ac24304a90f461dd83d085a70f04169429d848e0a7214dc247053510c61eb8430908308cc8ff45718ab215c21f4c3d507d10fbe1ea83ee86630efc198426d848a09b2135c24504d509a6122826885ab0f0416a42cf87820b3a16bc3c105ad0b461e082d08533091c14c42ed84920bb2174c24905d1200e1dd91d4879b0eec1e643cb87760f2a1e4c3bb07910fae1ea83ea87db0f541f643f187aa0fc2241c3d9090513f62ad84fc8a03156c28044598abe116227dc55b09f51e6640187989003200c40047ed90061fb23e6c8030f991e2e401878a8efb200c3be420b90a2082a3cac8510f29206e428881a9047214441147f590a221023bdc8510ef51e264288788802b1fd400a47ad8fea1eb23b8c7f50ee11d76422875c9077211441d486f90e221ba410c87110411f2643887c8905f21f441747d990fa1f6241ac87d1069219e4458888907f222c41f482d911620b240cc88b1031215e44a88568ebf22543af483d912a20f2418c8951061207644a881c8fcf22543f347dd912a1f7241cc86710711fce43387f28fcb219c3f2419990ee0662409c87710251fc643b87f08f43220c3d0475191061d42413c883104d1c6e44d871a9127227c38d485d912e1c6a42dc89d0e35216644c871a90af224c38d458990b2162242ac8570b111e8642a85888f3f21742c4479d90b61622105c79f04151e6e3ce820a8f331e84105478d8f36082a3afc799041506663c68198802b1d7c00a475d8eba00523acc75900291d563aa80148ea31d4400a52f78d861ba21bcc3bd06f10dee1de837a89ff156c27f44b78aba12da25ac55d096912e62ae84b888b7157c22d456f8ab215ba2b5c5590ad515b62ac856ca06b128c81a52e18ac64b8296cc23725b14b361e192cc825b158c09652b38ac24aca942c56525094a961e192a4a55b0f7c95652f5846a49a291fc747247d49f6303927ca4c30f74930526387ba498a922c3dd24894bce2d8825ca47b0ef491e524f87ba493a91bc3d5246d08261e18208a4031524900446b8ace11aa288c5630a2110fe1ee843e88730f7421c443787ba10da33bc2510ced0cf61e2833c86830f141a04343878a0d0a245c3df09150e3e1e1838e87130f0c1c4438787860e1a139c24d04e5325e1278c9685ef094417b42fb84a20bea246c3df0919101e1ed84068993159426444c78aca131a262c56509890cee1e2833a867f0f1419f42ff84a20bfa17cc25105f10bf612882fc854b093c152440987b61022202c3db080910061ed840088070f6c201443b87ba10ea21ec3dd087912461ef84908983159426044c38aca130a2bcc5610af114662b185188a2b158c28a45138ac6144a28bc5630a2d47c61ee91f0a5bb0f6c96e52db86c64b6a403c565100d48e61289238a0930f1482452f18b6e19ba977c1eb024d4bb60b492eb90961e1e43e8786a5d3080c0e252e78b2e19ba41bc851106d1f7e43e87dea5cb067c0f752e3847a061a970c1a902594b7e034807508514b7603a85d908114b6e1e2868d02860cfa96cc5590e8e15ba8f2c1a723c94b5e1ca92d6891f0f7c24752d78a6a4ae296ac229072a063c0e452d38e7e138429a92c125a308ac42981c90f2f200c3cb52b9846e4ae2967c1970d8e11f427f52cd8d9e0e22951d2a320f23f3c24d907c8ae715642b952cb89d213842678b28a593468c81e84a523994b1e1e2814306754b162ac873f0f7a1a8c961c84b10f721f443d52c18ab208ac29a856e891f199c24752bf833a03140f7448f8216123a95ec42908ba102295dcf8f1e7e12747c552b98ab21d1c2b79241079d4ade2b0823d0e9615e21c5c3c307154ad6106821502fd4ace11e8578a563180404e8589053621743e1c7f50f854abe9548239042a07ca956c1010921175e2eb8499092641ea2ebd08f093e41e22e9c5d70ba61cc2175c24905d54aae24b849d1e354aa611c817ea54f0f7c080848ea54b1b3c1c552a3a5463f4c24c8fd6a547129424e9090a5430f7c247529f8b8601742f38087253b218c3b7c8450edd201632487c5900a1f1294dc0d105a94a662e3864f06561624136800910b90e361e1838ca52f0f0c367838ca52b067c0fa52938a9611e2948c7350dd14a3e2d585e6a51b091c04e829ca36710a423184089f8b3f148d18417230d3f1620e841123653ece7d9928d1f42110c7e2528d9f664a342208fa4a51b111c7d9528b88be10fa7d9cfb71f6611347cd4adb95fa2b6c9458c2d06b230e2945c34d06a2)) (q (ReplayFast.packedGroup 6 0xfbaa23c097030d511620785c3251d510e2e78406a8830404094543f8e461cb435e543d985e2b841a68c4ea8770f0c1e294398cba0be2a1bc65b255950d63198646a80b1374a025433874221c2a18c3bd0d86215aa17d42f189e0e5c61f542f87360e84657542d8fba1fdaa15c745268308cc9a054299002224aa13c4870991198633286608dd71b0c375542580860952a11c0c3044e072aa10c23d028a15e438f84c689b319ec26c86a2a83f183c316539781aa4e5aa0ec451203d506e0a28180a79708d406993cb0ae550660439417910a372aa0ac231282705a43c3884b0ae550460d586d90a29503e3a69408a81b4c5c1e8540b87624a5aa04c23b0af1501e11a8572a80b04dc33d84b6a807150c99d54018f5a1e7a962d2c50ddd4cee1ce933aa7ff18c432353fd86a204d49fdc67d06614fe627084df164521fe33d93f510fe213c41b857303fa12da9fbc14f09914fd633d86a6a387066c0f751939f6621f48c9845123850426084810504414fce8df8fc1088a46929f8c5370a722b028ebd1d723414dae39f823109de4daa9f7c6c10a4e4a1a9f6c22f07421cec1a983cca7d70f0c0cf8220a7d3067c1c64a69810229a295cc53309c64ae29dec13d277925fe1d9897ea62b08dc98a53e78d8e4cda9f2c19f25494f8e1a38a70a7c3197433953df846649c43a2925d0fee0f429eec1910a5249ca9edc2270e6e030c625534990ae4d22926c2270ef61e5492653d9a41603923f0c13d0d0a082c3f0832e9303260407252998ab2135c09b92990ae54f469e881a505ed4f5e02d826ca7ab02040b653d1a4724f4417c538184564e029e9c6c10dd54f463328514a79f012c04c53cd828e0cea9e5c4591043208442653c985b648f29e3c2db06f14f1607f82f6a787053c26353c1828a131a9dfc3df07ba144a9dec685065d4eee3cc8824a77301e407347978f2e072a9dbc7950fd54cee0c786c32676072a9dac14524b54ece0c884fe90ab20ac42a43158fb20c529d8c29d00b61d743e053af8e521c1a9d6c6d705420e329cac3c327294eae025928b00614ea63c387fb07a14e962ea8406a70b050c0c153718342151c0fa53258b1a16743394bd5853e2f5294dd38508b1322e2db8672990f20fc4244c83879e072c63fc7950ffd316e06980e49897189c9c44c399062211c2b94bd585de00c2576c19b033a00c2534c13502d925ee5349371190e320c4bd497d8cb64a9a4bdcbd5190e2bb44bd8a6918b64e944be8c4a930348243cd497d8c6603441e09325130225f405c80c7018a0b0c93580e50c4e1dcc9048c8b24ba1ff43a5924b0e0e21dc1e88c7f0e4a1afc13183450ab6215c192935b1871312e4bd8aed0476321c62d9325252a312c94d8c8b0e9615e29d3c83f103d4e96643863312f62bb428d85470a9631fc64586270d82191c435938790ce1b929a4c8690c8d320e3a28c5a92ff067c94b497ba70e322c6418c8714d208d45768bd501a2316c4bd80b901ca4824426853125e925ee9d2932523ee14c431983c10e8608d42ac932512fe25ec97a88892622211c3bc834524ba312c938887706e2098c42b8679064a4d229d2d32512fe25ec28d854925ea31fc3bc8c4b0ecb065c3638764a7471c7c3928706a7430a9416453879906321c5348bd518b614cc11a932512fe25ec97a93110ef24e1a9cfc74b0d9e1c1a9cec42d103a116294dc745264a189c361839726ee146c295929aa7371a3c3985399885a4e5e31a8458a72b1b4c1c586618cc21cc29c9c63505a54e462f3938f90561e929c6c7ff109e15ca9c5c6d707194e1e1cb8c4aa5374a6c0fa4b6b8d9a15143834aed96d614fc9c58c8b190e29a45b580c3044e4c945ea80d101ca1dcc3ba920924ba1e443fe9271052a316c3a2938707a2312c1a292970316083410a81c7021e045c0c18aeca717321c5348b6b0186089c39b862717aa4e26068863324d54e1e0c7839503954cc61d19330a70b4bec072534f873a4d3a9c1c0d101c94e0629d937f8e7215c29aac3a326a94df614a9270a6f7089c29a93109ed315947b453798e764dde1e793758dd64dce43387f8a6cf048408f8030a64b29a49b383b5190e0e4464587370c4e316c1199324a6e308cc62d536f8102039a9b6c23726214c169828646a6d715cc975816ca6cf321c9b38a68a6d318cc99f536796d6089c1c88c5b263e1ffc3bd8795018614fc926533f8e8a4cfa9b2c7870eed4d8e1019340a6c3482c2b9535f81ca49c492e8772a6bb1b1c2168500a6b748141a0535981aa116a9abd26501c94d56114853b26214d4e36c8518a6a31a1409e84b8a69f1b0c29d8739269b21249a5c8670dd14d261a08c38a68f050c19f530f8c624c3a9a2c0d308b6105c324534381a24d061e7931701c94cfe98f933da60e191a991c6270e6e150c0c886c1085a1bac9918500a6771bac3cbc79711214ce60e587938f26039299bc1970a014cd6108821d03014cce0a18340a49b49340e553318e760f3a997c1a10a2d4cb63188458a65717642035329832214bc993c6c10a014c961e787f90ffa219c43786470e2614f437553238fea223a990c1ab0db2145a325c72b098d1916325870d0c894c7e114931d8e8a0f3a98dc6eb0e26191a98cc6570ce54c5e3bd87fea62b1d1c1e75313909e1f2a988c747079e49042b8530f81a61162986d20901cd) (q (ReplayFast.packedGroup 6 0x22026cbcdc71ba2365c2518dd29ba3371c6b68dd3009a125424f8dd11baa0404a56545b8092516aa5bc7410d4e52d6440880107a152ce3a083d09c2f163470b54b187860f146158c2d072a2d62a57c10128a552b60f4812aa95708cc4c054a9884617eaa53d21704d552962cb858f0bf551ce0249472a94716d42fd54a1878a1eda562c34f06b22b12a4fc62724d5527613f82630525526e02d8086a933098c03c8292a92f006c01180988c1f0f0c307879ea92b105c6a454938d42179aa45c5b10072479aa3bcd7129123602a37c5c30bc9512e32d92a09adf0dac6f8427f9ade09f413f54198cb6169a94dcc8f06a23362751c59d05493a6e6e094571ba139b60f480c89cd7027404f8df12912394213fcd6f04ea09fc726ce4d0b5a16ac6e34e4d9cc616cc6eb427f84fe35ba3c6c7df0f1939162ca862c9c7b10749474df5a8de21926e2c5bb1c8936fe09b93f50ec71d8c0b44db7a86a1f1443b4d4b8c1a493a217c5bb0dfe19b21d3c503091509fe1d387230e5a10bc6a58db70d7a371c10f821304fe4a6c0c04db7874e10bc6e28dc728ee37346eb840f1b6e09fc94d8d471b2e374c214815d15c136de1d3842f287e352a6bec45708e9352e6e2897b0b76371c6eb8d4b1b2e4a6c6e186a11ba5352e24e86730cb637426a4c05d010d10be1d38dc528ee35246a583a71b8a51dc21784a31cd910be6be842f0b760f146b1806904e6165c25286750dfe3a8a6becd7d09463a6a6a9c04302b650626a5c3a71b8a51dc7268d5300f2352c2088d7d1b6e087c39684c708523a6c62f84b112fa3a426bec41100ba011c2dd83c52896372c37f87ab0f4a1dbc4158087288a054c34d83670ce62b6c32d8e2f093238aa6a5c0791a963714a3b8e73083a35f46fa94771b7e0b0471e4dbf87860dac2148c3e9afb0adca448d7d088a39aa6a9d4772916354c6df548b84f6358a6a9ce4d085f103c6a9804707a616ec121872904320f146e587a30f4a1d4c41594450d3619c433986ff0b2e19342ce865b04e61e8428a8055004201a41f6843d085e3552726d4771a9339347318d490b860f1401c841700ba372c3d587a50ede20ac04385e702a61a6c56d83671c41512e2e185bb082e372c3d2882b0bce1a6c722c62d1c2f16743374dc5a92637146e38e07060e0c2c1818e391b4a38842dd87011c8938460a9944a9b8b3844a498dc11c2e370c94d8d9706120b046e2529b8b76374c72286ff093e375270bc3c3060a0c046cb8dc50e020edc0f581e71baa113c6b64e119a960c1c2dd8e110582385a722c3c50cea19c42cb827306ca390600b80230251385e72184950cea196c7204e118e021bfc722849f1c85383638086749a97524ca3b8e0d1c32011c8f385bb0f4a20aca22869b0ce619c432d86ff1c22126470b43a7874e522ca3b8e0d291e524c6e08e1b008e479c94d827b1a95524e1e183c505f20bdc2cb9491804609caa47c3c3078a50e47034e0d87860f14a1c8e0ca9170f0c1e294391c311e7624e8db6874f0e9c7318dd71d5209ec6b1879d1d0311446c84e7582560ed433a479d8f3a110c740479f81520a923ced4771ce6104402e8047078a1e7c8f380170f4609cc3a9879c8f3f02aca3b8e7308220174023827923ce38cc3d5876f010e056c22680c91b6e07a4751479d8b2a16fc927845707d90e9e1d3879d0f3e352613d8d4e8f3f1e7c13d8d648f3f110ca4594890f3e18046a4479f8886522c3cf864d0caa39d2a45c27b1aa939d61e2827b1ab211342288d5f292235023cfc04707a6354c124948d0f3d354ea3b83c50b7e170c13980691aa536fe13d8d529a9309ec6a4479d874e09ec6a343a7a8ee1e747268dcd1cea0e9c2218e6a874f10740239477291237d430091e70f461eac3d487a50f721f3c3b787f3105611446be8dbf0c4e09e415f8e251c7a0c0c1b583a7053a002c0088087069a0b9a6dfd477078a17942f585bf04e6015404384e91cd91e76a458dc71bb2110c6e785c307aa0924a448dbf0c02523c3ce864d0caa37441e2844d08a237546b694918a0602ac248843d00461654139548f8076170c20b805d10161dbc1f7808709a2374a94dc03b08a2110c94d548b8b86105c02e80392916479c3d187ab0f4a1d4c3b7882b07de021c2f384dd1cb552363d691e6a91700e4a4584510886479c94dc5c3082e01743d187ab0f4a1d4c3b7882b0faa021c04285e5045a034c31e929aa91700e42e1841700ba479c3d587a50ede20ac04385e709d23a7aa44c3c3290f186405a82a490ab21542f354858c021e82a41c5950875096e2d6939104b522164428086a9031d1c28f8888a8ff22148f3547d8abe0354105547b942e0d3c50d54798eba1eaaa3bc3c528eb176403a8272a8e70264a38c021019151be3d68256a8db058c043546b88ba11baa34c45d0ead519e2e183e8a8cb140c922546380d6101aa30c01b004e0322a2fc019054951765ec83511591516e0358098a8b3196c336545787860f14a2ac10b0cce0bfa6f4c60d0c5900160018005053a484c1764de799ea0d4464a4de58c660b443e68892989b0e546264de186d63776300928c9b33196c6454d6f9bba379c2518495093e36646f28de90202196c95685031bc211146b7945383d24762a28c6ff0ce1513e32d86ff0ce951365ae8b5b072e2db2a25c69b06cd512620b85c300ba) (ReplayFast.packedGroup 6 0x56662258458ab1b0064ac6542d9dba41ec2089082a7fb4ff4a1683ccab2f1d4c1f75595806e3b5aa09c1152825564e08c8168a5b34b649208802a11719f43555077a11641f42239076a117110c226908aab234b0c2b94f8d9f1a110c7c54f559eaa41dc2258f529eab11442218f54ab1f11147cb558d80420262ac5c10305f5562622f924eab0f01ac202558590f21a9a3b0c24d0ec1557601c955c802319540084d8d861236326dfc4dd1b7d1f862ae87e090ff135443f529984624a6244ec61111390bce2d182f2aaf31a3cabc555f8466557a6c2d43b1b09321e28e8c868f7b1cd43de4db78c6636da6a9c3111aa529a61168a68a68708cc9a155698b9655a28fed2cb23f9551e11a95469873135461c5539808654e2ac1c5c529a551f61e0947ca73303549cc535d832e4d729c1c23327054c4611a9310aac7052cab154d5828653522bfc0470afd509e3479426a66308a4998537184764dc2900c23d24ad2146123885090071d1c40145638ac64802ac0c09d0c020a6aabfc503087955f6028957b83d604aaabcc5a50b46481c01883fb098d55de03f812aa7871a5c9e155758b96173439847bd89c21ef2ab9c67d065d116e2b8882108b54b163a18627258a4e02ab8c0270036078c064556f83421452ab6c073080555ae10a820f03e155a630485b50b4d559e2e88404aacb01bc110556384de0d02ab0d5611fea0c1c7ea556186260c2482d555f8792497c43b400584fe38cc6fe8e1906d60c84002555da8fe020a6c2cd851af154ee33082fc91e308bc0b448ef91de23c42d3516f845208cc1178a1094071354a9d49f193e2135c501515da2ba1134221916ea2bb458c223915caab7046455f5557aaae556608d811715bd555e558811916b9555676e8eed060e3c32aa9cc2101a22a92aa8c393072a2d9aaa7c393072a2d8a8fed1fd167247f42688d28aa9b0b6c18b554b8c3202d42a4843ca68b18c406987ff0ffa1dec411886f268a039aaa4c6370b4d551e06893d925e922263a38888aa8b034c318845aaa8702cc285843caa83147c97a4c878996220c643856caa7f08ac0e5553d869e0d3459c553b8e7e4fd261cc73f046230e4a02466f8cba19baa9cc3111b9554de0f48126aa6b1a6c93c5533a97654c640587aaaa5f00e4a63550daa1a2192a96c0430626372aa95c04901520322a94c1e7024d549e0a98128aa4b00e402d9523a8fe021a706c5bb1c1954863b8880caa3f1a6c339520d846a4832a42c2470b525212a8ec1690f120f32a8dc035112d546602d888aaa2f16ec38094ecaa2b03fc091551382f6049aa88c17b0251543e2e285e4aa1b16b4a46550b8cba34e2a84c2370e8e0f4492092d8aa0f1c0c33a53bba7761162a82c82308b1540e069823526c2039a2b0c5610ace11d2a80c03f23cd53fe32e94fd81fe0bf2a7dc6a310f62162a7cc0630b920fb2a7bd2ed0add53d605a8619087d53ce32e82fca9e31c0c2a854ef81fe04a2a65c65d01fe532aa76c65d0ce94e4e06a9392a9d753942b854e9a6160f42a73c74325ea539697f8648a9c71d141e5530ba6161ff2a70d3730dd10226a3f8088a9bf040424654dd8c1a10da9b1c74b0a965022641c5430186089c39b83a326c6320aa6dc6d903560e32a6cc3a3073a2c029bbc73b0d824dda995c07526551ef62ac85330f7a535e96186a6a9ab0d7c1a054d3883216aca4954d180c609aaa67c2ed24263772328c6510caa0de2a66c5cf0809532e1d782fca9931b3428854c78b5a479aa62c60d0875530e30c843ca98315340d08556a97f15342ab94bd834214621bec37d05f952ee2e1841700ba0fb2a5cc5c527ad52b62e184170bcd52aea3b91e6a89f48643aa53f78d2e4fda6d5c58d0b16117420287a7804210ea3adcdcb07561fc43d3457f807e00e475a401181f20c1c1768dab1b950016002857f04ae1e8c3dc87cf0021001617480050eb61ea412a4d8d80860dac077829d0f7e1ee43ad87a305da15fc6e54d859ae636141838d8c9b0b36146c6cd77289e363424f8d88a8ef48643d2544f878607ac69d4d858b66011c6e587a30f72513ca3b8d89093e12546c68d850cb634e46c9544f86d649f46c08d89093e12546c68d851b77196c173c5032559004617482e70b0a004414e4da18b66011c6e543d39ba21a9a0ddc1bb07a636826d5c7cf0f45368615f8d7887a706ec15f83d29b27110c6c94d9d8452320a6cdc3211c6935a62d9804723cd34fe1e181ed1a771c0c1db41bb837638e46d084a31c8534e637f85bb0ce906ee0dd8d7907a735a42518d888377365ca1d81bb1b4a50ec70380ef00860c1c69e827f048a0f0c1dc83c5055637c41b5895b178e30f461582cb06520994a1287a30ea2296405094aa84cf057404341bb837636742518e12837706ec13384a307a5183e2dd944e87a70aac6fc42679b3652243078dab088636ea0ddc3070b66011c13f83c307720f141b58dcb178e30f461587a30f561ea43d282cb06521ee43c187f3105606ec69c82c314b236ec1198601053a02844c041bb86d60f0c1e28c2b04fe2f1c195832906420b2c1328c3d07a609141dc80ef0ea202840dd8d3b295629620ddc4a307860f14615827f178e099c61e83b903760d9c56e869b045e045c1d5873b07a20f843ff8c3f0bce082c2fc8d3e8377054c1b2811d12f606eca5b4dd19002)))) (q (q (ReplayFast.packedGroup 6 0x151c9975123a23e44ac2219122ad73034c0688c0ead6f08bc1128a32ad6b182431656b398ba0d2c64c56b198062f241cd8be4ad5f14c4254505f9ff643a4185905ead5b08dc2b956ab833e0ebc1c556a9873632e2b53c62b0b4d5a96ade8570ad335a6458456a382161242ae2d5c52d435a84542835714355a861a98355145157164bd8a5b06b22852adac355069e2f129f1c34717c1437e86f95b51509437e86f8355069e295a86fd3e312f5436e86d90d90886437aa3dc0632b8929c60248098947f28fca3d835906a229b251fca8514520d3453843ff87fe0e841d18a2e87ff28fc1cf8a6a80ef0ffc03b569f8c4e300ab21c4e92c855a7600e802901915a6e37183aaa8e3005ca38569986ae313ab00c7270e56580216bc0d505ad5a5e4c7834f11c15a5689d9151081e44ca4e3c9c7069a2662b49c39919755a461cc8caead1f45647c38451226d5a363a083ccad1704040925689888a4582b43c44520495a166298c3d11063152b41c65d05f55a06b298c5919720e645c8567f8e7e1d04677555b8236556aaeccafb069e2c4a6f3d5d91bcd48ce01c923304a959f602e805b219959ee66b8d1706b22c82652c67b0cfa3292b3cc237045608c4558567783f63cca88cd11921293c467888419083e3c12788d16508363c42b3ac3a519ed59ce8bd9161083a3c32b38cb1b099e2c8a596c4e709ca1334596566f8c260a92b36c5b72c4956cead98c58acd71744200565b8b16596aad0d5a1211159a63a0822f1b7d599e56f966595620e9458b5663aac60bcab03d60f2c0d2e161c9839f07422e12b30cb11044a2e3aa8ec1372a39597e1ac835515c159761aa8ca0ac931d043a28d16ac8f591c2679648a36746cc2e88428980b13ac26a8c04acb7163431d4bc3873e0e845e15659873e0e4c5b74b83873e0e4c5c1565796860e8c5eb5655873e0e4c5a3565397022da41ca8c4897030e7c1c98b80aca30e7c1d08b56ac9f184421d4913935e244c1cf8966ac9b029c0528220ac97005c00c80daac93133466c564799ce1394668525984564962a6bc4e129ad591655d811b15d1590e27184e71a25590620e8eb8ac7f009c092563d86b213a40b45617826e19ec27483572c2d569e33e95a6ab6f14d4adb498f91d20d444c75585aae61f74ac2563b873e4f72a7bc73929ed58e69cc963790461ffab1ac0ff28a558ce114839f07994b661aa92d890e308a41d188712c633744ad1562f8b2e167431d43d3845e1d0427494330a7a0e841e987f90e22219c9484169822e08bc1d1854110e21fec3ff87870f2a05a23b1c1350cfa1d8ab16c35312f507260e481c508924e5a1e9c35907a64fb2b15c11707c2139c80f5273831e0e6493954f78462138c08c853329ed1ef611887bcac530934128833cac4f4b0c35455b7844a15bc42588490f0e1e440b4d5b702d1217641f885cac4b172c2fd55498c725522b11c7d9062d588629a81170ada4bae9758166ab1f45ccac79166a07340e424a9024ac3f407c81384111d9d58762f183e12045586e9e09587240158668a9913308a23e0aa8ec22f2a39585e08c8762a82704d411883492825547608a839f2a3958560268124ac270d94390872b2c19584626284c1029a1012b07c3df07b61302b06c5f90d79582e02b8084a1170d3c84553f589c64fd227fc6c7032e13fab04d085082241fab03d207098d50767e78fd108863f6a356d03f283a3d1a354c6ad0e161aa297bc39725ed58161158a32a9af1cfc29894d6ac07114c7cf55d7898e575c26053a7a6ba4e9c9cc56018a32085426455ff8232045c5a152ed846204d497655fd8fbe0cbaafdc47b27ed0c5618a87faa9af535c2b555f987c21152afbc13702cd57d608b81ccabe7152499747638ec61a9aaf8c11524b157be39f8572abdb009c01180daa5db4bb42b655eb829e0d0a92cc3a524b157a609e84b6abcf045c08c8b68a5a34b442b855e580ba5124a908084abc704540b455e1ab365342aefc7390a6615baaeec47d096d576e27484e71a2d57661ac834d1955575e0a48490abab407c813840f2079574e09a9572aba31dac3aa55cf8f1223c2ae6c67b0971572e3a18572ab931d0c2b54fc58a8a145a3accfc50eb1571e20e841720e9505ea0b8082811300e40445235a46a1fe28f7d1ef1f123dec2218f7ea5b30e7c96c55c58b920fc2ae1c1ab03461242ae0c14f0681529ea5387a2ab7f13b4a0355bda4160382a68c5c929a156ee8e28fc7088a46aa854cfe5061642a288cd03d06164462ad6c1072b594f4e11483a310e146d641f87f89e4f3b4c1858ef08f2f06443cb93d283fb07ec7998f27081a3c820fdc1fb231a10548d241fb8822106c8da41cf822a05920e6c1cd03f6073a0b7c04323cd05ae0b781fd02d556e60c7811b25a556de10081c8a4b314ec9c09259039d56d6536834b14b556ce589835719e942368408f5b088a4232798cf31167a138c69a55b1962a138c67855af83560e3a83bd077211a42042209098a7fb11347a951e98e8208bc9fe4f3189d2138459b47599e6247a478d419983321d62ad6c37f05f94fe627193f8ab5708c4277867d2b531cfca6b8572ab4f21ec35355a582320c72ad1c7350d4d5686221907aab3f1cfc11884ef0ae556763b787c0a437486c135559b8f6a202c91b542da85a566c76b840d1db1566e20a841b20e9) (ReplayFast.packedGroup 6 0x5ef603f804b2aee04a40ea8860a07340e481f91a5093a472281cd0390946125c8cf57bb845e08cc5125765848e02743a8521ba206441c20a97648b0316042be857b24360a6a2c0d1e7294e1e8c2c087b905355ee62d6952f271e52b2a53d4a723cd08061a582db0cfa1b0c39a82010fae21e4443954d2b46128437447dd847a060a100c7dd0fce0802920d40724825b52bdbc1a10476151c0f957b58a4e220abd9c08102cd4ece29493b2af6303444c057af8d161302419c83f10655eb632d9284af23151409641a983525e42bbec0492ef95eae057843aaf530514bd3c23903015e96bc497830a2d5e8eb518806ad1b1ba49b9968caf435e242d384330a2d21c61a788708cb3196432d956eaf3b06ac9a9848f2f395e7e0d5979d8db20e2abcdc89110020f3abccce95093a39a2bcbc68b24b55e562dd862caf070f742dd9782af275d6c32d8657043e1312bc8c1a500614dd69ba83ccaf1f31fc1e6578d80965a2a264c21d09915e2e10b8518a6a706ac9a957898da21b542d35787803a00b4092563f803258fabc2c6271cd15e0e30685a6af03157c2ad80a30c0e10c270ad6a31c2954c6a989466aeff0a446a8577d815600c2a33c55f0aba519abbdc10100615de63a99448aeef01741f557758f72028414e81930ea1020eb9283cf045e020abb9c65505d55dc6350841f0bd55c8606a9720aedf19a43359548aedb0f143468730aed71b8432354c3816a530ab04c0752ed5477e8ef827281c3059410280e0ab8f3e7c7d4840f1f7d3b6676c95c72c115dae2ec84049db33b7c76b840f1db15da634984c6aecf198417c576589625782bb1ceed1dd610347745761a08640942209030aebf198c32f8730aebb1a3c3988663099148f616d923caeb7196432b8730ae8b08ccba257598b7a19d2babc6cf071d5d5636085270dc94d3639c85330d864d342b552f981aa4be2b69c7472da55d4e38b86aaaea31e443fc83c8ada708dcb69574f8d121a1c2d352478e8a21049329246ae9b0f4410287fb0f0e4f52534c233069a4ea4534574b8c6621dab53c6292d4d5036119940cae93050c11e92db06c653fc0c1574786c64ccaa06d40d01cd0b7616e832eae8b19eca5b55cd826e1374ae653d5845a4f523c4c7892da91b2636686c90e4a19acaeb83f924a5501e3a19406ae871cfc1aa94b514055d0639e94071096213443d886f0d465cfe38b8648ae7b0d6491f573b8d16131a244c4890a3159ae200966b2e7317543985737aaea17eab91d42f2e455cd694081f0ae671d342bc570984f25c22b98c2332de15cbe3a2873719ed5cb69b18670ae5718ccb21572986be47cab93c67304c20b22b92c233079d5c8e66d839319891f1631982d50f8a590e39e9642ae4318d49cb970305a95c7ea0680e4ae3b050c0bf47818086372c3c0811cae3708ccb61571985220a3c0bf5717a34e126c8ce57158cb6122ab89c5970bf55c4631896f0ae1f034ca15570d87421ceca7093ecae17185421b56718e7a59c2b84c27b02fd5c1e13c8342ae0b17d42f79252a71b1d0411b923f09d64e329c9d393272e5c0e41187caa67b1d1499e83caae03090c02d9479a8f20952320c42d0c621cdc313852b0d82190443987f510461404b74c20308b15b9607880ef220d27c61ed89f0adc716ccb7456db83d25b92b5bc22d2d6d59fe39e967e9f8b1b347e255d386a2574a9acc63526b157ce2d89500ab831b34af955898d2e5702a13c6112b114f960a4942687670ecc9f253bb8abe4eea6f2c3c11bc946ceb6491b29a0b5b8c68984cb1a094baeb6d95ca9f7b118cab349f18ba2169a4f4d1a11f7a11148dd48fd84624baa26ac4d513e223f226ac4d511ea13744f444d589de135447756ff8982140caeb56e389c25b8ab7ec611086d5bee03595668b97172c31d56f987e64f0ab7bc78907915bd62658b2aa6031d0c9808646addf5bbcb6a56f38ba2118c31d56739e2259cab78d31d2ddf4c1cb6556ed86d60042b75d2e129895ba62d785ab21355b9e2d685b10b6646aab72c04d2d155b8e2678d00adc334042688b1eadb30e54b6c54eb8e8653aab6fc5a90b5e468ab6ecfd502b64192928c46924a15a8e33396a2acc3010c76356118b62372a596cb2d2c214f769ee9660adb71d0ca72530b8e8a4c2c98f56d9831e36723b1c3510ec55a5e11783592da956c6ad884e92d2d5986b3c9660ad871d04b6183d0adaf04242465671ab96178ca7256438bc61922b08d67109d21344682553d8e561744b08966aa76f08dc11788f4938f54f49db835915f1263e4c789c6a7f34fe4b218b1f09ca2ce2b6ac74507a15a5e2708b10931f5a5c1ac898eab93572497fd2ff0c895b4e9c6923ea60b1d0c98256d1846e1d1c2b9924126295b3e0ae8ffaad9b4c1c98e56cb8e8a191ab64c3db08514f76b3c822f04522aea9dbd53d1951271e4e388fea46b0e8491a9632a47b0e6491e93b727b95b1e1da924aad8b1cfc26a959114054c262088f9ea32f085410e80b72405464e308845f086d0806ab9820106f13ece11a930890fb3ecc8c9887d08a6113c8cb535da36a4d72a82d5050ffd4c260618539261148d62a19234ad87374435456bf89e25afa543ca87074a296ab60c06304d95afe040816aad530e84b54551d89ba5472375c6270dd55af61078578ad770e641cd8b9494630e7c1c98a30a65f)) (q (ReplayFast.packedGroup 6 0x16e6a4382a907150fb62288453221644342dc8fed007a4c7c881847308ae02742259105288e018c2e483d5048a1d5425583ed05223ba420a9108a88f117cb7285032dca03ac0068e0b08f215d49d4d75f09214c7e228910d001a382c229910b0896441422e94cd004201cc21c850b044215dc23845b988a244342259105275242942dc944728524c7c881845d299a008421c5429815e118421c531f88a2114c88585b92212112c8828e0b001a15d48529447232650a488384b10aee01fc98f80b32a8610e42c68615289a5ef4b9b836524f54c7e2298451221615dc0068e0b00fe442422591050aea511c8c99429220e12c498f8473289b018c2e4845707e220343d6812908a20144a4f544788a2114c885910908964414281850b0a8e441c239845d08c2440c2588127263f0034705815310c23ba401a8415246e54846a445b988a2003470584532216112c88294470a12513c3d7845108a6442c2259105214a511c28191070a124c7c0068e0b289a11c422b845d22061724031948f07e220343d697370b72527eaf99056a91f12c4884544f88be11baa26c00d1c161c7c237845d08c2440c88484c127f2341443084152ec5511e22884532216153437c944708a2112c8828453221615348c9800d1c1651343798730a89b17342db85faa88f1abc228844b220a114c8858e0b001a464c2a6874907ba1cc430a843d00525c12a14d75f05cd4ea6228827d22194e6e284970aa63f142c0ea854ea62f11742024e9f8cb6140c2484e97847a050c1af94469d131a34ba34e79a62e038a3c6c1350f1a574a721c22701864e22402c633100a49c2709c395263d374e1a696ee8f2f14bc3cb4db18b1a167433a4011802200326c4d44d170a5aec5bb4d3f8b8a2152008cd3f1d3e0af469f8e9f0582374c6d88e13008e16cc69f8e9f1c86362474b939b060e372c3d187cf0f7202741b5829d002249f42c28e891cf20bb432d85031bf303ac2484d89a752374c6d88e131c8634fc74f85bb008e16cc6c482b71bf20dac0088e89284b196c33a53a99ba636c47098e43060e011c2d98d3f1d3e1b7437f8e971b1206ec15b8dcb1bf21ea41b587f300220eac74481af0202476274bc44f1d2d4e6e1568df8a5ff16d43164db1a8ae3a241e194ff1b6134fe1e18d3f1c26515ca7f8e891b6312746d84d3fa73634fc15d8dd29a7f4e6c05c92ff1bf216bc1298047037634fc6e587a90fe64ea40d781e703d2390c74b836b2d354ea69cd80b904a606ec02684431cf202ac0644d3fa7360c1c7218d3f089a3a5a9cdc4511b114bfe1e19487088639e2736c04d015639b2933c59d0921495616d90e89cd715949cd4e678cc20bfa731c737293d397e2c7862c9cb712fc2044e5587660e2c369867483ff379c59e40e980965dea071c0e303fe03a2728c73d0ff61ff443d886f2e7e1aaa71cc3bf026a1e62710c213043e0602416c56f095a20b44244e078e7606442978d9c9be31c441bc46eb8e6e1baa6e3c58b0b2e19d26d2d2ff25e908061cd82009b0b49549cc4d798342152492582c303e935be34686bc9adb13b42b94d4f8c6634f63a194e5280d25de11793a892b703e4bb949578c1a10f2458c5ef0bea169a362cd851ad9193e127824b059118162d985ad226d171e8999149093a400a2c1c5a10b2618b21dcc59f0b2218b2175c5950b1a17ea172c68d067d09ae57681ee81e7025c0c24083a89e09aa006ce071b8e09fc1228d3d07860ee41e2948f001a020c71c8307178e30ac61e895b06420cac19482651c420a3c1468e4d1a9e29646248257007208cc06896d50c664f7c3a287a30ffe1fdc10588570c0a5dd2041c00d1c0e371c15482bf058237c46bc8e67002737743dc87a32be50036a478e071b8e0f0c0098d79007e003418583071b4a38e41608e6701e60edc381808281e70b0473381eb0107114c72f401385560afc6b7400da91e0f0c006836b1be2521c15682ab1ca2399c2258d78801b004c1e283b904fe34f47038dc7291e003471082451c720aa415f82c11be235e473383751cd64bcc93387a30f560b343b780f3065609943a88961051e0a347318d4f12ee18fca14808281e7381c6e382bf1af239ac13f83c512ae5efa009c3c5077209fc69e8e071b8e523c0068e211162091400982e305ca2f140798e3905520afc1608df11af2399c14b85b125e61e8c3d085c5051e398a079d48f01f239541e282e3185a0f0c1b58397296237c461d94872b8250da006c32104aa2f1461687a3242e1f3c52b8c370466034431987450b060bac006819301e609b410587990b8e1ffc449836d2e49160e06882330b061b14327826d0e36215c44980611cb522c6a478e071b8e09fc1228d3d07720f146d281bb01de39ac4588e21064250945e28c2d12ae1e8c3a887cf00c2017c52b8c3705d608cc31987450d8a193c42b871b1126396e3fb87c90f325c941b782d29163523c6d280ef1c0e06ec6e383c311625c0435c8e4d1cb61e0425081af037a397c69d8e38ae03523c6d280ef1c0e06ec6e3821f04260f141b397191c9a1e040de81bf1c7249e472f48b19c0e06ec735948f1b4a03bc6e3827f078a054c1b3828f051a1a6c7318d4f0b8a5c0412d808111615efeb80828d1a9d381ea1d8e0704fe0a0c710832107860f1415c97bf1c720c0461557bf85720a9c6b7cd6f1c71) (q (ReplayFast.packedGroup 6 0x5a6c4e583df133a26ec2b196c8933b13d449d89c31176146c97a884724ba49c414a85692d36272c2a7876512fe2672b64c0c3121d53264e1969b139635fca6489bb0c3a1474b64570181a25bfe11a80e4adcf02e407256e3aeb20b229ecc23527b215c2b64c93b0c664d3c45d569b8dba574e2d185910ce926be1f089aeaae715146bf54c987ba21f29a7c23526014cee2fc96c8939f0f741ef899f26a6273a7dbcfb7140a1d0c5064fb78e7a1cfc5004d7f87ba0f7ca6449b78c624c124d9d34f270123a62a085331239190624a8fae8a2322ec4d989c30056007c1ee83df08e619047db9363121e032447489bb0d9a151428848e99176030c31880d307b60f741ef842d0322574c6bf93bb11d204bc09b84c3136d3ede4d989c313960ee439b86272d3622ec015801f07ba0f7c48780c90a86030c99d8fb7133a10b4ab9569b9386189c39b88bb1366034cb4d89bb0d8210b4295932d270e207a320c3db044e08b448788e9012e10a49b185dd139619044dd969b8a8e5312b38c4eb2ce157be1ed83df2bd7051426155e7847a5ccaaf2c68b2c1d574e45d802b003e0f741ef92b70a960324487842d01863ebc7d884951f355606061920caae74d4c4dd5521842a083c0f951cba3961274820551187be137c27384e5099a23dc502878d13d5539624e903aa98b06849df49fd8a7a14944fe54b1a9e64924083812ca93f198c245549386c64e129f5c6272601423611c93ea9eab3d548464c4d874636225c2cd89170a3132a47c45d298952161d792e4a8db175434b94629d5321840f845238456148c9684e819d023aa2742c451088a3a12a0cc5d50d16518a73ec44f088a39f2210c3e108410fe61ed83f92832190a304c6090c161cc2a12c5bb284951aeaf38abd02362baaa27c68d289b1d2435e50918216201a57dcafb21220d341a48c58a88f41ec847849d1fa94e3e2718d26a0bb417483e526d8292190a90dc65b0921442e39587210d79441eb7396e3210216a483f51058cd219ac2d350d7962e0e6c580509195d60d1c5894cbd874a32f257dcc3715f60d4c64a505da0ba3f5484981010bad417624a849f212204047eb4fd98baa1a2c2044e0b80965442702cfd906124172243c3db07f2052426284870b4d37e632d97829b570314b1f489f8dfe37a2432c6ff2f29202e92490488f1b0514321c68b09890f9606984d307ca2084a0345e58a724c02240c2352bdd0fc6372926d0c85064e34b95ea81bf140cb51400988a2002420583f11dd2037c3b887ad2be6415c240910881bf219422883f11dd200d4004840b2212064c82b95f30f561dbc06f910d08460a3c40540df88a2415c88483f10012112c88285dd085251a422e90d701be0d1414992df07da4b7206fd5f30f461ee4ac08ddd0f561dbc90b85b108a20fc477480350012102c7028e0921d609e485285c500b64f5ca8c82cd059617942f38087026a55cc06f863f0d3a1e343ef837710b1064e228819310ca00242058451050e09d488690a50b52218e2e29492890300d4240480ba20643ac0b18d48890309d414190a521d611be02d946c87e300242058451084a109c8849103221a16a42e18285051a415c87595f3271e524a1f6c5d904f24124139400988a2114c8858009002b15dc23c400988a2112c8828015015e02cc010800d1c16114c88582210012440c22e8fbd0ed6101425f8595086e1424398857508dd00262288481214a0fc4774844b220a005488480b521ae009c1f6845322160f8c74f910709620022240c45122120fb41f88ee9089644143aa910304ea09e482b90eb0d425ee21f8c3ed08a244242259105002a02cc057800d1c16088424081450ed6440c209817521d61a841f885a90bce21943d68285293d1dae22e956c8903563400a43f18b8a170c8528755220500561f68451101642941f88ee900b600d42e285a92212107c00a84810bce1a8426e90eb010e1dac3d2952f0506415a240c45107e23ba41f69109083e202c852805b006a218c432876f0f5a021ca97816320ae064e14190ea802b11441f88ee907da442440590a508964414229910b113e435c00a819328d600220c9c503286e196c21c848b0a9e1174b7f97a90d164fe200ac451001a382c229910b089644142bb80150a0650a40848e9e802b114c228910b0aea44241f88ee9089644141f6880b214a227c86b931f001a382c0048dab08ba59aca9e84391cd61cc42a2868b0cd90026228910707b2107c02d8035013a09142d48e051c12440c90d94492bca0b2c406875301be1f0c0048771002a217c6ee94b91a92064c3c694ac87e311cc228844b220a114c88583ed1016429444f90d7013a1714122845708ba440c031848107aa140cabf859d255a3fb401e83f1101a37e400a43f187e212bc245448188a2202c852844b220a1174881806307aa115c229910b07da227c86b809d0b8a0914883828520ae00fcaf987a30ea61d44a42848107e1227e98f86192a8616e2405c451089644143aa910304c60fb413a827b20ae3ba4af987ab1016170c1ea85a908a61144885844b220a00d402e94bb2892115cb9087570872435c2818247013a227c88384810eb90fb6228910d07da09f4852531f8c2a142421e475588ba58221f6c451089644141f6846108e50fb622884532216112c88283ed21ae1864a6195430a12) (ReplayFast.packedGroup 6 0x2666017801f07be265c24a812b201d25a61cf89688a470644291499787be264624b84a322bd263e8c784b1230926261ed83df22be2496258915a91f7030caa348e189d223da453d5e50b46164433683db07be130c10e83dd2c1e1cac23582150e4a146409795ef2bca4fdc46688f311c223fc47683bf09c223dc9b188fb11aa229c3188191085a089c06993ba919b0f6c1ef84c3043a0f74b07872b08d6085439285192bde5794017801f09d2138c4fd89e3140a4d8c0928925119a045c061842d1e8525e6360873b0dd125ce04f8607053925ae2d185912a0d086e10d873092cf1a3419e47d186421f444ad4885a42e225a3e8c7d12432225a27bc4f7050a22124b1c2a721c9253607c836b05da484c93e493b833e0e1a45ed169081e45ea45dc30d1b4122ce0f680c8890715742ad8482915b090c2d885ff2802372a442c4f7005e007c1ee893b129a221445688b3117a46848dd8443239e0b1c8bc830d062622ec094903a917b14c4a6289fd298a4d8c29289f69167531405c896b116622f4295851f13124d8c4b948bd917a13dc03c8962915b221405c894d09ee01e428d88ad116622f44b1c92f12e6254e9b195d2925f08d4ade856c917b22f449748ad910a25340f4893b0b460f744568313203e40ac2218d39207d22b6442894d03da146c4569160910b0f742a585910b3e18b41ee854b0dfe22124a6c5a307ba00ac4428d390a9500ae015801f019124fe6268b848a974fcc2a5919108963e7a442c9e9110a46442248f9e919740ec80f8499206522f606888b29177453c0bd903a8a97110c2a548ad87ba0f7c8b6917522f222b40f4849d20212216220844f1f61152e2288fb089ef168c01783db09ee1d64147827d0a960c7c442913b219a0c8417d9110910b152c18f83db09ee1d6413e828f0b4600bc45d84112266430c19082fb2211152e1ed84f70eb20a1ca16827d0a9622f4b3b8885117522f62a583db09ee1d64143942d04fa0a3c45d82c1007210448b0913321860c3444b947704a922162d880390822430ca5588968a970f6c8c383dd235a13dc22184452cee0b0c7d443b98dfe0ee227bc88507b60f7c4b3894d09ee3c6c83d854b27ee27341ed91870a2222f446591a32f72243e1aa974491970a3c13e890f2265152e4b385a3005e264417d910906160b6c80f8979133d13de442894d12ce168c01783dd07be24fc844908f0a96264417d905b05b6273c4cf84f72126232c8379447005e007cabd48cb92f255822a5c885129a0f6c49f908312c6254c4b388cb0a220d4c487835504fa152c84a48cb929a41941ef908f093a232a49fc885129a258c4a98967131e24fc4cb8303060e0c2c2d1802f0b22007c46591271cea400a49fc88507b60f7c4a6895312c6263c9fb89cd0b4600bc17e8369139e0f741ef847d13aa144445e893f236e1d1411980d10c66110c222926a932f265c1ed9111005e007c4cc498f8b4600bc00f83db05f6263c888899713332664a938d48933316cca3f499787be445c24e8ff4931f168c4c889670b220f741ef830706160b6c4e7898f2056404481984f72a0e40ea4c7c99112ce0b6c4cf85a3005e0bec4bcc5a3005e164400f8675076604aa4b1c88512ce168c017859107ba0f7c7968f2912c6264417d95551dda0b6c4e784f72a0e3cba4b1cedd12f23bf4442896712c63bb418588ca92c722141ed83df27ee273479685a3005e0bf41b4896292f30f7c796888512ce168c01783db06063bb417d82fd27ee0da44e6896388fa273a4a9c03b008e3b724a6c967050609d415d82bd0a225864487c353068e0d5447589911d12275a465c34507b60f7c9fb836106be27344eb85112cd223aa463cf1b1e52110c79948adad123e42442c51107b610a4456890f11960d14971814302a6102c2fc828704fa22144cc8355118d22161ed8347117624ecb3e8039110a0952487c3db085217e446591e1131e0c7c463c3db0852232c2ee827d050e231c456846d081622ecb3e893b121e48ca49dc3dd20f642242228443244a3d5a487c745007209543d187ab242e1dbc043835912a6278c319864910e621a4411925d2a8a225c97c48cb87b610a413e828f050e231c3a2840b07ba3bf48579133228644ec832967d007617242d984450886529ca8c82332711231e1ed84290bba232c28888c711f617e450683592e35231e1ed8429115a232c2ee8511046617e474b8a0d132e1d041a794b5211522ee1ee8f1b1e52110c2228f3305863ae2456c51107b610a44568a010e8e5ab44298801247e17e4506835512f122b61ed8429115a17e47db48ad87b610a42ee88ad118e22ec28885f9140a2534319864910ea2004b6a835512e522ee1198510915b1d0c45696ad0a2122b63a183db08521774426920910de1924322862f0c660f6c1ee847508d622b4065823501ca112c2289190912f1724b60454b8b56225a288c54b137e1444b4d89cb0056007c9b180c88a975a6c4e5854b1afe26ec28880b9138624ec45d851f2a8d152e28880b9138622ec49d851b0a96551c4df45118a225a6c4e5899d137e22ec0619363121d1446288899d137e5a6c4e595730a4a26ea288c99d137e152c7d0851108da26ba2a5d69b139655cc4dd893b1176034428d854b121e089c0c880e50eea1e440e3811b12c526764e188bb1276532428d95471176))))) (q (q (q (ReplayFast.packedGroup 6 0x22ae45588bf118622a445c88b70a5a273c9ae931c9157220c06182271146277c4d889a10a5a1d14b6c48a38c62034cb8780e513724e743b94883922a2464486863101a610b41199505263920ce2a2887c8f830e5cb9247519066220a327c68511d5088e11182698b4a164c33a42418a5e25e2111c937129e088c1208901045209a41d887030df624cc49585791292384c3ff8795122d0b8e1b285f905250a6e29c936c84d309044a788ab1202094412792cd1266063c49b88d70e8a5c943ff87950a7e508a120c94f044624dc45588d70e8a5c943ff877b04a20ecc49983b51146092c120824d049e24c432780b92856038c06680cf000e2504312862105c61e8c8f39047209e415414d87c10f761d7490c826885c70944120824d049e1ee490b87510536427486a826985c609a24a0c24b049a093c85d90730b024382498c8ab126e235c3a297250ffe213c1da86f71af22514aa093631291235e49b8251049e0e4496688d71265088e4a7893704a2093c1069757126624c44a4822311af0e4c49542239256088c49b8941120208e446b88ab06a6138c920494184a2093c1069757126624dc3a2818f1f6622aa498c251049e0834bab8933041e24dc4a78745049a08f411d88d712020e5470987fb0fb2045c49583532a9a24c40c9833b06c22504a8e895093fb37c419749d38356274a2e3c5c713fa125424b8ffc93fb452480084a3226127ee3a0940c8ddf08c427185728ddb1bbc38486ec81c308b407049f78156483a4fad32b28da4cca4f9c4a5093a452a4f7c5c50b5a179a4f5c6890bb527a639d94e10795279e064920f0092506a4f1c2a9071d277629485410a6a34c24ebc39d18b927561158229044e2a024e9c251049e1b641c749cf8452089c45c45138a32144c3668556939b007c10e80d701b2061c0748182939745bc1e449af8e8a53a24cfd3452da92666117878911e1265e20b912c931f14c444449899dee103c78049698822107489f48038d0a200a48ec6331b0a5b2a48bc53524e523de31988f692271d34b0648f784c60b52479c68d068123be39f867d026a56123dec67d0f7923b68fa8f848ec708b43b147bd86a21ef2475c80310665ed2474d15d22e6459c220918091c3102c23c48d5aba2021a42ec67b10ba220a460c22f2da9200e23e95e88fd30d3c91f459f81863e7a2ccc7ff0ef6210227bc21d08d5007e00f84f68b23034c4cc43df846e5d0a1edc3a106aa200a1dcc235256100be41187f5085a5ba4993402ba70e212200fc02b003e57bcaf288c080570f6c1ef801f0986083c015960f0e3e15e446a401f80560ee42cc95e70b22007c4708a08803f164401583b90b32579c2cf891d005e007c6bf89f70a521fa2470c02b07721664af3859f005e007c47487e9825623822c8c4cb0b21168eafe87e88b230ee401585a30b22265c4f5823d0af25ccc3a5866c91c300ac1ef88cda06a408424b919a8b3f16641dc802b281e267c015940f099613344c489d28b330ee42cf84cb0056168c2c884cf0b3228122cfc3b90056168c2c889af13d6166695b866c877300ac2d185910b3e166447083b911de27ac466940f139923361dc89170b3e16642c885a311de00ac017801f07be049408b903520420f76249901c877300ac017801f0772233448988eb024a1d342368579041a4efc26888f307ba23b21dcc8cd0056503c489402b80560ee426589cb11ee272c01583b9139e25a44c4898e939f272c0158913077125a601584cb077123fe1a3943287bb0f741ef847d085a23fc4a9c4a32051229e1d18e068057168c2c895e50056229c9b1866c914f57bcaf288a6877325a401588e112a627aa015c02b0771273627489f292d325a44e5c3b912a600aa4a6c655129925a64b489f3133f26244cf49c3847207bc4dfc215030526ee04b84289183138c46049af89c227ca4cfd511139923862b485a30b22167c2cc891309c623ba46ad5e52bde2384502451186ca03ca1dcc511077223524cec73b2819263e2678a0491ef54444e948df8e8a192246ac3db07be237c46a88ff0896263c7ce48df87b60f7c47b88df088a3eec2588fac931f12c47cc48ff87b60f741ef898e91ab114422188d491ef0f6c1ef919f09624632475c4d1099a23aa46ac3db07ba0f7c7d384b11f5d2336267899c914f229c27484e111ed229e50284e311fd144628888a707b60f7c261821507ba583c39285192bde57944cf48a78a2257942d18591114e19b4af7936311aa0f6c1ef84c3042a0f74b0787250a3223342aa499f8a9a233447b88c189c223fa288c99713d614444a989168a23265c4f58511133e23024a1c627207123064e683e11182030c4a18f8b0e0627d24cfc9ef1182267c23689dc933f089c061863101a6398c07289f50ee655cc40e89e7133310b499649978b4616442cf859909c6138426f88ef13e627344c4c097267525ae744818705021af2489c4cb09a223da46fc3db07ba0f7c8dc84b1235d229e46f88a7122625a627089ea92270f741ef894313ea55cc4f384e5139a11b446089dd018610b43208f9a91bf229c4b588df1225250e4a188c127b627ba489c1af122614464b48510922700bc00f8997133204ac80548df835e00bc00f89890a220e7c4cf812b09a2133446f80f31225267e4bd84d106ca237a4cec4d111fd26264b581af1312) (ReplayFast.packedGroup 6 0x16b4a9c4489846e5eea0d2c1a50911255639d9234929308ac9684945846a5a924a0c2252c4124de1a595a692570d64a8e49198d22598a1e9c35707a5242e11295f092131cec97b48db86ae5692450c53725891f861df87e090ff1cfc43f42f38d220bca2cdc3932d751356114963a86eb0d348f4432986ae56aa0e5c329039622e426a88991189072e0e5826906ea166c9b188a0805b00b400e812891430ca44ff88998a624db22cdc2330652166a1bac1cb04d20dd44e047e9a21e00247b745e5a4ba21da194c32909ab072c9b18268865317941118899072625bc4578975046e0ca431989372daa0d1426a8955069a1fa446d897b05c6137c4b248998bca09441278269259a088c45b89a512b208cc31989372daa0d541a389408bcb270413488b903960dd69b189bd06520dd427084df138a26ac171c09705c50dd649589bc865308d4111863301a2092c1279407260a213430e92092dce0b22166c35909de5b4a14bc633135d072e0e588a9052e088c4908633121a08cc2f2429784a2093c13492cd0396242c48283931219072e0e58251049e09a496688b7119222e470987f704461d1448c8633059a063c450824b115e046c19482971fd63f34146830320bd0ca6016801d02550a5e3f3822307820944125824d049e3fa46d18feb1fbe3f3480a8ec506ea16b402d829710ad0b3616682230396232431985dd261622e2166c1cb04a2093c13492cd1231072e1118329059a089c068826904a2093c96683c1049a072c0c98909134a27b40c7855d11321d7c3fb8944913309441268193113227b24a2d72507921d041a2896714152266097813706760d7c47c45e5926e4c720e5c329059a09a4128824f259a00b400e81cb0c3a17944d28995025625d416d811b1fd517969b4822283970ca40e582690e36179444c89f88bcb17941944909844e166a44cc899044e17944ca923d12e922661348251049e4b342f289a48e371d2c5b545e5844e0b342cdd31d128a088a194c2cd04d2094412792cd134e2704b4e82270446092c12782c90c3a390c061870f0e7a0ca44e2893313190b36128824f04d24b342cd82cd1335166e1ca859a865b0c1c7ee41cb865a24340e58251049e09a4966899b0b370e644af432d839609441278269259a0cb4485839312090cb6128824f04d24b340e58395059b0e7c4ac41cb8396267c166890905362632166c99f04a2093c13492cd1292088c128824d059a428c16d832d0c6625d2196c251049a0b34851859b06ea0dcc111899f137215641e085e505aa26d43e587c904160cb438d45e5933e26e411180d11132187445485e511912266125824f2d3a0b22166c59b0446267c4dc82cb059a262c44c93150ffe09441259055044609944dc85590782082c09a832321d2272430e828f051a43fc77385ad134255724e4c2510496415488085b1049e0b2405c8747051a3b9c9a0955c931709441278269259a24344d3898a859b088c16582cd0ab20f041b989b5065526e611b822b121926d63a387431381267e48d899f044626f446289ff13470344a15499f818623120e5c1cb118a072c4de891b04a2093c13492cd1346166c111824d01865a747b082cd13fe24dc70941cb83962266128824f04d24b344d387470406267c9a0936d0186114c44c49a79336063c48649a18e8e4d040618898933f267c0c788a8933f09441278269259a2526485829b1335072e11181cb01a222e411181cb01a20a6c45441cb839618744a4890d131727043a18fb31171252614d8899846e088c4a88920839724cc2ac8251049a064c13482230782092c12782c90172072c28d93a306860cf4a6a812f068a22643af87f710f24c544da8a031389072e4a481cb121a4c4445441cb8ab20944126819304460f0411581cb0ebe1e4409787f906764c541af89b5026e23924a4c78f0fee54fc4a449518c665bc24a4d31512190ca611180d1078209441268f611eda0ca44c0459b9292166c4de891b044623144ff927124be384a2cdc9490446092c1278951117224344e080d1044e1d0c93887cb24ba1dec43480e50b3650d24a8c2230496093c11b894f11522484068863324e21f2c92e877b10d203942cd96ca929f0e5414d494984a2093c13492cd0446242c4d1899b045622dc06889a50c6649c43e58937109e1dec98a92f5038603924a2c633126d25064c58933134d24de3fe886f0ffe1dec111824b049e5b2c2cd938286f70e4c49b43798e765c9499888a8852f0de414b837a926f0d1c92a493384a209341b0896691334edc4de823111c9166e30e80b905910a5e14b889889ab094412681930b4a164c2d0859b258e259c26a4931828a5cea495c4e311c90b8e125824d05c50cae1ba832906564a0a493c4e12bbd246645c88b7072a22a2480c53326d923ae1198745133d235e11996d491874cbc451c5470e3a5022419c6c30a5610b499b470d8496093c16483910b4200a421d88a3119227844e0892101a608cc06180e526821dcc386873b103a283c22c8833085a27e2451c24b049e0b241c885a1005210ec4418833114622fc46788a9117218c4313933e9147228c48a8927121a22ae31382332e21228e0618227114618c4069970f1cc62722451c9e5190626c2441c39111560ec446188830186089c45189e513be381c4d848c3917e233c46193231151)) (q (ReplayFast.packedGroup 6 0x5c4c33645f38b62095a2b0c5610be5368e2b08da29f571584bb34ea98ac23aa2304c5610c113e6e2b093a89ccf15848464e118ac2399a50bc5612f79283e2b096d6940f1584bae49ff8ac254ea4fcc5612e6d27b62b0964c93c71584baf49e18ac25d6a4e9c5612cd5273e2b091de93971584bb649c18ac255da430c56110c126f62b095748cc3158433041098ac204224d8c56113d926ae2b09394934b158494547618ac21d82359c5610d651aee2b086ba8f5f15843d7493d8ac224f203fc56100fd1cc62b087308443158411049a384520e54bc792d489ab08a41cf975109a9265611c956b0305264e58884cb1619263682d8321209526162b085f308090df632e837c92eb138c63a495f8f4a20aca37495589c2133c63a4933adc2248626584e31635246e2f885a6922b2ba4486c4cb15c924162cb867291f300e4a4d48f5942e0d1c50d48e589961d42467c04b012e5452464c5b729d923163dc8ddc9187012c09548bf8692324a45cc04b024522de4f183b6916b12c491b48af80b22352454c4e125812296a6c8aaf072e2ac2386c3550e0b189c4aa45a189c2138c56b42699f3605242614223a4724d4a012c025115e009413481cb130a0ed44af8905044625d2134c5a1004a25d436e802504d1168601288ae8b271cdc313943484471d140e583910446159e061934286f354bc01c87a30f561e9490b876f105652e418f870c85c70d1caa640258b26169433982e3004a11e2171c5a50b2619d42b382e30bf2009449981cb076a072c1c8853106f24db44d5898d11ca138c9764567804a27fc46281cb0722088c2b385a1137a030c4d14567844618cc0e58391140e189cb9889bc86f3088c125824d068a0a4c03c83790692265445a81c913250de611188a511f223d40e4c0d11f4d00960e4846d039616942c980252a0e579a012c74d03960b04012824b049a007404c856705261abc38294092d3a0de2382c1cb0b4a164ca83456783960b042d285930d620afca8383788a5f189cb7743798b4a164c33a81c90e9a15e4109856703961bd4398845f10f907260e5839104460de431981c90a5e034445487052e6250ac229936c915308d40688743104a20743be884710d203942b8845328691c16297837913624c3c0e482230e861c144399435088e112caa348838a7223ea382c223136208d4068877b01ca1d0c427857108924c3a297c8b9117e072411183790c66072c1c8936d262a08dcb7887ff1046111c9cb4269844618cc0e58391130a257c3139730839309a40e481cb0a5e0ed448a45a183960ed448d452f844614bc0688379039218cc0e583910b4224343a2973128565c943ff882308964c3a297c1c906f2072c454852f076a233a297c8b90e6e088c31988af0a5e1ff443786272d9514be0e5839104a209341e593ed068a0d1c45292c7116907261bc852f0e0a22fc45b818f0446072c1c889cf117222bc3a283cf02361ffc3ca882303911c1611180d106f2072c1c88705018650aa386c5e71c22021a382c1cb057e0b040d7870d137914be1bc89d3035e220c0e5437986f214bc49089c113fe168450781cb0c6b0e4448045a1876a072a297c37913fe072c1c8829b13810de62d08635141e24840e58391076e27044e9873b06f214bc4fc46358e9627842d0892103960ec44d289751382063c31a92b30e0a5a7438646359192248411382230c6a072c1c888f906a6272caaf87ff0ef6208ca3e884126b204dc09a80810bd514be3fc86c10a5e4d2a419c40d1f5516862d0802903960ed421d83af119227844d28a0f13821f043ff87f5118620cc4fc508b93920602827c5b70ce917ce03995648bdb17cc2f685a6a08f030c926501d8e6e0d54373937329c540060d586d92822123c1c54feb8a6e49a27f4caed03e13f7e11c92b503dd3f764b7885310025cf22e9c5610ba53ede06c80309f6708140b64fb1818e03143764fad8e06196cae192a49f4f08d495e4fa18b6e196c35c86729f3713049e1868f05f53dbe108806524ad0b5e31a82d69e5f090ca3c4f0182320d4c26881372b9e0f22773c4cb2da1396e29b93ea9c0f08b404092fd2c8537c61da81f68bd7566c44b45e98076512402e880d0ea61dc442f808709d251122bdc5eb0af617a2133c03704cd368e2e897388ea31d444014d8586aa58c4a19401f803e44126bfc01f2d4d03a600f80e89163007c4584d79803e5e926b6c01f2ef9313600f97a09897007cbc441a9803e06a2135c01f04d52bb600f8aec8d93007c3644bd5803e5d3a5c2c01f26b52dae00f976e941b007c8fc4a0b803e465a504c01f17a9281600f95489403007cab449fd803e4d9a4f6c01f27551d8600f87608d77007c35d4189803e06220fcc01f03f1279600f925293bf007c90249c9803e480a376c01f240d00c600f80308b4f007c2d344d98bc61362372c3a327a64dcc376402f8a5618c431387370d8200bc44786e4938b0e6c9e449b989c6564a4dac7fb0fee1f7c3f389fc9357239408b890c934f112c22890be934314cc374421b8432086a4a0c4e31281267e39b8c4a933708cc1e847c18e761f02120c3a30481245e115891691bf18cc46f48b3809222ca4c5c2311ad90fb603a83ec8acb1594bc942dd846e490209cc13905b924ae3a0892a9233169448c42f38b4a0bca4b7c7472d5925962ea8e5a92b3) (q (ReplayFast.packedGroup 6 0x53d6a7a9486ab57530cbcf9486aa33131c26081491d3d53d6bcf94f4a39b1d24a8c51b1853e00c287fd1cd2342103c8d84e5f8b3a397a80ad01506260c1c7fb5015a1fe0c2c80a5515841e07ba487c4cf121d268639c89a0937308c44dc49cd84222732477c35111dd374e1178dd284d7072c13553bf843e4efa0b5c35702d5136639e84d8a3371994a8a49658c6e466a454c73f115101ce0398964834b1b440d255a7812a023cad2c0250061174e13185d287f30fe4b9d43f18e6e0fc2041c245010539560cf8e549ba718cc6e9559b848e5dd29fac73f27e93f7626e8fdca69b0e6c9a64a0984725cd217ac2511411068e0d182f4ab2708e495f9228aaf33f8418590a4aaef55dcabc83a107462d9a490c4df1241561619f962913bd51dea3b824d067555eeb3a8b92aaf3315c1d28b8eaaef2f04679839f190955d639a968c970b58a45c2531986a62c8a968d319068e597257cc4152259271e4e392d0917f22fcaba8ae9068e2be2abac34d06a630d2578c34715e12bd6a1e834706a62bd28a2c44322890bd60e582f5071955ce0838220aaa33bd42288f0296ff2dfcaa88c57073232daaa8d551073e311a5bfcb8f2aa22dfaab4c22f07424dd639d937498ff31fc0e65565aac24044837830b21f9557e7ab844b2111557639a86a4993b327468a55499576139c5ce553f8732323265ed69312f50bd615082f50715275e4eb8c3c8b37166c65e4f2b9706339a75fc6ed09893ade7958eb708863afa795c451088a3caaa9dc0b1054954e65af8c4f0746319aa93c1091f3514de29b8539172900ae39c802b0ae15476345944c9cd739ac398551997aa1bc4398551587020be2059c0b30871544639f96271151541e4f08c8aaa0b1c9c383535d8e820f2a2e9c27f0ba522b61eb88aca4c349849ae4f01845e3c02a74c215016e277a945c02701664a2aa70c38d0346480c1c446c58d8a06ea945c9a52515281e50397690b4d53660228f38a9931a4c2ed54c587860882a5ac1cb003d52ae08e83e12dc9529e02689c0a82f00e4a0b4bbb8a3a2eeaa4dc59508114b9e2c592e6a8db51b450651ed939200c403f8182a16b017402d90b49f1b47b47c653eb87860e0c9f551ed889647b2a48d12b1ef2114488f547f8b9a1a62a3ec8a5158132866508b2315ea0d3c584529b8d160542650d29b069a0d646505479845a28eaa3bc695067d4d1e34a9346a7cb12ec3984487aaf2121c9f2546f8dae1b4c2f6546d809a0612355c73d0d555116aff8aa902362b0aa19c5b70dea27e299fc38f0da64cfa984cb9316ba0d2c5b84fa99d724c247d451bf888246faa00c6d30dae22c2848d09120914fce392861b0d294fae11093bf8206480a9dbc6d92b5d4d0e3448272a64700849914cc193c64a8264eccc1193a4d0c63153aba5ba202e4058806a753158420353a5804e036a9cec9e10ce6162c34c53958ba6273a9c4d49105f521c633e8870a70f16b43c053678d2a1cc29aec1db10f94d6e2038758a3a33ccc8d2841d23a14d2e3a489ca84d348e413448bf98ae22fc5884e6b9cd61a4c2d35235a46a33c29a2c67d069656a2842ca5b142a0d3452b483390663e642098fa2906710644195075a10a41d4209907ea10b10642069084a5ef4bdc67b49939326138c2688ce4a5a3324c9688cf0a687080468953418462286a99fc6d70b4d3b4e9768ed302be3cca99dd4c310f93d36b4390309e873d047a684431e854cde6d184048d2b1a5434885a6a65f19f457b532d8c2a1cc247ec8fd13154c9e35886b70e613aa611c8ea8a12b425483d840f21053b7676e9095083a41ea991c02702a105ae274811902d5424e83d8fd5094a424a7e5d06120ce12947e55319991e0d2c66c52d186a22c42762cec502c64b4225fc073097d3bce779911f0836449a985c0ad01b54bf611c81ee97c32f841a68ad6a2d745ac8b2841322b545ae206841922d53efe81a9179094a40427cfcfbf2c823e7a97bcc9906a22c5a976c16302b640fa762cec502be3c32968c15b20214b1677996cf224d144e289854ea583277c11052bd842e08440f9529183c60764110528b82a20882935c2391ed10bd617a85a6a4bf1bdc4f0525593c2169a0bec17d02ea0882929caed0441493607f8030a483490450a811b1421490608b8119145d48f6a7982f9028e484a914c9c9245148d61a58c92a4670d3c4bd451583521452912c0b70061379e150861a910b0c7c44241ff9bce57640ff521391e60d042e685fa9863314c572834d1861481e37684c2a40b02cc057886086ff0dfc1c182c8a407198417d50f186160c4487841a7834e068c01844bf897e4e928b4cf0d082245a28c6c04d02e205dc4f6918d019207444d251f9816610f28f4c5b51bd147861e281430441477e1b1868d0bf251328d7c0d708ed25ae1b2874d047a1a340a1896aa35b536cb51519b88661b54bc5846aa32f138c08c83530e8e0e7cadb518d804a27b402689fd019146063a585450af1141e25d85050a0e3ef639885611f7945ce2a09290a2bb08f40a28182a293117496e407180e201b4110510fab12123a882c027025143a64e090e583a20882870c4c72e764c6286ac4c5250a052409450cd816208820e7c22906a6073a85fc3650309427634586bca11b10942634ed5a11a3b540b1815d1f953b5676a815f1d814236b6e8edc8cdb) (ReplayFast.packedGroup 6 0x3edaae9c6092de61cc25bcc39316f13efe50284729c2355cc7084e7dada63204b9f8bd09c430f747df42139c4239f4af486b70582072c37f847316d65744109857908f139f671086b70d720a34af484290b760b040e586290dfe007cae982130af25cd2710c5bb27c2514413c86710ce61bdc32b8e2108f215e4107823d06860d9a710c5bb0ce6195c2cb86710dee1bc4314828f28a20a3416081cb057a0b0c21496f324be4d9c2b2821b04260034362836703ea388492191d51cf932966528cab0d0a34b2b75d6eb29b934a627284cd1a5153261fe94c8aee713342738ae4aedf0034008841b0832358abb6cba1099e2e62b73d5432dcd5da6bb38180834b069417b490d89c62432bb3c1e103aa0882bb1d723100d5d7e1478428a20b006488255c383265c8c9fb53e5a55a14149f295c2aebb02dc376522587ee119422e9224aeb719949f4438584420e14b43575193be0d0aa4fc6cd293d5d3e17b8fab05f255cc233962eab87278c9534ccdab860e6e1cd83a107263332ba3c145098a5cde38f9736ae8b201c8fe574395ba2bbc1cb8adeab87597462b4663a9b65a8c1c483870cc6570ab9fc6332ddd5cf6292853f176d5ce65e08527176d5cd6b9a8428ae6f1c943958e6aae6b0fd423a57338cee0bec09f8180ae475a8ca6d9248ae370f04bd857138186038ab88cf3f088a403290ad215112d5c3e392872b0e5a39aa8fcc60d23f15316a6282faa35b46b4a2a56b39b46169a8e2c44508a24712b53c97b15c60d646285591979230041ab8ac89f5f127422184511f5d49de93b8f2108a63ad26e0c301061a3702866d0cd1fbd4b466258518a5535acc67b4ca99a260d5466a4c35995225ec62b834f186926ae39f95910e7e1a8a4cbc9ab1dee265a91ac4330a9d339e11e971c994f329c1a38ce6930b1584110898501ae00c2654d235068e0d5465446958d2a4cca660c3c319824d4a866c0c7018a27249544f9f8a6a5422617d2d1185d3af605690cc985f25ec617834f189d265e4d596a691eb03fc4ff47a791ea4212200c401080616543d349899f3e262475e84191d69262620d841f1f4525a64cb896913115ab657c80d99dfa0364899543d8d125ab257ad43d15ea2c241a48c8eadeb49148a256e788c20882b2fcdc3060e380a958c081046a4ac44c554e9af3e153298cd32d248901de0a680769e3b114478e4a87a9d2597c98c897a81b3104489d407781b201da1ffc3ff150e28caa9cd1172a715a66aa88eb0a9d35a6466c4997a26e265c77a5163843a53a28a3c0af04412ce68a3916316722c428b1c35706a633c28abd6e71f133e24227845122ad3e267c4844d1f0904ee09d84b69f273e4c7c5916708a6458a8a3c97b18ae0d645744b3986aa2ce28a2d1472dea11348a25147a272455c2209146ae0b089c5124af7868e2bdab0ad4612c292e1606380c517095bd689a8447225d5ba64f680c8adcf44e489a84531ef55b9606491eeadc3278c2455609ac12032277bc2a10b4d2be677b8af91de945a68b49160ac1302ac151861a8aa74edc2a9495592aa25eaa3ec97b09c213a457448a5914a51f458b8395160d3f662368fd8aadb5824ab6464b828a39ac325872b2f5a27c278ac41f1e294e7637a939d0e6112fe25f846aadbb173c23556d9803204aab6bc24f2d19087e109821f030d4b3e10892cead9f173c9d456c9937a169ab60c32122115aee34a8340aadb5624200956d0baa0d02b56c68b080d46ee22191baad4f4e2c2d356a58e62368c34c569d8d2a0cf22f6c5ed0c2f184c30b87aead3713a44bd5695a5ba10a2b49c3f308e95a3635a86af2d193bde20d840d1ded5a3635d89e1209d5a263199304ad0f55cc17e5677a9b64912b3ac2fb247249b2b35d6d507a259a6b3f8d34977727742998bbaacbb311c1cb8c84a22f597466d83a5170d40d607780f1222d233680f907b061644221eed035119a12841ee46db8d6e278436d4fbf9f7e4582b31c4511e9159761d0839f174549d693a84068a43336c66a852119a559369db82a92f3d0e6e65b839b19e550bea17972318cd242629e8908965f132c2718b2eac8334ac2688b3aac7758ec26784d1162958ee67384e916191b6e36d9326ac63219c94355d3aba617448e655d18c525742838d01520e13f367e684a320d949d693a8da2a6cf1bdc3789366aa2b0854a8a41e583ca076c110562783521462b10c1cb03ce5e1a9f9c72b27e5583e0189573820655ca84ac07f025141d683a9094ab6f1d343a586709adf1d346b751f5a3de3dfe7aa83111e8523b68fa88ed2b6e11047bf5007a27e5a527a6d00720d20c2c8794f439e863d3422584512035135e6408aeb09ae31da9c8c5ad2722479ab06d32d086d57feb41865d298b041c08194c505f157f6996843c887f3a7c28180271b6210faaf8c6752bdf58bc4f0532d8c224cb2a86d21b0c8527bea8689eeabd336c4bca4e4586b258b24bac4d112e9281e2c58e448c97192c50355e597124e5c5a455df9aea57662288e34ab6f47d47bd513fab6e44dc206913eab6f104c20c912ca157011cadb4f5d9eba002485553798e264de2a41c45d2906561a9b3c3c526cd574e3348d7eaba318ac8e655cfac9e10ec21c86d5264d56f62a481f69d470e0c75182fea71f4e3cb7a8b36a71f13449c754d980825362adbc03f00863d02ad7c19f2a75)))) (q (q (ReplayFast.packedGroup 6 0x58a419e865d0b4d5366300829ca69b42aca6c51fb89be4d326c9d6cd11bd2bde57b8ae49b033a146c98d80a3af3f048eb4e2f9aea113c717514ba3f644d48a58495229d54163909504ac07510cb2f4fc19f82580c8d257d3a416038a7e0c44f089a3f0298bc5cf08464c5a74fc1091d3d5f2e2a39408aa470edc2aa93530eae4eda694c08b24f5341668284df1a5146b601c9522a21f443c8d657c387fa131a792c41b1e49043610b810caf5b0efc1dd8c8e9e4b1034792577da41e489ca045251844e030c0e351b9aefa2ba41178c56a33f12142aa4fbb9f76467c22291b8a323111c8c845d18ba24942bbec231046e2b7a778c54b1d6e05747a146999d5e0024778465f8976175432f8698aeeb27f40c14ca7986a25542708ca6aebb13944bd54e9876653a2b9ccc670c4e3192b88c28f03095c1638886a490e3139443856bb9f1a0c348f756b3a89a19d2b48d04f0de61ebab45d539254a41c2961cda3080d3b7e20d84191dbd41c6bba8b79a0e20e7c5bc4f17a94a322a75bceb71e2d1aae96186aa849b093403a8030ab1f44d44f99004a937335cb688d10a75f098c13f971d256a273a919c451105924162c58904a3a714d44a451bf8cba041a838d691170d405639193ae99570d1c1aa8caa986f48cc61b4e05889a46fa285d0151c0a41c2059c50b016547168e2844b23293b5e76b841f20fd3f1e010949a9f1b3e34ac74fc3a3a63e8c7e3844d1f85474eb4591ab089e474ab45c45308a2469aab9c219042e55ccb41565fa6560a4aae8cc5911123202abdc5e31ca102c6110957301610e3e10a83b7071e093c14f89c8a2374264821830b22354d062449340a65f1224997822d1501043610e810d1f6d55a61129704a65f12249a08b109fcf19ec9974f4ba08a11447a54f3b9fce114479d502d889a110c8164f179e423c5c2258eb484d34f0c13442598f5a09629a0c2352681480ebe5920283a71824b59412383a6048a8b7d16f1561544624d91308aa7154c1db5483858216d29b3c08d2115479610a92a49fa7174c13941a3804e068c1524dc5892a3f4a699c3a11845331ebf48c569607331c2688b029a5b5f4c4bd4cb38a6214f464245b5842616d2652c4e1099e2ec25c5cb8b073232ca53bc6ff2bd10de62d6837892af0bbc8f248e5a29e3e0c22791328e5f58fcb45812d12ad16d6a4185bb05860ab40128dc50c521cbc2ee827d052216d432e927f2d3a196c6e286f70de251442dd861d004a4d9c56d90df2f5a087c325927b186a497c0968531046a18bc9808ca5113634b453b8cab11ca34ca9b3c65b1b8a514447696eb08be55a2397c2bd004a520c6e295110526025404b862928a216ec16182ad0e5e5aec56d88ec8e5f520c6e282bd004a544414980970c5216ec9b3872f08be5df29b3cdc50b7600949b38adb2ad33714a2885bb0ce6196c92f91fb1c5d544637b86f10c5216ec131827b04fe07e4abd4df58b5a37d42f354c9999a138c4eb54838bf2442ca1f80252ba257a2698d7112015149629885250a7a34c2751d4712f8537066e0965e816302c47515433884a520a477c4e111dd18e631c94c8a6731d3484e524d84a24932195c3bd065548f632e923c890f163c2435261844e4ce20ebc1d724c143a637d943291fb13b447e501d809a43a2336c5b70cd936961d0901c8bd3104c2f44d798b7635e2667c3532ad1332e270951097772eecb9c4a77999e332c6d28a7692371a3c95645b58b6a246ab5dd1632d752f865f08c00a253085410e975c83833fec0e181c11e793fee7fd9129037e3de2bf8c0ff0cee5d6c17b410785f60be40839296a3f309e40c95147a3f2451c4ab57efa9fa19dc0a18e668ec3098c13f8760afab3edc23a5793afaa25ea73ece7d17925e4c62b57ed81265fae0468030ae1f1c7cb874ca78996329abf4c23514b5560629c9580ac0b08d4b0257e781864e0abf2d46123b15f8e13e97e1a5be09cabefc0c316915f7619e833b0e3e5af2bedc2fb03460be2becc42908da1022bebc05113815d8ebb19048afab56441ac8ac2afa72d741ac8aaaafa331641ac8aeaaf9f55cc17b57cd978625eaaa7cb3f157a0e8c589533d8e264cf2a68c19d016d523682387fea40f1d0c67a51e5a3ca00c2621cc432a9e314a3a8cc3d18aa30b43a88c52a1ab1a3c86a516b8202481a45ed16b117a45820efc1df03a62692871c03f291921463dc921710a2438ca68909eaf970f0c17b57c9a0460c2c88657c7847607ba739c00d002210642068e72af8b285c0f749fb81a227eabe1c02528c235b2888d10908224442775c40f1dd5088e11182f8af8301bc06d57bf8e7a2012bdec6f10dee27e2bddc71326015ec63198bd08c8f1cf432346a78e7e1a9abd6c6ff256d4e9692189c1274a04aa9f2c9e327c95e9611d953b83ea4a54a9d57a18aea1824316429986d60a62760c03b008a3b02bc9d68918b15e3e02982f4af17397c50385bb2f065ad42355789818a031c0185787818a031c11c89fd21155df637b977babde19cabbacc3f189e0e545af573d8a625cf2b4ac217042207baae9c46508510d0e882812913be03fc1a1557baba610a210dc333066a0e1410d8220a1af335c68c83a3173d36261f1954497872f0cabd4b0788da5a524ebd0d707260e84583459b93ae362449f859a93af24fc4eb8d88ae6b18cc42d4fb781ae) (q (ReplayFast.packedGroup 6 0x25d457445ab93260e4c58145658df2152409d85b5076a4d8c8fe91ef2326552c2b297268917441495f42f3a48a0b2209dc13b076a2b6c334866b05e6165436597db07661d242da87070a365b1c9b188bf03c2072c24585ab0c2220b405c81e9057606ec398868b2aca264c1a9936d07262bc2416c2f326c60ed42da813b15b619ac33486cb0b2a5f6c3a4870703960784b63851b0766122c2d5954b05920a1441687d308e920b609d8adb0e9216d41da82f30d965fe23e9c45d085116ae0e585ab1f1a0c3423a8f55140a0a9c30d45ab83960aac30d8a0508e9122e45f934115f649a4423883d24ba16ac215848a8b5716ac61e93e718a916ae2d593e70f0330ac1a68adc8b5730cc1a68ae68917421457d88bf26822b6c23a909d140a30c430d829524e22f1c6438bce85e704ec56d81e1076a19ac0e581f928990b5ebc9959106aa0d4c56b4257970a47dc1a0413b83c2513c1da9363167204ec9fc91fd09c2138cb7c97632b124f0c5938ad7052a098c1f182d72e064d6209dd36316720f142da81e1076a072c179813b100e122c12b80b9018a57144ef853107c22a1c2d580792b4e24bc0cd80cb252208848e381dd29c916aea62842925ba4524ae99291091b46ec8e742578276201c24582f30b6a0784246812929de4f34138827b1c82095a246c8070916158c1e285b5076a072c44d8df0891716d40f08017018e097c245804b012a4a4c6f8448b852609c412bc25726b62a1a12bd1d50a9504ee2da83b502760064063825f0592095c24596a30a92475a245c3b320920a942ce92a684af097c06383b500a656f4a8a827b2d460cea09dc3b52882122c12b813b2aca49240859723091e0a7cac4824d2785095e0f08257259104ee4bd85b52882122c179936316720ed42d5813b202245f42289325094a110c7c8917928ca45b2245c2610f021f4c245848d004e24623e9c5490cb219ca3c0c3b52ec6412415795bd2d4516ae84982578a925a8c824971482771a7c2d59363237211ec36e81af04ae1ea4be887f307560eb4298926906d20d644259249106a20bc82484a915ca04ec3c042f3a6c62ce42ac85b503c20ed436e81af2346469472c91612dbe1f4c1799441203e0c3c8dc897b0e7e1a7c32d86730b7a41ecbe882570c7a572c3d488470fe6497442b83ab2f2657141b892708fa70ed48b085b526c62ce4063825f059241ec14a93412b8a0c34bc9897b2fa2572c989927085e7201c2b181e10b6a4694b6f83b522c24d8c59c81af0fa60bcc2eb851d061a31546398ae71fba25ea3e9d19922c22ce436e82f320f60c3412b91b912f61eac3d4873f0f061fcc41683ad008603c41ac811c85e7458418f86dd04c21f4c720910505e619ca3e9d199203e0c3c33987d30cba44223e9c95b0fa61fc41d5836b12c5226e81c845108862a9424e902b11361ab2552cfb9236e226e06281d903c650a496048599b8a511a27cc65d2fde53ba0f0c287076a5fec2da81e109f247dc6f893a30bf20a3c13e83410f6e0ecc992953a83c30ed42da84f90cae5fec2fc85b70a9219cc992865d0766530ca2f81e08caf0a1c16441e1aff616dc27c83b5039617c44f285b526c60a1c2fc85b70ce6195c99285f105920a3c148827d034658a442c81e10252495c2a589552d763d5242ccfdf15b647ba27cc28f076a16d427c93a304fa2e1442c97fb0bf2226c2ce8659248a5b3244dc3b50b6e072cbfd85f11136169a51fc0e52dfe4cba44dd7fb0bf24c9242cc3b52ff603140638097039608e41478a0c89f3031406383b5039607a40f184f913925c6227cc2ab12fe09f414785490a3602e4bfd85f90bba4d8c27c8679170a2164552885909121c5c51f889b160a271c27496c29137539c44d4a3f9e6207fcb61489b947e1384b6148598e2e216433e8a6d1926539c64a4859950a33d4a738cf089f34d8c27c95b110b22a146008cf51a9e33c242cd67f11361a8c5fe8ceb196e33bc43d83c10c66156c363885889f34d8c2448aa511362c1427484f8960b28945698b372ffe4e0a552d36309122a94b168b05166a2cf4514876515ad2a9669a9553154a308407297ffa4ca237ab16d62d11115ff624483d091374d0444d57fb9e2e1d242da83b50b6e072c2f789e52ff34a4c38357f78cd222c22dac3b526c616d423c56c98df21bcc4f096c8afeb1d043525063a0c6110c835553b83ee0b24a9d82a50472441292ac9050b7a4952bb0ca5b0232286ab83c97b02322c52b66cadb228955ee38389050b7a2792816d761205a4084223901aa98b0aec1494ff19fe2110c7f654b7a90611ca03bc07708e55046b838366a0f318c4b6644bf843a12fa10dc21b2989371683c84a31b8941e683c84971f9d4f4691c941127a14c0e0c89302a537272c94d540583fa3adc20a841b230a112c7cc539d885a1dcc40e930ea61b55ec46b4e07909a081498649b9826a0d244dc44f986b252da1bbd39d0ce1066606886331c0d05b61ac873d0cf6137431980d1045a0f0409b855d2d2e4f7c3fd87ff0fee1e1c41a820b10ae05b4a0280a109f203dc1bb807b00fa0662bf9c68d12254ffe39b862727fd14be318852eae9b08b404084f10e820d64ba6940cafd34b442aa56cd81a608b41ac96972b335bbc3ff877b104656640725639ac72266aa84cd112a12335ab2fd363024d533621194ccac53) (ReplayFast.packedGroup 6 0x9415590e701460afc8b290c7035e07a40ec81e3204626940218d8d0be6372c88681530f461eac32e87b90f06536408e836901d60bfc01880a523c1431e15f91650b620aac87380a3001a17fca3085f3231a408c8d180431b1a372c88687a30cba1ee43b394d9092e0da48ce82ff002a3a5c8de45f3857e459415590e7001a3fa413d840b084a468c14690c7231617cc3d187b90ea6536445a836b233a443c88644bd9f6a110c22391c1097a408ca309452897b470483f85b11f6a110c78f80391b961e8c3b387531f6a110c78f84472346125c8ce91f7001a0324a30809b014e512c90d91bd095e14142bb96e9029e12f49ca918b218e105491b51c1a0fe3ed422184470bfe07a40f6902322ca0aac87380a31b1a44348d184972e4646728dec5ff0a9e13d46be8430a34f0afc8b244479f6a110c22391a6a0ff3ed4225844320fe0aec7d15195a4da201c17d4fb58c3a46548e28fb4a32b465422691bd238148561428184a37b465480e91bd205d0056a30944b002a279e0a289ed13cd47de2ba86f90aad47ae0ad8aaaa37b128c8de501d83d25f92243c59d090d2b9610c901c905b072c5724729807620b2294c52926050e163948384a31b08648c6493d843224f2552c72b154912fe39584be82770d1409d47658d265f0a2c4c20d2ae5147e9978569268113ee1159568848b5504423925d24e2147caa3884d10de1d0ca1a87651bba484431086330c9216a443b82450b8a1eec90c80d11f4e52e41e08559109e216c340844b107a13ec1ec8588a1cb077410c90e4a3bb08dcb024373af8a07d2195c3730655473e91f966aa39b16dcb4643438b6e48f2016c02d0685471e2c1978a932f072c4cb45a587865382243c5a5090d0e16332838491970f7446551bb8b6e5b5a8dcd21529f146de3a686bd1ade4d0a4a2c0b9128946662a383af200145e6360957494df0d1c537484581a6064421692510f1e207441e84590e2621128b6ce0726d53fee06880c3031e4982261c225044e08a450d41c183823fec7c281bd2009101626284c30baa10120e7c22f073e5bdc0e75163812e5e9a689cd130e7e1d0466a4d139a261d1c66c4f9b846a4d8451f4e3da512442c30d4dbfa8ca140c2ce9429092255c40844d4b85225c42445cd030c4e341a431c28d22b91d8e20f8863253a11ba396c0ab004a01247518fe913924a42136c05d007246b48f3888b2f721cb411687a30e7a36fcbbc40858072531c3d2882b0b5a171420e8e3d010a13a4a9240858b8a016c01c94c70f46485c13687a510561eac3b785ad083a38f4042950f2a4a1cf43b1422388ba352a0d2d23904464d4c0d246fd8c1a140cabf9193004e12447cd858f0dfa37a2264d601297a11ac39284c8a02b275cba14fe994e251cc03280672521082610493b703d61552746c217042207c2705d2dd06790ceeb1296dd0bf5052e0a5833a9b2f574c23c4d4d9fd20e1a391d3a32a0a1aea10cc2bb22c61c8c10c86b91e2d08668b187231a9a0afc10c4d4d82f6525c70542198022003405c8d970b660f143db827f04325dbc24f84951d1a054ca928d5f1a9a07a4b454723809a1c8ca1f82bf058640540f49220a02b405433847238522087c6d592271b56458c39184792812483a8b1c0b9081609fc0068d970b66004424f84951d1a054c04b95251ab252bc6af4e8d809a54dca208e8ca13b0fec3384207840e52e27f9c97b18760d3c62e4fe98786083410b819f2fad3f7613886949f730144a7f85bd29de487403893e09cf316ecbde4e59804a5e1a0bac239004a024c046817503ca3fa269ac239004a4bf48e197ed250133be11c802503e607dc94080a703360124bf54ceb85220612038c23900e20d9461881829867371418883031fda12547f94c31847200941d79485257e031c4e44b85af4e050411c80252f0e5212038c3650242047c0cf83c3047201c43698b8510c202941d791ea970b2e148f983af16692e1611c83c3033e047c090829f0da700944d88a0c80e3067c0f580710da61edc1c546d387861c9c94486d32d212cd60cf97f1070d01c6090811f033e0f0c11c80251d1247cc8f080711f6e4c2c140928927d119867db84768b97185cb6b84630b95048e07e81228437198410d41a983521242582d10b23992c0e1289489016a583a578c03f13dd2b960d392968dd714f43754aa58e3e0cd4901485d89ca4c323e2c5e301a2491ca4c87c48d8f0ef429486c70ab621724b1c4e105b9257e05c82950591256eb9b84c0925f084410e81829233458c9f9834091370fb4995482d883611ba396c5ad2a5e105c4af46118b5a105c02e91ac8b5749240c945658f7e1fcc1d543fb827616d41fd96190b6a04ec1fd85652266454c226914f0a9220b22b2c1e123ba0ed40e5951d2c32031c0628485a64a19cc0fc865b1d7d0fee09d85b503c20ed40e593630aca02e406380c50c223ec4a8e83fb0a36152499293f928fa56c492291230726121439692911e6211d41f995d304d201e41d988890b5629d2242d36324b611d21fdc1cb2746581c75f83fb090a4c94b7a43fb80620fec23c46118c221c7c1da85b52746159409d96c7105b5c540f485c68c2307849b1944d23f916ae73c88d68acb04ec2da9157027616d40f083b526c6146c3798565289a19ac334910b26961a2c34497db13260ecca4888890b56))) (q (ReplayFast.packedGroup 6 0x5b224adc00512b53eae00292c28437001410d4e9f800a3a7a7b4c0052ef53cfe00294a69e0f0014beb4ea9800a5da274dc0052d213a4600297ce83a700140e940b1800a02c2742c005228d0dce00283729d030014bd04e73800a4f92735c0052ecd393600297469c9300149d24e11800a3842723c0052e9d38ce00296e69c5f0014b704e2b800a4c62713c0052521261600289849c4b001493a464b800a192a70ec0052d491b6e00286da9c3700148e64e19800a5a1a701c0052d9d37fe00291ba8c2f001430b4dfd800a57f20f2c00503c937be002932c9bb30014b064dd7800a57ba6eac0052b9d373e00295269b9b00147354dcb800a47b26e1c00521d1370600293a89b47001499b4d9b800a4c9a6c8c00524bd3606002926a8a0f00142834d77800a3ef22b0c0050ac135d60028da29ae700147d54bbb800a3aa250bc005142d283e0028a0e93ff00144ff49f9800a27e24f6c00513d9278600289e093a700144e949cf800a273a4e0c00513812ca60028f6890c3001443049bd800a26f2084c005021126c600289b0934b00144d246b3800a1aca35dc0050d751ebe00287ae80ff001403f4731800a1cc2110c005044124ce49984e7099a2ca22f6d11f224e1254892424f800a093c2f649dd93ba2eea6b8d2a113c70014b1789e29acb0c0c1888ff71fda103c7f74d6386060c447fb4d5f845a4dba6acc1072599355600c921e9a8f0844b844d43a5b60d8cba48d6f05e2413a6a0c23d08163bf40c39201028244cc20e841122a2510c89d4d31800a1d34205808b05224a2499c92c3200d034e119863101a6566446b4ca1800a08e49294c99800a061404891ec9857467c2624b7580360bbcac24977800a57c2200c45d080125ceb2b8bc891eb0094ac9426b847209aa478c24f23611fbe002871f0e4a1cac1c688f480070dac18385b10dc618041d587ef0fe61ee43d4829d0006372a3adc31300861d6a12ec30704b922d68b488b5082a103478248b5a2b6106c783479d8f3a402a3ead22d29751e763ce90108f9f0014a83479d800a1e7480b849508a21134221900f1e7e404c6df900c89bb5124a4a84dd29591e761618f3f2016113c6988e3520251e261868301061e3f220bfc08b02fd1b1657783a3155516162c286c5185a0e8c61d46c5874a0e7c64c458596e22d641d08b74898708b43c493d4878b45841e1c45122f90de61e09734840f17141034321811602440d3427facee0b22126d091049909962888478843f00e420f89ee843325dc47841bb89865adc8b740418cfa1a9a008c39914e5003604580910061001610f8265000a358c142800d037608646c8400d843e001400680b900823a02002c01104ca0014146827f0582359213fd26100220de413281bb04320a346a0401186f200441908011001a5764020c2c10009004600282c106f21b141bc821f078a30ac04b800d008209fc2e284511d0a11cc6ec845d002239cc350939086f30ae40024265800a0ae4362800d043e0014132807918560b0491e827f083a0ba62e2829980b60de2132c0b905823a02002c00d043e0f0c45a82ad000a084c16182ad1b8638cc6f78e1d1aea011ca6387a30f721d4c3e7948304ca515c71584950021099604e827f1c0637041b5829912e60a74713858505d211cc132845708ba389420787d4864306ec10c8d74800b22d410f8e4d001a32847238dd7008e479c3d187cf000a087c00694571d2252843ce4005861a37f41a2827f1c320014190836b0b0a0ba2650c8b507860034362827f0b8a010400886a10832111422793911baa38d46e743c5843e50fc1e28ada9857087ca4e48b5857a0f0e0068ca128760a0c15382bb04fe0f0c1e288b51aee35cc6b88c2b1ae922d615382bb116930ae180836b064230aa45ac3c3078a577c2288e491bfe386c45a830106d630aa650c6c5078602e416494871b0122d613f8d9b1c351b1636282190375087e143828f1a86003413f83c51b860a446a38d550022087c394841b0ed232843a992170846373444b88b506423a6a6aacd430522351c1478dc3001a0f142fc8d5524422bd26aac291051e087a6a1d1f104a61b147178291001a00447da849f092a350c6af8d59286e11142818d549c6b18344324e2f851e003413f85b3008e49848f387ab0ede38bc92d8e349c5f00342d9827f008e47c48f387ab0ede00443948e2f088a1bfc8f48e26a4c31144006525b8e52004291ec4511bb1488620d8010a3e302e410c82870375471637986f90ba51fc64de86bc8eff1fc43bf51c1883e099a8dec0ab08ba032423897b70871469e22e924ea33b140ca6150c786d6028ca6c507f8b8a020a0cdc19b0a1e499c8f84fb5801a128c0084d3ba3de3adc0ad8f428c13062c94b45f38c660b52223c7092e0900062e184472722217c0009596888f170c20985e685db169c4f286090e0d0ace7da844308963e8c019cfb5088641fc22384bd003600cc02690230be6012478f85b10bfe372c3d187ab0f721f3c3c190c7221a03bc15982ed023a06bc15590e70146363469d916485db05748d142b3a21a0da4176927d0caa439c8ce921b05665e7a863c4bd006641fc2d88fb50886006c02690230be6372c3d187b929e60da493e82ab21cd12f67da8443088e41fc25e901d204617ce18991a6897b3ed4221907f001a111c2d885ff097a) (q (ReplayFast.packedGroup 6 0x1b7433842e79b163ea46b5849f092a363c6c3865b05ce360c69c84431b2903e632a80f909053ede3068e7925fd3ea66bd84a31b153e3e2dd84272d6a3dbe33692ff0c17182c3d74f25819205cc0bc89ec9e3f157c2ae977680cb019c03290e49e2b394c2ff843099a302ac0548cd09d5336f42218dac8e5b3fa4751872d01ae11842384e91a31a5b6a712cdbf1cf53816080957c9baf1054bbf8e649a8757cc6e44d418abe1574a3d4d35889611447294d318506388c3b182751bbd3436a808dc899a7108c7324cd19be632bebc08e529937377c1408d50991f46348ae440f881e519a326c471273615d46d1425984b2203217fc64d05fd0fae2af855d00ba10441f54c339c0a46448d2448d891a46825c2d285278208f43a685072bcd2cd60408d5f26ca059a47ad18d018e23d2548c093011a27f491449c5a0c211448354925a57a1d623f6c2bf2f6d07be15482ab2b5e07ba342c28305910a2e15e8292849f005c010936681af035c9b1828b049e08e40f587ec849f035ca418239004a093c04b825f05761a149b8846d0506061c1538657141610a40398dd8923708e401292bf21151a1612780d7012e08e415d828324f615d40fa424f849e031434295b72ef922d6119971e8d0b009412780c7018a27248b180d6849f035c11c824f257e34d2127c0d726c6520c11c82c90d0a075404b88b500423af40a2846d0aea19c46e38dd7049e5f6245ac12101ae08e40128a0d13fa0a3c43cc56108511fb6adb857887874bf40ce8d348517144433840d787860a341e1828b01ae11ca145c473078602443f68879078608e44218183027e00940188215018a4bf4154823907861fb443c8843030604fc012803126c615d4b9680710a8e3dbc71295e9018a282c21a81431d22283c0d7815305160a4488388b520ea34c48558d6523ce1eac3c194ab11e30f8480f90190826408a45ad0392e72222e2e3885918660c0c8788ff485170094145826103f21af243cc025002e00840a08e6b24511fb61e1808b078608e423987ed01ae00944218183132a04fc02480c50061210e012812102e2328206bc239004a087403280d72ee91fb614683c28eb30094048808b19411a1e012846500d6328225fc4bf0eb10f0e1e18685abce5cb2327c2c122ad0f0e2a383c3028a210c48d44bf897e106479244bf897e10542098f1e897f3c548c543c38fda07540f481210c9e0f0c2a3936304720094adb86711b8e370434292cf030e283423984bf2bd24494a0244bfa6c6371c33895b703d607a42a386bd22161a1c8a397590592530c25f464f90f20d94327887926c601c43a683c30472151c4e28185030e07a40f58141285e3894af4888b092a2492445d17722be11447c7464fa6c621e46a180710c9e151c28d8c9b19fe32fc445834718bd222e68383970d822a2c119888b26e921e61e1864f0a8e146c9b19729185e21e42678d071516317c67f8233074245e243cc97b1a1a2a4468d83a104661cec1e6937312f10f0e1e187ed830a1a161b2972c87871a140f481eb07851d461b2867087874d8c3388071285e45847c895e907851a169b182390d0a07543a88dc71b811d469b195e90d0a1d640f581e90a8e152ca6186568d0b1a14b8887588d0b5e9c0a085750a8e4d8c5c28e248c9f4d8c2a387ed0ea25ea40c283452f4e050c3278141047215d434280711c4a1ae43ac4685a5024b9c3368dc10eb1193e6688cdb19a6323c401864f0d0a20c4657887900e2568c66c4751a6c657a411c93630a8e1fb408f812103d23aa47b788f1138a47cc0c38fb71a8207f40f588b503d23ea42ba85470a36152c228919329863c6c9df8b3522220c043a84fb799a2336c6698cd708fa189c8e448f1830e05040128575080238944788a0a9d53047c0908025047205cc84a8ea8938b537c99a8a0e8fdb151c4e287ed028a246e26395eb12365ea23f6c7ed06ca591a4e2c54726c608e44e296470e9a01c4712806b028201bc75449c58fda151c1468843828a009411c97a71d52047c09081d500de3edc4c284050b2e4ab23f6c5470a364d8c7b7964700e2350c8748cd119b6334c6478caf08fa13fc42187ed138a313a8a3c0252f06449e2358472a1d3151c7b7964700e24d8c3a6823921d2060c0a08e25043a283c09f8d4305ee449c8a38185051630cc2e35147a21644fc6b289e12eb241d2874cf6f2c8e4d8c6a180710e9a151c0128239023e04840f481eb03aa4f1436980211c4a43a410e817108e657a48a3910b13c211acbac80b50591451e0108e252c8e44948f78f8d1d6e50bc20a912708360c048815127899a314a892d193086a278445850e9823e04840128e6b212b3edc2394f6f8a8e009411c814524ae457408f8121142e3dbc7db8405255a165c347961aa11b05148469256802328cc0088a5aa1232004b925017809251b2809c8b1251116862d096d2a0231cdca01500fa49e40b22edc6cb0dea4e82176d3a30bb60bb2806c27b29aa02624f3c1150f39001600289e6802b001400a47f1800a1fc2176c00505d936fe0028dbe82fb00140be45cb800a172a37ec0050df9402e00290948da700143694175800a05d27fbc00525151cb6002872c960b00145824723800a1c8a73cc0051cf13fa60028fe89f93001490241df800a077a75ec0051d793ef6002925486ef00141bb4fb5800a) (ReplayFast.packedGroup 6 0x15142dd94511d0239ec345897d092a39da0ebc20901ae08f40e1802905ce50dc0eb878d250a1c7c2bc9451088a1144743464d80520b9c222844f1cfd08260e182090c5b00a4173844508a2520c7434209838600a4173844508a2113c7438e7f0dfe4bbc73d8e3f0412106420d8e831f1e355a104c6ff0386542c70785bb0aba5e54a0f94511d0208246fb868b06d632fa287d5b72811143692180d71c8113e6adb84830ce2579ca04812689074d8c0fcd2b7024d074e716849f1c61070e24182b50c1a13dc2dd848303f2196c95394370386143428781cb2e1e37340e9845f2c9e5ad400c93c10b6a1cba0fcc60d09ee520c0fc44f78b761bdc31641f98052120c27c845f03f215f430685bb09ee1c0437881cb1b9915f62ae855907c2340227cc60d0b765bac31641f98c1a16ecbca80250e961bc40fc8730890736ec01482e708a238d424144f78c1a5e5225dc451090700a474a84951d410ad601482e708a2113c753425d89f248720e1c65b1c19066e0618aa0805300a4173819b1cc2070c73284831cc20ad412e82c11cd1097612e802508d1097613e8ddf0b9e393c6a0825d101911a62db840b0bf61ad435782911cba37bc6a884150b4e386c727865b08d254f215ac40b039612ec15a425d8f5a097225dc5b70c1a3edc6f486b503121bc44de41c3805239742098e4f0336070c173443fa8321af20e1ce610816070a0cdc0290816066c73485bb0dfe5ad450382131cba10fc732841f08263544727946328a24ce423c443f8dfe3dba170c45d00d619320cdc0290336102c23941f1850e39920cdc19b1cb9075e2ad855d175e030c54e419b85ce00a469a845d1c9e104c6eb4029887e520c73482e7087e075c25d857d1cba0fcc69a95190d160b9c69a82e70052369c21f81d703e20b8425d857d004a0fcc2ad855909ee125c2a68d2f1cae1c0c274819b25fa2cc22bec0291b4e3984284c4a11cb912ee23a82e185ce00a421f81d703e2157c2ad846d26c6520c73484491a3e189c69041f19b4e07c4236855f0ab60b845d38bab290639a422986271cc215145d642e18abe06fc0de80c31cc238ec54c870329065e1454d41f18abe15640f88ba9037a1c5438781bf0abe15647308e3b0e06348c374889110024cc466f41f1804a156c2ac81f1176e2ef4a418e6908a634d43138e6108be10cc2848bc10df21c0c6e68e3b0b7a37241898b6683e315640df81bd0186398471d8aa30e06520cbc28aa683af10fc173855d0ab2075c0f88bb101862a7a0f8c55f0aba11b45d280c31529075e21f855f0ab615740eb81f108da151c68e41f18ab615742ac8d250a9234aca4197851a4d075e21f80291cc20b840fb846d0476520c0eb81f0887f00a4173855b0aba156421f8cff1a022a2c0618b990893151c0d0823b03e110fe0148da705ce157c2ad855d087e12ec73081bf172e2e6c488844908a6394c73484330b7637a437b86cd1b0d12ee21f80291b4e0b9c25d85770aea39742af855b004a1c640618b970afa2e6a38cc0250abe156c5468a890afb125c27b85071cad12ee21f85590052369c5ce811b18c510fe0148da705ce156c2ac843f097615f468485490ce215644988b1f0232318a27bc4971cae196c2818d351cd216ec2178a0509ee5cea2bec55b0a8e035c58e811918c112ee2af855b1cba12ec2bb85750a8e33ec2318465092e373c72b44bb9cba157c2ad85591a1233f44e881a108ba118c1fe84651a6a36047348b1f27f216ec0af8c4b1b36388a21fc2e70abe1564730843f0afa12ec67e457d9cc200a4173855f0ab608ec0f881a119f612ee22e84838892394a21fce6100520b9c2af855b087e4d8c11d81f1042e068467d91c7056910fe72780292ad60b9c2af855b0ab2342467e89d10cb2068421f85bb0b6e16f47348e651b9254c4af9443f8eca3132170c51b03ee0e4417387190aba15642298d27153e5cc467242df88da151c21c409f92b65ebc70b402985ce00a416f809f0abe156c2ac8cfb19fa151c5cb80c31511027e04f845d1a6a29dc73442df85ce00a404f8e6103871124729845d08e500a6173809f005210946a88e5d19a60b9ca978dc903860af473441c3806a16a469840298f461ee44138d831ca611740e1843f1b9216f4a348df300520b7c44f8e6885bf3ee4704809d29b2378417082df1c76120c7028e56887f1e8c6c18e5308ba070c41387b928d237cc25d843f1bba38d4734443f86d253fc704830705c20b7c71d84830e0610fc72b44bb9b06394c014ce6100520ad62298e68805311742dd948f1bd2537401492e10de21bdc4be865b0976074a0e1c55f0ab615646368c6b14be030c5b094830a8e39a42298e60813f393c0e185b7056220343d6825d1cd2027c729860d1bd2219437887010dee072c4de8df92f065bac22f8d908563350478f8c9a84bb0a1c6a141c38abe39942e19467101a1d4c3b887ad10be070c73485a91a1a354401a952f1b9209d41418d490bce377c71183512371070e6bd8e6528ce027c0e18e52813f2024409880d0f5a157c2ad809f2f0210c42248df30afa398415882b52a16372471d825d1c11070e30685bb0aba37a443286f10e021bdc73081cb1c76070c6c3c47908e64d8c22f8dcd173135ee2148d7b1a1b3994a33880d0f5a16a41428d0c9b07112c6bdd4831cd10b9e1738d7a9ad7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc05580a92c7e05dc0bc82bb19a237246a88e231ca637cc40b80390f861eb493e825506d20c0ca7f8e0880ef00a40ee920e80630054018802900ee00940e981d703a215844fe41d7802a01dc014920f03a700a405280a723c22ca43db897d19a2395c3018e0880ef01dcb0a802880ef00a402681e92882395c2498e6080630174727401580ee005401481010062074c0ee91d8806300a40128101009a0174052803100de127c9138e7083a700a40e9821515c9074e014865b254e00940268221165236ac376401580ee0054a418dbd05ce146c221846e802b075c0e98d45083601dc01482af05620adc15a93f905ce5ea400a42b583a6351420d81d7055e0adc02e8da900ee157c2ad82b519f60b9c2bb85750a0d0ad602e82b51b510ade02e8da90abe157467c82b588ba36b422182131b790ac60e98d450836075c15782b500ba36a42af855b0ab233f468484630562366a15ac1d31a8a106c0eb82af0d6e01dc014855b0aba0ad467f97cb28c2512a15ac1d31a8a106c0eb82af0d6e01746d480770abe156c15a8cfb05ce15dc28342b5804a01746d480770cb611741fe8dad088636f46bf9424856301dc28282e6855f36e46a2855d0ab206146cf81630d422c6c58f93391645075e0e98d450836009402e8da90abe156c2db85cf08465c441478d9f02c62c7458c8c4b08c61ebc07441d383a60a446dc41d3805201746d480f900d61094024802500ee15742ac841905ce005457680d71a0211c42328d8080ef01dc24a8dae81f31094a2d40e98b6e173ca54406580ca4f3a03bc029092a127c80e8e8e80bb157407c81d700ba074c03b8e8b1ab617a474940778cb6017403b82af0a3634e415880e90992110c75042b180ee196c1578d3903ae0f8c0e984290afa0172157c05d05ce0ad203bc1d707c6074c32d842900524a9c157962100ee36ac0144077820201341b5807700610abe08094370cb64a9c1f1802912624f04012871f0e4a1a4c91791d9295e19c40e88d790e0d074e0eb802903a60abc6dc80f91d260174158918d2db6127c75241d380ba0ac415780f90052074c6d7918d093e54dc74741d380ba103c3a9885f0b860ac4a69828d055e017401481d31d22367a158c2af0052012407c8e8b1b664634a2042af80ba075c07c802901d23a2c74e840f1012129440984c908865e0475082b71bf503a6251805d83ae03e40148e571cca39742099467101a20243d6881319a203a49138dbf1b4e394cbc08df300ba354445982b7055e38ec6e491072a5901760148e5d03ae399420994671012204c66880e9244e369c406877100ba4702074ce5d03ae399420980f91cae196c1f180290ab2398407484290942070c6d3804d254e50dc0808269025248bc9e1814528425cec263979f27463272074ce5d03ae399420994671012204c0148cd101f2395c01292310a12369c03280e885030ac4380828103962802158c583140e0ac2140ce790de21eba0ebc1d70cb600a43168281058e072c50082b10b2a173450384f70de21cc2158ca010b6e528c30585a685030ac47508e6903ae0fac6b382811bda12ac6a043eb856239a475083eb03ad18b60eb82b1084e520c7508d671cd20fae1f584ab901a1eb425584a31b7912ae32d85b7005201340808fa1057639d471b8ddb1176392a0ebc2b101f2075a158c291056111be0148dad1b7e36d2158c2b1005218b472e8d5100ba3c7c40688090ee2204c668846f1cc2489c255446f80523c7c404881319a220343b88e5d01f2395c01484a1050e369c1b58dc91f42377c01c846f1c4518b607c84430c5a357424f864c8c5b110c30e80f9005211343168e8b1cee3a3c25180ab244e36ba316c71500521324251862d1b7e52bc754462d8c5a00a238ac3eb101a1dc4014871909921cbc6df87148e5f0fac40687711bc63e843948e288e3303e40148e8b1d1e128c80e8dae8e2b37ac7d0872903a519360148d5b1ac236fc6ab462d9cfe36d4055836a8afb00a46df8ea92db607a400a44c98052389474c44ab84ce369a1b5c1010ec2483a158c2b11cba10546a842b1882210346ae41d780520b0c74a41c3858600a207cc0f90386397207cc1c30052124c24b8da703ae03e473096351c11075e41484ab038635046ef81d728ce0ac473241d7882a104c6a882811cc9070e24a80290337127424c8db3203a3a62014c029038615f40eb836b033615dc26481c3005236bc2518e8a8afb15f424e8db28afb125401444c98a0650a474f436b80520dac26484a51d3113261b581c31b650dae0e1802905cf128c24f8db4856b3a642528db283af0b9c01484450386075c014419b8ab615641b582b5176e066c17342b585ce00a422882b5038611e431694830a06132215ac47929060ad21b5c36b056a070c1b582c103ed0dae1b584bba90611e21b5c479038600a4173855b0ab212ec228862d1b7a530c700854d12fe1c0c6648e4b2f32128c1b58e14897718b417380290a0612ea264d7991b79075e6d684a31cf5070e01482e70386075c22284511d0e1324a4184708993075c0e1864d05ce00a422284511d0e1bfca6085570e2a1324a41857c899307ac0e585bb0c1e4b441fe84c88e2b075c2ad85590e2a34241f080288e2b070c31646038c0603e2387cebd059108263458b8483af075c0e1802905ce1114228864d1d0e) (ReplayFast.packedGroup 6 0x2be2019c0332089205e0238ec0808b01140219594902b2b6c1b387669027296c62c8bc91a9e315a3a0c7410e7634da408c2331b252026257897c833711940cd47c385ee5d6c17d479b8e620e044ff46c78e7a1b1a157c837055d1e664de8d7508511dc604b927a805b00b41b343bf877e0eec1de8c8c89832bac3138aee829b1314260814d29991db606880e725f64e5a135c84304d51d9e7fe876d1e7a1d9c2228ffe8ecf1d7c8048e350ecd1db63af82c320110b8621282e08ecf40147fe849f20051d96012858b0b2a3f723afcffd08a2110c2268f3d1ffe40146df85c68b3f0f842cf472f8a8631fc998462d8d5e37bc014460f8c1e18b455945998b320f3a204d04908121754705472386ae338238cc1372bb91c562da93a28e031bcc37c8730829709bc0a546d397c22b14a2e46b9844a0d5caf14693a8024a22311c6230c3e2152039c36508e6025c48985f925c601cc2144687841a26fa326c48f2b1248e2316c11702362b82305c60b25563c642518f2c8c1f045c08c8b5e8c173b1c76784951d99180ea4182c88bd316d4af4442f80a216f4bac842f02551736a02854a8b1b5f4c2404583af5e196caeb457d8e8222d22afcdef234d15762ae841b08323cda2aed1ab083e3c822adcedf1dad156600c80211f920262284c731189637f2283cf391fb6112c7e8440dac3e103420d841520311006200931708ba005c011814d08e202cc2bb89848a0b3fc47fc44f7a0c64182279c04d1e4a5852032d18d00ca51ca264c0392cc1124e0638052881b3b1c2068ec8891b5a8c7d6446f84a2006401080271d7a20b4a7942ef804e0bbc1524339a4ee3b4219ad021204a114c7a040db8ce61a341b080db2d65094632e83b105fa040c01182f92492201c12883350e5611bc1a0828d067111be13d833981b646ca19ac2bf0cba0ec417e802705f21c0ca5886fb0e021bd44e59325087a21f2128c65d0df61bd412883350cd611bc7df89ca866b11bc32e95ad0e0612349f0848f025a16f42db858d0992088c19b8339066a1c041d894ff05fa009c15f84f3030608f4682849289e7525c14944c98e020afc246865d2b5a1c0c247812d07620bf401384c7913a21f2246c80707624922237c3b12871110655f8ab106aa2aaa06dc5f9191501b61da846f07f611bc220806d03a2197417e80272492158c17c858d26c6036c21e880723fa017206dc4410b6e16f4036828d0cba0be417e8147004e16349b180db1c4e4e8206dc023004e365c06d446f8cba01b417c82fd028e53fc11c835f030501b64bf819f00da12341af87b708dd1236246806d03a211041b382ef0b1a1974950856326c647f44bf82ab053e124e21e854a891b124c24644abadf24fe2249c1d1088201b41b382ef0cba1244ae09363051a25fc2db847928d210a2246c06d03a2201c1b3406d833e25fc22085bd0b6e0fec32e8251047211bc07f97ef024202b492689b100da0a4a237c2ab25f911a69059406888307449f0443181a23e6a217c67303a316d41da81d0881f005c01080230da639020f8c993117e0d4c2658af683ab25d448a41d183a2103c0ea81f107f65a543ac8fde83ab07440ea83fb04720a9c0288287050a103c0e5866b26c6513450692cf17aa534421a847483ab103c0e881cb0cd60fec1648239023e04842178bd527460a8c0ea86d2885f07440f0944c881f0744334866b081e07a49d181e12d65103e0e8840f039643341fd440f83a223d41fd41d184f2072c9b181d10de6366c5b5847483a319a4335936303a211d21bcd2af2a42249200ac01506f1101600a971a865700541954403802a4a0a1fec01526910fd600a881087d7005471c436b802a53ea176c01528610b9e00a8de4858f00544c042c5802a1e6a105c01504150ade00a875e856b00543cc42b1802a224a157c01510b5095600a885684471bec37a873083e35454381956a83af41dc816831311d1074e9228dfd0d624c920e8c74903c20ed401293632a0a0bb423c83f50e45070e926958480cf019c9e7419b880a100a03bc17302f22b9202ecc330919013ea17893b2a7100a62db89e10b4d005600a805d1cde0054014804f00ee013c00a819b1d321324221860f1d41066e0278015005211042268e7b04463a8203bc19b1d15013e00a8e5c806f009407c8425009200da018c0ab2865005600a84a300ba00c47274037939248c406b868708e100c601480311aa2009407c8049002a043c142828d052237247118e6512b21e8c3b38cd1245248c2018c015005200dc0188e650b6e173c0278dc901d21ae471183110586172c0128e691be658443d181d10ece11a4657404f83e200c600a81c3021e00a420f81d31b92013c16285bd006201dc8de8e5283a7107ca9781d1802a125c72b865b02ba00dc0e1855f0ab615742ac87a30f561d9c3b7883b11f2021c2798ddf0016128434d87551cc2394c21784310bfe39a20e1c0150052157c2ad840b084a334c6a8803702ba070c2c685bb0b7a39a46e4952f0f461eac3b3876f010e469c0058f148387102c00a84251aa2125c72b8cd3005200c403b8e5308ba498c28184a11cc100c600a84971cae196c0ae855d0ab200c440a407780ee070c7344077802a125c72b865b02ba157c2ad855d0ab217fc218800b23821db4018c8392a3e13ca00ac0151b4e0054014803103ba)) (q (ReplayFast.packedGroup 6 0x12948209023093240da252d717094a472a2b0cd6520e9130e2c9899f10d202e492e937d059112f631384718a7a0fbe9bc96f085ff265c165c82724f505f6040899d040a130a07cc2d92c9902a60ae8766814f117423880b3273615dc2ba85611b4502967228b4106aa2bba04dc62720210266751829105860264024828d097a456204cc0f9081616b42ee804924625184a38809900ca026c05480a5014e05f43b39007020a010c0b784190f4644bc86c87b90c0e49f41b482c322720afc13d911f08f242b41898d8d191e171445690eb13ea0bfa07cc5ad246202a405280a701f2463404b817d0ece05bc3d187b9106644bc86c927d057e0da4838911e81f309ec918958d290603e4054828d057e06ec89190db0596585441942cb8b5a44bc89c90ad225a171403188f70f461ee43a9921710a2431c93e83ef112e0b2c1b787e091ef05bcb0a8766906704142518766902320ccae3480592f633641cf8ba08e6b29bc53c4695874224021fec77925e90fc606882330e8a5c946c987f70bba497447b8292803318cc3b9877b24ba21cc00c85f286d756cc7228aeb06aa2cf20a8c13b0ce1006613182930bba192200bc345009a097c0a880170bba09f400c81210276571456d82d72b121a541b583af033e4eb497f82c9052a2014bdf972e86d718cc1e087352c760ff41b58cf71976189c29e86c307e10dae1ab873d18ba30f462986c30cf60daa39ac2331b26391480a4695ab6639145758b3d121e2caa1fecb01162e2c5458686c30e6a189c33d83fc803b18cc068899f01ca1dec43988df0c921cf467b4019803a005c13e8345024e006499983c7a58e1a44a7e4019802e17740a8810f21be27fc00c8391078e17d64e889de878f03444089309044e14fc06187930399006612f8151003a013400c85f5185e520c500401d82a200741d88670803b005c13e8151068a013412f801d024e0f1c53a82ad05423e34ad587b70b6e1a5253ac2c90c06278c50394a50eca35621e3c01704fa05441a2804d04be0f1c999871f0e561f3a4f1c2c90c06528a1e3c5dd21be27fc1e382950592180ca518a07294a35621e3c3c713c6089c98449ff93fe56d49f1897a93ff2f645e4834b1801278e06883c72612030c9af89df992a31641a58cf4878f0f1c40289d1995630da2fac151002e102c78b446782864b8a00bc4670bea04844e880170a9e277a00bc34502a2005c23385f513a219c4025825f0526278ca41847514ea59344ff8337276a400253ac04d04be0064500d325274127feb268337276a5e7437c845f2475278e4e8847893bf013412f847929064cec30149d1802e17d41a2814300964b8a2fac5f50276049a47dce851193530c164446788ce17d60a8867088cf0e4400b8151068a012c1d883b5024e050c971810f0bea119c29f89d1171d119e08788c908ce23ec3ff879513a2073496a80c314e927465df835516cd23ee1e7931d2cd1232665b8b8f17fa3fec54045f5a3ba14c42fa936d17262d245c88a3309c259fcb4492332a8d17d614d85310bea063c9699207129117d65398be511f632e200bc3450096097c149801704e60544482448985525e92233c229046e08cc2448121147505461a2804b009a097c00d801713be0544149858b13a24a24139847908ea57a4b7c87d3289625fa0a8c9df068a09f40a888c912cd05462fc847908e617d42f789df068a1d3400e801b0032005c3578e1b1b62413c28496f308ce196c04f89e3024e0544735940893c7012c00e812124f65fa4af349df868a012c12f801d002e278c36589df0bf211cc31b87ae93e708a41198a2e93c7278cbfb944c93c71c945ea85f513bf0a4c2c5910b269609ca4e8d1b7052526fe55f8353172526f672a81269363592c724450988be14224c2c2a1071126060b98179044125fea5f887c92eb009448a49598c320b2249dc9152511019e0b88066924b049c0e88db08b17162c2cb86892d6524562f78e1a807b4d348558f53007a3f3a488c7311bfe4a22126d589049a581a47cc137133123964f18490917757b408448b3886e3f1c21c489f8e765e6c4bc489d883e152a449c18f278d22463ab86191c650c163ce905f06220c1482a48658116372a42dc019202d215e0c281cb13860124914483b8cba094433a442f8202196c2174839a38a4b9a413c08d0126069a3eac64524ca5c4a396c1270c1e1d9a376c1272aae1d9a30ed1dd13aa2e3a16fc779280d0a2e38f87250e564fa44ff4105a2660414145915305863e0c47284451c6a450a145c28b1dfa1874221844d2c32450c8a780ab1d460b7c3964105804a0a2c77e847908ea44cca4191532c32110c22680492286453c23080ab1d4639b40ec81e31c4e2a444d286ed13be054408285c685030a04a5286691cbd0a2e145882722661f548a9482785860a2eb0c948305164544b0c827d215e209c83291331ad21e8c3a988392276104491694f890730b040e585cf22663e0c47284450802450a413c28b050e4542145c28b22a644ccb0c87d58886113441c914285171f5414590508fab44cc832828b215e520ca9787a30ea648ac8a187550faa44ea145c2630bba01e4413828b22a5209e13185dd00f2209ca628f829073453c6df8e6d0b8d209e228913281b3209c06c45b18b6244e241bd58f13e65442414cf6b001243d2413c40b2886) (q (ReplayFast.packedGroup 6 0x2a2493c8d99025a1bec959973c906f0a3c07947c9afea3744a59409fa8b2027a3dfc8370ecd1eeeb4e8ada8f6708cc1148a3c808b01147e747779d8e0c2c774470bab6e3da2384c6330e7a19222d9c28129063bd408295511d623c0c2268eff08863be46df84951df50a061408f031dea11342218eff1df23bd471a8f030b66114475845b38b6e509c0558479263e15d43d789f88b6316cc2d84637804a5fdc48a863708e5001611e80048d070ec49cf422396d6088a312d46f2511179e06e81c48757049c1d545c98aaa579a29cc53927b1059e1b2951d0bf2059a207c145012225144e8840e878701dc1e145a3846a262c70388fc8b0f049ca3587668acb063c1a98229073e04d416d89b5079a1c2438585a3112508c611884ed25d513ee11183b689732d9c28e8b64896b4b8421d43ab874a279a162c4fb2cf251e214ec0771385091e09392410ecd059e1b289310f1a0744a8e865b0cd6245450296fb2ace490c0c240f78e8a217c1a681670ffa5c9409b823307760344162836f01ed059e068874524121f244378d5f108217cca1a88df0c4a081a07bc85f06a623140b388310eee03da0b3c85f0e8a1e1c41a80f724121dec3fe887302ce5c9207bc3bb0466034409b8353118a0adc050925d0be62074123834d1abe4e0c42080c102c601ec1d593d70f6a1ecc908829d24fa161c987875d237203dc25a43ab8d06172425c41b38c4e1594a6c4167877608cc068813710be0d4c46282b7014249742f9834d0e8a50d42c988df0c4a53642e287bf0f761fcc90c882b075652e42f381b309b6059a462c7450ee61fdc43493832e4a50d42c980c30aca377242fc0d10e8a18cc11988d72dde4f7c45a940d135e1fec3fb862501021f7c92e85f30b8a081c2f393bd10be0cac462416d925605b2504c3b1254909ae2368072812701dc504408d811a024c1354a0d80ee5ea2500c23d283502b605680b508d5274692189c1025604040cd4995a8c649ec6e0441188223bac777441188221074889497980ee42fa42bc07704724afc42b4339a9060a020afd1d722ae057c0b1833892bf16f4a76438f8e0657fc1c7494580ee230a3f5c20b0fd514060c880c3284636743c78709107a140248dc7ff07e21dec9dc401d844e030c00e48f5a4ba257c16948e58c621d0c9e542f18b3a0bc415246d580ee5e9a368cca5177e132c5da41df8da21b5480941a9a92e4f3c0ef88b88213088408481a891773b149624843a3fa0412291c52319d91fa62a190468e2b02e403c858c8a5714ac4bc410d80a60432389c8bb11c9026e11380c3013501768eb8e2b00b907ce03b823903e519861198da50e265bba2f4d331236a4ca2294c87727620b4a282c5290e221c620cec077219904862828121033a0ed414688f4833b0674338450593ea01dc11c8121073707d472c426580ee14420cec0d700ee0992090c0d7024206741da8cf2833b06746b580d700e232dc09081db18ae01dc1cd8c9328720b6c2888cd507c217a43f4439b80ee08e474489d123c106760ce828980ee26520cec12101ae315c0ce8cf306be324c1b28cf104020ebc65b419d876a048606b8c5700ee4bf40d08239238607dc06b8a81035e054c0ce82890dba030437f921b099207449929543024214143f48009093a3eea144c0d700ee4bf40d0823923864b941cd879d13864a0490d94f305122644ab2419d81ae08e403b92fd0342470c972819d0736486c95d419d833a06848e1921b03ee1bfc26481d10cc24c9421e4661a5763d0c1848f770fd2110c7b841e781962514b4a41dda4ee1982016c27903ce00b423c85f908ea077403b804d20160a34ae941e7818a079c0f48077009a0d9c03b94ef0e2a19c2016c1e903ba01dc026940f0af21c7c016477fad522a5238ac1cb0e2a09e4ba846619d763c7479a440f804e45aa1d6c5c30b8a433a127d16521660ba478241f5804a093a0f0d7d30ad904867a18f8d01de0c2408e877f0759047e03b82390302246c063951480ef01dc090811f03c205cc06b8e6b004a5f5203bc1e10426103c0f08365023e048406b8239004a07d4bea807683eb4a540fa819d05062802207c3b50ea207821e3c3c70681078611c81e10cc2162c03894ff25b62a4409080d7004a210c93d8a0d030e495c149840f018a0a9c50591d508f12a5662c839718912a464e78d2904e52a361aa96d2951708dc11a8a8493fb3fcc954834706aa32b2421c0d7012e009404589fd235e210a330c11f0242035c0128a8b012e022c3308842951747cc54581e101ae08e493d840f24ae34140828c2f097e24142034a8b83c249ec54584290576047c09080d7004a0a9c9128474951707841499475085107860f089f5151317e43384a77820a437c61a89ff1a9e17d253ac59d28fe37ba537d0df186a27fc2fa863329cd27d606b8478878b0f147c849df88320412492c9252649224e1cc88928daf1b5c6f3471989a21c624e8c21d1a8d05fe0a0817e8fe31a243f844878d1e121a4c2c6d713091d063a28740899316d40364047808e13224cec02716e91d961af87648ccb4fa40cf8665070d092e125957a8b9716dc2e5499784963ef24abd29b0e6123de1c8968a90a3072c4ab4845a7d63842413c52d108902be0578ff6839f0d4c0e747e18b6e3ed23cdce9b1915156e2ad8edc8c0f480c19b879a894b) (ReplayFast.packedGroup 6 0xcf41a0814729e5057e0148f16813f00a4147827d02be562409681df020a07fc04f89c70672177415f83912da2475c7e087032b92189c97b41df813e04b401495b1013e00a40968f31013e04b428f828f005209f40af958906720e442ee8745263a364c3fd87fd10f621bc32286490c4e1c5c36982bf0d4a455c3818c2882bf027c096802923fa00a40af809f072204b428f81df2da22ce20efc09f025a00a459c80290b6e4f8413e828f0bba077c67a92eb0c6630020efc9ab0cf219ec33e833d1921057e04f8029025a0a3c421409f805216dc9f0827d025a0a3c04f92ef2a525f7419c8adb22ad027e15f8025051e16dc014827d02be5624074812d013e2b6c327409f8e06027a0afc15f03b700a4338415f851e0a440ed82bf05821c0c0af41db850e00a42db93e1072204b4148827d051e177411881db15922c5458983c103be1c2439e8633052e0fd4436865b10f64bc4223870306875f7456d4297850e00a42db93e1051e222a0edc1db2b8a284c51394e3260e237a0edc233052e0fc416b8acf03b62b5a14bc36b167a077c3e4423195be285456183f115d507be10587cb0be5077e33c833d1fcd076e33d87c8834719bc70b87ba809f0c0c7fa40298bf20a4401481db0346013c2f7827d025a0a3c2db8afb052e20ec4b341db825a24940ed8025009e17bc13e828706721abc35a812d051e16dc4589629220a196c57d81ef22964bbc16441db804a0a1c19c812d0b6e185c15482ab116244149d0865d1379068e14781a2809f00942fc85b7122a013c32d8fbe809f013c1188025122a00a42f7827d050e0a442fc83390d5e0a3c2db84730146281422f84630cba3bc415f81db1175013e1478029052208c4012891503be17e419c86b50b6e07444bb867508be118c32d865d1a760afc45d804f081a5ab40ad860a8463009448a81df050e0ce435a812d024e441449288b103de0b249778659098d07be2fc977d08f1077e01285ef0d5e1ad4096828f0b6e244430b88b10cba0aa40ef8127220a3954b3741df8552009430b88b10cba196cbfb828f0bde1ad435789110c5e00a413e8287052217e42db85dd1176172c0ed81ef1caa08eca1782311999076e14783ff2a72020427385b31dc6555441b40298bf200a4086c56908f1028e5b586ba805304b401480a307220a1c148828f166e2c4451283f115a5028e15f80a3021a17e4239410d8bde0ce435a8025021a21f422f862c821b0a4409692ef0e0617e419c828f0aaa077c3d7845f08c63d0c2e6860e814717e435a812d0b6e5f2ca07823b10764bbc0ed81ed08e6009414385f90522014c14786af04fa0cf42f78339025a028c2e5840108ca380c894822081471abc35a828f0b6e160cb8a810d04424c8c28491ef0b9a2bd2014c5fb005216742f785f90d5e16dc6d881cb1f7e1aea014c34308ee072c14780a30bde09f414383390d5e1ad409685b70bba5fdc45896290052197431785810b622c5c911886b10ce17f480a8e552ccd17f69f78305161e5f2c09345b18e8a0d1c3248aff10ea0e84848458195de2b7c11984c315850d0e051828f0bde09f4357812d0b6e0d0cb1487a68687028c13e85f9025a1e9c30b828f0b6e484c4b3821527160d0a23bc0a30bde09f42fc812d052f1abc14785b70c6e2bea051c28f0bde0a1c19c812d01462c4c5138ad501a20a5c59f873b116a0a0405c862f1bfe0b2214bc1d10b0d0a06068899b116a23d43fb40a38bf204b42ee80a3161228745658233052d028e05182910bf20a3c23b96ac81470a3c14885f90502041420d81cb0bde09f414383390d5e1ad409685b70d7618b46ff80290dae195c2fe91390146189c58b40a38172041420d8ef321b244e483090ad225e22944eb85b10072522c02d83d70146031479794170b021e8cacd977d0ebe03b411984048bf704b42ee8b370bf6147c588829715a517ee2f7827d0bf21abc14785b70bf618de90989672c5208540a38617271653ca2fdc12d117d17261808ff48aa32484499433bac8a045c08c8b6683470a040548104825b0a1c1478ceb05220cec2f7812d004a386a096c1a3025a11de2318472834711dc19d893112fa16dc09681a304fa17bc19c8e890f6e0a3c93d802500ee0aac99f82bf13ee11cc9688b6b0b9215442cd88e888ef0cec09685ef051e217a19dc12d0b6e01dc0d18025051e0bacb1282910cda4b3c3f092b708ee27dc19d41a38b6e04b40d185cf051e17ec148818500ee18dc3c692432c0518de14785b7034604b42e785fb0522061413e8e890f6e0ce403b927b004a196ca1b897d1162077c0b38617116e0b220d1c28f19d604b40d188930c6e59b2449c12d0346224c17586cb0f5d224e0d1812d004a1f8495b847883470a44147927b00ee04b413e866d1d12224c39387b7116e0e2c2f783390b6e195c30b82a503465b62449c28f052219b42f7885f8d6a4b3c012862d224d20de7768f2d0fa23c8a368d0b92166125485b412d825a2a242fc883700ee009414785b70bba366442f8339052217c44f293e1264a4a949a38e4d0da2195c0d196d927411b4696780771e7e08f453b8955194e1b442f6839f16fe332c65e485f906e01dc147885e825b20dc03b828f025a217e93d80fd118504b614785f90b6e4f8413e92c724f22a2437d92b31b3217740968a6f229504b62fc883700ee)))) (q (q (ReplayFast.packedGroup 6 0x103e07c866d19ad03e668b84d5173e335c07c840f1a22138429a92d918c9103e63284d5173e335c547823d1a2e03a4012811b06aa243c3b38d03081e480226acd1701f2035c68884e109aa1eb468844d5985e03e4074823900ee4e1207cd67b01d22c84aed810481d31b5c1c880e91a2203e468b84e1293503e6632834501d2344466b923f0ffe213c3a380f90dde2c8207cc0f9173e0d140748d1119ae48fc3fc88670ffe213c3dd81d11a3103e61a280e91a22335c91f87ff109e14d445485171a2e0d9459040e999ae1b5c07c87bf173e0e441a2822907921ffc0748b212bce2a3c28d904681d31b5c1c8834501f21efc5cf874d18ca13547808d0b1a061a2c3b48d190a8a1b348c0866b041a083c07490e08f7f035c9b183af1642346466b8cc318ca1b0cb86851b281d03e668b87bf1a32319407c80d716420f4c66b40f98f7e345c63286d707220d145cf811b19ae0edc9ae84d50ff6342c3ec80f9062d1efe63286d7068a4d8c5cf811b0762335c66196490a7e268a3d6d6d319ad1b5e36b8b9f0f5a035c6888345131e335a3ddca8f01ae344411a83a11342249c3618d1700e2330a3d6cb2119ae319408c86d7173e1eec3ce802d0f591eee10983930742330c68c806d07651eb611786d7173e0d141e487ff109e1eb468887470ddd1eb69b893631a163464293889e8daf319436b839f19ad1b5e54780c30dad0a969928671254a0a9236bcc65035e046c3ce9513024e054c3dd87ad0dad1eee63281af023613cc3ce47ad9d660a0c1098f970b523d44a9282791ec11b5e14786d68f1313241d945e98452229c2f483a308964dda3b4cb9f045e1cec36e90d7079e1ffc3f48a8e8d031504afa465380520a4a197c1350d020954329832e8ec716a401a87628db707a404c437980ee0de236bcf9522ca1b5c36d475f805a13ca391d1650da61b6e3ce84a322f51b4e36b86db0da51b5e16191830dae4594226917e8db71b6c8b2470b82ba1e7236dd17b0db6127c8bf46db9f2a1bfc2dd8de9088a45c236bd1830da645940f489f7088645c2369cf95230611448b246bba9e60c1235ac2510ce11abeaea81bf21fd1a96a2587be8ceb024411e88648cdf4c944cb466d9a2231943368b9f00e20744a1789011a3119b6688839f053519260618c5a880708cc068864886471384b6842b181a20ac420187cd064621da32cc22704662e1a32bc0c30075181e07f8606860b0c14327c7890ece0c4c18490528c93246cb924637a59e2702099c0c316bd04c609881330eb918b60c7820a891f562424793cd2541185e35886b7232637bc36d402baf7600aa306c60f0f390dfe1bf82208bfb315427f8c3c8bf70edc2cd879c8be359444b945cd866657fa2e5c33b1112555a2dbc12706761d9a2d8c119133116be20580a7097d168e6d283a1267916769d594748b030e8c0fb45179a22138ca8440b7a35e02da284d0991eb2114483e44c7ad1226dc5fb4477a10e57848264465965e5902223c68b0b05110625f928913a5103684c8f5b089e4202059c0291add00869cd80b30872464ca1482210042009c4ab4401856656ea1fac62707dd0cf6264867085fb02042d142f1804e03fc07e8a0927410ab6216850085330bc477b82fc852f171420f8298836702740d94259a61e208497a423196720dac01d82d7110657120ffc355164d07de2a183ee83bf31249f38c7c83971c8cb5341c1876e166c45e41899ebe42c422890ac824b455ca41915711da0af4156847308ae11740148125039606242278f4f1efa3e1c75895331ad106267c2913d22aa43748338eff04b252ea092d157296e455c47682910c1a520c23c845d08be0094803827b058204944f58188824b01e40e0804b0ab2076c21e802301164dc409241c183ee070451a8b87174227ec5a541db825a4f3a0e5c8ed22ae3bd489b8473039620343d6952f057a41820e5c45708ba52ec896415f88be11ca096c177009605ec0128fc908c2372a074c7310ba2145a04fc09f16ba2aac1a68b58813f027c55883471559027e1a9834916e100ee696844106ae26fa014c5b7005200ec04f81cb01d219cc992865b12b500ee01d815f0b6e00a409691fd08da1c2a0a3c9c51e9d00ee0af83390816027c0968291005203a42db827d051e04140a3828703b607fcb3e81df20f6420c8259097046200ec7ea9217093a225c221908f131a037c8444231a0964f8482d898d06021f442f58809211d077e2db802904fa03a4096829102be102c19c828f020a051c143809f03b607fc0ef87a3242e08c48c390c327c25b0444b423182be102c096829106720a3c0828147050e00a413e80e9013e076c0ff80392cfa077c3d5876f010e0a5c769844304610a5e0af85f1050e051c19c809f005204b42db93e12a6e278cad5854a8463057c205828f020a04b4014827d01d20a4404f8339028e0a1c0ed81ff007259f40ef87ab0ede021c0ad87a3242e1d4c0e58fe50d5a40ac3389027112e509c3f086f9246e0c7c2578a7483ff3c6c79984511d72110c7948dbf1cda182a01dc1050ed21e8c0ef8ed520f600ec04341df861a00e46d096112349076e786967d22fa45842d7906f078a354ca9b879c828f0a3c0828339013e04b401481db028e4e7c09d93dd0bba0dac59c92eb0c660b5a0a3c09f0672076c9d1828f020a00a413e812d15b6) (ReplayFast.packedGroup 6 0x2dbc28d83471111059e14d84cb02b607443a3823702061d241e7936d0ff6146c29a84a10fb21c1c12892db02ce2df41718b7282b707440ad84e3053622641c2c393073e2aba0adc1d12da25b4c0ad8393073e0d4c557415b92de211c92e96d103a21a6c17e84b907ee10c46218b432d0203dc938401f8972074411b829b2da20bf46218b5b190e2d942b4810307221d2436687070a365b4c1a2810f02b602e41c283910e921fc40c2854b003e0a144ac415b821e074414d843112de213490496d3068a038c03c815b030a0fda25cc1d105365b4417e8c43086212e41fb896f109a4824b6983450bd2043c0de80e30f1b01e40c245e98a6a10c43a384ff8186080a25cc5350e8e0eec09b81171282080c06e81b5253110c651792d714b10e160e8843085fb0a6cb6983452da2074411b87490d160bf4398862f2d024bac2ee951c85fb0a6c4b7884d2412211c41e96d3068a5b440e885690d7e1b34364907105fa28bc5ad84b916ca13fc23d878d047e2aac04f8d5f2092053c065838485fb1d1c96b8a59188a4ecc23d878d05fa2b7214dc1d1099617a4621829b16c517a60e884e302ce0fde555894f15b908461fb842882ff08444d84175925e05fa046c175011914b629685e88c93089c32440a38cd6028a40bc3612fe51f7612891be8f4f084c342406f843a01ba397c07719dd1c9e03b8842881f08cc2074025876a00922d9c28f0b651bde03b8c308b6b16d492542c582a60b1206cc0d9097d176e1168b3488271bc42ed400188260002244c2ab091105fe0bf88b082930524615417582f605d20cdc72711d101be037819a8d2f0e8c39744ab895647f230ecfb91a99093634b824c8b77102c4fa44bb80ee0612234c62716250c9e44e8eb6864b2c04558839915bd07be1e08325064e07ba17ec11705f90ce623496fe810b27548ee80850c390b0e23e8a7c848f57141234103abd218a42dd82130672229c25d81030dfe1bdc2bc820f28ee4adc56d82c30249040e15e87a72d06205c13e84bb102e008c3d38213236e03fc109810329061f740c2923915b6171a40bc0ff0426040ca4186530fbb084c25d87dd292d1e9e25d8213067235bc2dd93e08a9b15342fd43b98772501a101c89504064f623cdd0850f4e0d4c1a48a6c8da3064c13c90488c8707c448688be8b070cecb6895568863147c920833b2aae51142b68747109a5b44b69843124120c3c0de91eb10811536920833b2aae51144b7884d2da25b4c904830f1082056c36242b58782034415a45018a9a4914476854e89e71554be3854c8013446c279850900121144185833483a70e440e944f39ee63d241858f5883a72d7c6308c4f14ba14b428040338a8a1d2c01980ab03a500ce15f936328e651848ec94710e960014379828f1f560aec15584bf006611ca248c6690cd61f84051879b287a12fa136c09910b100ce88393630c1e00cca0e84050c1e41c494b821708d61f845968a87118e09b481340c98156491471580c9264a1ac4346885b15ea1cb21c4c8792fb102161198a3a808f18cc1404045902e011c022406d9fca021481e4005857e001403684c928c2197417d82ab29b65e8a036c6cf05560e22002c06d11ea00143a582bf04261c6c141946129e613cc14782ab051a09e40c983670d361ac433485830922190c10a820f0abe15e43798d7708161b44285956510b240e402389ef2af2125422189528da3084c88388592072011c15989ef0da223f422190c1214a253484f48fda14e4344b7690a091eb0a3c14684792d2610a2036c1d1005a01b41b3828d2f5101b6109806d23f123b60e89324882f02ac6ea8e17249d00960128416844700941114675804a19d214cc0250531068e01281a281470094051400d804a0032165c02505951896012862482cf00940b34109804a0422126c0250499216e012885a91d3009449d42ff804a0bfa349c0250d2523160129788833b00940ce48bb804a3282458c02519310c860128320834f00940d348a7804a2c12242c025090922960128918913f00944ad4897804a589a28ac0250a29192e012864a9127009475f4865804a373242fc0251b95210e0129228907700947d84837804a27321fcc02507f1007e012801e904300946b64811804a3132364c0250d9120260128bd48fc300945b547d1804a27c23e6c02514151efe0128a048f7700944f247ad804a27222d3c0250b4d072eb53835303951da6571811b15691bf6b4f8bfe8c5b0ef431643a7820a1d9c2e384a11066512cb8a865b226a006c0138547074e5b92357c6af1021106620c8c2e8daf040402589452881113e2278f048c1b487403b94ee889f183475986d7089e3c3a36bc60d1d663c34222849508a23c2478586fd1e25183678282c31e26110c784860d1e1a39b432cc4a30f3918362268f0e882f06741fd44118822443488184171dd1145e8b6959e881f08d4116865919aa035c5844405824e183207cc4d1253d03a666b85171a3231942028b21081e03e407483a11e02340c336c0292671145e66b840f26c6101459080e918ca0d4c2c34405881e035c5cf8a8f19ae101468c90d709ab4cc43f487fe880b103c06b8b9f151e089c07c95e7004a151468580c30322059c681896b193e04f42028c0a881f335c207866d01f1103e2078d111642138c3d6440f881e2c8466b835318c9)) (q (ReplayFast.packedGroup 6 0x7c3df862f0a36074434d816715762af45548ab5046a1d0c0e495471a9e03440ad4167822e0e7c5898227022e0e641cf87030a36053208bc0db0cd219ac00f87bf0c5e146c0e8869b022e2aac50a8aeb15862b8c11380d1027a2ba43a194e70392551c0add30508b616a4a8d413d942a1514573864925f64e6208bc0db0cd219ac00f87bf0e06146c0e88117145e2da45a18b61045a04f45b3854516ca4e9c2168b5b0eda4e4c040829516be205c6ac413d83a228bc48389030e060b7c0ad8b5c822f036c0e881270cd219ac00f87bf022e04f423a8a5f0a8a5bf4531842d205504f611281170cd219ac00f87bf0a3604f42a2829b01a2059c635819101861e4c92841678cd619a400f87bf022e151414d81670de61c0c28d88270c921dcc3ba925d0f2249c492882950316063c1c68c4482cf31bc4138c7c827b089406d851b027a32045e9856d07820344426920918b228fc07395d10e8e06d40ab87b0827b19ac334801f0f7e074438181170a3604f43a184fe827b31b45e88b7f027a1dcc324413da4ba2074418883d24e2551414a83e329b6198c6ac8c7b27ee141463a40db8cd219ac00f87bf027a07840b384e309ce32046368c6314ca036c62b88bf01a5059e09e81e10de61c0c28d81d1142a236446e8aeb15d22b0c97a877902ce0c920f0c13d0cd219ac00f87bf03a215140f08aab142a2bac57182a115cd0a6e5e788271799078609e86690cd6007c3df81d103c20c045178b6916c20a6c069430189a20784334866b003e04f42a2872b0e06045c1ca8385060229841b68a58870b19ac33487bf0e561c0c6348c4106db575c24687d1232a2612180c649104e1dcc6398c7d103a3624aeb41e18a8a04f43358669003e1efc0e8955718aa31445ae882714b504f6334866b003e1efc317872b03a206ec09e839f02360e640f0854505fa13441808a4714fe29ec53e8a730782064421680d5091a131409793ba8603046c1cf866b0cd2007c3df872b0e0621e41b6848d060233721b6c11b073e19ac334801f0f7e1cac381882710f2338c2468301898a46548f242fd9616286c4138b0e83c304f41cc839f03a206ec381851b03c2053458941e1827a0e7c4c981d10cd219ac00f870309c6139c5bf8cd501b63564b3a86131f5a1f4444f414d9622286c56488e311ce2c043a182e2827b0744334866b0e06146c0a681e1027a2ac446888d314222aec55483fd02b504f62718b8f16fe552451d8b5106a6036c09e93de83c32af42718bbc829b07443358669003e1efc37f81270e561a6c2a296fd03c25a045dc8abd17562d4c491946b123e123421684d109ce40a481893932e422ecc23f814d056616a43008d3e83c307442a286690cd6007c0dd87bf053607845168a39146e28cc9cc96372da907863358669003e1efc0e881270e06078455a8b89169a04641c993df0ece2dec14a83611ab10a6e1a280b3013d07860e885450e06146c33480d30dda2e345a48361085a4e9c9c98b77027b0a546ac4107820e0becac595ed0161007e33586f30e921c0c14d813d06021bcc3a487310d1619e43d78d9b13961bfc0e883bf2872310c00f81e116fe132c082809f0f365a043a19407108e0a8c81f903d1fea17a431e8c3d06da0952151c11707ee55620f0c01f0de61d24398868b0602074409e866b10121a243d78d9b13961bfc2a2971503c2171c04f879b01860a8c14982bb054e262430d857720e21f4c01042a3afc651d425f907083c3151437f851b00f25a041d3809f0f365c4c3b99209107a1ff4b428e130f01007e0e8813d0cd61bcc3a487311012366c37f870310b606144978285003e08f417e8221059204fc151800c803f1bcc6cd813d030a01e43a487310d160c040e88c430a3602145bf84cb003e2d7452d80c303c104f637987490e621a2c34487af1b36272c381866903a2049c3db92a72486216c1c584410de61d24398868b060207444e58d9b0f6e1c0c093885b0716310c1df810f0a3605dc50b80cb070a2dfc265801f010a2d746168a5b187a04f40c782b70f1e49421c2c1d1024e05c433586f31b360a140bb87490e621a2c18089cb0f6e1c0c42d838b1886202437f854505fa23ec44a854a860319ac37987490e621a2c34487af1b36272c381866903a212441c9839f05365f6c5be8b6f068e041426584cd09a22dfc83883850a8a08f442d971506020e22248c6f30e921cc434586891b36272c38186690cd6074414d97db1716210c24892150c9d12463798d9b03a21d244e5866b0e060a6c39886890cd25f6c3458b8b1086216c3d792a724860c04220c4412fb215c2220c6f30e921cc434586890f5e366c0e8907109221102180c2850602041444ac4cd012e41c243cc399196a209c6584301861a0c0482d9057092a416242dc20d042a085c0c18a1724f5210e09386ed2aae0c0404f8ff5073213445804571a3aa144a25cc40b1f5622f217ec85b2c110b8e3bc857085434e74324429b93961cc42d282a11011007e0e896d12da625bc423925d053612e4b6881d12da625bc423925d05360bf4621801f109620bc41a823716b6321c5b286cd0722074408187490e0e146c25683e120e2477c5ac935107c6584c4ba89ba85370d1451883472cb21a34999965504c65d2c5c0416782b60744081874909be0a6c0b3839120e20e4c1cf870723be) (q (ReplayFast.packedGroup 6 0x31640f381d30e7a25744b093f518a60fcc5e48e7d07820344319970110ee0b4c1318295013a03d461694b903264fdcae187b524920e4409883af0b06505207ac3eb11de0cbc19580f5299d07d6628846d01a9079e27781c683c304b406a41d39a7a572c38b86aa825b11b462b808d16ba31640968a5a838f11b462b40d592f6316452d8c4f038e035456f41c78bc61cf427881c710ea2204ba99642838f1df43c58d5f040a4f5206ac97b011a03545ae408d81ae0232057c081015d064645b838a81ab313c52d84e501aa167a0adca5b18b231740ad8b5d02cf4f6c5e4415b98b2315462e86c114b6056c1228bc882b7316409f8c5d14b6315c0908adf179203442c988730ef6357c2368c4e827f296c62c8c5518a2164440e8869027e4ffc62e413f94b6315462c8c510b222074423954118ae20943be93630c922d7206aca5b18b2035462b812d91062f2206acc5914b6089c05c8bc901a24f6c0728c5d0ee61dec40e887301aa31442368c4f2e5600044bd40d59792316452d93970b2210ac62a8fc5041a4602046c5bb189e023406a82bf0e5d035604680b900ee315c52d851b025a15240008c5918aa25ec90692f509c201e442591db141a20d406a8c2c825b02342dd8c4f00ee08e40fa8c5714b6317439c81ed0a3601dc46280c71cb204fc45d807903cd023662b85bb189e331c1e1808d0a360ed462e873926fe2124433851b07221ba436183af1879023603b82891d1a023404940db877203445e440d59006314a057cc57015e540c52d40af8e7e1ce44bd80a38002317200fc717135d00460a98c532aae04dc2ed4001805203540578001002207443a480a32bce036c39286f10d9a4a2400f86cd0de21b3c37a8725025a521c71582c8825b1bc436786f50d961b34392812d0f3e21f2096c12d20e20b240eb805d000a5dca096d6730809045e9209557288a011e3a2804681b7040c06d41078a7e411a06dc0110146036c05780010e921c1c15f8429020e174443e41078e62366c3458b070ca5036e00887490e0e07440518579041a094406a80af000219a433584730fc2088c6cd86890d16202440882a90c365c54215845d111612fc0e940a388ea1f840818001002219ac3a480a30e0e366c3988809055238f43e984788147035400090bf251219ac3dd86cf0dea1c943f080d5015e000400881d10e920d8413c8d730c72028ca4f855125461294465860b1c42558481a92410676183c04082a3270d03560e8812706ca066c057800103a2049c1b286530022040c92187490e0e094496d8fd2815f00443a482b902061c1c1419288800300a4146800081471b3408180110e92007e364949f00130f7402e40018022040c334866b2d664e8c15f82850cd219acb59868d04f6004408193a3072254740e8869b003e109404b80090206000432191d68003049c08191071f961bb441981050b6e44dc8968ee7000100260e88127007a102c00881030cd219acb5993a304a21a34a8e869b074e027c29f80091f8614241d6825a803f19ac33496b30d1a5474944801103a2007c23c95e7024e525c352944b07ba2bd4357809e802302bc00880a3084e0a3488540af81461bcc3818749015e1e64a5a40af8cd219ac00887bf01461c0c0e885950c2602bc14787a7000a51c4bec8474815f00a4885401181461bcc3a489cb0e621ebc34497e10cd61bfc05186f31b361ebc3a487310d1620240088653085202bc3e984750a8a22ca057c2a71c79004633586f30e921cc4404868b1396028c00881d10e061bcc37f8095012e035423a96091f1a15142bb80af08710356236854f2c1210cc7c640a380221bcc37f87030cd219ac0e8874908e61f843988d9b0f5e1a2c40480a3080a035400f80db125e11e423584350ce9036e045901d025a3e3206acd9b0f5e1cc434580a3080a202485f92cf24864a9c80e8fab08f22594235823d29863c1c16440a3897222f40359672803f1d246ba95872832028a008c0110cd219ac00f87bf2c2611ca008c0110cd619a400f87bf0a8a5bf408b815b0232036c0e881270dfe1c0c3a4869b01aa0a3c1b0903f207a40ac2d483d70bfe11cc2058577020e1c4cab28ff5206609dc12486551a7e3f9206ac6690cd6007c00887bf0e56244c23940118022056c0e882c5022e046406d86690cd6007c3df851b01aa0e7c1cc81670ada212c4238787106a20bc40e883d137212a423d819117fe2f945ec8bf704b2551421583e326a64fdc5fd850517f10646068856d109a482406196fe82cf19ac334801f0f7e045c0e8851b0c5e036c0ad801101aa0e7c16281190e065ae45bf8bfd02ce28fc3b9877524ba1e4416981c7052a18220b3c11703a2146c00f866b0cd21efc06d815b0022030c06ac2c501aa2e3c5de8ba906a6034a06ac1190ada212c423882f103a12b406a8b91098e110caf2401182b6045c06d86690cd6007c3df862f0a3607440088a33147603561a9888880230b1408c839f15022a0c0088a4714f61d0c2b6941301aa212c4238a6d08b620bc40e83e30952116423d842b26a64fdc1618a7e82b7045c0e8815b14220e7c50d415b822e19a4335801f0f7e056c2a28167073e046c17e41678cd219ac3df87030a3607445548ab515724e9c9cc842d155e207c9c9848d107e0a546ac9297031613f423e8807156d056e06d86690cd6) (ReplayFast.packedGroup 6 0x78477f84991df6076c0808761025507860c48ef503c2071a0edc5b303b5078673684431df1076e14982bb0311071e4198ef483133ac42288ef482ff4f7ca22415f80b2016c9fd413382fe02bca41875f02be04cc205823d02a60a3c0c48f55220e0d943389181286e54947dd8279092a43220bfc0af29061d7c0bf815f0816054c2258451038e461421184010b5206247aa952504f2269a0e3c0af02f60f8cbaf417f815e520c3af817f1f4a04cc11e83650ce24604a1b84951f7505fe05781330ebe08f4147818902fe0d942218671230250dc320418982f608f406b80510b7a10bc78383650ce6085c48290d5071105fe05794830ebe057c147840b02a63d5420085a92a4a09e47b1415f815e1d7c0bd94831d6d04cea41875f0a9502be084807f015e04cc3af8213051e0712099c07f02e6035c4fb80af02120624109823d02be04cc23991d703ba117420d841503f646242298f9882bf579c2d7815f0d6504ce2d782eb02fd02be09980af0e064ada057c13301ae0edc057964d0f6e25ac33840af81ae15540574189847a1c7430a817f256504ce03f875f051e05cc1098109047a035c0a9818920e254e4341874b00021b3c992850d02fe3adc20081330c960a0c7d58f5504f20ba430890cb1eca111485e4133aa72000407488050bc2084c0a9858f0b7a3d5404482e9235a103c02c805706be09e4bd6867711ee3d740c5830702660b1a0c4c2131f1a3e4c448868482ff550c71997ab044105c614784be81b30c0c208407f847a042490080d90e9a056c967807f0206035c0a991d913823c1c0149107097e005c0c440d9847a0424967846724f6035c06c92b71e0e3c5c0b840d9847a04240c3814108ce4b3c239920101ae05fc9598721038e11ac06c89f7185e04920e3c23d02124b3c08181872402035c3b58f3f10f905fe11e8109030e05040818467240205fc06c876b2886071415d9602838b0c9c20040d9820603640fe85f50c4e27f20bfc1090206119c06b817e83135a640a39525031209f4b478611225a3df4228914082ff30bca9c817f24f252420bfce6d057e448a0b8c2931072273a084c1092bce4adc338410982120a1406b817b1186040c8c6817f0aaa0004381932505e104260bd810910b64aca084c0fd042e1c84239810908d615640064109809601ac11e817102f611cc22e85750e961c7c10b918d10fa281c72f8995021213120bfc861047a2694148918108e6076c41b8519251219c20adc9950b9e175435e41498a8e400209fc5ef0d121af204fc46d013d04b627397b2822317e421440f58222071206dd4b902621ed2051c0d1031e0634294409f8356025c11e80d7140205fc594408d80020234236826b024e555ca418db1201e0cd48eb849f2cc6410a046c26b024e555ca41874d011a17e40518d6f0dda162c885879b013e000406185550bf60354a3894612fb2208466040d59e8e3d047a184950a063d12051c5f9011a09ac0939557000215542fd86d91b36028ca418f43051a174421440a39b8e51c414697d8811b09acaab846d0d16049ca4180010aaa17ec0a488172d065e7c9db82bf2a4646747a14011811a35f4008408d814619c43a58a5b011a2d740088457020604fc061853f0a8a1c6c9599557024e0afc7a440a38146296c04680db16b902beaf38670811b035452d808d15be3164008812d18ae1d0c27186ef11ca211c215925d103a5514057815b2b8231740e380f512f5071e0968c5714b6023456f8c590022138c472842b02b6570462e8533034202bc62787430dde211c40e954507c6212443380d518a617e4b9d8269041e087441d8167187a1b0c0e3839106e610a20e3c7430dd1059e1d7979e82b7023456f812d18ae004452d8c590e861bbc423881d2a8a0f8c06a8c53088e04b40ad40f58f7a17ac07a415b92f6315c62a851d0022296c62c808d15be1d0c3778847103a55141f1883d109621ec27180d518a619c409d8789008217f4afd8c2c815f00440578a5a825b004422b813f0a8e143a06ac12d26c6317406a8c55095e466461e86c3077a316439b808d15be134409b80110c62056c23d8167055e12da0b3c0d518aa04b42a3867b281e25ea0adc547114655ba096c0d518aa023456f84d114b63164008863118ae1d0c47286ef0856212c42395c1106a207462e954507ce04b423d84b326a60bb461e412d8022316452d8c5707ca2b7c09b822d08ae25744b08c39096e19fc263862310250356008845709ea04fa008cc5101aa00442368c5918ae331c5e486331cb6028a008c01114b602345ae800118ba036e0b38c588023296c627800115be04b42ee80db09ce056caab8bc901a2176c008813526720d84616415b820631746278c5902b6189c1f0853d0a8e46a206dcadf14b6313c62b84ed0102036c62c412d95be31640008c5d025a21bc3138644825b296c627808118b2000462e8737109a56fc62b815b18b2296c0008c5d0c4e1d343ea97cb16b9035606a8c4f12f6316452d8bc901a25cac0cc887315be1dec0468b5d044e030c07240d598a2071c4bd80d518a204b456f835115b6102c1a2959f1096211c41a925d03c2314cae691b901eb316407a8a5a83c3316452d958904c603d6ba58bc881ab314406a897b03c207d456f8c572b3e2134904884724ba212c43d87df14b608b428b807d10a6))))) (q (q (q (ReplayFast.packedGroup 6 0x2bea056c0010b3502862f988772c1501ce1b2823d0e9a017c09f80732402265401484be80e708f4039810902e901ce11e874d027e009c05089950122579c4b580d700be03840c1892f00e60a44944910b03820e3c05685a481c3035c6aa40a184120514a86405f821a345402f8b2519b60284070896b19460d1c63340e199b6028468d835518cd028666d8a9301d2235c3ff877b0142043468a805f164a035c5d180af0f1a5c4a06fc15f01bd028e0619713116a0334067800711a902866068cdb152603a41a288d70ffe1dec0868d1500be2c9406b97e71745017e02f81bf19b5017e02f80a11989017e02f80a306c2328c09a8a9301d2336c46b87f7045a0eec60680d1056e319c0868d150e9a15940cb8ba32f96343a050c0e9181a18cc66d874500be084c549836901422e8c1d78283050102860748a9319b630349ef805f01460d84651813511ae1fdc11683bb01a20adc050863318ce49743a289db13b2073c0c6807d0a52180472140a39a3613a40b6405f952603a466d88d70ffa21bc3fb925d0e8a0eec0b6822d13b6276402f804d00fa05640708ba3181a18cc06893df056e0284051860128690386070816d00be01340ae8767021a34540f5940f09d2346a070ca93045a05b402f804d02ba0564070836900fa03a466d88d70ffa21bc3fb925d0e8a0eec4ed89d9181a18cc06893df286a188415b8295014214a4a6d81951a1d038654980e919b6235c3ff8745198a50bc0de8ba30352071c15d80e0838f2a4c07488d70fee0eec0868d151ef24dc406e8d0f032e0ada0d4d42f01d2336c3a28a93057203862018c0c80bf040c54980e919b6235c0e3942f00be01e40a987ff0ef61fec3c3876701c206a405c9490838f054ca4b810d1a2a017c3b388b9279e08ec0cf89a482db05b454980e919b61d140dc416d99b603a460686331526235c3fb925d10ee1fec3ef93df0e8a0f0411689db13b226bcb7785a90b8a18040b6869b040e0cbc42a416d98ce2a4c074874511ae1fec68d89371946303431987f724ba21dc13189db13b205b4683819305b2562443d87d902321aa41748318837f0d4c63341bd8f2a063c2f3862c830f0d8c74481430d1a061ca49806900964032041c67d0902212c3ef82350696074c19881390bbe020a0dcc22f07a21fec3c38fb3281906c608c835309a223e20c4c7ed089105be11c80770305048611e868b2119032609081890a8a530c9b1857700521be438187a7051a498c23685af019104860b781890a8a530c9b187030dfe04840dc4189831211d422e847900520a3421441898e06062442b83fa8313062438181b1024205bc37986ff0b7206e20d8c12102de1c0c37f84c9036206e430c80b505564e820dcc2c91d46194a0d8c4c90242062423a846108f205bca058653012e0254047823f1605048609086f9036106260c48703041a085444886ff02421be416481b1800219ba0c4d543042a11d42308e27246a11d20b7c6f90e0606242da816f08ea117423c800102421f3c0d88ea3085106c60b784790df20004090866f264a550c37985d313c21c0438186030b720cdc9c4418982de1be400081210cde1c0c37f8501119105be000932502421be433787030dfe1514a6182f28243117c090919282571d4409341218a8a11d208ec42923663872080cc850c4e320207dc469162d03c64f0866f00025d62077c07f030903ae93c93250969039e419801281bf033c07340c58b56201a055cead08963b6a04ccac902422d22032c1cb2d4e07fc58540638cae5712030c429097e03a202fc10f020a20cc0ae801280872a5c36084750086287c6678a5e8087035c2968a36807f178c2788e50806f021425d851e806311748a4880708464b7c06f84088027000c148804c800701340958103227241841218003035e02647bd803f00621d9c0de81bf223e0aa486c809d002643ac077830b25e61eac8f7913505c244b41ea875d00c6071a009c12b20c201340819139000606bc04c8f7b002644c40188767037a447c15490d90c0206fc01b928d06d2492201bd131226a1ee43d192f3061643ac06f81888027013409590610c0a040c89c8003035e02647bd80310ece06f40d881b9226e03c41ec911f055243643009061007e090c70f827b2a0242b400987a30b8a1e84bb2865100be01843f54031809a04ac8308003035e0264092906101323dec01882a921b200dc8988101128a5e3201bc1032272180489b804b006e4184302824307b254043d187a10caa487487540378b8a071a018d061020644e404c8f7b226e0b2413d90ad0b8a447c830803f0096230c093860d020203ec0bb90eb226222441838655115a44ba001c04d0256040c89c9061226e076c7bd82bf223e000c36d80990ece078c06281d900860c4c4d280372c22041480388c5225a1eac07585c30f0604742748df480070afc88f82ab21b2040c89c90610c0a44d4371800321d609ec8569145006202ac89680650ece1d6c24d816f06d244c43d1888528a9019607f95a700c9076e026812b0172049405c810303c20b240829061007e040c89b81db05c244fc89685c32a6a4e420f0c10502064184302913703b60b843ab919d227e44b422b91310b8612c41f490e31019076e0c49138838f09ec8564189889644ba095c285009b3bd402681031e0501360c481c7009a) (ReplayFast.packedGroup 6 0x4c741c88133000255dcb2e819f17a203449388019052a0984a76838682671a34ab185f90022025435e8001190a04cc9988c4716ce21448f14141802229944208bd0827b0564026413394ca1f0400840f780221d3400480f702660ffc535940f2f96189c236851b14c62474021413381ee0e44008874d290618cc11981330c4e5bbc1a284c30bf2442c078413380220024577881718760d34069811681ef00443a280090c6603dc06897252e6250ac3ff86270896208c987811788da31c207bca1514d608bc3138950814b00443a280a508f202bc0398627020608cc319973106ca48541c884c2814b034431980a501d603dcb9c92b1020103de008822d01ee318c72d800100bd03ae052822d01a218cc004810300221d1407580f718ce4f6c73197312dde36dc5af80b9072250bc1a28af504c608ec97284c31f72259a07bcd5f24ca5b2a075c0110e8a0024052869b01a25ce40408d5f281a1dcc1a2925d0cda49c431380f718f10296068863300220004119810315de13047318e5b27b65cc405c8ae915560e4480a823b09864b94153861c80d311e400481030c6625ec39e80690c8e21cc43488750ef64974400801124e2266cb4b972500924e0c14a80a507221b1480a80b9098602d611d861d25c901a626081992e7101264f9823301ae2852019c01b004e525c3d6807f03050026004803300924d8c0648133024d012601980090aee1d2c3798049015e1dc404b879924ae00a41c44049acbe00ca01dc2cb254900ce014804900d24d8c05a860f0012040c01d803301d6183c081828d038903ae004828d0b5d02d60248009020601a401d803300021ab45968f43014e4f0c1b3403b809201a405a87670012000428d936301d625ec123803b06d6045c3a2839f291a5c9208bc04926c62a1c01d962b162903ae0248069016a1d9c0008a872c3a0daa05ac00126c651ac0e9860f0bc60f8427291a280d3012400485450a364d8c2368069000202d412381170f3a074caab80eb027a00ec1568064822f01249b1824708da00242a2811712f6074c3b3803b00ca0e7c4138cec822f01249b1824708da00242a281170ece00ec0328827027a00441ab8b0e827b0d541ac8ae6822f4d8c123846d0012555c075803b00ca0d541ac813d05ad03aea358159020a0134069815d0ed101a600493630aee012400080b500d203ac146947108da15143a583670e26201c48297d881d70d140818f4328d649043d39557052a05fa062c11728d502d6381800880930024381804880d303240044049a6c6002402482bb000215143a580c90de64c9448280f10b7a18bcb79863b0b4e192c236865d050a06149408171254a040c03480b52eda152a05ac11b1e8501a6074897b16be317c63086c7187d01266a58001001215142bb936300d203240629715012e02d4a3894612a560a340248197105a09b40a186bb21be27fc61785f512f61f1400840b5820602d2062c86300d102d681c8f430a963ebc24b8f9d0896463a034c001120a00242bb81810282506c2a29335141e4a048f081850206441c0a99363071209cc0d48407254a12fc838844f216a113c8d68dc520dd002695b810300d21d2c05a80010496120c9b180090e364e8c71580b9068a075c816897b28d64904a22873d01a222d400840b580d2040c000874b0e0e092c9cf80b480131d2c0348103273e00243838001049602d620982c9016a21f2004c74b00124acc0348103273e4e8c38d800126c6518471594f320925b32004d2b726c6049c03481030e361d2ca828e2f27460022034c2c100d209e40008069018a0afc3a592b308da0d9c9928251032621f421b843b01d6009c6b840c5a56e01a41b38683018a2cb415f91d680d34adc00081c100d209441a141c1a6c607042368001038d07061c885870dda06ec1e487fd10de049c3b3872d00025114b9581d280d301a4000874b256611b40e08adb038d01a60e080011b86073c3a586f50ba64d8c0e581d900d201d44b4872d047a4eba0ecc1c10e961bd47e941d3aab625ea0e7c74b0dea174c9b1924304e5072e3a586f50ba6070413981c100d201d40008dc3097e30ba0e0c74b2d7a0704128833e838f4c948a2924f02490706346826326c607040e3824703760b5c031c36b01a218cc43b87cb0ef6018c07241c7890608f4b8440d981b23b620e0c1c10b7a0e44241868d26c61d9c13d8ce7048e161c37683f12889070634686910ce506fe284845327f906f620d9136835308742e6419793da48c2085ccf5021605d467b8cf115163fac426886f0b2630020cac11b23a505d60858cf1150a33d40ca8175172506560858cf10a62158c23d81a10a92042c67a8cf1151649a4425882f032a5c1cad896ae832b0ed40f9417591063002085c10b197633d454281751726026c67b85450186004465e853f023607e47a482bf0f3905d654280d7162a08b467a936319ee042c65d8c010b26267c43580b910ce4dc41c886ea821733d40858cf703561b645428c010c6603449ed8593172621a492e82d3052a0ebc1c6410b83561b64bc8874b0a8a3f143418a09281618a4315866702161d5c3df8865289505b631980d1078207bc158415f828e13dc2268e6d20cd056603c80e70026041424a94830dae45348a580970dae01e4009812703d211447c0410981924e8a070c36b12ce)) (q (ReplayFast.packedGroup 6 0x246448049028a035c099c13309aa2da20a2c015001232240a28b69074601240748aeb01021cec119859917a5051602480e915d6020400a800919121cec11d8145068a2bec3468bd32ac6210490487fd2e4a0e443bf848b0293267446295a5002e52120a2c0e9002a2bac273804901020024644873b0371012600a8011009208bc533800914d6189c0a28a2f07fe07da0a2ca67002a00245358627028a04040088049045e054c11d853d097a0e441cb866d14822964530863301ee067c0a484d12d962974531886d10e60f8423e882f1036115425380b9021e13cc94a414582020d8452b801500220124533800914d6189c6e98a40809300540048a1501ae0ffc008804914ce12f45354121847a1d3409089310d1635da080c01500330024338401582ae00540808019002208dc9348853100205140b6897b09c2290498888d707220d1416b819d0e2a0a720b6c16d002a29020b6c1450002055c00c8101002208dc934885310020054081931111ae0e441a28bd7072e2f1c0388ac3069a2f14346899d2ac623140b783910d1a0d144ce9563118a0a9c14f95a5002e54541a0827b00a505160a280151685055e0ab8015028a2d0c00c801112de214c40082370a3632cc0088001076a25eca59834506f204ea00ac0190a6200520abc01909c225ec0008cb2802b040431981450032004411b888926da0e4400a8a2f02ae05b20b7c6652dc505b61a28019002208dc080897b2b8a59c40ce809714b9055e0008e5b14d50056934884724ba213c4298633260253ac3a19547039249c443b81b306de0dc415a801502da055c34f835b0fc652e20a2c0190a6a05144bd816f003208ac0809269035e00449b69355072200041ff898713061de449f416f828a25ec000801917ae4d540084145803213840088f9f003214d434d84e1028a08ac080926910a620040089315072239141a2884d10de211c92e81af046205bc21890df148218cc46f96710bba297404b817104c609d416a82d101960a5494b8603041a3cfc95a416f803214d408087431106030cac08137125224b4089c203019a033c003811311c223520a2c011003213840d78101028a29ac44185f12da105161d188a082830fccaf541018202004209bc0c30a7104060808aeb00321d1c533813719124d545b48901047201dc1c8877f0dee067ca428e6703e602e4065851b27b104de09b810115d600643a38a67046a05041c88145108e2134429925d241220041e883450bea1d945e99383108202e403c829d2ca649ec5338bd301a2502c95293ad052a0a7c1778299059e09841318652828b25ec270896e82830c8c4bd413782022bac00c813326da14cc0008c888267000464483a30efe01c45b4410180321d1c533823502a604044bd813318ee135c2b9884b108e2134429883524ba4824b698801026e054c3a38a67046a0d1457d8bd301a24e0c4209725056a4ac405c8079072206d4074800116d217e4644877f14ce2f4c068819704c621dc1678717052a1c64a6d8c7c826704044bd815300321d1c53386ef108e4974099834515f656240a7826317a6034497c92b118de5e5c07441338032138cb694101859a006204ec14502dd00ee04b84ba803302741a28c8114ca0044119801918c604cc574803b0722036c4bd85e310ae2f445b380d111be030c9ab403b8032318c5328011046632043a283cf0ffa21bc01d8001030225ea01dc01114ca08cc64084bd190900665328011046632043a28019079e1ff4437803b190a164c5e8403b802229941198c810e8a00641e787ff00760ed40838b66807732040088745013a0d1453280011672215c5e8856716cd00665328011046602741a28c81072200640008c3516721dc442b80f317a22dfc00b814100764a5c13782f480330e440809577199a02741a2810310ae2ba459c88bf00321a4c34692ed27d2558c00b829f0385065e479896705263ee4a8a417f8c6608cc3a283cf12a2364c3fb85a9040e17920b8d4d505261c7c395866e828303cc04b81430eca0f1ca6a871f0e560504149826105720bfa0a0c5dd0bee364c1c882fe81b70004abb8071199902765e880db14ca320400888d70ffe1dec04e93df27060a5405c87a714ca040406183b516cd036e5328c810022235c3fe886f0e8a50d45e8409d833205fc0088a6517a203446408633033201340cb8ae900fa08b40b8810f12da25c43a288d727be26bc45a87f7013a49740a088772d36266409a80da832f3204532807716ce004446b87ff0ef65f9c5e8417194ca06640268c6301022ba40b8897b14ca320400888d7032e1ff20ccc15918c60664bae8104833305640cc876702e2070672093ce833301e408780e6832f21bc0c0d72b17a105fe0828767009a06140ae8ae882e305c403b8011000205fc5328c810022235c3fc886718c623ac6369577190a2d9c0829007251211741208c7b03023c4415c83f117a10606025806b0dae225a0bfca651902177403b8b67044e5ec44d74171802205066408a65028209945b38001190632120a0c10502b2299464088d70ffe208c0ea8111190229941f183f32a8a31b2099cbd114ca318c64080112e9a25ec0008081045a21043b9920924ba1ff4938931d052a0e44abb965d03364fa200cc01119021d14532822d02a604f459c88bf02821dcc904925d0ffa) (q (ReplayFast.packedGroup 6 0xee11b8a46805700ac6008695002100ae01d802b15aa0b345ff402b807608d40158ac909de0b5cad487171cb500ee0cc823500ee02740cf803b125e501c4298801028606844ff94b28343050c01d8bd9268a00420a1c0770472050c3ac971c833f027411a83450b760044b62819f17ea2fe404b8a0c833f08d439c83bb29660b7444485a3003e1fdc36f869d033d02765ff85bb002203a41ef8097141a305201dc03b013a30120ccc19916aa2d4c5a4802b877608d439c84e1124e14ccb6996d100565d04423869f0dc2067e31e825483334d545ff853b046a189c015419788da30420c0cad919062aa20bec19b04ca49ec45b41718c4e017a054c163015105be61383a117fd05b652a83a1148d055e5fe8c21121e304a06cc0d912d102be057847882ab0d7c33b401f803e1f220a8cce909a6017a0a7c3a50021012639b86270a8601220a6d7df148d05265c88b95171200bc5c640ed834215240f940dd81ba0adc0aa80ed115d051602681bd020904ce765841d205d045ea0c8561200d04062ae91d081ef107420f88cc81d70c443ce40a5860a0042034cc25184e2fbc1008bde80931fa4439888f2635006e00880491422006c51583a5144e284c50d862726d1006e0048a25000228a400d8010809302940008a2b009201a2052c0110092289400d8a2880930024515801114360e8407580a5009203dc511852713d20d14405879a81ef151c0048a2b281e35aa075c00914561b0c0528a18809301243138a2680932884075874d014a28643618049144e1cdc373888f0fea5ed4be58a2281d7029450c86c30092286c1dd8a270e6e28a433d86e7111a221c43d825509b218c450e846d143d02960248a27142618cc03480a524de288a052c19f075e4eb42a3848929b501a60248a1b12022892024ca1b004f0e84008401b8d36138400d80eb004e11ec0a8804900d22cac0328b0c80d303ac013847b0d36054443f404990fe2882013c0eb09c21cfc0138049046a01a4a03856f0ac614745994049803628841ef8a1a804f1a6c00d884b10f601240138a212b8a280a024c69b00362cac1b58a02804f03ac34d801b09c20194586867b004e19c200dc01d09c2012400d8a11157a501c425887b002a201c556401b8092040400d86d1014a04ec27096d301ee009e09d94d68037201c17c82f70d1e006c013889282031e2405240f78cfa2bca024c0a501d61e2405280eb02760124270924901ee0404b69976082031a6c0329407109621ec00a86a715e619e40a79411209103de09d898f162503ae024801d09c2284455e80652aad029634d867080d3138411a9407124e2cfa024c69b009219c2032c35505b90126298869b09c21cfc2b5884b105e12a423d8569020601240938069205a3d0c289854f28c206aca79806480d3032481d4049a64a04ec26485630766012403280c9248a37c2032c103205a3d0c38182bb2ac901269928103220a10f402091ef10fa4bbc14193a0808307a43af9144803b14d427092d90d3619c411588a910921e449398b13045615a458083b1029900561a580408023004405280eb0e8a01240348065003a005400488d72e4a39141a688170b0902963ff877b0092019400e8015001202945b68649022d029600e80150ffa21bc075806501ee4ffc05240f781d6320c02440eb80d201940248015001232245b483a301d61ffc3ca80c30d0103ae00a8009191201945b483a30e765c940244069803a0054004806912f603ac1358aee81d703ac034897b00ca012407b8c83155503de00e826b002903ae00a806912f601940248009191204cc57540a588da2d82034c69b0201019600e801508da005406b800900ca2bbc0758c7080cb0194024823300d212f4637406980ca012445580650e760124119801501ae02944bd97d1079a1fe4433806912123122052c73b00ca005406b801d009208cc3a697cb281e146c05280f718fa10b440b8afb079a1ffc3fa81df00d30ebc03440f7809208cc1fa40a5809208cc1fa8c6e80cb005406b801d001202946378c710c4e019407b8bcc80cb0124637823300ca5bbc3198bcc814b005406b8009014a2bbc075c01500123224024907901a625ec1a2834d016630ea052c39700920e4400a80d7003a00240349015189241e4069897b069a03dc40b8bc480d31cec024801504760074080874d2f9602941a2806918fa58e45e940a5833e4eb431296ab27d21fc431d89cb240657b4422406981a6012200ec015003a25ec0a2800900d201cc0758bd680d300744bd8145002a00240248069014a01246418b4280d3051400e897b002a035c03480eb809203ac00a4069802a00744bd823b01ae01a40a28745009208cc56184e7097a05f45348391072e0d145e2848b178e1a34ab1814880d300744bd8049028a005400480a51795007634d8049028a0054004806900be5d342f18aef01ae2db40ab801d0be1055e00a800900d20514024805f0bc608cc6c98bd680d305143a2804900d25c943fd87fd10f621bc0ab85e32c861c5c27286a282af0514024806917961d14b9287fd10de164a034c69b00920514119801500120e8c0348b5f01ae2a1cb9c973f179501a61d1869b00920514119801500125d342f1806901ae17c43198709248e26bc4368079068a21ec90084d916c501a6024814500d22b0a0a2c101002a) (ReplayFast.packedGroup 6 0x3b6021803b001217c400880a301da002452a80690e8a0d541e581070ffd03b603480430076004438680a38012009c0348a5316aa02766418c288077009c01d8073984204dc0cc403b8022009c034835500e6258c01d40738022010c0398355010a01a4527894b128e2d4446b87ff0ef61d14051818d11ae1ffc3bd8795073e1d1406180f5014501ce1aa80690e8a01ccb1987ff109e027442e8a4e80e74e345a84043804e010c06b8073013e03e447080ec81f304ec61040ed804e035c039809f076a03b4008835501f2301ca408c0881f3009c06b8073013e0ed404b811e813f0664611407381ae0044013806900563084527801f1812025c506815680870044013806905ae006c56b802f15a6002456c86270cc1007e119801e805f00740cc4027804e00bc0864027808601cc52780690c4e027c51680d7003614f4117802707dd027e31382290b0101ce02180690466009c25e40438002308c017800100be29540398ad9010201a43a284e703720d4c008402f808600bc04f8533004e4c4204fc09f000200bc0218ad909c603e4008409f800200bc02182650be24c44299853516ad00be0348043000200bc132826b1846320c5a8402f80860004034809f15b22b4c3a681812f9611b4568802f1599027e0348043013e00040088353023206c446b87fb0ff21f64433816902ca308c60983a10f3a0c5c9f7812705b230640b38065033e0b6c5ee4165808601a4008835311ae1fec3ef87d90f0e06c408c8233013e00042fc869b102e06cc60b8bdb074205bc09a8723063a1c440b2821f066106ce3a6804300d200441a98119013e00042fc933908da25dcb2d8d9b0d7e05bc0cbc0d3182105be00883a12e1a1e7428d940f024d05a60348011036204641a9809f00021d14082821906c204bc09a8be317ba2f6c1d081690e9a1a2cb9d84c50f3a2d14a048db12de639ca07cc0692da20b741d0835315b1010e0008043149e295407c82650366006a07cc043149e00040de8a548087205c5218011068e1d340008a5500d203e4516940f2f9611b428d8a4d0c4e00bc02140f98e0a01a204fc09f032e293c40b8a43000229540348011068e03e41d78a2d0a82189c37240f98022027c0cb800114aa293c03283b70d860994a07801b0a365c3204fc001072201a43a297250ff2219c0e3809f075e019436192870a36503c0cb809f00220ebc032826500d21d141c897250ff61f643c3823315a60d4c08c80f92a9a304c0cf8bdc813f000404f839102dd027e0cb8001013d071e034874507225c943fb87e7032e308c3a6881717c605bc1c883af2f96019400893c91839065e1c8819726225b44299853509c6000456c826516ad065e31a800114a905be03487452e4a1ff4437816f16ae4ffc2368b4c82df01a43a297250ffe1dec6418649032d048603487452e4a1fe4433823316ae189c9f783ef169e593428d93d0813f0e440348c23149e189c119847080d300440348c270012307c0008c2506aa263a034c6dd0ce2048404f8b530dba2944119874d00d20d845ef801111fe05bc3fc88672f9614ac60d4069824201a456a801106a60414268866d182904860348ad50366307a04fd3310ffe0e8c3f48a5080d301a45ef86dd013e066460f8e9701d2035c0e38b52813f01a45ef86dd12d60752034c121039630941a786dd0332307c06b8b5327a61fe443387fb0fbe048418f801100d2090460d86d90356027c60a93bd05b20642090c0e90242073c612412181d21b741b281d303b21d3411e812100ca0c7c00883b71c8e0dea090c3650d2600441a381052bce0d9442d8121099a30520ecc6dd03ab074c5a99355183d074e03880d70342307a0e7c6dd0d3621c40cc8b5301ae307a0e5ca510a2209940878b5301861a5a0e3cc2526621fe443383a314a208cc8b984e50e22361400841b3804e4ae200fc5e306aa007a0d0c0650342300c0d98393002106ce0d08065180606cc5ab81992da2071c02f826509c62b620e3c1a11806137cb6841b394aa0e549bd41a180ca06840d989b316a506ce03286c3038e06cc5a4839d0a764e04b188848836714cc0d941c7948e06f69aa8a2c834301940cc81a1148e0e5c95c801b04ca29248fd8010834301940d08bff072e24020d0c0650a6606840d9c3972621068629992f51092219c03286c32d6226820cfc361101506660cf819880cb06845f88065033e2fb40d98b4701ae2b1c5f78a4517ca5d345f3907908da2fa20d9ca4517de01945f98c8317c901965f781a117e229140048bed00ca2f920d0c1b300022fcc0d08010836700245f981bd168e06cc00841bd97ca2fbc6418a44836706cc0d0800117e506ce5f28bef00121d3406b8bf3158e0e849f687f910ce4fbcbe58bea83432fb434a8be4833300ac614413b800204de01d8c0102762d5429a9311073e0042089c5350e86030cac08113026d04ee600801d00ee263c1a2819913fd0076008801d007608d409d873f159213bcacf832910962f643c381a116921ae4102813683430fec13c8ac90022585c5fc84c9032504ee600801d803a04ec5aa8ad7232e004200ec01d027704ec2d0401d859a2aa400e8010833f00ec0158c03184e01962708065002106664978142807700ec529409d89d625ba01dc01109c22a34523402b8056294c0088a4700760f6c3ff884f124d)))) (q (q (ReplayFast.packedGroup 6 0x440198079027a00ac01d830d0606023c01386d70086004c87e849521f5010e04788cf01fe2312013c01100f204f401d804b061a0c0ca4182530c0600f40138012807b53fc17a87b6805700cc04b803d005600440198079027a09ec003836b15fa5714ac480d124f200d4bee803f967247f41dc403d8066025c01580330dae00040cd804b00f204f413d92ef0246023c28a8007006a259c45b80e10f36503c45f8525039100d6a6588ce80570afc0198035012e00cca418079027a00440148311081609ec015881506aa0d5cac48b0d099e1ab201ac03300f204f40088029057e0c44a41840b0d3609ec015c253007a441c8f387a5105600d401586ac806b3d048118af11fc1004e008807900260c3418190f68067010c019817b005f01fc23c400d852205dc0bd80670206000494481870f6e00d4164802f02ee05ec03b804b0116003442f8db101fa064464b403580ee22dc19083b680670a3401980430522004401f8303062209ec02492c7006a3fd420c8fec8093004401f86b5007500ce02182910d0e0044129800122164a2423c823d01ae1d346b7803313c20bec45b83048087070413d9497051a0a44129804300920aac15f94731fd2029414582570f85012603c80e72b1a040c008825306222a1c7bf943311e1010e146829100f2039ca4b801104a611e43a68d6f0d7a5a0c08b8af4807f01e4073403b861a03aa01ac2531ac63d32017c93d0e1d00ae7a595831e750096012879c804f3db42289100804b0c2c851401f8792538c3d940158a76007c1ce8014803f1d0c06883c10a764e0400a81c927b2211c0c780bf017603744a440158c6603449a781c92a8e4bd430f8035108e49742f982d300b64a34ace8086800f009c00f8007002a0234012881f000e005400f8bff148e503c2a3846d17f616445fb40258022219c3c8801f000e002437e802517fe300c39b8a47007600fc0218b48802b0054017802a802b0044003801f0012300c5ff8a470ad2005404c402b803e2fd44078785003e291c012822d0102139c0968421005604bc1f1973b17f100be017851b003e2fd45ff800700121bf460187371032219cafc814d0087151cbaa8bfa805f007c5fa8007148e0094af38ac9005e2fe426d802b0f0a1e4401fc01f000e00240128c03148e004401d940f169100ee0618543074a0732017c01f148e001caf38ac9045a1d3400486fd17fe300c39b940f0af211cc5a4814d041e026cb9d806508ba4c845fd814f0f2d00ae11680812bed009e00f8007001235ac6014025804e007c00385690049009e08c8010804b026408d8010803b04140ae813c802b0e940244007803e00940038391002a30040cc83b5076200445a495b900c9005600f80150002300a00ac025003e001c36e81a1075e2d24008811b004a007c00386dd03420ebc5a48011029a4962003c015004a001c00f80b90dba06840158011003a2b240388b490236496200ec011003e02e436e81a10056242c5a480270d1a0d84ab1899d1189005601280070dba06840158103003e005400e868d06c2558c564802f0076545447982e504f609d4bc782c880771a341b095630d264fa4b5582f5002e138c082402f803e004456483ab1691007601280070022005400f8ac9003a2f62013c01f17b2004400ec349026a53da00ac007004a007c0158365053a2d245ff8011074a2282003c025003e009c0328c030002007409b8011000e007c5ff8a4709c2501c425884910f61e4400a891717b22d241af829c800f007c0138025180600440008137003a2ffc523893900ca02e427094070672163442480cb040a033406780070f22020c48b8bd916920d7c0a14027804a007c5238bff18061d0c008802701721e245a485350236080a013c01f004a0044000801d026e13845238bff280e212c43d801517b20d7c14e8b4902a624e449a8112804b2ff400fc027003e391403488c100760094529803f149100960128009003e009c0178c292e9a017a017c02f003e01a411784bc807700bc0128009004e007c1178069007612f4614403b804a0024013801f1c8a01a4117803b14aa14bc2368a4a807700ec00f83d3002100ee0128009004e007c722804300d100be0128009004e007c722801100d20e840b68c292e9a028a012c027003e054c017806900e6293cba68c0900762d4472288c10ffe1dec3fd87df045e009406080bd00f601f41b38bdd02b2037c04e407d8076009c00f8153005e2d44012807b149e02f406080691c8a034c6078947129601cc46087fb0fb21e1c00880ed095604c446d816b1ca21eaca97407b804e00441c983a100ca1e2404f4025804e007c0a9802f149e01a472280d3181e00ec5a888c10ffe1dec3fd801101c628fc03c807d00f6081406680ed06ce02740128d3281db009c00f8e4502a6004403484ab0b610276013801f02a600bc4a5807310f61f7c722801106ce2f74012867d02720dd4611907f2ab900ee013801f1c8a01a446087ff0ef61e540a9802f045e00441cf81150076293c06192e9147d00ee0138069001200ec04e8a528077002400f8011022a009c722806911821fec3c3803b14aa5afc051cc0d008711b40cb403bac7a007e01380690086007c00d802f15a600240c0401f808600ec05180ed001217c40088069145a2d5c00f8b4b1d2e2d14100812100c9) (q (ReplayFast.packedGroup 6 0x132015c04b04a6002c05280130bba0a4c2d680392a5e1e8c3d587a50ea61dbc41584dd00560c1c18191210bda0fb44be402b8072094c00985dd052654bc3d187530f561dbc2d687a5105613743d487e50062001c00580a500560c3435081632ee2440487c80890c7e100ca3a831f06b900ae00590ed21d60fb424a897d21dd003e08180250026004400582bf001e01341818698801f0044012801300560afc154800b001e0c0c09281eb25de1c0c93c855302fa03ba007c011004a17741298013052600c40158103057e15fca6387a510561eac3b78007021e0e44131800b005e1a6c00097b90af64e4400785bf0f8e1f6418b803d2fc205f43469105002e561201ec00b1136017c3139114805f004401285dd04a6004c14980310056040c15f800b24f2049401e814b209209c401791d510f900be00885dd006200bc543403da8ea10a461740318016004c129840b11360362015c011004a015c12980130bba0a4c02294c70f4a20ac3d5876f0f461d4c01e800b072216b400380f7030a00ac05484dd0112021c0188055113651d420483ed063e11b4965938f02fe264a02bc03d0016004c02683111d85013e391830d060e43ca025c00b020a0c3418190fc807b0c0c18587668063002c7f7831121d900ae00590f1009e0412012c279051e00440158031004a1d7c01e40258022002c12980250ebe142a012c01100961d7c012801080630afc015c279051e084c008800b002600ac018844f060e1a62018c2130022002c0188723060e014e7ba910d08a24472018c0110096084c00582e900623d741838f6108a242ea018c011001600c418390a48097002c0099673083a107c1839108805709e414782130026012c02b81dd051e09e402580570056084c7e1402b851e09e402580570426014c02d82e90056127c7b3845121a500ae14782790096015c02982e9005609e410990c900ae114c862405b8426475a029c40b00a5015e0f587030255014e27c84788097084c008800b0026012c029805b08a2015a02dc00b00261dda025c04b00220184009857f0426094c883800b23ce1eac3b7806500b60a5c1338f4b2f910196005957909463cea030c00b0836107cbe4404b8022002c129911901ee012a02cc4cb09c23caa012c2e900160094189832c804b002c01240579d560c2c75740538016004c793404b8022002c129911905d242a201ec00b0026113c18983071d8500ee004847880671d041e840278e16113a007c6330141002e00587b70016003c1b0835f0065002e013800f051e09e401e800f0426004c91c903900160044024831311961974ac594390b1200ec228844300960d9c33886d52e6608f4064851280974eb41298013008a1a6c000804b055609fc15989ef1fc5012e06a84f280931e744c89161093a45d201ec00b0022009c007828f04f2084c1a2801304a60ccc1b091db264a19c400484c9047e11bc01e83130076012415580052e4647f4036860a8093084c005801304a6014c3d38479274211d410882f4807b03143ce4027801e197401e8013001e0a3c008800b2ce60c4c25f82130202102c01392392d06232c03780a72bfe55c44c4844b0266406a013c00f0426094c14791070026002cb39804523ce1e8c90b8011062609e418f83e1004d00f63db815506c200ca01dc0131fc2408c1748ec6804f009c81140318026093a013cfe129723b1a007c00f000e002c01887b70026002c0ce810304a600a4883803101fe194c3b0857f23ce1e9441587a90fe61eac3b782c9052a53fc1b48263021e00440d782d904de0cdc01e8017067a013408280272d1e1a6c05986bd0af64e4428f87330c6602842e087c724ba0b9c3ec87f710d20c5c1e8976b0751003e01d87b7005200ec12980130526003c2338126801f00ec131831f01fe001c09391d902a602141298103220e53fc1b48011021e0f0400582d9002615fc16491e7052a1ea43d287f310560124186804d020a009cb4791ad0112003c02b8059059e1f2c92e820b0fee012c33891cf0dba0ea40db81b51f0a03248f7404b80220c34121869b0002036c2bd83fd247e14da013c027009901261299107002615fc8f387a510561ea43f2844f0e4659cc8d683c500ae0b3c3e3925d0fb21fdc18b86a12ee24c741ae403b801600c6008803b0ece0c4c419911e801700c43db800b06c20d7c0188033867a049a005c00b0d69009e20f8144801700a4018869b0022040c07f810f07220b6400982530526442c13194ff0f6e0df43038369063e0afc00383af0066102c306812702a6002c8fb80171f11002e1299107002615fc8f387a510561ea43f287ab0ede1e8c3dc8027011246b400580490af618cc050817f0f8e0d74b114049a35653648734033805e049a013ceb5004e3c82018c2510ce200c4147865d04a2545c00983610d6e5a0c91c919b2cea008c6cd91b31f5612fc030894300bd00c615f82510ce2094c0098653005200cca8b8043006211d43e9887c808719b458340318052004c12986530852176496f801104e600a412980130ca610a401891f48067545c154865d2b5a0944338825300260114014910723ce1e8c3dc865300a6061432e803308f235bca1c8af506d220cc86c91391bba3dea019c4bf26561d5499c9675016e0932015c0131f463ad41748f62804f37747724013851a) (ReplayFast.packedGroup 6 0x1b4c2278671001230d43a183c50d4200b498481750a4500ce96387ef29a900be007800510ae00ac07997e50ee203cc42b86031aaa0a9400b921c805b0d1c0bf402b802200140078159033a04140c28023054e098412f82bb292200ac6aa861d16fe121402c402ba4f60024971846d0b361f34a6d970b0719008e0058159030a41ac0af9060801f008c0028159050a01e415f802b0002066c13d8097012a001c0168123006a4bbc45b8967281e003a016c005004605640158007012e09ec15f828500f200b4007800b12ce1974142848f10b1003e3cd8afb117e03447d3851b001d00b60028023057e00ac00882851ade19b401683af089250e4b8a888a805b002c0118005005635bc04a808f0336000414283b7034e01b445b402b804600140ac827b012e2b6c003958900f2056404b80192b8a034401f836a80470ae4005800500460ec415f82930852167422e8f5480470ae401140279fb2244a011c2bf0046009c977800e804f00143388011057e0a4c214804308ea11748fa4023800a19c415f8185259e05f412e801f802e002c0a3401d803a1d9a007c00b037e1032002c28d05060084141800508f2002c0118005001e074402f80e9003e009c0088345281e189c770909b212e41cc1d08b0914f209e40b0804f09a200ac26180a708ed00ae00580411ea9008e0058005004e0a0c00c93f90056425a00fc023001e08ec00f8027281e07b49779485001e007ca0781ed0e9a5f2c0e882830c2e00ca013c00f01ae008e0028478803f003c1da8670801f003c0938283003e0086005855a803f002c0028283001e183c026400f80160014007817302f2007c2ad84bf00a2274200fc36505060d1400280e90022008400f80851a26001c023802316f20e7c53c89a9135a335429a82e28047002c0159072801f003c0058022801f0a0c0058345000a0044010928106be001c0238027001e0aac94b87dd16f23f34ab2400f8236003a013c00b000a54e40224021800a02bc01040238506156a010c36524f2002c14182bf001e019c25084a320f9007e0048750800b0a340118005003e00b41418011068a0afc2148027000236c435b86b1234e00bc23a95d307e6118c1b0803b05b24efc0d280211c4e017201dd56500a65324a7481d6805f1adc016823b08da062400582830e262162013c00b06ce006423a84ab007a425a011c005003e00b411c839a8043002c9c7899308ca1d14bfe83a10629007e005802108ea1f4c00f4021804600bc002823b0e9a11b4a0797cb0042009a019c00b1ea9008e14180190016008c23a402f800a0f0c13292790125003e0058fdb1e7211447e74005800a1d7c00740278016007e1418f54801f0014093801f000a03fc552800f02e605e41af973324724f142cb87a7250a0e0c1c480610161007e005800f05061e9c00f80238fa63d5200fc00b29ea3d52007c005024e002c214800f00120e44002810f00220d146aa802301fa1bec18e87db0fb2208c3fd801f004e0ec40d6402786ca4c940c5835f07c60e440d5810b2cfe001cb79935909f60ddc32f814119be06545c44023801e002400280611301003e0958005850609e40088023001e009c0048001000a0d9c017800900020d9c14183450556002c06280331fa900be02d9564800b009c00780230002476c1418011005e002421484750df21bcca38800508c6278408e402f800210a499291a703ad009e0078023050609e400882ab000e01940178027047e00ec1b095ff00ae5a0a01dc23f08520d9c3a7833313da385cb798073043500ceb919744804f0d142369461004e0d84b414027801606ec05c8033004e0ffc2cd97cd01a2536c2be926302920454a0e402f8852559401780690d621adc2af855703ad00be1a2846d082e075c062802f29b617ea007c02304f2003c004803b047e0004004842905060044037865d035211bc0388073aba65f02038c37f1c3101be03495648077002c8ed8023001e0a0c3d3803b00db48e442c403b80164a0495294871ea9003e011828300ca0d14003803b0aae003a034c36700b7064c8fe400f80160d14062800f1fb5008e15f8429050609e401180010e06094402d83670326000400491fd00cf002c849405b8552002c00091db264a4a0412882832eae5bcc27d865f10b1008e1db80650046019402d83b70506593433886b729e2002c2bb846d00423d5202dc3b700ca016c011c38100460d8433840238cba0d9cb4196751b36008c8d9405b80ca0edcb26867100160a0c1a286b10d6e016c005846d1bb241da032d0bf0ce1016e4ee805a80c3574c23a405b8b963f5a02bd5d32bd9015659d83a51575014e0058fcc808f03a451a8047170d013e005841f02ba01360158fda8097002c022d06d0cb241ba01ec00b0fa65682013c00b004e41ba019c01b01a2039490487fd00662c5c2618b128077002c3018295001211b43ab803d1eae3ab47a88f5b0076553c00d93df01f500f60058031007a00ec0558ee0807b002caaf90968077002c0ae85068073006c0618ab11582240455d40318036030c5588abd01a62ad2017c5550012153a015c03b004b05c40744013881611cc25f845d0389003e19a844d2cc5002e01280110016003c0098029009d004e0088025001e040c00582bf00525a3c1818052801f0094008800f020600ac009844f061a))) (q (ReplayFast.packedGroup 5 0x12a005c019000a003c005874d047a19b40ad804d0522010a005c0070032003c0088103000a007403c827b0522024474480010006003400588570096029404280db07fe1614187865d23fe0d1c01a803b2cea48240a886e3109a4dfa005c005125e1a1c00782bf0552002c5dd87271b02079400b94d080170064002868700023a240cd88b72472002a006c019001e4634006401d8052008200cc0190037003c23c4003807e277c00140178ed60132002c213051e0012007c029002e006ca4180050002007c14282bb001e01440cd842f085239042c591052eb2009c24391d512fd003e00d9483002e007c15d82a70022008c0079515000200140cd910b27d216f4bac8db112be03c432d83f905ca1d3400e81f100920c3c2e4401d803a275ca484023803e0a9c00d9483001e0004002801722165d64078865b24fe1d342cd85fb1322153200fc01b2906003c0008005002e007c0cd80950046043c36b8127220a36c430681292d564e8402081e90089008e00f9483000a09ec00780a50c9a002a00fc01b2906000400280170526008c01591051b8e3904139868d0386031c00f402b8046005c09340238022520c0078005014a0a4c00d8001002e066c023804b0046275c9f4842925be124c17a9474804759941d0839f1581005e00d869b2906102c002800f0336099400b828505760a9c93d838d04ea02b4a48844f0e460f1401185c500564a3c94e87288057459c3b18f8a804742ec85984511ec1005e00d802b29060014885819b001e025c0888653004601d4a3a92db139653fc00b88508057520c00280f28037520c002802b213a013ca41802b0036001413a8261046200240d1401b809e520c002827500625624082802b003647f2018c04f054e0aeca4180110056003c002801b024e1d9c00e803129220c243ee8828806300c402a966527e22222018c0391ef1006e003804f0576520c008802b001e0014004846d0036049c00e401b803600c40688f79178615f4b32404fa906004401581bb001e0014027807902b22bf4b50836b000e09ec06891ff0c661dcc92e82d3052a014c45c88cf2799014e182910f0015013ea418011005606ec0028293000e098c02780632d41013ea418005001e00ac09380c50ecd002e0058858809b002c83a404780163b52022c00b20b9010e005942c8083002c2eb403f801641a201ec00b063500ee0058fda806b002c7ea4033801641aa017c00b20e500ae015800f000a215c0178285054e0aec0c2927b04ea001c0088033006a00eca05803d170632f4984403d80220d2c1aa953f261100ee00897cd0696161201ac5f521be00440c2810f0816) (q (ReplayFast.packedGroup 4 0x524488b800d16f100060058003050a0ae40028009033a097c1308275054e0aec15e800f002a001c0008013185d005611e82850c6e4852003c00305720a140028009033a003c008800b222e113c02f800701d218cc13a8085002a396c6544015810a003c07481530d363a2439a802d19aa26b44d48015170d004ea6a81091149003693d940a8013000c002800f0016002400683fb0e590036007800500060ae4008800b00120a9c15d82bd001a50bc88b80b50a3e003c074805f0e6e001c0018011054e0ae4a1783a129b633544d68a7913521484171400d804a44aa004caf5150e0004004400b80060a1c15d82bd050a004a004c27512be259a001c00b000a003c00d80090006040c00b8a870019005e007810300360024001800b000a02cc57a800d804a00ca001c01b001600140078011003a040c03c829100060134035800d14e24f3c57e956d08ba3dfa006c74d087d002e00c8005001a002c3a6823d016604fc93d89cf0ca5002e006800f00160064008810312f2005c0009117004a00ba00bc01900020e440068019217e043c002803724f625e40cd80070016004400788b705b203a43198653007a098c3eb87d924ba1fec43b931d14f10036005801900220014007827b01220034744801b001208f4af380d70306066c4979117071e) (ReplayFast.packedGroup 0 0x60a9c15d82bd05720a14002800f002200240ce800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36060 : (runProg 6 (evenMask 217) (s36060,get4 s36060 0) p36060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h38 h42 h84 h86 h88 h90 h98 h102 h104 h106 h108 h122
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36060 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,Z7112,(R u1 Z3 1)⟩,⟨(R u15 Z731 15),(R Z4712 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1812,(R (R Z5462 u87 87) u96 96),Z1812,Z1812⟩,⟨(R u49 Z2707 49),Z6343,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z159,Z3864,(R Z7255 u98 98),Z159⟩,⟨(R u84 Z1006 84),(R (R Z4855 u72 72) u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2099,(R (R Z5581 u90 90) u120 120),Z2099,Z2099⟩,⟨(R u63 Z3031 63),Z6618,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4130 u87 87),Z7586,(R u65 Z441 65)⟩,⟨Z1289,(R Z4991 u96 96),Z1289,Z1289⟩,⟨Z2319,Z5775,Z2319,Z2319⟩,⟨(R u122 Z3221 122),Z6826,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4416 u90 90),Z7728,(R Z613 u108 108)⟩,⟨Z1480,(R Z5135 u120 120),Z1480,Z1480⟩,⟨(R u49 Z2514 49),Z6070,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3417,Z6976,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3684,(R Z7133 u98 98),(R u65 Z24 65)⟩,⟨(R u79 Z757 79),(R Z4745 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1840 u40 40),(R Z5504 u87 87),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u38 Z2756 38),(R Z6454 u98 98),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u1 Z211 1),(R Z3895 u72 72),Z7299,(R u1 Z211 1)⟩,⟨(R u86 Z1058 86),(R Z4894 u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u42 Z2149 42),Z5615,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3091,(R Z6683 u108 108),Z3091,Z3091⟩⟩,⟨⟨Z496,(R Z4178 u120 120),Z7634,Z496⟩,⟨Z1343,(R Z5018 u120 120),Z1343,Z1343⟩,⟨Z2351,Z5831,Z2351,Z2351⟩,⟨(R u127 Z3250 127),(R Z6846 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4482,(R (R Z7759 u98 98) u108 108),(R u79 Z648 79)⟩,⟨Z1513,Z5155,Z1513,Z1513⟩,⟨(R u113 Z2536 113),Z6126,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3467,(R Z6997 u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,Z7167,(R u1 Z42 1)⟩,⟨Z811,(R (R (R Z4799 u72 72) u87 87) u90 90),Z811,Z811⟩,⟨(R u38 Z1929 38),(R Z5524 u90 90),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2880 u40 40),Z6510,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u38 Z260 38),(R Z4028 u72 72),(R Z7356 u98 98),(R u38 Z260 38)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z4920,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R Z2236 u108 108),Z5668,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3127 63),Z6731,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4346 u87 87),Z7658,(R u79 Z543 79)⟩,⟨Z1392,Z5056,Z1392,Z1392⟩,⟨(R u42 Z2367 42),Z5954,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3271 63),(R Z6891 u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z690,(R (R Z4542 u96 96) u120 120),Z7812,Z690⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5189,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2596 49),Z6182,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3524,(R Z7029 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3794,(R Z7228 u98 98),(R u1 Z102 1)⟩,⟨(R u86 (R u84 Z903 84) 86),(R (R Z4820 u72 72) u90 90),(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨(R u104 Z2007 104),(R Z5546 u90 90),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2953 113),(R Z6555 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z375 u40 40),Z4072,Z7442,(R Z375 u40 40)⟩,⟨Z1242,(R Z4969 u90 90),Z1242,Z1242⟩,⟨(R u42 Z2254 42),(R Z5730 u96 96),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3186,Z6762,Z3186,Z3186⟩⟩,⟨⟨Z583,(R (R Z4379 u90 90) u96 96),(R (R Z7692 u98 98) u108 108),Z583⟩,⟨(R u84 Z1429 84),(R Z5107 u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6015,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3328,Z6921,Z3328,Z3328⟩⟩,⟨⟨Z710,(R Z4638 u120 120),Z710,Z710⟩,⟨(R u42 (R u38 Z1723 38) 42),(R Z5441 u87 87),(R u42 (R u38 Z1723 38) 42),(R u42 (R u38 Z1723 38) 42)⟩,⟨Z2658,Z6262,Z2658,Z2658⟩,⟨Z3578,(R Z7058 u98 98),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3645,Z7116,(R u1 Z7 1)⟩,⟨(R u15 Z739 15),Z4720,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1817,(R Z5469 u87 87),Z1817,Z1817⟩,⟨(R u113 Z2727 113),(R Z6411 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3874,(R Z7267 u108 108),(R Z167 u20 20)⟩,⟨(R u84 Z1010 84),(R Z4860 u72 72),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2128,(R (R Z5585 u90 90) u120 120),Z2128,Z2128⟩,⟨(R u127 Z3049 127),(R Z6654 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4138,(R (R Z7592 u98 98) u108 108),(R u65 Z450 65)⟩,⟨Z1294,(R Z5002 u96 96),Z1294,Z1294⟩,⟨Z2329,Z5779,Z2329,Z2329⟩,⟨(R u63 Z3232 63),Z6831,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4420 u90 90),(R Z7737 u98 98),(R Z617 u108 108)⟩,⟨Z1495,(R Z5140 u96 96),Z1495,Z1495⟩,⟨(R u49 Z2524 49),(R Z6082 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3437,Z6980,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3699,Z7146,(R u65 Z29 65)⟩,⟨(R u15 Z761 15),(R Z4749 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5508 u87 87),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u86 Z2788 86),Z6463,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3978 u72 72),(R Z7327 u108 108),(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4906 u87 87),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R (R u42 Z2159 42) u58 58),Z5648,(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R Z3095 u58 58),Z6702,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z4313 u87 87) u90 90),Z7639,(R (R Z509 u90 90) u106 106)⟩,⟨Z1355,Z5043,Z1355,Z1355⟩,⟨(R u42 Z2355 42),Z5858,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3256 127),(R Z6858 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4513 u96 96),(R Z7764 u98 98),(R u79 Z659 79)⟩,⟨(R Z1524 u22 22),Z5168,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u49 Z2542 49),Z6135,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3493,(R Z7004 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R Z7178 u98 98),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4803 u72 72) u87 87),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1933 38),(R (R Z5529 u90 90) u120 120),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6526,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4038 u72 72) u120 120),(R Z7360 u98 98),(R (R Z295 u72 72) u102 102)⟩,⟨(R u86 Z1127 86),(R (R Z4955 u87 87) u96 96),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2241,Z5698,Z2241,Z2241⟩,⟨(R u127 Z3151 127),Z6739,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4354 u87 87),(R Z7673 u108 108),(R u79 Z551 79)⟩,⟨Z1397,(R (R Z5091 u87 87) u96 96),Z1397,Z1397⟩,⟨Z2384,Z5970,Z2384,Z2384⟩,⟨(R u127 Z3291 127),Z6897,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z694,(R Z4550 u96 96),(R Z7835 u108 108),Z694⟩,⟨(R Z1627 u24 24),(R (R (R Z5420 u87 87) u90 90) u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2610 49),(R Z6195 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3540,Z7040,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3826,Z7235,(R u65 Z117 65)⟩,⟨(R Z938 u20 20),(R (R Z4824 u72 72) u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2015,(R Z5560 u90 90),Z2015,Z2015⟩,⟨(R u122 Z2992 122),(R Z6563 u98 98),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4080 u96 96),Z7567,(R (R Z379 u24 24) u40 40)⟩,⟨Z1257,(R Z4975 u90 90),Z1257,Z1257⟩,⟨(R u42 Z2258 42),(R Z5742 u96 96),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R Z3200 u58 58),(R Z6808 u98 98),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z588,(R Z4400 u90 90),(R Z7700 u108 108),Z588⟩,⟨Z1447,(R (R Z5112 u90 90) u120 120),Z1447,Z1447⟩,⟨Z2454,Z6030,Z2454,Z2454⟩,⟨Z3351,(R Z6936 u98 98),Z3351,Z3351⟩⟩,⟨⟨Z715,Z4678,Z715,Z715⟩,⟨Z1786,(R Z5446 u87 87),Z1786,Z1786⟩,⟨(R Z2672 u20 20),Z6278,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3593,Z7071,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3661,(R Z7123 u108 108),(R u1 Z12 1)⟩,⟨(R u79 Z744 79),(R Z4733 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1822,(R Z5487 u87 87),Z1822,Z1822⟩,⟨(R u113 Z2738 113),Z6426,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3879,Z7279,(R u84 Z181 84)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4866 u72 72),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2134 u106 106),(R Z5602 u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3057 127),Z6662,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z465,Z4150,(R Z7600 u108 108),Z465⟩,⟨Z1302,(R Z5008 u96 96),Z1302,Z1302⟩,⟨Z2342,(R Z5783 u120 120),Z2342,Z2342⟩,⟨(R u63 Z3237 63),Z6836,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4432,(R (R Z7743 u98 98) u108 108),(R u15 Z622 15)⟩,⟨Z1500,(R (R Z5145 u96 96) u120 120),Z1500,Z1500⟩,⟨(R u113 Z2528 113),Z6090,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3452,(R Z6987 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,Z7150,(R u65 Z34 65)⟩,⟨(R u15 Z765 15),(R Z4756 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1897,(R Z5515 u90 90),Z1897,Z1897⟩,⟨(R u63 Z2814 63),Z6479,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z3995 u72 72) u90 90),Z7341,(R u65 Z237 65)⟩,⟨(R u86 Z1109 86),(R Z4910 u96 96),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2191,(R Z5655 u96 96),Z2191,Z2191⟩,⟨(R u122 Z3101 122),Z6719,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4318 u87 87),(R Z7646 u98 98),(R u15 Z513 15)⟩,⟨Z1366,Z5047,Z1366,Z1366⟩,⟨(R u42 (R u38 Z2359 38) 42),Z5865,(R u42 (R u38 Z2359 38) 42),(R u42 (R u38 Z2359 38) 42)⟩,⟨(R u127 Z3263 127),(R Z6875 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z676,(R Z4522 u96 96),(R Z7787 u108 108),Z676⟩,⟨(R u86 Z1535 86),Z5179,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2548 49),(R Z6150 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3500,(R Z7011 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R Z7192 u98 98),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1943 38),(R (R Z5534 u90 90) u96 96),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2929 49),(R Z6538 u98 98),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4049,Z7371,(R u15 Z308 15)⟩,⟨(R Z1151 u24 24),(R Z4961 u87 87),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u42 Z2246 42),(R Z5711 u96 96),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u127 Z3162 127),Z6744,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z562,(R Z4362 u87 87),(R Z7679 u108 108),Z562⟩,⟨Z1404,(R Z5098 u87 87),Z1404,Z1404⟩,⟨(R Z2397 u106 106),(R Z5991 u98 98),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3317,Z6906,Z3317,Z3317⟩⟩,⟨⟨Z702,Z4574,(R Z7846 u108 108),Z702⟩,⟨(R Z1631 u24 24),(R (R Z5427 u87 87) u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2632 113),Z6210,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3555,Z7045,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,Z7245,(R u65 Z128 65)⟩,⟨(R u84 Z952 84),(R Z4836 u72 72),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R Z5565 u90 90),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨(R u122 (R (R Z3014 u90 90) u106 106) 122),Z6587,(R u122 (R (R Z3014 u90 90) u106 106) 122),(R u122 (R (R Z3014 u90 90) u106 106) 122)⟩⟩,⟨⟨(R u1 Z415 1),Z4100,(R Z7573 u108 108),(R u1 Z415 1)⟩,⟨Z1274,Z4979,Z1274,Z1274⟩,⟨Z2262,(R Z5748 u96 96),Z2262,Z2262⟩,⟨(R u122 Z3208 122),Z6816,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨Z593,(R Z4407 u90 90),Z7709,Z593⟩,⟨Z1456,(R Z5116 u96 96),Z1456,Z1456⟩,⟨(R Z2478 u40 40),Z6042,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3359,Z6963,Z3359,Z3359⟩⟩,⟨⟨Z719,Z4686,Z719,Z719⟩,⟨Z1791,(R Z5452 u87 87),Z1791,Z1791⟩,⟨(R u84 Z2683 84),(R Z6310 u98 98),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3601,Z7099,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R Z7128 u98 98),(R u65 Z20 65)⟩,⟨(R u79 Z749 79),(R Z4739 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1832,(R Z5499 u87 87),Z1832,Z1832⟩,⟨(R u113 Z2745 113),Z6438,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3883,Z7288,(R Z189 u72 72)⟩,⟨(R Z1044 u22 22),(R (R Z4880 u72 72) u120 120),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u42 Z2141 42),(R Z5607 u96 96),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3068,(R Z6675 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u42 Z475 42),Z4170,(R Z7624 u108 108),(R u42 Z475 42)⟩,⟨(R Z1312 u58 58),Z5013,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2347,(R Z5787 u120 120),Z2347,Z2347⟩,⟨(R u63 Z3244 63),(R Z6842 u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z643,Z4464,(R (R Z7754 u98 98) u108 108),Z643⟩,⟨Z1506,Z5151,Z1506,Z1506⟩,⟨(R u113 Z2532 113),Z6106,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3460,(R Z6992 u98 98),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3729,Z7161,(R u1 Z38 1)⟩,⟨(R u79 Z785 79),(R Z4763 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1919 u102 102),(R Z5519 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2849 127),(R Z6494 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z247,(R (R Z4006 u72 72) u96 96),(R Z7348 u108 108),Z247⟩,⟨(R u88 (R u86 Z1113 86) 88),Z4916,(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨Z2214,(R (R Z5660 u96 96) u120 120),Z2214,Z2214⟩,⟨(R u122 Z3112 122),(R Z6726 u108 108),(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4327 u87 87) u96 96),(R Z7650 u98 98),(R u15 Z524 15)⟩,⟨Z1383,Z5052,Z1383,Z1383⟩,⟨(R u38 Z2363 38),Z5883,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3267 63),Z6884,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z682,(R Z4534 u96 96),Z7806,Z682⟩,⟨Z1553,(R Z5184 u120 120),Z1553,Z1553⟩,⟨(R u113 Z2571 113),Z6159,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3517,(R Z7022 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3769,Z7221,(R u1 Z90 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4814 u72 72) u90 90),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2001 u40 40),(R (R (R Z5539 u90 90) u96 96) u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R (R Z6549 u98 98) u108 108),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4065 u90 90),(R Z7424 u98 98),(R u79 Z344 79)⟩,⟨Z1235,(R Z4965 u87 87),Z1235,Z1235⟩,⟨Z2250,(R Z5715 u96 96),Z2250,Z2250⟩,⟨(R u127 Z3166 127),Z6755,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z574,(R Z4374 u90 90),Z7685,Z574⟩,⟨Z1413,(R Z5102 u90 90),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6006,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3321,Z6913,Z3321,Z3321⟩⟩,⟨⟨Z706,Z4585,Z706,Z706⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5432 u87 87) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),Z6226,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3566,Z7050,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3858,(R Z7251 u98 98),Z141⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4849 u72 72) u96 96),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R Z5576 u90 90),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120)⟩,⟨Z3018,(R Z6610 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z426 1),(R Z4110 u120 120),Z7579,(R u1 Z426 1)⟩,⟨(R Z1283 u90 90),Z4987,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2314,Z5762,Z2314,Z2314⟩,⟨(R u122 Z3215 122),Z6821,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨Z603,(R (R Z4412 u90 90) u120 120),(R Z7723 u108 108),Z603⟩,⟨Z1470,Z5128,Z1470,Z1470⟩,⟨(R Z2503 u108 108),(R Z6062 u98 98),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3395,Z6971,Z3395,Z3395⟩⟩,⟨⟨Z723,(R Z4698 u120 120),Z723,Z723⟩,⟨Z1799,(R (R Z5458 u87 87) u96 96),Z1799,Z1799⟩,⟨(R u84 Z2693 84),(R Z6330 u108 108),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3615,Z7105,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R Z7113 u108 108),(R u1 Z4 1)⟩,⟨(R u15 Z732 15),Z4714,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1813,(R (R Z5463 u87 87) u96 96),Z1813,Z1813⟩,⟨(R u49 Z2713 49),Z6402,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3866,(R Z7260 u108 108),(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2109,(R Z5582 u90 90),Z2109,Z2109⟩,⟨(R u63 Z3035 63),Z6619,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4133 u90 90),(R Z7588 u98 98),(R u65 Z446 65)⟩,⟨Z1290,Z4998,Z1290,Z1290⟩,⟨Z2326,(R Z5776 u120 120),Z2326,Z2326⟩,⟨(R u122 Z3222 122),Z6827,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4417 u90 90),Z7730,(R Z614 u108 108)⟩,⟨Z1490,Z5136,Z1490,Z1490⟩,⟨(R u49 Z2515 49),Z6071,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3418,(R Z6977 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3686,(R Z7134 u98 98),(R u65 Z25 65)⟩,⟨Z758,(R Z4746 u72 72),Z758,Z758⟩,⟨(R u104 Z1850 104),(R Z5505 u87 87),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2764,(R Z6455 u98 98),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z213 1),(R Z3915 u87 87),Z7321,(R u1 Z213 1)⟩,⟨(R u86 Z1059 86),(R (R Z4898 u72 72) u120 120),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u42 Z2151 42),Z5616,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R Z3092 u58 58),Z6690,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4179 u120 120),Z7635,(R Z506 u90 90)⟩,⟨Z1349,Z5019,Z1349,Z1349⟩,⟨Z2352,Z5834,Z2352,Z2352⟩,⟨(R u127 Z3252 127),(R Z6851 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4498,(R (R Z7760 u98 98) u108 108),(R u79 Z656 79)⟩,⟨Z1516,Z5156,Z1516,Z1516⟩,⟨(R u113 Z2537 113),Z6127,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3488,(R Z6998 u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,Z7168,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4800 u72 72) u87 87),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1930 38),(R Z5526 u90 90),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2881 u24 24),(R Z6514 u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4030 u72 72),(R (R Z7357 u98 98) u108 108),(R u38 Z262 38)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4952 u87 87) u90 90),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2237 u108 108),(R Z5669 u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3128 63),Z6735,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4348 u87 87),(R Z7662 u108 108),(R u79 Z544 79)⟩,⟨Z1393,(R (R Z5088 u87 87) u90 90),Z1393,Z1393⟩,⟨(R u38 Z2368 38),Z5958,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3272 63),Z6893,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z691,(R (R Z4544 u96 96) u120 120),Z7813,Z691⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5192,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),Z6186,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3525,Z7031,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,Z7230,(R u1 Z104 1)⟩,⟨Z917,(R (R Z4821 u72 72) u90 90),Z917,Z917⟩,⟨(R u104 Z2009 104),(R Z5547 u90 90),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2955 113),(R Z6558 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4077 u96 96),(R Z7444 u98 98),(R (R Z376 u24 24) u40 40)⟩,⟨Z1247,(R Z4971 u90 90),Z1247,Z1247⟩,⟨(R u42 Z2255 42),(R Z5738 u96 96),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3197,(R Z6774 u108 108),Z3197,Z3197⟩⟩,⟨⟨Z585,(R (R Z4380 u90 90) u96 96),(R Z7693 u98 98),Z585⟩,⟨Z1430,(R Z5109 u90 90),Z1430,Z1430⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6018,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3331,(R Z6922 u98 98),Z3331,Z3331⟩⟩,⟨⟨Z712,Z4644,Z712,Z712⟩,⟨Z1765,(R Z5442 u87 87),Z1765,Z1765⟩,⟨Z2664,Z6263,Z2664,Z2664⟩,⟨Z3581,Z7060,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3649,(R Z7118 u98 98),(R u1 Z8 1)⟩,⟨(R u15 Z741 15),(R Z4722 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1818,(R (R Z5470 u87 87) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2731 113),(R Z6412 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3875,Z7268,(R u84 Z175 84)⟩,⟨(R u84 Z1012 84),(R Z4862 u72 72),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z2130 u106 106),(R Z5586 u90 90),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3050 127),(R Z6655 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4142,(R Z7593 u98 98),(R u65 Z452 65)⟩,⟨Z1296,(R Z5004 u96 96),Z1296,Z1296⟩,⟨Z2330,(R Z5780 u120 120),Z2330,Z2330⟩,⟨(R u63 Z3233 63),Z6833,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z618,Z4422,(R Z7738 u98 98),Z618⟩,⟨Z1496,(R Z5142 u96 96),Z1496,Z1496⟩,⟨(R u113 Z2525 113),(R Z6083 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3439,(R Z6982 u98 98),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3701,(R Z7147 u108 108),(R u65 Z30 65)⟩,⟨(R u15 Z762 15),(R Z4750 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1871,(R Z5509 u90 90),Z1871,Z1871⟩,⟨(R u86 Z2797 86),Z6470,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3990 u72 72) u87 87),Z7330,(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4907 u90 90),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z5650 u120 120),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨Z3096,Z6713,Z3096,Z3096⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4314 u87 87) u90 90),Z7641,(R (R Z510 u90 90) u106 106)⟩,⟨Z1356,(R Z5044 u120 120),Z1356,Z1356⟩,⟨(R u38 Z2356 38),Z5859,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3257 127),Z6861,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4514 u96 96),(R Z7766 u98 98),(R u79 Z660 79)⟩,⟨(R Z1525 u22 22),(R Z5169 u120 120),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2544 49),Z6138,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3495,Z7006,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R Z7183 u108 108),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4805 u72 72) u87 87),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1934 38),(R Z5530 u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6527,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z300,(R (R Z4040 u72 72) u120 120),Z7362,Z300⟩,⟨Z1141,(R Z4956 u87 87),Z1141,Z1141⟩,⟨(R u42 Z2243 42),Z5703,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u127 Z3152 127),Z6740,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4355 u87 87),Z7674,(R u79 Z555 79)⟩,⟨Z1398,(R Z5092 u87 87),Z1398,Z1398⟩,⟨Z2390,Z5978,Z2390,Z2390⟩,⟨(R u127 Z3293 127),Z6898,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z695,(R Z4552 u96 96),Z7837,Z695⟩,⟨(R Z1628 u24 24),(R (R Z5421 u87 87) u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2621 113),(R Z6196 u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3542,Z7041,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3827,Z7236,(R u65 Z118 65)⟩,⟨(R Z940 u20 20),(R (R Z4825 u72 72) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2029,(R Z5561 u90 90),Z2029,Z2029⟩,⟨(R u122 Z3002 122),Z6570,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨Z406,Z4084,(R Z7568 u98 98),Z406⟩,⟨Z1259,(R (R Z4976 u90 90) u120 120),Z1259,Z1259⟩,⟨Z2259,(R Z5743 u96 96),Z2259,Z2259⟩,⟨Z3201,Z6809,Z3201,Z3201⟩⟩,⟨⟨Z589,(R Z4404 u90 90),Z7702,Z589⟩,⟨Z1452,(R Z5113 u90 90),Z1452,Z1452⟩,⟨(R Z2475 u40 40),Z6031,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3352,Z6959,Z3352,Z3352⟩⟩,⟨⟨Z716,Z4680,Z716,Z716⟩,⟨Z1787,(R Z5449 u87 87),Z1787,Z1787⟩,⟨(R Z2673 u20 20),Z6279,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3595,Z7096,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3665,Z7124,(R u1 Z16 1)⟩,⟨(R u79 Z745 79),(R (R Z4736 u72 72) u87 87),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1826,(R Z5495 u87 87),Z1826,Z1826⟩,⟨(R u113 Z2739 113),(R Z6430 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z182,Z3880,(R Z7283 u108 108),Z182⟩,⟨(R u84 Z1020 84),(R Z4867 u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u42 Z2137 42),(R Z5604 u96 96),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u127 Z3061 127),Z6663,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u42 Z466 42),Z4152,Z7602,(R u42 Z466 42)⟩,⟨Z1305,(R (R Z5009 u96 96) u120 120),Z1305,Z1305⟩,⟨Z2343,Z5784,Z2343,Z2343⟩,⟨(R u63 Z3238 63),Z6837,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4454,(R Z7744 u98 98),(R u15 Z630 15)⟩,⟨Z1501,(R Z5146 u96 96),Z1501,Z1501⟩,⟨(R u113 Z2529 113),Z6094,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3455,Z6988,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z35,Z3718,(R Z7158 u108 108),Z35⟩,⟨(R u15 Z766 15),(R (R Z4757 u72 72) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1911,(R Z5516 u90 90),Z1911,Z1911⟩,⟨(R u63 Z2815 63),Z6482,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z3996 u72 72) u90 90),(R Z7343 u98 98),(R u65 Z238 65)⟩,⟨(R u86 Z1110 86),Z4911,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2203,(R Z5657 u96 96),Z2203,Z2203⟩,⟨Z3106,Z6720,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z517 15),(R Z4322 u87 87),(R (R Z7647 u98 98) u108 108),(R u15 Z517 15)⟩,⟨Z1370,(R Z5048 u120 120),Z1370,Z1370⟩,⟨(R u42 Z2360 42),(R Z5866 u120 120),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3264,(R Z6876 u108 108),Z3264,Z3264⟩⟩,⟨⟨Z677,(R Z4524 u96 96),(R Z7788 u108 108),Z677⟩,⟨Z1536,(R Z5180 u120 120),Z1536,Z1536⟩,⟨(R u49 Z2551 49),(R Z6151 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3501,Z7012,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3764,Z7215,(R Z87 u98 98)⟩,⟨Z864,(R (R Z4811 u72 72) u87 87),Z864,Z864⟩,⟨(R u38 Z1944 38),(R (R Z5536 u90 90) u96 96),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u49 Z2930 49),(R Z6539 u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4051,Z7393,(R u15 Z309 15)⟩,⟨(R Z1153 u24 24),(R Z4962 u87 87),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2247,(R Z5712 u96 96),Z2247,Z2247⟩,⟨(R u127 Z3163 127),Z6746,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z565,(R Z4364 u87 87),(R Z7680 u108 108),Z565⟩,⟨Z1406,(R (R Z5099 u87 87) u120 120),Z1406,Z1406⟩,⟨(R Z2398 u102 102),Z5994,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3318,(R Z6907 u98 98),Z3318,Z3318⟩⟩,⟨⟨Z703,Z4576,Z7849,Z703⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5428 u87 87) u90 90) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6214 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3557,Z7047,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3831,Z7246,(R u65 Z129 65)⟩,⟨(R Z969 u87 87),(R (R Z4838 u72 72) u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R Z5572 u90 90),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120)⟩,⟨(R u122 (R (R Z3015 u90 90) u106 106) 122),Z6590,(R u122 (R (R Z3015 u90 90) u106 106) 122),(R u122 (R (R Z3015 u90 90) u106 106) 122)⟩⟩,⟨⟨(R u1 Z420 1),Z4104,Z7575,(R u1 Z420 1)⟩,⟨Z1277,(R Z4980 u96 96),Z1277,Z1277⟩,⟨Z2267,(R Z5749 u96 96),Z2267,Z2267⟩,⟨(R u122 Z3209 122),Z6818,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨Z594,(R Z4408 u90 90),Z7710,Z594⟩,⟨Z1464,Z5121,Z1464,Z1464⟩,⟨(R Z2479 u40 40),Z6050,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3392,Z6967,Z3392,Z3392⟩⟩,⟨⟨Z720,Z4688,Z720,Z720⟩,⟨Z1796,(R Z5453 u87 87),Z1796,Z1796⟩,⟨Z2687,(R Z6311 u98 98),Z2687,Z2687⟩,⟨Z3602,Z7101,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R Z7129 u98 98),(R u65 Z21 65)⟩,⟨(R u79 Z750 79),(R (R Z4740 u72 72) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1833,(R (R Z5500 u87 87) u120 120),Z1833,Z1833⟩,⟨Z2750,Z6442,Z2750,Z2750⟩⟩,⟨⟨Z194,Z3884,Z7290,Z194⟩,⟨(R Z1046 u22 22),(R Z4882 u72 72),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 Z2143 42),Z5611,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3071,(R Z6678 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u42 Z478 42),Z4174,Z7628,(R u42 Z478 42)⟩,⟨(R Z1313 u58 58),Z5015,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2348,Z5788,Z2348,Z2348⟩,⟨(R u63 Z3247 63),(R (R Z6843 u98 98) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4470 u96 96),(R Z7755 u98 98),(R u79 Z645 79)⟩,⟨Z1507,Z5152,Z1507,Z1507⟩,⟨(R u113 Z2533 113),Z6110,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3463,(R Z6993 u98 98),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3730,(R Z7163 u108 108),(R u1 Z39 1)⟩,⟨(R u79 Z788 79),(R Z4764 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1920 u102 102),(R Z5520 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6495 u98 98),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨Z249,(R (R Z4008 u72 72) u96 96),Z7351,Z249⟩,⟨(R u88 (R u86 Z1114 86) 88),Z4917,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2229,(R Z5661 u96 96),Z2229,Z2229⟩,⟨Z3115,Z6727,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4328 u87 87) u96 96),(R Z7655 u108 108),(R u15 Z525 15)⟩,⟨Z1388,Z5053,Z1388,Z1388⟩,⟨Z2364,Z5907,Z2364,Z2364⟩,⟨(R u63 Z3268 63),Z6885,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z683,(R Z4536 u96 96),(R Z7808 u108 108),Z683⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5186,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6162,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3519,Z7025,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R Z7222 u108 108),(R u1 Z91 1)⟩,⟨(R Z888 u20 20),(R (R (R Z4815 u72 72) u90 90) u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z2002 u40 40),(R (R Z5540 u90 90) u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R (R Z6550 u98 98) u108 108),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4066 u90 90),Z7426,(R (R Z349 u72 72) u87 87)⟩,⟨Z1236,(R Z4966 u90 90),Z1236,Z1236⟩,⟨Z2251,(R Z5716 u96 96),Z2251,Z2251⟩,⟨Z3175,Z6756,Z3175,Z3175⟩⟩,⟨⟨Z579,(R Z4375 u90 90),(R Z7688 u98 98),Z579⟩,⟨(R Z1418 u20 20),(R Z5103 u90 90),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6007,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3324,Z6915,Z3324,Z3324⟩⟩,⟨⟨Z707,Z4587,Z707,Z707⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5437 u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2645,Z6227,Z2645,Z2645⟩,⟨Z3569,Z7051,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z146,Z3860,(R (R Z7252 u98 98) u108 108),Z146⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4851 u72 72) u96 96),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2083,(R Z5577 u90 90),Z2083,Z2083⟩,⟨(R u63 Z3024 63),(R Z6611 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4112 u120 120),Z7582,(R u65 Z434 65)⟩,⟨(R Z1285 u90 90),(R Z4988 u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2316,Z5763,Z2316,Z2316⟩,⟨(R u122 Z3216 122),Z6823,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨Z605,(R Z4413 u90 90),(R Z7724 u108 108),Z605⟩,⟨Z1471,Z5130,Z1471,Z1471⟩,⟨(R u49 Z2509 49),(R Z6063 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,(R Z6972 u98 98),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z726 15),Z4704,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1800,(R (R Z5459 u87 87) u96 96),Z1800,Z1800⟩,⟨(R Z2694 u120 120),(R Z6331 u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3616,Z7107,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,Z7114,(R u1 Z5 1)⟩,⟨(R u15 Z735 15),Z4716,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1814,(R Z5467 u87 87),Z1814,Z1814⟩,⟨(R u49 Z2718 49),(R Z6409 u98 98),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3868,Z7262,(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R Z4857 u72 72) u96 96),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z2122,(R Z5583 u90 90),Z2122,Z2122⟩,⟨(R u63 Z3037 63),Z6622,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4134 u90 90),(R Z7589 u98 98),(R u65 Z447 65)⟩,⟨Z1291,Z5000,Z1291,Z1291⟩,⟨Z2327,Z5777,Z2327,Z2327⟩,⟨Z3223,(R Z6829 u98 98),Z3223,Z3223⟩⟩,⟨⟨(R Z615 u108 108),(R Z4418 u90 90),(R Z7733 u98 98),(R Z615 u108 108)⟩,⟨Z1492,Z5137,Z1492,Z1492⟩,⟨(R u49 Z2518 49),Z6078,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3433,Z6978,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3688,(R Z7135 u98 98),(R u65 Z26 65)⟩,⟨(R u15 Z759 15),(R Z4747 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z1851 104),(R (R Z5506 u87 87) u120 120),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u38 Z2765 38),Z6458,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3974 u72 72),(R Z7322 u98 98),(R u65 Z221 65)⟩,⟨(R Z1075 u87 87),(R Z4899 u72 72),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u42 Z2154 42),(R Z5640 u120 120),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R Z3093 u58 58),Z6691,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R Z507 u106 106),Z4184,Z7637,(R Z507 u106 106)⟩,⟨Z1350,Z5020,Z1350,Z1350⟩,⟨(R u42 (R u38 Z2353 38) 42),Z5853,(R u42 (R u38 Z2353 38) 42),(R u42 (R u38 Z2353 38) 42)⟩,⟨(R u127 Z3253 127),Z6853,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4502 u120 120),(R (R Z7761 u98 98) u108 108),(R u79 Z657 79)⟩,⟨Z1519,Z5166,Z1519,Z1519⟩,⟨(R u113 Z2538 113),(R Z6130 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3489,(R Z6999 u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,Z7170,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4801 u72 72) u87 87),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1931 38),(R Z5527 u90 90),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6518,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4034 u72 72),(R Z7358 u98 98),(R u86 Z281 86)⟩,⟨(R u86 Z1119 86),(R Z4953 u87 87),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z2238 u108 108),Z5671,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3137 63),Z6737,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4350 u87 87),Z7663,(R u79 Z545 79)⟩,⟨Z1394,(R Z5089 u87 87),Z1394,Z1394⟩,⟨Z2377,Z5959,Z2377,Z2377⟩,⟨(R u63 Z3273 63),Z6895,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z692,(R Z4546 u96 96),Z7815,Z692⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5418 u87 87) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),Z6190,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3536,Z7032,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,(R Z7233 u108 108),(R u65 Z115 65)⟩,⟨Z934,(R (R Z4822 u72 72) u90 90),Z934,Z934⟩,⟨(R u104 Z2010 104),(R (R Z5548 u90 90) u120 120),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2956 113),(R Z6559 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4078 u96 96),(R (R Z7448 u98 98) u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1254,(R Z4973 u90 90),Z1254,Z1254⟩,⟨(R u42 Z2256 42),(R Z5739 u96 96),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R Z3198 u58 58),(R Z6783 u98 98),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z586,(R Z4382 u90 90),(R Z7694 u98 98),Z586⟩,⟨(R u84 Z1440 84),(R Z5110 u90 90),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6022,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3335,Z6923,Z3335,Z3335⟩⟩,⟨⟨Z713,Z4646,Z713,Z713⟩,⟨Z1770,(R (R Z5443 u87 87) u96 96),Z1770,Z1770⟩,⟨(R Z2670 u20 20),Z6270,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3585,(R Z7063 u108 108),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3651,Z7120,(R u1 Z9 1)⟩,⟨(R u79 Z742 79),(R Z4724 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1820,(R Z5472 u87 87),Z1820,Z1820⟩,⟨(R u113 Z2732 113),Z6414,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z176,Z3876,Z7270,Z176⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4863 u72 72),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z2131 u106 106),(R Z5587 u96 96),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3051 127),Z6658,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z455,(R Z4146 u96 96),(R Z7594 u98 98),Z455⟩,⟨Z1299,(R Z5006 u96 96),Z1299,Z1299⟩,⟨Z2338,Z5781,Z2338,Z2338⟩,⟨(R u63 Z3234 63),(R Z6834 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4426 u96 96),(R Z7739 u98 98),(R u15 Z619 15)⟩,⟨Z1497,(R Z5143 u96 96),Z1497,Z1497⟩,⟨(R u113 Z2526 113),Z6086,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3445,Z6984,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,Z7148,(R u65 Z31 65)⟩,⟨(R u15 Z763 15),(R (R Z4753 u72 72) u87 87),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1873 38),(R (R Z5510 u90 90) u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6475 u108 108),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3992 u72 72) u87 87),(R Z7333 u98 98),(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4908,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R (R u42 Z2162 42) u58 58),Z5652,(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R Z3097 u58 58),Z6714,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z4315 u87 87) u90 90),(R Z7643 u98 98),(R (R Z511 u90 90) u106 106)⟩,⟨Z1357,Z5045,Z1357,Z1357⟩,⟨(R u38 Z2357 38),(R Z5860 u120 120),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3259 127),(R Z6869 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z669,(R Z4515 u96 96),(R Z7771 u108 108),Z669⟩,⟨(R Z1526 u22 22),Z5171,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2545 49),Z6139,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3496,Z7007,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,Z7186,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4808 u72 72) u87 87),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1941 38),(R Z5531 u90 90),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2912,(R Z6534 u98 98),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z302 15),(R Z4044 u72 72),(R Z7365 u108 108),(R u15 Z302 15)⟩,⟨Z1142,(R Z4958 u87 87),Z1142,Z1142⟩,⟨(R u42 Z2244 42),Z5704,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u127 Z3153 127),Z6742,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4356 u87 87),Z7676,(R u79 Z556 79)⟩,⟨Z1400,(R Z5094 u87 87),Z1400,Z1400⟩,⟨(R (R Z2395 u102 102) u106 106),Z5986,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3296 127),Z6899,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z696,Z4568,(R Z7843 u108 108),Z696⟩,⟨Z1629,(R (R Z5423 u87 87) u90 90),Z1629,Z1629⟩,⟨(R u113 Z2622 113),Z6198,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3543,Z7042,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3828,(R Z7238 u98 98),(R u65 Z126 65)⟩,⟨(R Z941 u20 20),(R (R Z4827 u72 72) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2061 104),(R Z5562 u90 90),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u122 (R Z3012 u106 106) 122),(R Z6582 u108 108),(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R u1 Z408 1),Z4092,Z7569,(R u1 Z408 1)⟩,⟨Z1260,(R Z4977 u90 90),Z1260,Z1260⟩,⟨Z2260,(R Z5745 u96 96),Z2260,Z2260⟩,⟨(R Z3202 u58 58),(R Z6813 u108 108),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨Z590,(R Z4405 u90 90),(R Z7707 u108 108),Z590⟩,⟨Z1454,(R Z5114 u90 90),Z1454,Z1454⟩,⟨(R Z2476 u40 40),Z6034,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3355,Z6960,Z3355,Z3355⟩⟩,⟨⟨Z717,(R Z4682 u120 120),Z717,Z717⟩,⟨Z1788,(R Z5450 u87 87),Z1788,Z1788⟩,⟨Z2681,Z6287,Z2681,Z2681⟩,⟨Z3596,(R Z7097 u98 98),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3666,Z7125,(R u1 Z18 1)⟩,⟨(R u79 Z747 79),(R (R Z4737 u72 72) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1827,(R (R Z5496 u87 87) u120 120),Z1827,Z1827⟩,⟨(R u113 Z2743 113),(R Z6431 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3881,(R Z7284 u108 108),(R u84 Z183 84)⟩,⟨Z1023,(R Z4877 u72 72),Z1023,Z1023⟩,⟨(R u42 Z2138 42),(R (R Z5605 u96 96) u120 120),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u127 Z3062 127),Z6667,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z471,Z4158,Z7603,Z471⟩,⟨(R Z1310 u58 58),(R Z5010 u96 96),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2344,Z5785,Z2344,Z2344⟩,⟨(R u63 Z3239 63),(R Z6839 u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4458 u120 120),(R Z7745 u98 98),(R u15 Z631 15)⟩,⟨Z1503,(R Z5147 u96 96),Z1503,Z1503⟩,⟨(R u113 Z2530 113),Z6095,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3456,Z6989,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,Z7159,(R u1 Z36 1)⟩,⟨(R u15 Z767 15),(R Z4758 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1913,(R Z5517 u90 90),Z1913,Z1913⟩,⟨(R u63 Z2826 63),Z6486,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3998 u72 72),Z7344,(R u65 Z239 65)⟩,⟨(R u86 Z1111 86),Z4913,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2211,(R Z5658 u96 96),Z2211,Z2211⟩,⟨(R u122 Z3108 122),(R Z6721 u98 98),(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4325 u87 87) u96 96),(R Z7648 u98 98),(R u15 Z518 15)⟩,⟨Z1371,Z5049,Z1371,Z1371⟩,⟨(R u42 Z2361 42),(R Z5869 u120 120),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3265 63),Z6879,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z679,(R Z4530 u96 96),(R Z7789 u108 108),Z679⟩,⟨(R u86 Z1546 86),Z5181,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2568 113),Z6155,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3505,Z7013,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3765,Z7216,Z88⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z4812 u72 72) u87 87),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R (R u38 Z1950 38) u40 40),(R (R Z5537 u90 90) u96 96),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u49 Z2932 49),(R Z6546 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z320 15),Z4052,Z7412,(R u15 Z320 15)⟩,⟨(R Z1154 u24 24),(R (R Z4963 u87 87) u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2248,(R Z5713 u96 96),Z2248,Z2248⟩,⟨(R u127 Z3164 127),Z6752,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z567,(R Z4370 u90 90),Z7682,Z567⟩,⟨Z1407,(R Z5100 u87 87),Z1407,Z1407⟩,⟨(R (R Z2399 u102 102) u106 106),Z5998,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3319,Z6909,Z3319,Z3319⟩⟩,⟨⟨Z704,(R Z4580 u120 120),Z704,Z704⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5429 u87 87) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),Z6218,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3559,(R Z7048 u108 108),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3832,(R Z7248 u98 98),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4845 u72 72),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R Z5573 u90 90),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120)⟩,⟨(R u122 (R (R Z3016 u90 90) u106 106) 122),Z6594,(R u122 (R (R Z3016 u90 90) u106 106) 122),(R u122 (R (R Z3016 u90 90) u106 106) 122)⟩⟩,⟨⟨(R u1 Z423 1),Z4106,Z7576,(R u1 Z423 1)⟩,⟨Z1280,Z4981,Z1280,Z1280⟩,⟨Z2295,(R (R Z5750 u96 96) u120 120),Z2295,Z2295⟩,⟨(R u122 Z3210 122),(R Z6819 u98 98),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨Z599,(R (R Z4410 u90 90) u120 120),(R Z7718 u108 108),Z599⟩,⟨Z1465,Z5126,Z1465,Z1465⟩,⟨(R u104 Z2494 104),Z6054,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3393,Z6968,Z3393,Z3393⟩⟩,⟨⟨Z721,Z4692,Z721,Z721⟩,⟨Z1797,(R (R Z5454 u87 87) u96 96),Z1797,Z1797⟩,⟨(R u84 Z2688 84),Z6314,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3613,(R Z7102 u108 108),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R Z7131 u98 98),(R u65 Z22 65)⟩,⟨(R u79 Z751 79),(R Z4741 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1834,(R Z5502 u87 87),Z1834,Z1834⟩,⟨Z2753,Z6450,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z200 1),Z3885,Z7296,(R u1 Z200 1)⟩,⟨(R Z1048 u22 22),(R Z4889 u72 72),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2145 42),Z5613,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3079,(R Z6679 u108 108),Z3079,Z3079⟩⟩,⟨⟨Z480,Z4176,Z7630,Z480⟩,⟨(R Z1314 u58 58),Z5016,(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨(R u42 Z2349 42),Z5823,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3248 127),(R Z6844 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4472 u96 96),(R Z7756 u98 98),(R u79 Z646 79)⟩,⟨Z1510,Z5153,Z1510,Z1510⟩,⟨(R u113 Z2534 113),Z6118,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3464,(R Z6995 u98 98),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R Z7164 u108 108),(R u1 Z40 1)⟩,⟨(R u79 Z791 79),(R (R Z4765 u72 72) u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1922 u102 102),(R (R Z5521 u90 90) u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2860,Z6498,Z2860,Z2860⟩⟩,⟨⟨(R u38 Z251 38),(R Z4012 u72 72),(R Z7353 u98 98),(R u38 Z251 38)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z4918 u120 120),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2230,(R Z5662 u96 96),Z2230,Z2230⟩,⟨(R Z3122 u108 108),Z6728,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4330 u87 87),Z7656,(R u15 Z531 15)⟩,⟨Z1389,(R Z5054 u120 120),Z1389,Z1389⟩,⟨(R u42 (R u38 Z2365 38) 42),(R Z5915 u98 98),(R u42 (R u38 Z2365 38) 42),(R u42 (R u38 Z2365 38) 42)⟩,⟨(R u63 Z3269 63),Z6889,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z688,(R Z4538 u96 96),(R Z7809 u108 108),Z688⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5187 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6163,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3521,(R Z7027 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,Z7224,(R u1 Z92 1)⟩,⟨(R Z889 u22 22),(R (R Z4816 u72 72) u90 90),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 Z2004 104),(R (R Z5541 u90 90) u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R (R Z6551 u98 98) u108 108),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z354,(R Z4067 u90 90),Z7430,Z354⟩,⟨Z1238,(R Z4967 u90 90),Z1238,Z1238⟩,⟨Z2252,(R Z5726 u96 96),Z2252,Z2252⟩,⟨Z3177,(R Z6759 u108 108),Z3177,Z3177⟩⟩,⟨⟨Z580,(R (R Z4377 u90 90) u96 96),(R Z7689 u98 98),Z580⟩,⟨(R Z1419 u20 20),(R (R Z5104 u90 90) u96 96),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6011 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3325,Z6919,Z3325,Z3325⟩⟩,⟨⟨Z708,Z4628,Z708,Z708⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5439 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,(R Z6254 u98 98),Z2647,Z2647⟩,⟨Z3572,Z7055,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z152,Z3861,(R Z7253 u98 98),Z152⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4853 u72 72) u96 96),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u42 Z2084 42),(R (R Z5578 u90 90) u120 120),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z3025 63),Z6614,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4114,(R Z7583 u108 108),(R u65 Z437 65)⟩,⟨(R Z1286 u90 90),Z4989,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2317,Z5764,Z2317,Z2317⟩,⟨Z3217,(R Z6824 u108 108),Z3217,Z3217⟩⟩,⟨⟨Z608,(R Z4414 u90 90),(R Z7725 u108 108),Z608⟩,⟨Z1478,Z5132,Z1478,Z1478⟩,⟨(R u49 Z2510 49),Z6066,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3399,Z6973,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z727 15),Z4708,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1808,(R (R Z5460 u87 87) u96 96),Z1808,Z1808⟩,⟨Z2700,Z6338,Z2700,Z2700⟩,⟨Z3617,(R Z7108 u98 98),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,Z7115,(R u1 Z6 1)⟩,⟨(R u15 Z738 15),Z4718,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1815,(R Z5468 u87 87),Z1815,Z1815⟩,⟨(R u49 Z2719 49),(R Z6410 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3873,Z7263,(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R (R Z4858 u72 72) u96 96),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z2125,(R (R Z5584 u90 90) u120 120),Z2125,Z2125⟩,⟨(R u127 Z3045 127),Z6623,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4135 u90 90),(R Z7591 u98 98),(R u65 Z449 65)⟩,⟨Z1293,Z5001,Z1293,Z1293⟩,⟨Z2328,Z5778,Z2328,Z2328⟩,⟨Z3227,Z6830,Z3227,Z3227⟩⟩,⟨⟨(R Z616 u108 108),(R Z4419 u90 90),(R (R Z7736 u98 98) u108 108),(R Z616 u108 108)⟩,⟨Z1494,(R Z5138 u96 96),Z1494,Z1494⟩,⟨(R u49 Z2519 49),Z6079,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3434,Z6979,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3697,(R Z7140 u108 108),(R u65 Z28 65)⟩,⟨(R u15 Z760 15),(R (R Z4748 u72 72) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z1863 104),(R (R Z5507 u87 87) u120 120),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u38 Z2767 38),Z6462,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3976 u72 72),Z7324,(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z4900 u72 72),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u42 Z2158 42),Z5641,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R Z3094 u58 58),Z6695,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4186,(R Z7638 u108 108),(R (R Z508 u90 90) u106 106)⟩,⟨Z1351,Z5034,Z1351,Z1351⟩,⟨(R u42 Z2354 42),(R Z5857 u120 120),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3254 127),Z6854,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4506,(R Z7763 u98 98),(R u79 Z658 79)⟩,⟨(R Z1522 u22 22),Z5167,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2540 113),(R Z6131 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3491,Z7001,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,Z7177,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1932 38),(R Z5528 u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6522,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4036 u72 72),(R Z7359 u98 98),(R u86 Z290 86)⟩,⟨(R u86 Z1122 86),(R Z4954 u87 87),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2240 u108 108),Z5694,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3140 63),(R Z6738 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4353 u87 87),Z7665,(R u79 Z550 79)⟩,⟨Z1395,(R Z5090 u87 87),Z1395,Z1395⟩,⟨Z2378,Z5962,Z2378,Z2378⟩,⟨(R u63 Z3274 63),(R Z6896 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z693,(R Z4548 u96 96),(R Z7833 u108 108),Z693⟩,⟨Z1619,(R (R Z5419 u87 87) u90 90),Z1619,Z1619⟩,⟨(R u49 Z2609 49),(R Z6194 u98 98),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3539,Z7034,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,Z7234,(R u65 Z116 65)⟩,⟨Z935,(R (R (R Z4823 u72 72) u90 90) u120 120),Z935,Z935⟩,⟨(R u104 Z2013 104),(R Z5550 u90 90),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2958 113),(R Z6562 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4079 u96 96),(R Z7450 u98 98),(R (R Z378 u24 24) u40 40)⟩,⟨Z1256,(R Z4974 u90 90),Z1256,Z1256⟩,⟨(R u42 Z2257 42),(R Z5741 u96 96),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R Z3199 u58 58),Z6807,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z587,(R Z4384 u90 90),(R Z7695 u98 98),Z587⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5111 u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6023,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3341,Z6928,Z3341,Z3341⟩⟩,⟨⟨Z714,Z4676,Z714,Z714⟩,⟨Z1782,(R Z5444 u87 87),Z1782,Z1782⟩,⟨(R Z2671 u20 20),(R Z6274 u108 108),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3589,Z7066,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3653,Z7122,(R u1 Z11 1)⟩,⟨(R u79 Z743 79),(R Z4726 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1821,(R Z5484 u87 87),Z1821,Z1821⟩,⟨(R u113 Z2733 113),Z6419,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3878,(R Z7278 u108 108),(R u84 Z177 84)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z4865 u72 72) u120 120),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2133 u106 106),(R Z5598 u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3056 127),Z6659,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z459,(R Z4148 u96 96),(R Z7595 u98 98),Z459⟩,⟨Z1300,(R Z5007 u96 96),Z1300,Z1300⟩,⟨Z2339,Z5782,Z2339,Z2339⟩,⟨(R u63 Z3235 63),Z6835,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4428 u96 96),(R Z7742 u98 98),(R u15 Z621 15)⟩,⟨Z1499,(R Z5144 u96 96),Z1499,Z1499⟩,⟨(R u113 Z2527 113),Z6087,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3451,Z6986,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,Z7149,(R u65 Z32 65)⟩,⟨(R u15 Z764 15),(R (R Z4754 u72 72) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1874 38),(R Z5511 u90 90),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2806,Z6478,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3994 u72 72) u90 90),(R Z7338 u108 108),(R u65 Z233 65)⟩,⟨(R u86 Z1108 86),Z4909,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2189,(R Z5653 u96 96),Z2189,Z2189⟩,⟨(R u122 Z3099 122),Z6718,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨Z512,(R (R Z4316 u87 87) u90 90),(R Z7644 u98 98),Z512⟩,⟨Z1364,Z5046,Z1364,Z1364⟩,⟨Z2358,Z5864,Z2358,Z2358⟩,⟨(R u127 Z3261 127),(R Z6874 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z671,(R Z4516 u96 96),Z7774,Z671⟩,⟨(R u86 Z1534 86),Z5178,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2547 49),Z6147,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3498,Z7010,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,Z7191,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4809 u72 72) u87 87),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1942 38),(R (R Z5532 u90 90) u96 96),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2927 49),(R Z6535 u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4046 u72 72),Z7366,(R u15 Z305 15)⟩,⟨(R Z1150 u24 24),(R Z4960 u87 87),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u42 Z2245 42),(R Z5705 u120 120),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u127 Z3154 127),(R Z6743 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4358 u87 87) u120 120),(R Z7678 u108 108),(R u79 Z557 79)⟩,⟨Z1401,(R Z5097 u87 87),Z1401,Z1401⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5990 u98 98),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6905,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z697,Z4572,(R Z7844 u108 108),Z697⟩,⟨(R Z1630 u24 24),(R (R Z5426 u87 87) u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2623 113),Z6202,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3553,(R Z7043 u98 98),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R Z7243 u108 108),(R u65 Z127 65)⟩,⟨(R u84 Z951 84),(R Z4828 u72 72),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R Z5563 u90 90) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨(R u122 (R Z3013 u90 90) 122),(R Z6583 u108 108),(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨(R u1 Z414 1),Z4098,Z7572,(R u1 Z414 1)⟩,⟨Z1273,(R Z4978 u90 90),Z1273,Z1273⟩,⟨Z2261,(R (R Z5747 u96 96) u120 120),Z2261,Z2261⟩,⟨(R Z3203 u58 58),Z6815,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z591,(R Z4406 u90 90),Z7708,Z591⟩,⟨Z1455,Z5115,Z1455,Z1455⟩,⟨Z2477,Z6038,Z2477,Z2477⟩,⟨Z3357,(R Z6961 u98 98),Z3357,Z3357⟩⟩,⟨⟨Z718,(R Z4684 u120 120),Z718,Z718⟩,⟨Z1789,(R (R Z5451 u87 87) u120 120),Z1789,Z1789⟩,⟨(R u84 Z2682 84),Z6302,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3598,Z7098,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,Z7126,(R u65 Z19 65)⟩,⟨(R u79 Z748 79),(R Z4738 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1828,(R Z5498 u87 87),Z1828,Z1828⟩,⟨(R u113 Z2744 113),Z6434,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3882,(R Z7285 u108 108),(R u84 Z187 84)⟩,⟨Z1038,(R Z4878 u72 72),Z1038,Z1038⟩,⟨(R u42 Z2140 42),(R Z5606 u96 96),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u127 Z3063 127),(R Z6674 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u42 Z472 42),Z4168,(R Z7618 u108 108),(R u42 Z472 42)⟩,⟨(R Z1311 u58 58),(R Z5011 u96 96),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2345,(R Z5786 u120 120),Z2345,Z2345⟩,⟨(R u63 Z3241 63),(R Z6840 u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4460 u120 120),(R Z7746 u98 98),(R u15 Z634 15)⟩,⟨Z1504,Z5149,Z1504,Z1504⟩,⟨(R u113 Z2531 113),Z6102,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3458,Z6990,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,Z7160,(R u1 Z37 1)⟩,⟨(R u15 Z768 15),(R Z4760 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1918 u102 102),(R (R Z5518 u90 90) u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2846 127),Z6487,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z244,(R Z4002 u72 72),Z7347,Z244⟩,⟨(R u86 Z1112 86),Z4915,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2212,(R Z5659 u96 96),Z2212,Z2212⟩,⟨(R u122 Z3110 122),Z6723,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4326 u87 87) u96 96),(R Z7649 u98 98),(R u15 Z519 15)⟩,⟨Z1382,(R Z5051 u120 120),Z1382,Z1382⟩,⟨(R u38 Z2362 38),(R Z5872 u120 120),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3266 63),Z6881,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z681,(R Z4532 u96 96),(R Z7803 u108 108),Z681⟩,⟨(R (R Z1549 u90 90) u96 96),Z5183,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6158,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3506,Z7014,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3767,(R Z7217 u98 98),(R u1 Z89 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z4813 u72 72) u90 90),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1977,(R (R Z5538 u90 90) u96 96),Z1977,Z1977⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z6547 u98 98),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4062 u87 87),(R Z7413 u98 98),(R u79 Z341 79)⟩,⟨Z1155,(R Z4964 u87 87),Z1155,Z1155⟩,⟨Z2249,(R (R Z5714 u96 96) u120 120),Z2249,Z2249⟩,⟨(R u127 Z3165 127),(R Z6754 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z573,(R Z4371 u90 90),Z7683,Z573⟩,⟨Z1410,(R Z5101 u87 87),Z1410,Z1410⟩,⟨(R (R Z2400 u102 102) u106 106),Z5999,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3320,(R Z6912 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z705,Z4584,Z705,Z705⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5430 u87 87) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),Z6222,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3563,Z7049,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z139,Z3854,(R Z7249 u98 98),Z139⟩,⟨(R u84 Z998 84),(R Z4847 u72 72),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R Z5574 u90 90) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u122 (R (R Z3017 u90 90) u106 106) 122),Z6607,(R u122 (R (R Z3017 u90 90) u106 106) 122),(R u122 (R (R Z3017 u90 90) u106 106) 122)⟩⟩,⟨⟨(R u1 Z424 1),Z4108,(R Z7578 u98 98),(R u1 Z424 1)⟩,⟨(R Z1282 u90 90),Z4985,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2300,(R Z5752 u96 96),Z2300,Z2300⟩,⟨(R u122 Z3214 122),Z6820,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨Z602,(R (R Z4411 u90 90) u120 120),Z7721,Z602⟩,⟨Z1467,(R Z5127 u96 96),Z1467,Z1467⟩,⟨(R u104 Z2495 104),Z6058,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3394,Z6969,Z3394,Z3394⟩⟩,⟨⟨Z722,Z4696,Z722,Z722⟩,⟨Z1798,(R (R Z5456 u87 87) u96 96),Z1798,Z1798⟩,⟨(R u84 Z2689 84),Z6319,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3614,Z7104,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3682,(R (R Z7132 u98 98) u108 108),(R u65 Z23 65)⟩,⟨(R u79 Z752 79),(R Z4743 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1838,(R (R Z5503 u87 87) u120 120),Z1838,Z1838⟩,⟨Z2755,(R Z6453 u98 98),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z201 1),Z3886,(R Z7297 u98 98),(R u1 Z201 1)⟩,⟨(R u86 Z1057 86),(R Z4890 u72 72),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u42 Z2147 42),(R Z5614 u120 120),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3080,(R Z6682 u108 108),Z3080,Z3080⟩⟩,⟨⟨Z486,(R Z4177 u120 120),(R Z7633 u98 98),Z486⟩,⟨Z1341,Z5017,Z1341,Z1341⟩,⟨(R u38 Z2350 38),(R Z5829 u120 120),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3249 127),(R Z6845 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4476,(R Z7757 u98 98),(R u79 Z647 79)⟩,⟨Z1512,(R Z5154 u120 120),Z1512,Z1512⟩,⟨(R u113 Z2535 113),Z6123,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3465,(R (R Z6996 u98 98) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R Z7165 u108 108),(R u1 Z41 1)⟩,⟨(R (R Z810 u72 72) u96 96),(R Z4767 u72 72),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1923,(R Z5522 u90 90),Z1923,Z1923⟩,⟨Z2870,Z6503,Z2870,Z2870⟩⟩,⟨⟨Z258,(R Z4018 u72 72),(R Z7354 u98 98),Z258⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4919,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2235,Z5666,Z2235,Z2235⟩,⟨Z3124,Z6729,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z539 79),(R Z4332 u87 87),Z7657,(R u79 Z539 79)⟩,⟨Z1390,(R Z5055 u120 120),Z1390,Z1390⟩,⟨(R u42 (R u38 Z2366 38) 42),Z5943,(R u42 (R u38 Z2366 38) 42),(R u42 (R u38 Z2366 38) 42)⟩,⟨(R u63 Z3270 63),Z6890,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z689,(R Z4540 u96 96),(R Z7810 u108 108),Z689⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5188,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,Z6174,Z2594,Z2594⟩,⟨Z3522,(R Z7028 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3793,Z7227,(R u1 Z100 1)⟩,⟨(R u86 (R u84 Z902 84) 86),(R (R Z4818 u72 72) u90 90),(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨(R u104 Z2006 104),(R Z5545 u90 90),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2952 113),(R Z6554 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z364,(R Z4068 u90 90),Z7432,Z364⟩,⟨Z1241,(R (R Z4968 u90 90) u96 96),Z1241,Z1241⟩,⟨(R u42 Z2253 42),(R Z5728 u96 96),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3185,Z6761,Z3185,Z3185⟩⟩,⟨⟨Z581,(R (R Z4378 u90 90) u96 96),(R Z7691 u98 98),Z581⟩,⟨(R u84 Z1428 84),(R Z5105 u90 90),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6014,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3327,Z6920,Z3327,Z3327⟩⟩,⟨⟨Z709,Z4630,Z709,Z709⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5440 u87 87) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2652,(R Z6255 u98 98),Z2652,Z2652⟩,⟨Z3575,Z7057,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z154,Z3863,(R Z7254 u98 98),Z154⟩,⟨(R u84 Z1004 84),(R (R Z4854 u72 72) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u42 Z2089 42),(R Z5579 u90 90),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u63 Z3030 63),Z6615,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4116,Z7585,(R u65 Z440 65)⟩,⟨Z1287,Z4990,Z1287,Z1287⟩,⟨Z2318,Z5774,Z2318,Z2318⟩,⟨(R u122 Z3220 122),Z6825,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨Z612,(R Z4415 u90 90),Z7727,Z612⟩,⟨Z1479,Z5134,Z1479,Z1479⟩,⟨(R u49 Z2511 49),Z6069,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3415,Z6974,Z3415,Z3415⟩⟩,⟨⟨(R u15 Z728 15),(R Z4710 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1809,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1809,Z1809⟩,⟨(R u49 Z2706 49),Z6342,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3618,Z7110,Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36060 ok36060)
