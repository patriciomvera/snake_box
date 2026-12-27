import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s10309 : Store4 := (node (node (node (node (node (lf 90117) (lf 11806492703664705601592) (lf 927847087293972544) (lf 101162854842388)) (node (lf 10182836931262867980292) (lf 7315742795) (lf 119857237147676) (lf 7248511036)) (node (lf 1368227) (lf 9445859000902036996286) (lf 16912449656) (lf 1368227)) (node (lf 101716973740197) (lf 3228003) (lf 91266444738568) (lf 101716973740197))) (node (node (lf 4764803079) (lf 5302214727) (lf 79171279847440) (lf 801730901410463780)) (node (lf 14698127515) (lf 16175194319) (lf 105561169854504) (lf 14698127515)) (node (lf 31338833174537) (lf 3293453) (lf 14965948436) (lf 31338833174537)) (node (lf 31339772813337) (lf 3449251) (lf 7785119752) (lf 31339772813337))) (node (node (lf 1155085) (lf 122060489179290) (lf 98959536488472) (lf 91266713534502)) (node (lf 221207) (lf 16577781943) (lf 12080382004) (lf 221207)) (node (lf 11142328850567594852366) (lf 3309861) (lf 14965948486) (lf 11142328850567594852366)) (node (lf 66524279021593) (lf 89619862323216) (lf 747674510937079820) (lf 66524279021593))) (node (node (lf 13892968591) (lf 942187) (lf 16107044888) (lf 97863783383090)) (node (lf 4362346525) (lf 17181942010) (lf 1135012667535917120) (lf 4362346525)) (node (lf 33538661834789) (lf 3408193) (lf 93461307097096) (lf 33538661834789)) (node (lf 68723570860085) (lf 1335336) (lf 828752495148040212) (lf 68723570860085)))) (node (node (node (lf 1138823) (lf 12953526433) (lf 1335392) (lf 7248248852)) (node (lf 12282159251) (lf 16040943787) (lf 9298086840443081441308) (lf 7248609372)) (node (lf 10773348921001831055364) (lf 8658067521) (lf 14965850120) (lf 10773348921001831055364)) (node (lf 93696104730989123407855638) (lf 3178861) (lf 97862038208520) (lf 93696104730989123407855638))) (node (node (lf 22541666230281) (lf 130856783569038) (lf 9664004112) (lf 828752499174735908)) (node (lf 33537051025429) (lf 7584194665) (lf 16107044904) (lf 33537051025429)) (node (lf 57728185999397) (lf 3227925) (lf 14966226964) (lf 57728185999397)) (node (lf 66524816023607) (lf 3416479) (lf 7248510984) (lf 66524816023607))) (node (node (lf 1206980094371930116) (lf 68725718605853) (lf 819754091852234776) (lf 91266713714726)) (node (lf 1319055) (lf 2056315) (lf 864791192066850870) (lf 1319055)) (node (lf 1581231) (lf 3309867) (lf 14966227014) (lf 1581231)) (node (lf 12886417590) (lf 131952334995480) (lf 828739301277106188) (lf 12886417590))) (node (node (lf 10035172900632860393480) (lf 133056612319394) (lf 837755296490520604) (lf 97864320385074)) (node (lf 6509830169) (lf 1007735) (lf 131955220676686) (lf 6509830169)) (node (lf 64324987412517) (lf 3162451) (lf 6174179336) (lf 64324987412517)) (node (lf 68723839311901) (lf 138549404860456) (lf 91266444738580) (lf 68723839311901)))) (node (node (node (lf 1335443) (lf 680003) (lf 10939531350) (lf 7785480212)) (node (lf 10330428900450345598984) (lf 13429788193594314408036) (lf 12080021544) (lf 10330428900450345598984)) (node (lf 30239724216359) (lf 17249050865) (lf 7785406472) (lf 30239724216359)) (node (lf 135802102669491) (lf 3285391) (lf 101161244229640) (lf 135802102669491))) (node (node (lf 2885804043) (lf 7584096273) (lf 9664462864) (lf 90166933553188)) (node (lf 51131384569869) (lf 7718199347) (lf 819754096281436212) (lf 51131384569869)) (node (lf 10994736881380117200906) (lf 3424537) (lf 105014367158308) (lf 10994736881380117200906)) (node (lf 35737953542169) (lf 89619861667856) (lf 765688905285664780) (lf 35737953542169))) (node (node (lf 85771571798154) (lf 778327) (lf 864791188308672536) (lf 97862038290482)) (node (lf 1269903) (lf 9298289549712696230074) (lf 9298023806540972556346) (lf 1269903)) (node (lf 1974465) (lf 3309875) (lf 14966161500) (lf 1974465)) (node (lf 855786745484361882) (lf 864780749122306076) (lf 76972793757708) (lf 855786745484361882))) (node (node (lf 1812111379) (lf 7852630117) (lf 7084360458003596869660) (lf 101161244442680)) (node (lf 10805813393) (lf 2105567) (lf 14630518874) (lf 10805813393)) (node (lf 64325524332597) (lf 3391835) (lf 828752495148040200) (lf 64325524332597)) (node (lf 532543) (lf 981884785264377910) (lf 93466273333268) (lf 532543)))) (node (node (node (lf 2483101701) (lf 119860593516682) (lf 10939727968) (lf 747687704271306788)) (node (lf 6107389979) (lf 1639378441600868452) (lf 864791188308672552) (lf 6107389979)) (node (lf 8486322024707295297670) (lf 3293449) (lf 122606552645652) (lf 8486322024707295297670)) (node (lf 9076653868811560468630) (lf 3309941) (lf 5503418376) (lf 9076653868811560468630))) (node (node (lf 13624254603) (lf 1794139) (lf 8043708236831480463376) (lf 828753597881057318)) (node (lf 87971467575436) (lf 8121147479) (lf 864790092555223092) (lf 87971467575436)) (node (lf 11476967565) (lf 3440927) (lf 909832140437930040) (lf 11476967565)) (node (lf 66524279119897) (lf 10939924496) (lf 76973061865484) (lf 66524279119897))) (node (node (lf 9731956871) (lf 12987084341976450695200) (lf 13825064984) (lf 97864319991858)) (node (lf 1564815) (lf 68726792364093) (lf 12885688384) (lf 1564815)) (node (lf 92487031319405306755432466) (lf 3506487) (lf 76969840574472) (lf 92487031319405306755432466)) (node (lf 35738222026805) (lf 89620667432988) (lf 76973062455308) (lf 35738222026805))) (node (node (lf 12013723795) (lf 16040911015) (lf 9297996768450533867548) (lf 101162855268408)) (node (lf 303139) (lf 2056415) (lf 983136) (lf 303139)) (node (lf 33538661720085) (lf 3440993) (lf 90167201529864) (lf 33538661720085)) (node (lf 1564859) (lf 12483584058) (lf 101159096746004) (lf 1564859))))) (node (node (node (node (lf 155653) (lf 96718788228421268288241696) (lf 981890282822516800) (lf 4698112020)) (node (lf 3691192343) (lf 7315742763) (lf 10469769244) (lf 7785381948)) (node (lf 1400995) (lf 8658067577) (lf 14965440520) (lf 1400995)) (node (lf 12349513906) (lf 3211625) (lf 91266713174024) (lf 12349513906))) (node (node (lf 11208351879) (lf 130856783569098) (lf 85771570872336) (lf 828752495416639524)) (node (lf 14698111123) (lf 16040943823) (lf 1135012667535654952) (lf 14698111123)) (node (lf 57728185999399) (lf 3326221) (lf 14966030356) (lf 57728185999399)) (node (lf 66524279136309) (lf 3506553) (lf 111058459639816) (lf 66524279136309))) (node (node (lf 1206973497100812292) (lf 137453853434010) (lf 100059182333976) (lf 91266445180966)) (node (lf 86441664369572614215221262) (lf 66528306077753) (lf 131953475846196) (lf 86441664369572614215221262)) (node (lf 11142328850567594819598) (lf 3326245) (lf 12818546758) (lf 11142328850567594819598)) (node (lf 106115288719541) (lf 1134996725959720976) (lf 765688908641288204) (lf 106115288719541))) (node (node (lf 7600842263877932630150) (lf 106994141370981130044981282) (lf 983064) (lf 97864320254002)) (node (lf 6509830173) (lf 17181942010) (lf 13825130574) (lf 6509830173)) (node (lf 33538661834773) (lf 3440961) (lf 97859890479112) (lf 33538661834773)) (node (lf 68723570860061) (lf 119857706909736) (lf 90163980304404) (lf 68723570860061)))) (node (node (node (lf 1335431) (lf 17248559289) (lf 16912769148) (lf 7785119764)) (node (lf 12282159239) (lf 16846250187) (lf 1134992876326617116) (lf 7785480284)) (node (lf 10773348927598900822020) (lf 8658034785) (lf 14966030344) (lf 10773348927598900822020)) (node (lf 93696104730989123407757334) (lf 3244397) (lf 97863783038984) (lf 93696104730989123407757334))) (node (node (lf 9740061023700435124228) (lf 7584096335) (lf 98965710602256) (lf 90166127984676)) (node (lf 33537050976269) (lf 17181843694) (lf 11677646894) (lf 33537050976269)) (node (lf 57727112224777) (lf 3277077) (lf 860288694903832612) (lf 57727112224777)) (node (lf 31339772715033) (lf 3383707) (lf 7785381896) (lf 31339772715033))) (node (node (lf 9731940491) (lf 68725987057693) (lf 864790088797028376) (lf 93464662868010)) (node (lf 1564833) (lf 8389615707) (lf 113261912113206) (lf 1564833)) (node (lf 1433745) (lf 3359023) (lf 122609103339594) (lf 1433745)) (node (lf 12886417588) (lf 89620666974236) (lf 828739303424589836) (lf 12886417588))) (node (node (lf 9731956877) (lf 7315726437) (lf 864776894657396764) (lf 101161244262456)) (node (lf 4362346513) (lf 2105595) (lf 13825409102) (lf 4362346513)) (node (lf 64324987412501) (lf 3342675) (lf 6979485704) (lf 64324987412501)) (node (lf 68723570810909) (lf 11678277678) (lf 828755793682972692) (lf 68723570810909)))) (node (node (node (lf 89070240874630) (lf 1663051) (lf 138549404860502) (lf 7785512980)) (node (lf 1269787) (lf 1639371844329750628) (lf 927840484519739432) (lf 1269787)) (node (lf 819750800901554310) (lf 17248952513) (lf 122604941901836) (lf 819750800901554310)) (node (lf 101717107859607) (lf 3178869) (lf 101162049536008) (lf 101717107859607))) (node (node (lf 5033517067) (lf 12470512451469747699730) (lf 131951059927056) (lf 90167202086948)) (node (lf 85837127663781805736280084) (lf 137455464243378) (lf 7084387492795500675124) (lf 85837127663781805736280084)) (node (lf 8633913991695749628042) (lf 3490073) (lf 860288695038050342) (lf 8633913991695749628042)) (node (lf 66524816023605) (lf 810737552788455440) (lf 801717702841499660) (lf 66524816023605))) (node (node (lf 3154255887) (lf 778319) (lf 100063611633688) (lf 97862709379122)) (node (lf 1564827) (lf 68727329366109) (lf 12482953274) (lf 1564827)) (node (lf 1974417) (lf 3326259) (lf 76967156219912) (lf 1974417)) (node (lf 1126004372998078634) (lf 10940022812) (lf 76973062193164) (lf 1126004372998078634))) (node (node (lf 3422724115) (lf 7315693605) (lf 98966515908636) (lf 101162049830968)) (node (lf 12953329821) (lf 2105535) (lf 14630715482) (lf 12953329821)) (node (lf 31339638464533) (lf 3440987) (lf 90163980304392) (lf 31339638464533)) (node (lf 516151) (lf 1080963977066709046) (lf 97860561813524) (lf 516151)))) (node (node (node (lf 1409392645) (lf 128656686538890) (lf 138549404860512) (lf 747687705076613156)) (node (lf 10537361555) (lf 7449731119) (lf 100063611633704) (lf 10537361555)) (node (lf 31338833174565) (lf 3178765) (lf 122606955347988) (lf 31338833174565)) (node (lf 1515577) (lf 3252619) (lf 6174507016) (lf 1515577))) (node (node (lf 13624270987) (lf 51133398278219) (lf 10469212184) (lf 91266444918822)) (node (lf 10738704538) (lf 8121147447) (lf 9298023803242437673012) (lf 10738704538)) (node (lf 1351821) (lf 3490079) (lf 14965850172) (lf 1351821)) (node (lf 35737953443865) (lf 927831143100301328) (lf 76973598736396) (lf 35737953443865))) (node (node (lf 13892722831) (lf 843877) (lf 704536) (lf 97864320073778)) (node (lf 1826959) (lf 114852675792889672658288700) (lf 131954281152576) (lf 1826959)) (node (lf 100617462112403) (lf 3178813) (lf 76971988058120) (lf 100617462112403)) (node (lf 35738222026781) (lf 1080953531236483100) (lf 76973599326220) (lf 35738222026781))) (node (node (lf 12013756563) (lf 16577781927) (lf 105563585773596) (lf 6174588988)) (node (lf 352291) (lf 2056383) (lf 16912449632) (lf 352291)) (node (lf 64325524299813) (lf 3490145) (lf 828753594659684360) (lf 64325524299813)) (node (lf 1564855) (lf 1080966176089964602) (lf 101161244229652) (lf 1564855))))) (node (node (node (node (lf 155659) (lf 11806492703664705601568) (lf 105564055797824) (lf 6174507028)) (node (lf 5838675991) (lf 7181262891) (lf 131951865233436) (lf 111057654480970)) (node (lf 1466531) (lf 8658067569) (lf 105014366601224) (lf 1466531)) (node (lf 12148162724) (lf 3309929) (lf 93465736462344) (lf 12148162724))) (node (node (lf 11208417415) (lf 122059683872910) (lf 9297861653864642740240) (lf 828752497564123172)) (node (lf 14698111115) (lf 16040911055) (lf 13825065000) (lf 14698111115)) (node (lf 57727112241161) (lf 3490065) (lf 14966128660) (lf 57727112241161)) (node (lf 35737953558569) (lf 3187075) (lf 7785299976) (lf 35737953558569))) (node (node (lf 1206980094371930122) (lf 68725987057755) (lf 105557411561496) (lf 91266713616422)) (node (lf 1319067) (lf 13872528070710259515448) (lf 12080578612) (lf 1319067)) (node (lf 131403384938639) (lf 3162411) (lf 14966030406) (lf 131403384938639)) (node (lf 105565532897460) (lf 1335320) (lf 801717705660317708) (lf 105565532897460))) (node (node (lf 1187857) (lf 1925351) (lf 16912449560) (lf 97863783481394)) (node (lf 2214797329) (lf 2072826) (lf 119860592590926) (lf 2214797329)) (node (lf 64325524299827) (lf 3506497) (lf 101158828015624) (lf 64325524299827)) (node (lf 35738221977629) (lf 10939531304) (lf 90166933094420) (lf 35738221977629)))) (node (node (node (lf 1204363) (lf 581699) (lf 113260637192270) (lf 7248510996)) (node (lf 100065692762246) (lf 15772246187) (lf 819754091852234792) (lf 7785513052)) (node (lf 12080947362) (lf 8658034753) (lf 14966128648) (lf 12080947362)) (node (lf 101717107957927) (lf 3260781) (lf 97864319909896) (lf 101717107957927))) (node (node (lf 2885787659) (lf 6510206993) (lf 105562780467216) (lf 90166933291044)) (node (lf 51129237020685) (lf 7852679251) (lf 11677728814) (lf 51129237020685)) (node (lf 57728185999369) (lf 3293461) (lf 105014366797860) (lf 57728185999369)) (node (lf 66524279136297) (lf 89619861536784) (lf 7248609288) (lf 66524279136297))) (node (node (lf 10537246859) (lf 794719) (lf 12080021528) (lf 93466273480746)) (node (lf 1826977) (lf 16846315739) (lf 12214517814) (lf 1826977)) (node (lf 1974447) (lf 3162419) (lf 14966128722) (lf 1974447)) (node (lf 1531963) (lf 819744752848519196) (lf 76971317362700) (lf 1531963))) (node (node (lf 10805715085) (lf 7852597349) (lf 1134992876326158364) (lf 101162318004280)) (node (lf 6509830161) (lf 2105591) (lf 14630469718) (lf 6509830161)) (node (lf 33538930286629) (lf 3490135) (lf 7784792072) (lf 33538930286629)) (node (lf 11658900734477227950108) (lf 1080962877555081268) (lf 93462515236884) (lf 11658900734477227950108)))) (node (node (node (lf 872488965) (lf 12175328519691862294538) (lf 1135026963804553306) (lf 6789149506826970382372)) (node (lf 3959660571) (lf 1639378441600868458) (lf 98962489376808) (lf 3959660571)) (node (lf 1035927981531652258) (lf 3162371) (lf 122604942491660) (lf 1035927981531652258)) (node (lf 9076653869361651925142) (lf 3228021) (lf 101162317971464) (lf 9076653869361651925142))) (node (node (lf 9597722763) (lf 12470512453668770955282) (lf 9664659472) (lf 765703202292449318)) (node (lf 85837127663781805736280076) (lf 68727597867061) (lf 9297996781644673400884) (lf 85837127663781805736280076)) (node (lf 1400997) (lf 3375389) (lf 122606955757610) (lf 1400997)) (node (lf 31339638497305) (lf 819744752043212816) (lf 828739301008375820) (lf 31339638497305))) (node (node (lf 5301739535) (lf 1827035) (lf 12885426200) (lf 97863514685490)) (node (lf 1826971) (lf 68727329366077) (lf 113262583201856) (lf 1826971)) (node (lf 131954281660560) (lf 3359031) (lf 765688905285599240) (lf 131954281660560)) (node (lf 1126004372998013082) (lf 89620667351068) (lf 76973599064076) (lf 1126004372998013082))) (node (node (lf 5570207763) (lf 7047274567) (lf 9297969746852769595420) (lf 101162318266424)) (node (lf 12953329809) (lf 2056439) (lf 138553095848026) (lf 12953329809)) (node (lf 64325255864357) (lf 3318163) (lf 90166127788040) (lf 64325255864357)) (node (lf 516143) (lf 1135007172595253302) (lf 97862038208532) (lf 516143)))) (node (node (node (lf 2483134469) (lf 128657491845258) (lf 131952335061104) (lf 747687705345048612)) (node (lf 10537361547) (lf 16175194347) (lf 864793387331960872) (lf 10537361547)) (node (lf 22542605918217) (lf 3244301) (lf 14965850132) (lf 22542605918217)) (node (lf 35737953558581) (lf 3375481) (lf 6979813384) (lf 35737953558581))) (node (node (lf 11476885643) (lf 104576584825608357357895706) (lf 85768349646872) (lf 91266713354278)) (node (lf 10537353356) (lf 7986667575) (lf 113261777895476) (lf 10537353356)) (node (lf 11409850508) (lf 3195173) (lf 14966030396) (lf 11409850508)) (node (lf 66524816023593) (lf 89619862126608) (lf 6125057699778824273932) (lf 66524816023593))) (node (node (lf 13892706443) (lf 876645) (lf 14630469656) (lf 97862709559346)) (node (lf 8191210140627507527822) (lf 17181942010) (lf 12885884992) (lf 8191210140627507527822)) (node (lf 133602945179827) (lf 3350935) (lf 76972793364488) (lf 133602945179827)) (node (lf 68723839311931) (lf 1134996726765027356) (lf 76973599457292) (lf 68723839311931))) (node (node (lf 29139004497941) (lf 66528037642281) (lf 9298023790048298139676) (lf 7785201724)) (node (lf 417827) (lf 2023663) (lf 16107110512) (lf 417827)) (node (lf 64325524299797) (lf 3514795) (lf 91263491948552) (lf 64325524299797)) (node (lf 1564847) (lf 1135009371618508858) (lf 101162049536020) (lf 1564847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 11806492703664705568800) (lf 1135012670153392192) (lf 6979813396)) (node (lf 5838921751) (lf 16040943819) (lf 138548935098396) (lf 7785513042)) (node (lf 1351717) (lf 8658067553) (lf 105015708942344) (lf 1351717)) (node (lf 12349513892) (lf 3342697) (lf 93466273333256) (lf 12349513892))) (node (node (lf 91269532598407) (lf 1071978770998050958) (lf 810727101253877776) (lf 828752498369429540)) (node (lf 14698373275) (lf 16040714415) (lf 786472) (lf 14698373275)) (node (lf 31338833158153) (lf 3178773) (lf 14966161428) (lf 31338833158153)) (node (lf 35737953558553) (lf 3391869) (lf 6980075528) (lf 35737953558553))) (node (node (lf 1206980094170578948) (lf 53332555816989) (lf 8053391384) (lf 91267250487334)) (node (lf 1319063) (lf 13872528070710259417144) (lf 138550545711156) (lf 1319063)) (node (lf 8781505959233624260750) (lf 3244331) (lf 14966128710) (lf 8781505959233624260750)) (node (lf 12416630964) (lf 10939531288) (lf 801717707270930444) (lf 12416630964))) (node (node (lf 1140957193) (lf 1990887) (lf 810733698323644444) (lf 97864320352306)) (node (lf 4362346521) (lf 2097405) (lf 13825212494) (lf 4362346521)) (node (lf 29140480991253) (lf 3162443) (lf 4026695688) (lf 29140480991253)) (node (lf 68723839311925) (lf 131952334995496) (lf 90167738400788) (lf 68723839311925)))) (node (node (node (lf 1335435) (lf 614467) (lf 1080977171206242382) (lf 7785381908)) (node (lf 10330428900450345598996) (lf 1126030764498567338) (lf 864790088797028392) (lf 10330428900450345598996)) (node (lf 1368103) (lf 8657838145) (lf 7785144328) (lf 1368103)) (node (lf 101717107957911) (lf 3342701) (lf 101160573141000) (lf 101717107957911))) (node (node (lf 5033271307) (lf 7583948817) (lf 113259361976336) (lf 90167738597412)) (node (lf 51131384569877) (lf 7852679219) (lf 7084369478396991160372) (lf 51131384569877)) (node (lf 1400875) (lf 3326229) (lf 122606553104420) (lf 1400875)) (node (lf 66524279136281) (lf 734172510832263184) (lf 7785512968) (lf 66524279136281))) (node (node (lf 10537279629) (lf 778331) (lf 98964099989528) (lf 93465736871978)) (node (lf 1269911) (lf 16846119099) (lf 119858981978166) (lf 1269911)) (node (lf 1581201) (lf 3227955) (lf 14966128732) (lf 1581201)) (node (lf 33539064487979) (lf 837759151358033948) (lf 76971988451340) (lf 33539064487979))) (node (node (lf 87970662170764) (lf 7047258149) (lf 6862999529118679597084) (lf 101162854875192)) (node (lf 6510092321) (lf 2105583) (lf 983126) (lf 6510092321)) (node (lf 33538930286613) (lf 3359067) (lf 747687700647411720) (lf 33538930286613)) (node (lf 1564735) (lf 864791194952532022) (lf 93464662720532) (lf 1564735)))) (node (node (node (lf 1409359877) (lf 128657491869899) (lf 131952334995552) (lf 747687702123823140)) (node (lf 6107144219) (lf 1639378441399517284) (lf 1135006070465789992) (lf 6107144219)) (node (lf 1035923583015338118) (lf 3219847) (lf 122604942589964) (lf 1035923583015338118)) (node (lf 9076653869361651826838) (lf 3277173) (lf 101162854842376) (lf 9076653869361651826838))) (node (node (lf 10403029131) (lf 12618104422856248573974) (lf 138548129792016) (lf 828753597075750950)) (node (lf 87971467575436) (lf 13724936101522781798452) (lf 105565196386356) (lf 87971467575436)) (node (lf 1400973) (lf 3490077) (lf 105015708975160) (lf 1400973)) (node (lf 66524279119913) (lf 837759150552727568) (lf 76969840640012) (lf 66524279119913))) (node (node (lf 5301985295) (lf 1827023) (lf 105561169854488) (lf 97863783120946)) (node (lf 1237135) (lf 68727329235005) (lf 12885606464) (lf 1237135)) (node (lf 1466419) (lf 3424567) (lf 828739301008310280) (lf 1466419)) (node (lf 9224227823600260169882) (lf 981874339434151964) (lf 76972794019852) (lf 9224227823600260169882))) (node (node (lf 5570453523) (lf 7047274535) (lf 7084387479601361141788) (lf 101162855137336)) (node (lf 105563922071696) (lf 2056431) (lf 16107044960) (lf 105563922071696)) (node (lf 64325255864341) (lf 3408225) (lf 90166933094408) (lf 64325255864341)) (node (lf 1581247) (lf 864793393975787578) (lf 97864319909908) (lf 1581247)))) (node (node (node (lf 2617319431) (lf 1053962173398212746) (lf 1135039058432458864) (lf 801730897652367396)) (node (lf 12550643867) (lf 16175194343) (lf 1135009369000722472) (lf 12550643867)) (node (lf 57727112241189) (lf 3260685) (lf 122609103093780) (lf 57727112241189)) (node (lf 31339772813353) (lf 3424633) (lf 7248248840) (lf 31339772813353))) (node (node (lf 13624500363) (lf 137453853434058) (lf 1080949679992307736) (lf 91267250225190)) (node (lf 10738704524) (lf 16577880247) (lf 119858847760436) (lf 10738704524)) (node (lf 1433647) (lf 3227941) (lf 12818464838) (lf 1433647)) (node (lf 66524816023577) (lf 1080953530431176720) (lf 738667311682322444) (lf 66524816023577))) (node (node (lf 13892706439) (lf 876647) (lf 786456) (lf 97863783301170)) (node (lf 2214830105) (lf 17181942010) (lf 138551351017536) (lf 2214830105)) (node (lf 1482805) (lf 3375425) (lf 76973598670856) (lf 1482805)) (node (lf 33539064504349) (lf 105564055535656) (lf 801730896981164052) (lf 33539064504349))) (node (node (lf 10182836929063844724740) (lf 13282160193960349040680) (lf 113260167282716) (lf 6980075580)) (node (lf 1351843) (lf 1958079) (lf 138554572243056) (lf 1351843)) (node (lf 64324987297813) (lf 3162467) (lf 91265639432200) (lf 64324987297813)) (node (lf 1581121) (lf 12886237248) (lf 101162317971476) (lf 1581121))))))
set_option maxRecDepth 524288 in
private def p10309 : Prog := (q (q (ReplayFast.packedGroup 6 0x9d428480db002e09d42a082750a76152412d834701f302bc16b833e81b7149c06d851304aa095c07c86a50a3d03e6108851901f208841378281065e14a41ba820f04c60e2c154829105a6148a140c2810506147c146851a86eb0ab4290421181b604ec28940db81b60a3428d85270442148c197826b0a520a0c07d82d30a420844156869486b709bc34d435981de0c3c0f8837b0509036e29180db0a3d0cbe13a851c81b7148411d804101b6033412a82570a3a140c037832e868f09d42a2433f855a0cac1ce4221867e153c2a6825504ae1a942a5823b04aa095c27282210a8d0cfe286854f0a2e036c06680d50a4a02e4056806f00ce108a19cc4c108e6091c25f432f80ce088421c42f9808204f2146c25504ae00fc146821e85e308ac23042e185f20bc4170432b88a20ada18cc14f0395075616780a703a903160628374842b00bc10a423584c208d217dc08106560c7a15cc2fd05550a4e146821c84a7019c024423785520a4a070c17d046e02ac1cc832d07390276070809c80ef01dc1588234800b00140ac4251869a0d6a006c00d00a108de15683a2842b08ec10a41fd867e0a4a0f7c275055209fa0d4c1fd03ee0552015c02b063209fa001c1cf0005046613a827e819707f40fb80cb0556055206cc1cf065d034e016804281870a3401f813281330d1c17f80d90452046404c81fb01a606a406185430a7e08ec22e84f3099e02141d082b9046d030e06c82ff0452088406141a983f607dc1d540c383f607dc26a84e7099613ac22c80e9061606a41d0833904a1026622d81fb099a020c0fb84d701ce07e426980d309da02640fe84ab05fe03640f7822909de138c1d0835904a6015c06141198232034e17d80d304850eae0d381c90a7104660fd81fd042e0864132800902310ea6004805084b309d412c4347868e0e9e0fd81f703910d1e0fd81f7034e14ca001c001000604c41a3815886830d041908042874b076c25a4047805a011a1b6c1cf0506112a0e2c1fb03ee071215ec47108de077423a4233856201dc119423786da08da0c5c0a7059e090a043c2bd010e062a0abc15703090e860d780830576062a1cdc465049610ea1cbc05f058d0e46153806104510dbe077836e870310d427c823109f909461af81f081230244198825086930cb41a442e385f60b8a04ec205016a0cdc1b2409b81360274009437f852e0a6e191838e82830a6c0a0437d8096004a1bac0d100dd0b2e165823c86e30cfc14b436f861e08120a1c29b02850b1e1508228852b0a8415541f3859607ca0a2c1fd0289093e00d82c6840f09c434c41f5835e0a520d3c445034d07ce12786a0817f0c3c05f41f183e2081a0a0c1f5028104c607d8130831707cc0c5414383ea050a0acc0fd02b10d760f8868e840707c4101420183e20802119c211046508f6127823c81870df4061433786fa0cda192c37d06490d0e1ae834286470d74191435386ba0d4a190c37506410da61d483a686ab0ea41b8433b87560dba19cc3ab06a90c761c88396862b0e6c18e4259874a0962003c3a5000d0a7e1d2836884c70e04131425986fe098a061c33b0185094619c80c2800f0c54003423784a208da10ac20f042908d61088234849b093412c428581de0a7a019c2850065042e139810a828f07f40a3423f84aa08fa112c2570449088e12b82228453095c114419783f6065a0ccc1fb0331075e0fc81d683a707e40e941d183f2074208ac10102290466080811882270404089419583f60652099c1030265090e12a824284830954120410d81fe0432198c3a106610db61ac837d06d90d5e1d0835688a30cb41cc41458602051406e429f849a0c3c12c41ab81de06aa14ec29f053a09a21cfc3a1073d11162288499088a06a42214499837e06bc24c4451838206b40de845088af16742ae80ab0ad5113e2278457015e02c42a944578ad202ac2ad444f8ace1564056859a834f069c22741ab849a0c3c12c837b0409069e0d581bb034e126a0d5c4a103561322227c453088e069422b438584f609e41804319870a0dd418c41d583f2075216dc303056a0b6a225c0fb005a04c2197c28301f600b434b8131068a0c6a0cec19d065e112c25781bf0961112e0d381af09710cbe0ce844f089206a4225403381f600cc098432d86ea0cb2168c35d065d099e132826705a11a5e0168696869b0e941a646a780b601ba0c4c1f303111a9601c82188d47028404e8218885f08c4115842e86970eac1a540cb8196036403741178202045a350c0970479089e12b8061044d1a7e01c821c86f70d941be837a817f07cc0d280ef040d02f605e80c5017d1a561318695052d1a7618882dc867f0e2c19f469b8256042234cc2d3052d1a5e00a806700851a561c483a506fd042e07c801d02150e2e1cd838a87470b5415b439d80ea0202199c211055a01d411a432b87220caa163c0ad00910a6604282b901220b1c199837d07450a560f980830576062c163835507560e7212ec29904ba0a52349c281052d0b9e146803f0435097e12f827e844f0a9c11342e585ca0bac173438384ae089a1b3c3a506cd0d161d28344862f0c5c1c14347869e022e1cd83468113022c0448012840b07c4102419d833a1a4c0dc81a308a11a4e0ce84c90342115a0cec1b3033a06c42294691813a028410e410981f20422347c0ef0405) (q (ReplayFast.packedGroup 6 0x46042809080170b94005808307fd002e019800b010603ac09f815501fe040c09e804f0106098c20583f908120f4c12580568017102c019815307c203fc0818309027a01041fc81dd010e0d94192840901d60044005800f01de0ee40298069005204ca043c20506de0ad202bc309012a03fc08182f9013900ce04180eb020a040c05381d303a2023c1648093013e015c20383e907ea10541ee81a5022200cc04380970479021e1b98357010e104a019c0eb00ae0fa404783f50222041408181d1013e0f74053841501fe040404b861901da040c0e68101006618d204bc247083500ce0198273068a0a4a02bc1050206074404f8093011e020c0758057012e02d408880e507a202cc082810303a2027c05380bf07ae040416c823b0c8102fe08080ed05aa191a059c0a707ae0f6412280bf01660b2a072c0e500ad03b6080864481cb020c0f483fe816b0fbc0f483cc812f0f7c0f483ca80af020c075809700ae044405a4097820a040c0e8809f011e029c07f83ef07e2025c1e640578106015c05ac1050206074404f80a701fe0f7c1f183cb012f0be404b40578106041408181d1013e015c1e88309034a08041b18357010e0f5202bc1010c7a040402b82d30c7d015e07f8083014e041408181d1027a0104049805708060c24198405781fe020c081813d0082025c02b8041016a101202bc041012e040c08281d101a2074c17b80eb066a0d2c19d805703e6100410983828107053c041408f820a040408181d303a20bd4078408381ca054404183c30462107a041c1d702a2039407f810102960efc076815701060b6408f4083860e041407f81010206055c091808307da07840f583fb02d20f6a041c0ff038610741e483f30106023a0a5c1d701ca03ac07f81010462055c091814b03860ed41e083ad022209f40fa41d782a203941d8823107cd052e0828103076607840f583b702d20eba072c3bd07ca0f1c0148151083610641f283bd082e0c141e380e501fe0404091819b04fa0a6420840eb87d605340a583eb01d609340eb840d045e0ef2126c3eb01d60efc207822d082d075e118822b077503ae03082a701d5055e07f81010589029e05381d68297052c1f5408386ae055c041423783ce121a108c2df0b1a0ac42d241e383c612ea0ebc10502060b3c0eb41b5836a070426241fd813e08420dfc2db071905a604f81d082cf06fc0b44161803209cc0fe8108819f059c0b040c7819e031c05d42218542088a108c0f3017506fe0f481b282d306cc14683a482c7058c0bd816082c7058c2f381650bbd058e0b1817d0c41018e12d8062815307ac2684071815201c40404005839e0014098416782d205ec0bf85f282c305840b381790cb1058630581610bed06ce15e828d03be11da0a3c45f05e2116204bc309012e092404e4133878a004a07dc0fb049a118a07dc1b3037e1132075c103028d039e13981fd0265036e07380eb084102961418296805b02942978211044204d409d85510a7a14d428a80ab0506006c11b829b008d001e07d802d000d0296110826f014a036c154855081b7036c13f83870686083c28540a5844204ac28540a3814a028c0094337866e09a202dc05b04510a4e1c486928287030c1c1403f807e0a4a02bc05702850cfe12e829b00010cde007821c866307a404e41478202051a185c1dd08d10b3623584a303c61272070c01b01c109d61858274810706bc0414257859a095a0aec15d03910cbe2278331016204ac1974331858a115c19880ab0bca04742f4430f866e0c3c095811d0c8509e613c8114861b12a4253822b0949047e08f86490c6604742d6411f861a15e408f8582861b04ac18643378afe15d408f85a6866316fc08e85c0865f16fc09285bc861f18c4092861885d30ba40e4430d8c3a049431942e9831a0612091c30d05d215dc2b781230ae10ba6174812902361602174c2e90b250c36186812d0242049c30d430d861a18540928626861b04ac08e8638860709e408b42e9823e15ea16fc2ad055e162216dc31d055a0ada162c2c50b3a15cc08f857c858b0b1431681250c2d0b1608e812b0c750aee151869f0511010e141802d06fe010a15ac0e7078d01be06380d700dd077e0ef81e108f909d61868274853b0bdc34e429185ee0bbc16f427586061382099c01d04e900f601e81328513016c112405980b2009a099c28902650a360ec81e503ce11e2142c4db09b208ac26a425b806e00d406e425184b610a2101c245097d062615a830b031101f60828198809301f40f280df04060d8c1b28331066e0122126c1b1098907b612881ec811f0de412640498092023a0c4c1890499038e15280e284eb09cc084406380c603720c4c37906ee0e7c1b482c505d20b6a022c24b03d20112078c0cf0331020e041818881830b6416a867681670d541b04049818202ca022c28506f609d2000c0490002011205bc0f1016d0a06157807302b1038613880e084a70054129423784d608da05ac247016907be13581ee83eb0c2c0fa4275861e0d72131c26304ea0ff40ed83dc84eb07740f483ce84c70fdc20381e307a1096e252822d094d062615d818884af0284121423585fa0bdc159829c843f0a1c10f40e3854609a205ac09701c602d210ac23b046a085207cc17d01f1083e00c835a81b7036c13a8549041e09d40be853a841f) (ReplayFast.packedGroup 6 0x46403f808100e200c406f801081f303e404b417f8272161a0bec0970086057c13882d502de04ec04b8005026a15520b7c01b015603b207cc13902dd025e0c0804302be025c07c817d0caa194c3288075855201d20bec1810086025c07c817d0cba038409d85c482fb060404b804301f20b54057817585ca050c24340f98cca195c2c5866104da005c07c865e82e3006c329807302e105ce0f6807c810f019c04341718cf608340108007026a192a056c0ad015e02ac2ec40ad8ba602b4340416b82621a0a0b2c67f0d160b54344416182c202bc05685d082c3062433f4131815e02ac2ed40a580e6006c055836d06920202021c13b000216e430480470c1a0b9405e82d702c90006000813b008e010c0c085b3000a04d42d840018262011c02182d504e2057c15b8399072a0c841c580a502c2000405881350bdd05860338047008606042b18005026a1582098c04703020abc15685f4808704ec2db856700ce16dc09a85ed0ace011c00a827100860b4c30240e7809e02da06cc17f058902d609884a3092e079423640a9816a02a42e580ab0bf5011e2b686130c2205842dd80d90c0204b402380e70bcd011e30881610b7609ac00a81350be2182c30782d90162011a06cc1710bce04d40b5860b01b217c20b8c12b01cf083c19e831701cd058630881610552184a0b0c611026e04ec30985f10bce0a0c095816081cf09bc154825f01cd007e033801e82df073c2c340c1818219bc33582d30cd905ae0868181012d058e1ac8494824f049c1864147816603ec0de8250828704ec05e40978cce025c1548668812f199c0a186210b1a196c137812b012e083a0a1c13b0bee19642e380ab0cd2198c05e82e505b2121a098c13103d607a4247413188ce079c2354047808e0a6c05240ed855e01cc076412782a6051c0dd828482330a0c098407d82d60a0201ec0d1007a050a02cc19100b201f2089c127022501f603e811881ff0bcc17140cf898e03fc260401d8bae18c4344801d0d09021613880848093058c06784c1090613e426c804908bd018e031824082db1224245822d084904561258436817f045413c8267017d04a62b386070256178a093c1270b4e04a42ba40e9873610f2067c09d01d102d605480b1015e16d2054c5f90cd602b42e4402b805602a405a80cf0bc502d60b8816f0bcd00ae01580b50c5205f42f040a982e605b40ba860a811f166403385cc8107023c2ea405f81d60142026c22700bd004e026801280bf0894111805f060500ce05481b3010600ca054c083015206ca0c4c0ab0bad05fe197830e82d302841204127824e04b431841658162121a060c0c10cf20b5c33a403b8076087203dc31102c901a60b4806900f505ee2498495045a109a06dc0db00a105de070858e82d305a403d40cd8276061a011c0cd00450226044802682d305a422381a3088505a60dc8168805700ac3114069836a06dc0bb405580d201520b2c29d0555058e0b284b708e607a4263402582c600920b2c16509be07ac23d416583ca08da02ac1f106b20d7c1a58431095a015427340f185fa03c203dc4c502ca131424681af088101e603c807a82cb07040b240ef81de085a0bcc0ef043905de0cf845282d306d40d0849a81df0a1c077409f813e10bc219822d09d1059e25e84c3045613020b2c1ad0891055e261842b046213020aac2d901620cfa04fc09f0861052e11480e385fa0bdc15980e2828b038c1144141895210a411884a68243121423f822b0905011624284db09ee011427f410f853e01da002c1650009033608780cc817f09ec05f40fb885a03ec26c40b582f205ec300404984ea012203dc07b0169047608e82cd03d2076c24f411d88da0c2c23540a983c612ca019c0330151008e01181168237026408e81210236141208ec0990a0e0474295413f821e0454066c099019904ce1558295043d048e17582f70555007e136801e8147028c120411f8c56166c095867e823307ec0448013016a01ec0cc41138b2219cc0958624816f031405b40e9835603a426f411185e60bfc155410b85da0ae2082c0890391007e092801e8207009c04d40f185ea0a3c07840e9896e115426e80e903110406011811281ff092c23940fb845a1352078c2c1057e09a2077c28b017d03b6195808081d7034406480ba81a70ba40e5402b8cde05fc2fc401f803e09dc01540cf82ee18ba053c0a30485001e06980070635021e00d82fb000101d613882d3037e021a017c075015a006c053832701010076017801c811f019c2d04025819e023c2f14023804a008c05a40e581a21a8c34882a30451037600d80ad0739024e049835880c301841634063843608641458242805b00b403140db805a096a06ac02d028903360168384817f00b418040b5805a0372059c4eb086a08b427c401d821600741a04097867a0c5c08c402d812e00b2053c367053e085204fc4e7045e13da04bc0cd01aa0b8405d8096813b03ec26e8455037212da04bc255012b024c27d84f10492120a049c093090e09142404093848e092c27a40918122131a02ac05502810016157827105aa0a0c15b8393068a0d34002409184061302047c62f02d6187a043c2d304b9021612782d3063e0c8c18e838f056e0984103408383fe059a034c0ef01b5015e01c805080a70aec02d404983620122019c1d903bd))) (q (q (ReplayFast.packedGroup 5 0x125a00bc033002e016406981c70326013c18c8040809f0094027815102ad016601c800b00b2031c08180ba80b3009419c830f092100e6035803500bd00ce09b813b0016075401c806b00da013c025814f05ca00cc0e5810501a6072402c8002806700ac0c380cf0066027408f80788073002c01c80630752028a031c1690073002c01c805701ca03ac12b814500c500fe01f803d8316030c01e82408043056c0c240118042028400840438056061c0b340198bfa17fc2fd856500ce16d409d81370bc217ac2fc801902560a0c16c804280cf0aa403381550bf101e60b1848e80ef002c009808d00eb03dc020407388460454218401f831e03dc00f402381aa008a038c18d027d010e13983710211004600880be8083004406d40238022008a018c01102f100be0088078805b004407740218022040200fc0110059006e0a98126802f08240e54003830a000c0c140018c0e00042f18567041e00040948609067a0c5c0f786028003181c30480010bf2011c172860505860b4c28040018002043200ac0150552007a008c0110276005c28280990a6204940fc81f70a5a03fc088811d01ce06a200bc3a70022033407f80110222041c0fd81f7038a046c0d4819d009e02d429b401185fe0bcc065400780060432002c0ad0c1216e4058860c800704ec00880070086000c00b809702be006c13882d5000a03b40b780af026a170a00dc011000e010c17280ad017a006c16b84868037001c04b80430022000c00b815f00e602b40408327069a01f40e781350c9d004600380430006005c04b807302be004409d85dd0156050c172868d0d0e020404a83270472043a008c0070086000c00b809700e6057c09d813101020ca418a82530bb60b640ba4007802219f40018021041a00440218017012e01cc09a813b0c9a020c00385d48023004402080430006025c039815f003602b4043401b808600440af800300ce02140c081708023004409d85d2802300440af801b0276173403a85ce8037010c09d81608023057c02180970006005c008828304e20abc03980fd01da02041698165064e006c12c867a8037083433d401184e2010c0018017012e057c07682d30c9604e42e740038006167c2d7804305ca16a405782d7002204e401740118b3e16bc04b804302be00442c24003812e010c0af80030b4209c42cd82d302761564227801b01d900be05e84868023073c0b940038086025c039818102be08440be85a50006157c00d80ab014a02042c38327053e01dc11c803f0b4600bc2d540038a1e1444021809700e6057c0cd80f902b20d4c1b5823302fe01cc0ac834f01160d4419682830006) (ReplayFast.packedGroup 4 0x11a009c6750cee19c400c80e10b950046187813d007e0132007c00f000e047a007c59b0cfe04b43354009800602dc004805b02420044003830d029e034c06c400980060024144800f0023053c05b8121003602a2007c003016e0024144812105ee0bbc17e80c500de001c186800f01ea008c06c400f861a066c06282f7048602dc03282850396057c14880950126007427c827d0089002600180c505ee090c17782fd016e01bc016828700620e4435382a5001e03d419b80e3001205740e5400980120bdc17782fd05ba0254006c117032e069c33b86750b9619cc2c880150c6d000e00180c70016003409d8003002200e4013809b017603cc0e481cb0042004a008c00d0276000c06980f3041607f417281490022070c0c68016801b04ec0158187007200340198157058e0b94048811302f5003609d81530066014c0214003827600940178051006a00dc1d4800d00ae061c0018225013e05440a6801f00ed00be036806b0016061c001802f06fa053c02580d301120722012c039002e0094015831900ae08940e3809f031e054403a4025807200cc19c802500ae0894172809f02a20122012c15300a6059a00bc033004a005c020833902261242020c0c7002e00cc005803902961a9409b804101e20652020c02500d20b9406080910226)) (q (ReplayFast.packedGroup 3 0x2c09180a6801300040a98003000a01ec0a88147027a001c05e80c1015205b2002c00505ce00240a6812300f604bc0a9800b001e00441898251026a0aac089830f00e208d2008c0b301f609d40a38054801f02f404a4009824608fa002c22100c200fa000c009000605041c0809f0722003c0028001038202f4172839b08bd000604f8391017a0b940008073012a023c0418239007a0ccc09e836b000e043416885c902be0372002c09f017a0b940398095007a04f40038005038200a400c85950aae05dc2cb4005817a03a423282d90009003e1c0809f017a003c1728011000e004c0e0846502ca09f4161843f02d6) (ReplayFast.packedGroup 1 0x10006001400482c7044201841cb80d10192035c02e80b9001600ec099826500f6042c1898095001a001c09e400b872e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10309 : (runProg 5 (evenMask 217) (s10309,get4 s10309 0) p10309).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h84 h86 h88 h94 h98 h100 h106 h108 h118
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u106 (R u100 (R u98 Z1749 98) 100) 106)
  have u114 := (R u106 (R u100 (R u98 Z1752 98) 100) 106)
  have u66 := (R u106 (R u100 (R u98 Z1753 98) 100) 106)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u100 (R u98 Z1846 98) 100) 108)
  have u104 := (R u108 (R u100 (R u98 Z1855 98) 100) 108)
  have u116 := (R u108 (R u100 (R u98 Z1858 98) 100) 108)
  have u68 := (R u108 (R u100 (R u98 Z1859 98) 100) 108)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u108 (R u106 (R u98 Z2164 98) 106) 108)
  have u110 := (R u108 (R u106 (R u98 Z2173 98) 106) 108)
  have u122 := (R u108 (R u106 (R u98 Z2176 98) 106) 108)
  have u74 := (R u108 (R u106 (R u98 Z2177 98) 106) 108)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s10309 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z1628 u24 24),Z4522,(R (R Z7117 u74 74) u122 122)⟩,⟨(R Z484 u42 42),(R u49 Z2706 49),(R (R Z5160 u38 38) u102 102),(R (R (R Z7728 u94 94) u110 110) u118 118)⟩,⟨(R u113 (R u65 Z853 65) 113),(R u127 Z3263 127),(R (R (R Z5816 u38 38) u102 102) u124 124),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1316,Z3769,(R (R Z6776 u68 68) u116 116),Z1316⟩⟩,⟨⟨(R u1 Z92 1),(R u40 Z1978 40),(R (R Z4747 u76 76) u112 112),(R Z7226 u122 122)⟩,⟨(R u79 Z648 79),(R u127 Z2840 127),(R (R Z5266 u84 84) u124 124),(R u79 Z648 79)⟩,⟨Z978,Z3378,(R (R Z6148 u74 74) u105 105),Z978⟩,⟨Z1397,Z3861,(R (R (R Z6838 u68 68) u94 94) u122 122),Z1397⟩⟩,⟨⟨Z247,(R (R Z2343 u105 105) u110 110),(R (R Z4923 u76 76) u84 84),(R (R Z7386 u105 105) u118 118)⟩,⟨(R u15 Z731 15),(R u127 Z3062 127),(R (R (R Z5555 u38 38) u102 102) u112 112),(R u15 Z731 15)⟩,⟨(R Z1153 u24 24),Z3495,(R (R Z6580 u99 99) u105 105),(R Z1153 u24 24)⟩,⟨Z1414,(R Z4042 u124 124),(R Z6929 u116 116),Z1414⟩⟩,⟨⟨(R u79 Z346 79),(R u49 Z2518 49),(R (R (R Z5026 u38 38) u76 76) u102 102),(R (R Z7628 u110 110) u118 118)⟩,⟨(R u15 Z761 15),(R (R (R Z3226 u94 94) u110 110) u122 122),(R Z5749 u112 112),(R u15 Z761 15)⟩,⟨Z1293,Z3615,(R (R Z6733 u68 68) u74 74),Z1293⟩,⟨Z1507,(R (R (R Z4218 u38 38) u84 84) u102 102),(R Z7041 u74 74),Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u88 Z1649 88),(R (R (R Z4606 u38 38) u102 102) u112 112),(R (R (R Z7126 u74 74) u94 94) u118 118)⟩,⟨(R u79 Z550 79),(R u113 Z2739 113),Z5171,(R (R (R Z7849 u110 110) u116 116) u118 118)⟩,⟨(R Z887 u22 22),(R u63 Z3268 63),(R (R Z5996 u68 68) u99 99),(R Z887 u22 22)⟩,⟨Z1364,Z3810,(R (R Z6812 u68 68) u105 105),Z1364⟩⟩,⟨⟨Z158,(R (R Z2028 u99 99) u104 104),(R (R (R Z4775 u38 38) u84 84) u102 102),(R Z7237 u122 122)⟩,⟨Z677,(R u40 Z2871 40),(R (R (R Z5282 u38 38) u84 84) u102 102),Z677⟩,⟨Z985,Z3415,(R (R Z6168 u74 74) u122 122),Z985⟩,⟨Z1401,Z3875,(R (R (R Z6879 u68 68) u110 110) u118 118),Z1401⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z2358,(R Z4966 u76 76),(R (R Z7395 u116 116) u118 118)⟩,⟨(R u79 Z744 79),Z3124,(R Z5606 u124 124),(R u79 Z744 79)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z3524,(R (R Z6600 u99 99) u122 122),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z4110 u76 76),(R Z6971 u94 94),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩⟩,⟨⟨(R Z374 u24 24),(R (R u113 (R Z2540 u97 97) 113) u114 114),(R Z5061 u84 84),(R (R Z7632 u118 118) u122 122)⟩,⟨(R u15 Z765 15),(R u63 Z3237 63),(R (R Z5793 u38 38) u102 102),(R u15 Z765 15)⟩,⟨Z1297,Z3697,(R (R (R Z6744 u68 68) u74 74) u110 110),Z1297⟩,⟨Z1516,(R Z4250 u84 84),(R (R Z7065 u74 74) u116 116),Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u49 (R u1 Z1679 1) 49),(R (R Z4678 u107 107) u112 112),(R (R (R Z7171 u74 74) u116 116) u122 122)⟩,⟨(R Z590 u44 44),(R Z2774 u38 38),(R (R (R Z5226 u38 38) u84 84) u102 102),(R Z590 u44 44)⟩,⟨Z922,(R u127 Z3292 127),(R (R Z6027 u68 68) u122 122),Z922⟩,⟨Z1371,Z3823,(R (R Z6825 u68 68) u110 110),Z1371⟩⟩,⟨⟨(R u1 Z206 1),(R u40 Z2050 40),(R (R (R Z4872 u38 38) u102 102) u112 112),(R (R Z7287 u110 110) u116 116)⟩,⟨Z691,(R u49 Z2932 49),(R Z5519 u124 124),Z691⟩,⟨(R Z1048 u22 22),Z3434,(R Z6222 u116 116),(R Z1048 u22 22)⟩,⟨Z1406,(R Z3982 u84 84),(R Z6886 u74 74),Z1406⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),(R u63 (R u15 Z2420 15) 63),(R Z4980 u76 76),(R (R Z7582 u94 94) u105 105)⟩,⟨(R u79 Z748 79),Z3175,Z5662,(R u79 Z748 79)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z3560,(R (R Z6696 u110 110) u118 118),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z1494 u94 94),Z4146,(R (R Z6989 u94 94) u116 116),(R Z1494 u94 94)⟩⟩,⟨⟨(R u1 Z411 1),(R u49 Z2546 49),Z5104,(R (R Z7674 u105 105) u110 110)⟩,⟨(R u79 Z786 79),(R u127 Z3251 127),(R (R (R Z5807 u38 38) u102 102) u112 112),(R u79 Z786 79)⟩,⟨Z1301,Z3735,(R Z6752 u68 68),Z1301⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4450,(R (R Z7081 u74 74) u122 122),(R u63 (R u15 Z1563 15) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1919 u97 97) u102 102),(R (R Z4714 u112 112) u124 124),(R Z7184 u110 110)⟩,⟨(R u15 Z634 15),(R (R Z2779 u22 22) u38 38),(R Z5236 u84 84),(R u15 Z634 15)⟩,⟨Z969,Z3357,(R Z6104 u74 74),Z969⟩,⟨Z1393,Z3848,(R (R (R Z6833 u68 68) u94 94) u105 105),Z1393⟩⟩,⟨⟨(R u65 Z227 65),Z2295,Z4878,(R Z7340 u116 116)⟩,⟨(R (R Z719 u74 74) u110 110),(R u63 Z3024 63),(R Z5540 u124 124),(R (R Z719 u74 74) u110 110)⟩,⟨(R u86 Z1108 86),Z3463,Z6462,(R u86 Z1108 86)⟩,⟨Z1410,(R (R Z4014 u38 38) u102 102),(R (R Z6899 u74 74) u118 118),Z1410⟩⟩,⟨⟨(R u79 Z331 79),(R Z2477 u44 44),(R (R (R Z5021 u38 38) u76 76) u102 102),(R (R Z7587 u94 94) u122 122)⟩,⟨(R u79 Z754 79),Z3197,(R (R (R Z5721 u38 38) u102 102) u112 112),(R u79 Z754 79)⟩,⟨Z1260,Z3578,(R (R Z6720 u68 68) u94 94),Z1260⟩,⟨Z1501,(R Z4174 u112 112),(R (R Z7032 u110 110) u118 118),Z1501⟩⟩,⟨⟨(R u65 Z446 65),(R u113 Z2633 113),Z5137,(R (R Z7687 u118 118) u122 122)⟩,⟨(R u49 (R u1 Z821 1) 49),(R u127 Z3255 127),(R (R (R (R Z5812 u38 38) u102 102) u112 112) u124 124),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1305,Z3760,(R (R Z6762 u68 68) u118 118),Z1305⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z4478 u38 38) u102 102),(R (R Z7107 u74 74) u94 94),(R u127 (R u79 Z1595 79) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1629,Z4534,(R (R (R Z7119 u74 74) u94 94) u99 99)⟩,⟨(R u15 Z518 15),(R u49 Z2707 49),(R (R (R Z5161 u38 38) u102 102) u112 112),(R (R (R Z7729 u94 94) u110 110) u122 122)⟩,⟨(R u113 (R u65 Z856 65) 113),(R u63 Z3265 63),(R (R Z5960 u68 68) u74 74),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),Z3794,(R (R Z6777 u68 68) u118 118),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z2024 u99 99) u104 104),(R (R Z4759 u38 38) u102 102),(R Z7227 u94 94)⟩,⟨(R u79 Z657 79),(R u127 Z2846 127),(R Z5267 u84 84),(R u79 Z657 79)⟩,⟨Z979,Z3380,(R (R Z6156 u74 74) u110 110),Z979⟩,⟨Z1398,Z3863,(R (R Z6862 u68 68) u122 122),Z1398⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z2344 u105 105) u110 110),(R (R Z4924 u76 76) u84 84),(R (R Z7392 u110 110) u116 116)⟩,⟨(R u15 Z741 15),Z3086,(R (R Z5556 u38 38) u102 102),(R u15 Z741 15)⟩,⟨(R Z1154 u24 24),Z3496,(R (R Z6586 u99 99) u110 110),(R Z1154 u24 24)⟩,⟨Z1421,Z4046,(R Z6942 u110 110),Z1421⟩⟩,⟨⟨Z349,(R u49 Z2524 49),(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),(R (R Z7629 u110 110) u122 122)⟩,⟨(R u15 Z762 15),(R (R (R Z3227 u94 94) u110 110) u118 118),(R (R (R Z5790 u38 38) u102 102) u107 107),(R u15 Z762 15)⟩,⟨Z1294,Z3616,(R (R Z6735 u68 68) u74 74),Z1294⟩,⟨Z1510,(R Z4234 u84 84),(R (R Z7042 u74 74) u94 94),Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u88 Z1650 88),(R (R Z4618 u38 38) u102 102),(R (R (R Z7127 u74 74) u94 94) u122 122)⟩,⟨(R u79 Z555 79),(R u113 Z2743 113),(R Z5189 u112 112),(R (R (R Z7850 u110 110) u116 116) u122 122)⟩,⟨(R Z889 u22 22),(R u63 Z3270 63),(R (R Z6016 u68 68) u110 110),(R Z889 u22 22)⟩,⟨Z1366,Z3813,(R (R Z6816 u68 68) u118 118),Z1366⟩⟩,⟨⟨(R Z164 u36 36),(R u40 Z2038 40),(R (R Z4817 u38 38) u102 102),(R (R Z7244 u94 94) u110 110)⟩,⟨Z688,(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z5475 u38 38) u102 102) u107 107),Z688⟩,⟨Z986,Z3417,Z6186,Z986⟩,⟨Z1402,Z3881,(R (R (R Z6880 u68 68) u110 110) u122 122),Z1402⟩⟩,⟨⟨(R u86 Z276 86),Z2364,(R Z4968 u76 76),(R (R Z7440 u94 94) u110 110)⟩,⟨(R u79 Z745 79),(R u63 Z3127 63),(R (R Z5617 u38 38) u102 102),(R u79 Z745 79)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z3536,(R Z6620 u116 116),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z4122 u84 84),(R Z6978 u110 110),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩⟩,⟨⟨(R u88 Z382 88),(R u49 Z2542 49),(R Z5062 u84 84),(R (R Z7639 u94 94) u110 110)⟩,⟨(R u15 Z766 15),(R u127 Z3248 127),(R (R (R Z5794 u38 38) u102 102) u124 124),(R u15 Z766 15)⟩,⟨Z1298,Z3706,(R (R (R Z6745 u68 68) u74 74) u116 116),Z1298⟩,⟨Z1519,(R (R Z4334 u38 38) u102 102),(R Z7070 u74 74),Z1519⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1871,(R Z4690 u107 107),(R (R (R Z7172 u74 74) u118 118) u122 122)⟩,⟨Z618,(R (R Z2776 u22 22) u38 38),(R Z5227 u84 84),Z618⟩,⟨(R Z964 u84 84),(R u127 Z3299 127),(R Z6032 u74 74),(R Z964 u84 84)⟩,⟨Z1375,Z3842,(R (R Z6826 u68 68) u116 116),Z1375⟩⟩,⟨⟨(R u1 Z213 1),(R Z2107 u42 42),(R (R Z4873 u38 38) u102 102),(R (R Z7290 u116 116) u118 118)⟩,⟨Z694,(R (R Z2961 u105 105) u122 122),Z5521,Z694⟩,⟨Z1075,Z3437,Z6246,Z1075⟩,⟨Z1407,Z3994,(R Z6888 u74 74),Z1407⟩⟩,⟨⟨(R u15 Z308 15),(R u63 (R u15 Z2421 15) 63),(R (R Z4989 u76 76) u124 124),(R (R Z7584 u94 94) u110 110)⟩,⟨(R u79 Z749 79),Z3194,(R (R (R Z5674 u38 38) u102 102) u107 107),(R u79 Z749 79)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z3561,(R (R Z6713 u68 68) u74 74),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z1495 u94 94),(R (R Z4154 u38 38) u102 102),(R (R Z6990 u94 94) u118 118),(R Z1495 u94 94)⟩⟩,⟨⟨(R u1 Z414 1),(R u49 Z2548 49),(R (R Z5106 u38 38) u102 102),(R (R Z7682 u110 110) u116 116)⟩,⟨(R u79 Z787 79),(R u127 Z3252 127),(R (R (R Z5809 u38 38) u102 102) u124 124),(R u79 Z787 79)⟩,⟨Z1302,Z3737,(R (R Z6753 u68 68) u94 94),Z1302⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4458,(R (R Z7096 u74 74) u94 94),(R u63 (R u15 Z1572 15) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z1920 u97 97) u102 102),(R Z4718 u112 112),(R Z7185 u116 116)⟩,⟨(R u79 Z645 79),(R u63 Z2826 63),(R (R Z5245 u84 84) u124 124),(R u79 Z645 79)⟩,⟨Z972,Z3372,(R Z6112 u74 74),Z972⟩,⟨Z1394,Z3854,(R (R (R Z6835 u68 68) u94 94) u110 110),Z1394⟩⟩,⟨⟨(R u65 Z233 65),Z2300,(R (R (R Z4912 u38 38) u76 76) u102 102),(R (R Z7350 u94 94) u116 116)⟩,⟨(R (R (R Z720 u74 74) u94 94) u110 110),(R u63 Z3025 63),Z5541,(R (R (R Z720 u74 74) u94 94) u110 110)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z3465,(R (R Z6500 u94 94) u99 99),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z1411,Z4018,(R (R Z6900 u74 74) u122 122),Z1411⟩⟩,⟨⟨(R u79 Z335 79),(R u49 Z2509 49),(R (R (R (R Z5023 u38 38) u76 76) u102 102) u107 107),(R (R Z7604 u99 99) u122 122)⟩,⟨(R u79 Z755 79),Z3200,(R (R Z5722 u38 38) u102 102),(R u79 Z755 79)⟩,⟨Z1264,Z3598,(R (R Z6727 u68 68) u110 110),Z1264⟩,⟨Z1503,Z4178,(R (R Z7033 u110 110) u122 122),Z1503⟩⟩,⟨⟨(R u65 Z449 65),(R u113 Z2635 113),(R (R Z5139 u38 38) u102 102),(R (R (R Z7701 u94 94) u99 99) u110 110)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u127 Z3256 127),(R (R (R Z5813 u38 38) u102 102) u112 112),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1306,Z3762,(R Z6767 u68 68),Z1306⟩,⟨(R u127 (R u79 Z1598 79) 127),Z4502,(R (R Z7114 u74 74) u110 110),(R u127 (R u79 Z1598 79) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z1630 u24 24),(R Z4538 u112 112),(R (R (R Z7124 u74 74) u94 94) u110 110)⟩,⟨(R u15 Z519 15),(R u49 Z2719 49),(R (R Z5162 u38 38) u102 102),(R (R Z7812 u110 110) u116 116)⟩,⟨(R u113 (R u65 Z857 65) 113),(R u63 Z3266 63),(R Z5962 u68 68),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),Z3799,(R (R Z6791 u68 68) u118 118),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z2025 u99 99) u104 104),Z4767,(R Z7234 u110 110)⟩,⟨(R u79 Z659 79),(R u127 Z2849 127),(R (R (R Z5277 u38 38) u84 84) u102 102),(R u79 Z659 79)⟩,⟨Z980,Z3397,(R (R Z6160 u74 74) u116 116),Z980⟩,⟨Z1399,Z3866,(R (R (R Z6873 u68 68) u105 105) u122 122),Z1399⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z2351,(R (R Z4926 u76 76) u84 84),(R (R Z7393 u110 110) u118 118)⟩,⟨(R u79 Z742 79),(R Z3094 u44 44),(R (R (R Z5557 u38 38) u102 102) u124 124),(R u79 Z742 79)⟩,⟨Z1174,Z3517,(R (R Z6588 u99 99) u110 110),Z1174⟩,⟨(R (R Z1443 u76 76) u124 124),(R (R (R Z4086 u38 38) u76 76) u102 102),(R Z6967 u110 110),(R (R Z1443 u76 76) u124 124)⟩⟩,⟨⟨Z353,(R u113 Z2530 113),(R (R (R Z5028 u38 38) u76 76) u102 102),(R (R Z7630 u116 116) u118 118)⟩,⟨(R u15 Z763 15),(R (R (R (R Z3228 u94 94) u110 110) u118 118) u122 122),(R (R Z5791 u38 38) u102 102),(R u15 Z763 15)⟩,⟨Z1295,Z3618,(R (R Z6736 u68 68) u74 74),Z1295⟩,⟨Z1512,(R (R Z4238 u84 84) u112 112),(R (R Z7050 u74 74) u116 116),Z1512⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u49 (R u1 Z1675 1) 49),(R Z4634 u112 112),(R (R (R Z7168 u74 74) u110 110) u118 118)⟩,⟨(R (R Z562 u76 76) u107 107),(R u113 Z2745 113),(R Z5222 u84 84),(R (R (R Z7851 u110 110) u118 118) u122 122)⟩,⟨(R (R (R Z914 u66 66) u84 84) u114 114),(R u63 Z3271 63),(R (R Z6020 u68 68) u116 116),(R (R (R Z914 u66 66) u84 84) u114 114)⟩,⟨Z1369,Z3814,(R (R Z6817 u68 68) u122 122),Z1369⟩⟩,⟨⟨(R u1 Z200 1),(R u40 Z2039 40),(R (R Z4850 u38 38) u102 102),(R (R Z7245 u94 94) u116 116)⟩,⟨Z689,(R u49 Z2920 49),(R (R (R Z5477 u38 38) u102 102) u112 112),Z689⟩,⟨Z990,Z3418,(R Z6190 u94 94),Z990⟩,⟨Z1403,(R Z3974 u76 76),(R (R (R Z6881 u68 68) u116 116) u118 118),Z1403⟩⟩,⟨⟨(R u86 Z281 86),(R u63 (R u15 Z2411 15) 63),(R (R (R Z4970 u38 38) u76 76) u102 102),(R (R Z7443 u94 94) u122 122)⟩,⟨(R u79 Z746 79),(R u127 Z3162 127),(R (R (R Z5619 u38 38) u102 102) u107 107),(R u79 Z746 79)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z3553,(R (R Z6664 u105 105) u116 116),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z1447,Z4138,(R (R Z6986 u94 94) u105 105),Z1447⟩⟩,⟨⟨(R u88 Z393 88),(R u49 Z2543 49),(R Z5072 u84 84),(R (R Z7641 u94 94) u118 118)⟩,⟨(R u15 Z767 15),(R u127 Z3249 127),(R (R (R Z5802 u38 38) u102 102) u107 107),(R u15 Z767 15)⟩,⟨Z1299,Z3722,(R (R (R Z6747 u68 68) u74 74) u122 122),Z1299⟩,⟨(R Z1525 u22 22),Z4410,(R (R Z7071 u74 74) u94 94),(R Z1525 u22 22)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1896 u38 38),Z4706,Z7176⟩,⟨(R u15 Z621 15),(R (R Z2777 u22 22) u38 38),(R (R Z5231 u84 84) u112 112),(R u15 Z621 15)⟩,⟨(R Z965 u84 84),Z3317,(R Z6088 u110 110),(R Z965 u84 84)⟩,⟨Z1390,Z3845,(R (R Z6827 u68 68) u118 118),Z1390⟩⟩,⟨⟨(R u65 Z221 65),(R Z2108 u42 42),(R (R (R Z4874 u38 38) u102 102) u124 124),(R Z7303 u110 110)⟩,⟨Z695,Z2978,Z5531,Z695⟩,⟨(R u88 (R u86 Z1103 86) 88),Z3451,(R Z6336 u110 110),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z1408,Z3998,(R Z6889 u74 74),Z1408⟩⟩,⟨⟨(R u15 Z309 15),(R u127 (R u79 Z2443 79) 127),(R (R (R Z5003 u38 38) u76 76) u102 102),(R (R Z7585 u94 94) u116 116)⟩,⟨(R u79 Z750 79),Z3195,(R (R Z5717 u38 38) u102 102),(R u79 Z750 79)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z3572,(R Z6716 u68 68),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z1497 u94 94),(R Z4166 u107 107),(R (R Z6991 u94 94) u122 122),(R Z1497 u94 94)⟩⟩,⟨⟨(R u1 Z415 1),(R u49 Z2597 49),Z5114,(R (R Z7683 u110 110) u118 118)⟩,⟨(R u79 Z792 79),(R u127 Z3253 127),(R (R Z5810 u38 38) u102 102),(R u79 Z792 79)⟩,⟨Z1303,Z3756,(R (R Z6760 u68 68) u110 110),Z1303⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4466,(R (R Z7101 u74 74) u105 105),(R u63 (R u15 Z1573 15) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z1922 u97 97) u102 102),(R Z4722 u124 124),(R Z7186 u118 118)⟩,⟨(R u79 Z646 79),(R u127 Z2834 127),(R Z5247 u84 84),(R u79 Z646 79)⟩,⟨Z973,Z3375,(R (R Z6136 u74 74) u99 99),Z973⟩,⟨Z1395,Z3858,(R (R (R Z6836 u68 68) u94 94) u116 116),Z1395⟩⟩,⟨⟨(R u65 Z237 65),Z2319,(R (R Z4917 u76 76) u112 112),(R (R Z7351 u94 94) u118 118)⟩,⟨(R (R (R Z722 u74 74) u94 94) u110 110),(R u63 Z3037 63),(R (R Z5551 u38 38) u102 102),(R (R (R Z722 u74 74) u94 94) u110 110)⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),Z3489,(R (R Z6520 u94 94) u110 110),(R (R (R u86 Z1127 86) u94 94) u118 118)⟩,⟨Z1412,(R Z4034 u112 112),Z6901,Z1412⟩⟩,⟨⟨(R u79 Z341 79),(R u49 Z2510 49),(R (R (R Z5024 u38 38) u76 76) u102 102),(R (R Z7619 u105 105) u110 110)⟩,⟨(R u79 Z757 79),(R (R (R Z3224 u110 110) u118 118) u122 122),(R (R (R Z5723 u38 38) u102 102) u124 124),(R u79 Z757 79)⟩,⟨Z1265,Z3613,(R (R Z6728 u68 68) u116 116),Z1265⟩,⟨Z1504,Z4186,(R (R Z7036 u118 118) u122 122),Z1504⟩⟩,⟨⟨Z471,Z2665,Z5147,(R (R (R Z7704 u94 94) u99 99) u122 122)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u127 Z3257 127),(R (R (R Z5814 u38 38) u102 102) u124 124),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1307,Z3763,(R (R Z6768 u68 68) u94 94),Z1307⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4510,(R (R Z7115 u74 74) u116 116),(R u127 (R u79 Z1599 79) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z1631 u24 24),Z4550,(R (R (R Z7125 u74 74) u94 94) u116 116)⟩,⟨(R u15 Z531 15),(R u113 Z2738 113),(R (R Z5164 u38 38) u102 102),(R (R (R Z7842 u105 105) u118 118) u122 122)⟩,⟨Z864,(R u63 Z3267 63),(R Z5982 u68 68),Z864⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),Z3800,(R (R Z6792 u68 68) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩⟩,⟨⟨(R (R Z139 u68 68) u99 99),(R Z2027 u104 104),(R Z4770 u84 84),(R Z7235 u116 116)⟩,⟨(R u79 Z660 79),(R u127 Z2852 127),(R (R (R (R Z5281 u38 38) u84 84) u102 102) u112 112),(R u79 Z660 79)⟩,⟨Z984,Z3412,(R (R Z6164 u74 74) u118 118),Z984⟩,⟨Z1400,Z3874,(R (R (R Z6878 u68 68) u110 110) u116 116),Z1400⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z2352,(R (R (R Z4935 u76 76) u84 84) u124 124),(R (R Z7394 u110 110) u122 122)⟩,⟨(R u79 Z743 79),(R Z3096 u44 44),(R (R Z5558 u38 38) u102 102),(R u79 Z743 79)⟩,⟨Z1181,Z3521,(R (R Z6592 u99 99) u116 116),Z1181⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z4106 u76 76) u112 112),(R Z6970 u122 122),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩⟩,⟨⟨(R u40 Z366 40),(R u113 Z2531 113),(R Z5059 u84 84),(R (R Z7631 u116 116) u122 122)⟩,⟨(R u15 Z764 15),(R (R (R (R Z3229 u94 94) u110 110) u118 118) u122 122),(R (R (R Z5792 u38 38) u102 102) u112 112),(R u15 Z764 15)⟩,⟨Z1296,Z3661,(R (R (R Z6737 u68 68) u74 74) u94 94),Z1296⟩,⟨Z1513,(R Z4242 u84 84),(R (R Z7052 u74 74) u122 122),Z1513⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u49 (R u1 Z1678 1) 49),Z4638,(R (R (R Z7169 u74 74) u110 110) u122 122)⟩,⟨(R Z588 u44 44),(R Z2750 u118 118),(R Z5224 u84 84),(R Z588 u44 44)⟩,⟨Z917,(R u63 Z3274 63),(R (R Z6025 u68 68) u122 122),Z917⟩,⟨Z1370,Z3817,(R (R Z6823 u68 68) u105 105),Z1370⟩⟩,⟨⟨(R u1 Z201 1),(R u40 Z2040 40),(R (R Z4868 u38 38) u102 102),(R (R Z7247 u94 94) u122 122)⟩,⟨Z690,(R u49 Z2921 49),Z5510,Z690⟩,⟨Z1023,Z3420,(R Z6220 u110 110),Z1023⟩,⟨Z1404,Z3978,(R (R (R Z6883 u68 68) u118 118) u122 122),Z1404⟩⟩,⟨⟨(R u86 Z287 86),(R u63 (R u15 Z2417 15) 63),(R (R Z4977 u76 76) u124 124),(R (R Z7484 u110 110) u118 118)⟩,⟨(R u79 Z747 79),(R u127 Z3166 127),(R (R Z5620 u38 38) u102 102),(R u79 Z747 79)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z3557,(R (R Z6692 u110 110) u116 116),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z1452,Z4142,(R (R Z6988 u94 94) u110 110),Z1452⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R u49 Z2545 49),Z5103,(R (R Z7642 u94 94) u122 122)⟩,⟨(R u15 Z768 15),(R u127 Z3250 127),(R (R (R (R Z5805 u38 38) u102 102) u107 107) u124 124),(R u15 Z768 15)⟩,⟨Z1300,Z3733,(R Z6748 u68 68),Z1300⟩,⟨Z1553,Z4426,(R (R Z7078 u74 74) u110 110),Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1918 u97 97) u102 102),(R Z4710 u112 112),(R Z7177 u94 94)⟩,⟨(R u15 Z622 15),(R (R Z2778 u22 22) u38 38),(R Z5234 u84 84),(R u15 Z622 15)⟩,⟨(R Z966 u84 84),Z3320,(R Z6092 u116 116),(R Z966 u84 84)⟩,⟨Z1392,Z3847,(R (R Z6828 u68 68) u122 122),Z1392⟩⟩,⟨⟨(R u65 Z225 65),(R Z2214 u44 44),(R (R Z4875 u38 38) u102 102),(R Z7339 u110 110)⟩,⟨(R (R Z718 u74 74) u94 94),(R Z2990 u42 42),(R (R Z5533 u38 38) u102 102),(R (R Z718 u74 74) u94 94)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z3456,(R Z6450 u94 94),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1409,Z4002,(R (R Z6890 u74 74) u94 94),Z1409⟩⟩,⟨⟨(R u15 Z320 15),(R u127 (R u79 Z2447 79) 127),(R (R Z5010 u76 76) u124 124),(R (R Z7586 u94 94) u118 118)⟩,⟨(R u79 Z751 79),Z3196,(R (R (R Z5719 u38 38) u102 102) u107 107),(R u79 Z751 79)⟩,⟨Z1235,Z3575,(R Z6719 u68 68),Z1235⟩,⟨Z1499,Z4170,(R (R Z7031 u110 110) u116 116),Z1499⟩⟩,⟨⟨(R u1 Z426 1),(R u49 Z2598 49),Z5127,(R (R Z7684 u110 110) u122 122)⟩,⟨(R (R Z810 u76 76) u112 112),(R u127 Z3254 127),(R (R (R Z5811 u38 38) u102 102) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1304,Z3759,(R (R Z6761 u68 68) u116 116),Z1304⟩,⟨(R u127 (R u79 Z1589 79) 127),Z4470,(R (R Z7106 u74 74) u122 122),(R u127 (R u79 Z1589 79) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1923 u97 97),Z4726,(R Z7216 u94 94)⟩,⟨(R u79 Z647 79),(R u127 Z2837 127),(R Z5257 u84 84),(R u79 Z647 79)⟩,⟨Z974,Z3376,(R Z6140 u74 74),Z974⟩,⟨Z1396,Z3860,(R (R (R Z6837 u68 68) u94 94) u118 118),Z1396⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z2342 u105 105) u110 110),(R Z4918 u76 76),(R (R Z7352 u94 94) u122 122)⟩,⟨(R (R (R Z723 u74 74) u94 94) u110 110),(R u127 Z3057 127),(R (R Z5554 u38 38) u102 102),(R (R (R Z723 u74 74) u94 94) u110 110)⟩,⟨Z1129,Z3491,(R (R Z6578 u99 99) u105 105),Z1129⟩,⟨Z1413,Z4038,(R Z6914 u116 116),Z1413⟩⟩,⟨⟨(R u79 Z344 79),(R u49 Z2514 49),(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),(R (R Z7621 u105 105) u118 118)⟩,⟨(R u15 Z759 15),(R (R (R Z3225 u94 94) u118 118) u122 122),(R (R Z5724 u38 38) u102 102),(R u15 Z759 15)⟩,⟨Z1288,Z3614,(R (R Z6730 u68 68) u122 122),Z1288⟩,⟨Z1506,(R Z4210 u84 84),(R Z7040 u74 74),Z1506⟩⟩,⟨⟨(R Z483 u42 42),(R Z2670 u36 36),(R (R Z5157 u38 38) u102 102),(R (R (R Z7727 u94 94) u110 110) u116 116)⟩,⟨(R u113 (R u65 Z847 65) 113),(R u127 Z3261 127),(R (R Z5815 u38 38) u102 102),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1308,Z3765,(R (R Z6775 u68 68) u110 110),Z1308⟩,⟨Z1606,(R (R Z4518 u38 38) u102 102),(R (R Z7116 u74 74) u118 118),Z1606⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10309 ok10309)
