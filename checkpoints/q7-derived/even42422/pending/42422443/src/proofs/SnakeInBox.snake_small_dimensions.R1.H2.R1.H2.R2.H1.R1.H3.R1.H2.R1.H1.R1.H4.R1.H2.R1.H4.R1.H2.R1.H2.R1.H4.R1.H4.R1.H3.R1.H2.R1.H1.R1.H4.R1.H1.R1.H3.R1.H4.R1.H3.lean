import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s31757 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 9002920916466635718676) (lf 57349)) (node (lf 8412490009117514285188) (lf 8855256889685120040976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564855) (lf 9298239971626505338924) (lf 1564855) (lf 1564855)) (node (lf 16443662515) (lf 990896932791222314) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624369291) (lf 981891931620196380) (lf 828753595465138214) (lf 13624369291)) (node (lf 59927477723149) (lf 98964099989528) (lf 59927477723149) (lf 59927477723149)) (node (lf 7584096337) (lf 837769594302578742) (lf 7584096337) (lf 7584096337)) (node (lf 114852675792889672121417788) (lf 129749620613188) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 29139004497941) (lf 131954482479150) (lf 1062947375842639922) (lf 29139004497941)) (node (lf 64325255864371) (lf 837755299040804892) (lf 64325255864371) (lf 64325255864371)) (node (lf 794719) (lf 12818571332) (lf 794719) (lf 794719)) (node (lf 3178773) (lf 97861903990792) (lf 3178773) (lf 3178773))) (node (node (lf 121506572181645) (lf 131954482544752) (lf 134148203872324) (lf 121506572181645)) (node (lf 66524279136281) (lf 1134999473396121640) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315742795) (lf 81370236354580) (lf 7315742795) (lf 7315742795)) (node (lf 3195205) (lf 909804095509397516) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335435) (lf 89619861717008) (lf 7453250307880231714852) (lf 1335435)) (node (lf 1035927981061849222) (lf 79171280355344) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6107553867) (lf 102261024309294) (lf 6107553867) (lf 6107553867)) (node (lf 16443662517) (lf 1098983324385181746) (lf 16443662517) (lf 16443662517))) (node (node (lf 702640716170477700) (lf 107213658701864) (lf 8117477210822571278374) (lf 702640716170477700)) (node (lf 3154485289) (lf 6443155480) (lf 3154485289) (lf 3154485289)) (node (lf 1810643) (lf 1080966172667019322) (lf 1810643) (lf 1810643)) (node (lf 1056863) (lf 1099000918181838922) (lf 1056863) (lf 1056863))) (node (node (lf 3691192343) (lf 981891933365026870) (lf 1098979471933276216) (lf 3691192343)) (node (lf 64324987297813) (lf 9298140883638609985564) (lf 64324987297813) (lf 64324987297813)) (node (lf 942183) (lf 122609103093768) (lf 942183) (lf 942183)) (node (lf 3440927) (lf 120952453627912) (lf 3440927) (lf 3440927))) (node (node (lf 1319055) (lf 6641530507245635469328) (lf 1062970465587003472) (lf 1319055)) (node (lf 101717040857256) (lf 819749693805674540) (lf 101717040857256) (lf 101717040857256)) (node (lf 8389533805) (lf 860280998322323492) (lf 8389533805) (lf 8389533805)) (node (lf 3539279) (lf 9003074034455920082956) (lf 3539279) (lf 3539279)))) (node (node (node (lf 10000375941) (lf 107213658325016) (lf 90164517371940) (lf 10000375941)) (node (lf 101166412513444) (lf 85768349646872) (lf 101166412513444) (lf 101166412513444)) (node (lf 5033730061) (lf 131948912230446) (lf 5033730061) (lf 5033730061)) (node (lf 13872528070710259515448) (lf 6375899196) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13892706443) (lf 94568939257900) (lf 93463186473002) (lf 13892706443)) (node (lf 4362412049) (lf 756690507358601244) (lf 4362412049) (lf 4362412049)) (node (lf 51133398278219) (lf 119853210615872) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023663) (lf 1098999268176199772) (lf 2023663) (lf 2023663))) (node (node (lf 1269787) (lf 113260637044800) (lf 1098979471933440056) (lf 1269787)) (node (lf 1098977826827436180) (lf 9297933724652820332584) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1990819) (lf 1004403881369075724) (lf 1990819) (lf 1990819)) (node (lf 3506477) (lf 666609714691473420) (lf 3506477) (lf 3506477))) (node (node (lf 6509830173) (lf 756683908678221840) (lf 6509830173) (lf 6509830173)) (node (lf 9224227823600260169882) (lf 819749694476828716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135039063399415980) (lf 90166329475108) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3408225) (lf 9002776801278559600660) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9740061023700435124228) (lf 138551552344088) (lf 8707773020082839044132) (lf 9740061023700435124228)) (node (lf 1417261) (lf 819749693805658136) (lf 1417261) (lf 1417261)) (node (lf 44535523139655) (lf 8855274923874838855732) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315707) (lf 12818366532) (lf 16846315707) (lf 16846315707))) (node (node (lf 1204243) (lf 1135001675037114412) (lf 828760193340211250) (lf 1204243)) (node (lf 102816485367955) (lf 927827290380156956) (lf 102816485367955) (lf 102816485367955)) (node (lf 1810525) (lf 131948912312406) (lf 1810525) (lf 1810525)) (node (lf 8657838145) (lf 828752495148040200) (lf 8657838145) (lf 8657838145))) (node (node (lf 1286173) (lf 113262784675918) (lf 129749620490300) (lf 1286173)) (node (lf 135801968418967) (lf 9297969753449839362088) (lf 135801968418967) (lf 135801968418967)) (node (lf 7449927751) (lf 1098983321835044876) (lf 7449927751) (lf 7449927751)) (node (lf 3359035) (lf 765688907030675468) (lf 3359035) (lf 3359035))) (node (node (lf 1466531) (lf 819734300642885648) (lf 1466531) (lf 1466531)) (node (lf 68723839311901) (lf 981879282807078956) (lf 68723839311901) (lf 68723839311901)) (node (lf 1974385) (lf 909832139229970470) (lf 1974385) (lf 1974385)) (node (lf 3178869) (lf 909808493555843092) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 548875) (lf 3441023) (lf 8117513229723985657876) (lf 548875)) (node (lf 30239724216359) (lf 8855274904083629555728) (lf 30239724216359) (lf 30239724216359)) (node (lf 565315) (lf 98960341893166) (lf 565315) (lf 565315)) (node (lf 16846315699) (lf 1004403883919212594) (lf 16846315699) (lf 16846315699))) (node (node (lf 3020038157) (lf 107212853674012) (lf 8707691956389057855526) (lf 3020038157)) (node (lf 130303739125901) (lf 100063611633688) (lf 130303739125901) (lf 130303739125901)) (node (lf 12396716473473078771728) (lf 1080963973643763766) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 141304224719085) (lf 134155384815684) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10182836931262867980292) (lf 138551552344110) (lf 945853783786258482) (lf 10182836931262867980292)) (node (lf 29140480991253) (lf 927827290380304412) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827035) (lf 122606552645640) (lf 1827035) (lf 1827035)) (node (lf 3326229) (lf 1098976173398310920) (lf 3326229) (lf 3326229))) (node (node (lf 990878240020267148) (lf 774698303697911824) (lf 111056043720774) (lf 990878240020267148)) (node (lf 31339638497305) (lf 92365419888680) (lf 31339638497305) (lf 31339638497305)) (node (lf 16846266603) (lf 1004413777510744084) (lf 16846266603) (lf 16846266603)) (node (lf 3342661) (lf 1062926485121695756) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7158066364012550996100) (lf 878304191582781456) (lf 801730897652367396) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 9298140877041540218896) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314800843) (lf 113254932676654) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443547829) (lf 105015709040696) (lf 16443547829) (lf 16443547829))) (node (node (lf 774704907479523460) (lf 107213658783784) (lf 8707854085975643488294) (lf 774704907479523460)) (node (lf 4362461225) (lf 8053850136) (lf 4362461225) (lf 4362461225)) (node (lf 14832787605) (lf 102262635233338) (lf 14832787605) (lf 14832787605)) (node (lf 974943) (lf 120952655151184) (lf 974943) (lf 974943))) (node (node (lf 12282159239) (lf 102265520652346) (lf 990893079265837112) (lf 12282159239)) (node (lf 134702591025331) (lf 1080949680529866780) (lf 134702591025331) (lf 134702591025331)) (node (lf 1925349) (lf 122609640030216) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 1062960569982205960) (lf 3195173) (lf 3195173))) (node (node (lf 1269903) (lf 702640713149677584) (lf 1269903) (lf 1269903)) (node (lf 33539064487979) (lf 94563771727916) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389500973) (lf 860288694903832612) (lf 8389500973) (lf 8389500973)) (node (lf 3277139) (lf 738671708118220820) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1105927) (lf 13086605336) (lf 990882084149493796) (lf 1105927)) (node (lf 90068884532267570048622626) (lf 92362064068632) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 6241787973) (lf 131948912312366) (lf 6241787973) (lf 6241787973)) (node (lf 1693423836756607032) (lf 122609103093820) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 1140973581) (lf 927848737165393964) (lf 1098971775351881770) (lf 1140973581)) (node (lf 11215908652483279650832) (lf 6715389547731715719196) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 104576584825608357357961242) (lf 131948912312384) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958079) (lf 801717702841434120) (lf 1958079) (lf 1958079))) (node (node (lf 6107127827) (lf 119857706909760) (lf 4698177596) (lf 6107127827)) (node (lf 65424767508531) (lf 92363272077352) (lf 65424767508531) (lf 65424767508531)) (node (lf 7315693637) (lf 76972189843468) (lf 7315693637) (lf 7315693637)) (node (lf 3326257) (lf 8707529812508821061644) (lf 3326257) (lf 3326257))) (node (node (lf 4362346513) (lf 774698303832293392) (lf 4362346513) (lf 4362346513)) (node (lf 68723839311931) (lf 8855256905078282829868) (lf 68723839311931) (lf 68723839311931)) (node (lf 7584211051) (lf 1004418176631062564) (lf 7584211051) (lf 7584211051)) (node (lf 3514795) (lf 801722102901522452) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138699) (lf 878296495806578716) (lf 1098968476817162276) (lf 1138699)) (node (lf 7315234859) (lf 1080958476085461016) (lf 7315234859) (lf 7315234859)) (node (lf 43435743043599) (lf 98962489475124) (lf 43435743043599) (lf 43435743043599)) (node (lf 2072701) (lf 111057050353732) (lf 2072701) (lf 2072701))) (node (node (lf 5570453523) (lf 102265520603182) (lf 97861904072754) (lf 5570453523)) (node (lf 133603213631667) (lf 1134992876326207516) (lf 133603213631667) (lf 133603213631667)) (node (lf 8389369947) (lf 1080983764853325914) (lf 8389369947) (lf 8389369947)) (node (lf 3187075) (lf 1062939679260966920) (lf 3187075) (lf 3187075))) (node (node (lf 85835946946058649289785356) (lf 10939531350) (lf 111055641034820) (lf 85835946946058649289785356)) (node (lf 9076653869361651826838) (lf 819747499211669544) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023655) (lf 1004392886789505044) (lf 2023655) (lf 2023655)) (node (lf 3178813) (lf 8707664920497642422284) (lf 3178813) (lf 3178813))) (node (node (lf 88255274378863047984037892) (lf 79170608939024) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570745373) (lf 1135001672419377196) (lf 68723570745373) (lf 68723570745373)) (node (lf 16175194349) (lf 1062954526560845862) (lf 16175194349) (lf 16175194349)) (node (lf 3252619) (lf 1062930883168141332) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 13086933027) (lf 747687702123823140) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 981863889644290064) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 1135006070465789998) (lf 1663171) (lf 1663171)) (node (lf 68727597867109) (lf 122607492366386) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 86321394720907) (lf 92369915854888) (lf 990883183661121574) (lf 86321394720907)) (node (lf 1062944631225090188) (lf 119852807749656) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12470512453668972421186) (lf 1080963973643943990) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 9445872513900345131228) (lf 115455096930374) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12147925139) (lf 107214463828020) (lf 8707854092572713254962) (lf 12147925139)) (node (lf 33538930286613) (lf 1080949679992602652) (lf 33538930286613) (lf 33538930286613)) (node (lf 12987084341976450695200) (lf 105015708942344) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490073) (lf 1062950674377408520) (lf 3490073) (lf 3490073))) (node (node (lf 778273) (lf 837748699420622864) (lf 1062970465587003462) (lf 778273)) (node (lf 66524816023593) (lf 9298140890235679752232) (lf 66524816023593) (lf 66524816023593)) (node (lf 16040943787) (lf 1004418175557320724) (lf 16040943787) (lf 16040943787)) (node (lf 3293511) (lf 8117477196528920117260) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483101701) (lf 927848735286345744) (lf 828752495416639524) (lf 2483101701)) (node (lf 3825541157) (lf 1080943083460100112) (lf 3825541157) (lf 3825541157)) (node (lf 1053962173196812426) (lf 131948912050222) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8121147495) (lf 945860937456959544) (lf 8121147495) (lf 8121147495))) (node (node (lf 3154239499) (lf 94568939110444) (lf 8707664936990316838954) (lf 3154239499)) (node (lf 7583834159) (lf 756690502392545308) (lf 7583834159) (lf 7583834159)) (node (lf 2007189) (lf 1080977167783411776) (lf 2007189) (lf 2007189)) (node (lf 2105591) (lf 134155384815696) (lf 2105591) (lf 2105591))) (node (node (lf 18143619751945) (lf 981886984287633466) (lf 1062950674377523256) (lf 18143619751945)) (node (lf 101716973625493) (lf 6715389554328785485864) (lf 101716973625493) (lf 101716973625493)) (node (lf 1925351) (lf 1004384090159480844) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 134148203872264) (lf 3326245) (lf 3326245))) (node (node (lf 1826967) (lf 6346436645261274316816) (lf 1826967) (lf 1826967)) (node (lf 94905178124558541550665754) (lf 1135001672419229740) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139104127639725) (lf 105014366863396) (lf 139104127639725) (lf 139104127639725)) (node (lf 3408215) (lf 747678906030800916) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4765048839) (lf 13086752792) (lf 90165322743844) (lf 4765048839)) (node (lf 129205167038635) (lf 92363272028184) (lf 129205167038635) (lf 129205167038635)) (node (lf 6241787917) (lf 1135039055815114798) (lf 6241787917) (lf 6241787917)) (node (lf 8389615707) (lf 122609640030268) (lf 8389615707) (lf 8389615707))) (node (node (lf 5435957261) (lf 94564442800163) (lf 945849385739649066) (lf 5435957261)) (node (lf 1466419) (lf 8043555121041219354652) (lf 1466419) (lf 1466419)) (node (lf 138003542139083) (lf 1135039055815114816) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067569) (lf 1062926485121237000) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361547) (lf 131952334995520) (lf 129749620391996) (lf 10537361547)) (node (lf 93696104730989123407855638) (lf 1080956277062221864) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6778560549) (lf 945860934504169484) (lf 6778560549) (lf 6778560549)) (node (lf 3309875) (lf 738667308729532428) (lf 3309875) (lf 3309875))) (node (node (lf 10805805200) (lf 774698305040252944) (lf 10805805200) (lf 10805805200)) (node (lf 33539064438813) (lf 7600896322462261133356) (lf 33539064438813) (lf 33539064438813)) (node (lf 7449927759) (lf 1098983323445657636) (lf 7449927759) (lf 7449927759)) (node (lf 3309923) (lf 828743699860488212) (lf 3309923) (lf 3309923)))) (node (node (node (lf 5033287691) (lf 819744752848519196) (lf 765703200144965670) (lf 5033287691)) (node (lf 4094009381) (lf 4295344152) (lf 4094009381) (lf 4094009381)) (node (lf 122059683872910) (lf 927840485727911988) (lf 122059683872910) (lf 122059683872910)) (node (lf 70926889558077) (lf 14965932100) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14161191059) (lf 113260637044782) (lf 97861233049650) (lf 14161191059)) (node (lf 8929061901273753084066) (lf 8043591149838238384156) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6510321693) (lf 131949449314400) (lf 6510321693) (lf 6510321693)) (node (lf 3293443) (lf 990883183660941320) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663780156267462668) (lf 138551552344150) (lf 129749620408388) (lf 85837127663780156267462668)) (node (lf 31339772813353) (lf 8855274917277769089064) (lf 31339772813353) (lf 31339772813353)) (node (lf 1974503) (lf 860285395295158292) (lf 1974503) (lf 1974503)) (node (lf 3350935) (lf 7453313345080875483148) (lf 3350935) (lf 3350935))) (node (node (lf 95119098552453) (lf 79172890640400) (lf 95119098552453) (lf 95119098552453)) (node (lf 95509714816837451367415836) (lf 94564443144236) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7986913395) (lf 105014769451050) (lf 7986913395) (lf 7986913395)) (node (lf 3449251) (lf 990873288056537108) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 878287698908119056) (lf 6789167521225479897124) (lf 1204359)) (node (lf 819747502366670982) (lf 1134986279256588304) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 12027664488512300269574) (lf 100062001020974) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13724936101522781798452) (lf 122607492530226) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 95117487743109) (lf 837761900606865448) (lf 1062940778772856870) (lf 95117487743109)) (node (lf 3154468879) (lf 138546787123224) (lf 3154468879) (lf 3154468879)) (node (lf 16309248211) (lf 9298239977124063477814) (lf 16309248211) (lf 16309248211)) (node (lf 1139548161054703836) (lf 1004423676739420234) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12147925125) (lf 107214464090164) (lf 909828284765143096) (lf 12147925125)) (node (lf 64325255864341) (lf 8855364982673246896156) (lf 64325255864341) (lf 64325255864341)) (node (lf 876645) (lf 6375899144) (lf 876645) (lf 876645)) (node (lf 3490077) (lf 129749620326408) (lf 3490077) (lf 3490077))) (node (node (lf 778263) (lf 79172890460176) (lf 1098989367538090058) (lf 778263)) (node (lf 101717107974313) (lf 1080956277599633448) (lf 101717107974313) (lf 101717107974313)) (node (lf 9224444023324234301610) (lf 1098983322371915796) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359055) (lf 990868890010124300) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630618117) (lf 1080971122617221136) (lf 828752496758816804) (lf 4630618117)) (node (lf 101716168335525) (lf 85764994203672) (lf 101716168335525) (lf 101716168335525)) (node (lf 7315529803) (lf 113256140750894) (lf 7315529803) (lf 7315529803)) (node (lf 16577880247) (lf 1062972119954849848) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301985295) (lf 819749701120606252) (lf 7453313361573549899818) (lf 5301985295)) (node (lf 7583670313) (lf 756690505076899868) (lf 7583670313) (lf 7583670313)) (node (lf 47834326425623) (lf 6443155520) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056439) (lf 1098993765584724050) (lf 2056439) (lf 2056439))) (node (node (lf 10330428900450345598996) (lf 1080966176089964602) (lf 9002920936257845018680) (lf 10330428900450345598996)) (node (lf 828761849185206420) (lf 774711500656181288) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1990891) (lf 860280996711710732) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 1099008059235991560) (lf 3309863) (lf 3309863))) (node (node (lf 1318945) (lf 6862945479326081286160) (lf 1318945) (lf 1318945)) (node (lf 855786745484361882) (lf 8043591158634331406380) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 139104127590573) (lf 122606552924196) (lf 139104127590573) (lf 139104127590573)) (node (lf 3391835) (lf 7453250299084138692628) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13745036271623) (lf 119859854393368) (lf 990882084149575716) (lf 13745036271623)) (node (lf 1053944578930204834) (lf 92367030124568) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7315431437) (lf 819754096281436212) (lf 7315431437) (lf 7315431437)) (node (lf 16980599019) (lf 129749620613180) (lf 16980599019) (lf 16980599019))) (node (node (lf 9731948684) (lf 1080958479508570156) (lf 990885382684540970) (lf 9731948684)) (node (lf 92487031319405306755432466) (lf 9297933718055750565916) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8191345281055680184474) (lf 113257751511118) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034785) (lf 1062930883167813640) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550627467) (lf 138549404860480) (lf 111056043720764) (lf 12550627467)) (node (lf 135802102669491) (lf 810740296198815784) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443613413) (lf 1004423672578670604) (lf 16443613413) (lf 16443613413)) (node (lf 3424567) (lf 6789149493632830849036) (lf 3424567) (lf 3424567))) (node (node (lf 417827) (lf 8855211853688846254096) (lf 417827) (lf 417827)) (node (lf 35738221977629) (lf 837764096744439852) (lf 35738221977629) (lf 35738221977629)) (node (lf 16175194319) (lf 860285396503117862) (lf 16175194319) (lf 16175194319)) (node (lf 3260781) (lf 8707691946493453205524) (lf 3260781) (lf 3260781)))) (node (node (node (lf 11476770955) (lf 89620667170844) (lf 801731997700866086) (lf 11476770955)) (node (lf 7315365933) (lf 819754091852234776) (lf 7315365933) (lf 7315365933)) (node (lf 7583965263) (lf 1135006070466150452) (lf 7583965263) (lf 7583965263)) (node (lf 68726792364093) (lf 120959097602116) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7748434236364146507923) (lf 119859854393390) (lf 1098976173398458418) (lf 7748434236364146507923)) (node (lf 1482805) (lf 819740898383806492) (lf 1482805) (lf 1482805)) (node (lf 14832853149) (lf 105012756471820) (lf 14832853149) (lf 14832853149)) (node (lf 3260681) (lf 1062942977795899400) (lf 3260681) (lf 3260681))) (node (node (lf 121506572230797) (lf 131952334995552) (lf 1098989367538040900) (lf 121506572230797)) (node (lf 35737953558553) (lf 981877083783823400) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876137) (lf 81368088805396) (lf 1876137) (lf 1876137)) (node (lf 3506497) (lf 76970377838604) (lf 3506497) (lf 3506497))) (node (node (lf 99517413499013) (lf 810727104206766096) (lf 99517413499013) (lf 99517413499013)) (node (lf 516155) (lf 1080958476085887020) (lf 516155) (lf 516155)) (node (lf 7718199347) (lf 105014769614890) (lf 7718199347) (lf 7718199347)) (node (lf 3219847) (lf 1098959680724058132) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90117) (lf 3539325) (lf 990873288056635412) (lf 90117)) (node (lf 8412526037914533249156) (lf 819734305072136208) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362575929) (lf 1135001672419835948) (lf 4362575929) (lf 4362575929)) (node (lf 16577880275) (lf 1062954526829281322) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624500363) (lf 107212853477404) (lf 828753595599355942) (lf 13624500363)) (node (lf 90673421238057828838834188) (lf 100059853537304) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6510223377) (lf 927841584031465526) (lf 6510223377) (lf 6510223377)) (node (lf 114852675792886373586534460) (lf 129757338239044) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 83417800140907063963435012) (lf 10939727918) (lf 1098976173398474802) (lf 83417800140907063963435012)) (node (lf 33538661834789) (lf 8855274910680699322396) (lf 33538661834789) (lf 33538661834789)) (node (lf 778331) (lf 105013292728328) (lf 778331) (lf 778331)) (node (lf 3195157) (lf 945853783786012680) (lf 3195157) (lf 3195157))) (node (node (lf 720662262378037388) (lf 138551552344184) (lf 1062970465587003460) (lf 720662262378037388)) (node (lf 35737953542185) (lf 927833887987056680) (lf 35737953542185) (lf 35737953542185)) (node (lf 7315742763) (lf 122605479165972) (lf 7315742763) (lf 7315742763)) (node (lf 3227973) (lf 76971183210508) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597579) (lf 107212047761424) (lf 765702101975515172) (lf 1597579)) (node (lf 1384489) (lf 1080943082923016208) (lf 1384489) (lf 1384489)) (node (lf 7181393995) (lf 1080966172666970158) (lf 7181393995) (lf 7181393995)) (node (lf 16980549861) (lf 1099000916571226162) (lf 16980549861) (lf 16980549861))) (node (node (lf 774698310208405636) (lf 981877088682983464) (lf 8707773021182350671910) (lf 774698310208405636)) (node (lf 4362461229) (lf 119853210615832) (lf 4362461229) (lf 4362461229)) (node (lf 2007251) (lf 102262634971194) (lf 2007251) (lf 2007251)) (node (lf 1007735) (lf 115455096930384) (lf 1007735) (lf 1007735))) (node (node (lf 5838675991) (lf 107214598307894) (lf 101159767932984) (lf 5838675991)) (node (lf 93091568025198314593337364) (lf 1080949679992864796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 942187) (lf 6375997448) (lf 942187) (lf 942187)) (node (lf 3490079) (lf 129749620391944) (lf 3490079) (lf 3490079))) (node (node (lf 1564833) (lf 6715317483540607893520) (lf 1098999263142838352) (lf 1564833)) (node (lf 12416630952) (lf 837764092583591980) (lf 12416630952) (lf 12416630952)) (node (lf 68727060930605) (lf 1004396186398179364) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211601) (lf 6567779561946705330196) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074117765) (lf 94568939094040) (lf 90164651589668) (lf 11074117765)) (node (lf 1400875) (lf 85769960259608) (lf 1400875) (lf 1400875)) (node (lf 7315628107) (lf 119853210615854) (lf 7315628107) (lf 7315628107)) (node (lf 13872528070710259515448) (lf 14965833788) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13892706439) (lf 94562496806956) (lf 909820588183748650) (lf 13892706439)) (node (lf 7583834153) (lf 9297915703657241051164) (lf 7583834153) (lf 7583834153)) (node (lf 51133398278171) (lf 1080983764853276736) (lf 51133398278171) (lf 51133398278171)) (node (lf 2023647) (lf 1098999263142862940) (lf 2023647) (lf 2023647))) (node (node (lf 1946378259) (lf 113262784528448) (lf 8707854095871248138296) (lf 1946378259)) (node (lf 1098979476296204436) (lf 810740295393460264) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8929278100447367282850) (lf 105012756185100) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359023) (lf 666609715228344332) (lf 3359023) (lf 3359023))) (node (node (lf 2214797329) (lf 8855193839290336739344) (lf 2214797329) (lf 2214797329)) (node (lf 35738222026805) (lf 7600878308063751618604) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135037413930598572) (lf 122606553006116) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3440993) (lf 801722101559345172) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9740061028098481635332) (lf 756694358065217564) (lf 945846087204864036) (lf 9740061028098481635332)) (node (lf 3020251173) (lf 94562295316504) (lf 3020251173) (lf 3020251173)) (node (lf 61028331806791) (lf 9297996781644673400884) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846250203) (lf 6375915588) (lf 16846250203) (lf 16846250203))) (node (node (lf 1812111379) (lf 1135014320024813612) (lf 9002839868166017318962) (lf 1812111379)) (node (lf 133603213615283) (lf 85768349794332) (lf 133603213615283) (lf 133603213615283)) (node (lf 6510321755) (lf 8053850198) (lf 6510321755) (lf 6510321755)) (node (lf 17249050865) (lf 90163980304392) (lf 17249050865) (lf 17249050865))) (node (node (lf 33537051025429) (lf 113262784872526) (lf 134148203872316) (lf 33537051025429)) (node (lf 7010591510958326464662) (lf 819747495453573160) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7986798663) (lf 1098955282677751820) (lf 7986798663) (lf 7986798663)) (node (lf 3391803) (lf 801717704049704972) (lf 3391803) (lf 3391803))) (node (node (lf 1351717) (lf 837748699420803088) (lf 1351717) (lf 1351717)) (node (lf 33538661785629) (lf 94564442964012) (lf 33538661785629) (lf 33538661785629)) (node (lf 8657969261) (lf 105014501179430) (lf 8657969261) (lf 8657969261)) (node (lf 3277173) (lf 81369229656084) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 8707854076080038838292) (lf 77978150488493595035746308)) (node (lf 30239724199943) (lf 9297996761853464100880) (lf 30239724199943) (lf 30239724199943)) (node (lf 581699) (lf 98962489376814) (lf 581699) (lf 581699)) (node (lf 16309182643) (lf 97860763222066) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946263557) (lf 1134996726765027356) (lf 91264028999718) (lf 1946263557)) (node (lf 130303739076749) (lf 102258876825624) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 100063611715638) (lf 1728595) (lf 1728595)) (node (lf 141304224719069) (lf 122609103093830) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10182836931263069331460) (lf 98960341893155) (lf 990889780731052082) (lf 10182836931263069331460)) (node (lf 64324987412517) (lf 85767678853148) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827023) (lf 105014500835336) (lf 1827023) (lf 1827023)) (node (lf 3375385) (lf 101159096745992) (lf 3375385) (lf 3375385))) (node (node (lf 990879889489035404) (lf 79167924404240) (lf 120952453726278) (lf 990879889489035404)) (node (lf 66524279119913) (lf 1134999473396301864) (lf 66524279119913) (lf 66524279119913)) (node (lf 15906726091) (lf 105013293219860) (lf 15906726091) (lf 15906726091)) (node (lf 3162439) (lf 1098955282677530636) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 89619861864464) (lf 801730898994544676) (lf 1089541)) (node (lf 3825541159) (lf 1080943082923098128) (lf 3825541159) (lf 3825541159)) (node (lf 1053962173398212802) (lf 5771886638) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1135041812513980596) (lf 122607895085112) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1171471) (lf 1080971124227833896) (lf 9003074048749571244070) (lf 1171471)) (node (lf 3154452497) (lf 138546787385368) (lf 3154452497) (lf 3154452497)) (node (lf 16443400341) (lf 1135009369001033786) (lf 16443400341) (lf 16443400341)) (node (lf 974911) (lf 122610311200848) (lf 974911) (lf 974911))) (node (node (lf 100065692762246) (lf 107214866481210) (lf 1062950674377506872) (lf 100065692762246)) (node (lf 99517816152213) (lf 9298239962830412316700) (lf 99517816152213) (lf 99517816152213)) (node (lf 1990885) (lf 134148203995144) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 115454224498696) (lf 3227941) (lf 3227941))) (node (node (lf 1564827) (lf 8855139796094808195088) (lf 1564827) (lf 1564827)) (node (lf 33539064487963) (lf 94564442816556) (lf 33539064487963) (lf 33539064487963)) (node (lf 110016824881924623630630956) (lf 1004403882979688484) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3293523) (lf 8117306064141126238228) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1006706695) (lf 107214463729688) (lf 1062939679261163556) (lf 1006706695)) (node (lf 90068884478223274941366282) (lf 810740295393411096) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7315529797) (lf 8053850158) (lf 7315529797) (lf 7315529797)) (node (lf 2056315) (lf 6375997500) (lf 2056315) (lf 2056315))) (node (node (lf 1140973577) (lf 107213927137324) (lf 93463186538538) (lf 1140973577)) (node (lf 11216124835161132335144) (lf 6862963500321660567580) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 104576584825608357357895706) (lf 8053850176) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445859000902036996286) (lf 828739301008310280) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6107127819) (lf 119859854393408) (lf 111055641018428) (lf 6107127819)) (node (lf 30239992635415) (lf 927833887449923624) (lf 30239992635415) (lf 30239992635415)) (node (lf 7315693605) (lf 122604942295052) (lf 7315693605) (lf 7315693605)) (node (lf 3162419) (lf 9002677717688710758412) (lf 3162419) (lf 3162419))) (node (node (lf 6509830161) (lf 6641602564839673528336) (lf 6509830161) (lf 6509830161)) (node (lf 33539064504365) (lf 819749698234925100) (lf 33539064504365) (lf 33539064504365)) (node (lf 7584211047) (lf 990896932388569124) (lf 7584211047) (lf 7584211047)) (node (lf 3539297) (lf 8117369114535909539860) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2885787659) (lf 89620667023388) (lf 8707854084876131860516) (lf 2885787659)) (node (lf 33538124898341) (lf 94566053412888) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364644900102929465358) (lf 1080962874132135988) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727732084845) (lf 122609103093828) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10134659219) (lf 107214866432046) (lf 990889780730888242) (lf 10134659219)) (node (lf 133602945163411) (lf 6715425576528734748700) (lf 133602945163411) (lf 133602945163411)) (node (lf 6241869853) (lf 119854821277786) (lf 6241869853) (lf 6241869853)) (node (lf 3195139) (lf 828753594659684360) (lf 3195139) (lf 3195139))) (node (node (lf 85837127537679366701088780) (lf 13087014998) (lf 5369282628) (lf 85837127537679366701088780)) (node (lf 9076653868811560468630) (lf 837761893963087912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892519) (lf 860278798225293332) (lf 1892519) (lf 1892519)) (node (lf 3244349) (lf 9002812825677532119052) (lf 3244349) (lf 3244349))) (node (node (lf 88255274414891845003001860) (lf 981863889644142608) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 95507501207548606221221916) (lf 927836087681400876) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 17248952557) (lf 1098983323579875366) (lf 17248952557) (lf 17248952557)) (node (lf 3375481) (lf 1098959680723976212) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335429) (lf 13087014947) (lf 747687703466000420) (lf 1335429)) (node (lf 100616656707719) (lf 79171280175120) (lf 100616656707719) (lf 100616656707719)) (node (lf 1728707) (lf 837769590141796398) (lf 1728707) (lf 1728707)) (node (lf 68727597867061) (lf 105015306387506) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 95117487743115) (lf 107213658374184) (lf 1062940778772791334) (lf 95117487743115)) (node (lf 129753983303820) (lf 6442975256) (lf 129753983303820) (lf 129753983303820)) (node (lf 12470404365078690807826) (lf 1080963973644025910) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1153060609606975724) (lf 134148203995206) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 99516339626117) (lf 927848737702264884) (lf 9003001997752602951730) (lf 99516339626117)) (node (lf 64325524332597) (lf 85769960554524) (lf 64325524332597) (lf 64325524332597)) (node (lf 106390194929471084095471648) (lf 12818284552) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3375389) (lf 4563894280) (lf 3375389) (lf 3375389))) (node (node (lf 221207) (lf 79169132363792) (lf 1098999263142838342) (lf 221207)) (node (lf 66524816023577) (lf 1080956277062631464) (lf 66524816023577) (lf 66524816023577)) (node (lf 16846250187) (lf 990896931314827284) (lf 16846250187) (lf 16846250187)) (node (lf 3342663) (lf 8707773006888699510796) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 107212048089104) (lf 828752495953510436) (lf 4630585349)) (node (lf 2751766537) (lf 9298239956233342550032) (lf 2751766537) (lf 2751766537)) (node (lf 8634058124478159274122) (lf 8053588014) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147479) (lf 1004418177973239864) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301723147) (lf 107213926809644) (lf 9002812842170206535722) (lf 5301723147)) (node (lf 7583686673) (lf 6862945485923151052828) (lf 7583686673) (lf 7583686673)) (node (lf 16443482261) (lf 113257751363648) (lf 16443482261) (lf 16443482261)) (node (lf 2105583) (lf 990907379560972370) (lf 2105583) (lf 2105583))) (node (node (lf 31337759285257) (lf 981891933633462330) (lf 909828285167910968) (lf 31337759285257)) (node (lf 134702591025317) (lf 6862963506918730334248) (lf 134702591025317) (lf 134702591025317)) (node (lf 1990887) (lf 860277698176778252) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 1098993765584617480) (lf 3162407) (lf 3162407))) (node (node (lf 1564815) (lf 756683905322778640) (lf 1564815) (lf 1564815)) (node (lf 94905178124558541550600218) (lf 6862999537914772619308) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139104396091621) (lf 90166329376804) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424599) (lf 9002758786880050085908) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208351879) (lf 113262784528408) (lf 990882084149559332) (lf 11208351879)) (node (lf 129204227498123) (lf 927833887449874456) (lf 129204227498123) (lf 129204227498123)) (node (lf 7315529741) (lf 138546787581998) (lf 7315529741) (lf 7315529741)) (node (lf 8389615675) (lf 120959097602108) (lf 8389615675) (lf 8389615675))) (node (node (lf 5435957257) (lf 94568939520044) (lf 990885382684442666) (lf 5435957257)) (node (lf 32439284441139) (lf 774704904257503260) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510733373595) (lf 138546787582016) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067553) (lf 828743699054886920) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550643867) (lf 131954482479168) (lf 134148203774012) (lf 12550643867)) (node (lf 93696104730989123407757334) (lf 92367030173736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1941733) (lf 945832893937762316) (lf 1941733) (lf 1941733)) (node (lf 3326259) (lf 738667309266403340) (lf 3326259) (lf 3326259))) (node (node (lf 303139) (lf 7600833256674315042832) (lf 303139) (lf 303139)) (node (lf 68723570860077) (lf 8043618180232095678508) (lf 68723570860077) (lf 68723570860077)) (node (lf 7449731119) (lf 1098968476817285156) (lf 7449731119) (lf 7449731119)) (node (lf 3342691) (lf 828743699994705940) (lf 3342691) (lf 3342691)))) (node (node (node (lf 5033517067) (lf 878301993364799516) (lf 8117333095634495160358) (lf 5033517067)) (node (lf 3020201997) (lf 6442827800) (lf 3020201997) (lf 3020201997)) (node (lf 1071978770998050958) (lf 8855364995867386429492) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727329366109) (lf 115461539381316) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013723795) (lf 113262784528430) (lf 97861904138290) (lf 12013723795)) (node (lf 8929043885775664726162) (lf 810733701276532764) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 68725987057693) (lf 1135039055815114848) (lf 68725987057693) (lf 68725987057693)) (node (lf 3326211) (lf 93462515236872) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736230924) (lf 119859854442586) (lf 111056043720772) (lf 85837127663781805736230924)) (node (lf 31339772813337) (lf 9297996775047603634216) (lf 31339772813337) (lf 31339772813337)) (node (lf 16175128745) (lf 1004400583371014164) (lf 16175128745) (lf 16175128745)) (node (lf 3375425) (lf 828739302619283468) (lf 3375425) (lf 3375425))) (node (node (lf 125905692598437) (lf 1134986279256440848) (lf 125905692598437) (lf 125905692598437)) (node (lf 95509714830349899516968988) (lf 1080958476085805100) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8255348851) (lf 122606955495466) (lf 8255348851) (lf 8255348851)) (node (lf 3506553) (lf 1062930883168206868) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1335431) (lf 756694357259911184) (lf 765702100633337892) (lf 1335431)) (node (lf 1035927981128999074) (lf 927820694518611984) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12027736546106338197510) (lf 1080963973643681838) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13724936103172250566708) (lf 945860937054306354) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 95118293082253) (lf 878304193193394216) (lf 1098969576328691750) (lf 95118293082253)) (node (lf 3154436111) (lf 113256140750872) (lf 3154436111) (lf 3154436111)) (node (lf 16309182611) (lf 927843783054721082) (lf 16309182611) (lf 16309182611)) (node (lf 1153060609204256988) (lf 1062960575552520266) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 810733704834072708) (lf 1135006070465912884) (lf 101160438956088) (lf 810733704834072708)) (node (lf 33538661720085) (lf 85768350122012) (lf 33538661720085) (lf 33538661720085)) (node (lf 942181) (lf 14965833736) (lf 942181) (lf 942181)) (node (lf 3522845) (lf 134148203708424) (lf 3522845) (lf 3522845))) (node (node (lf 86441664369572614215221262) (lf 6198808649475800924176) (lf 8707854105766852788298) (lf 86441664369572614215221262)) (node (lf 101717040857256) (lf 9298239969427482083368) (lf 101717040857256) (lf 101717040857256)) (node (lf 1941613) (lf 1098959680724262932) (lf 1941613) (lf 1941613)) (node (lf 3408207) (lf 1062926485121794060) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2483200005) (lf 107212048367632) (lf 8117396144929766834212) (lf 2483200005)) (node (lf 11342766245) (lf 819740897712504856) (lf 11342766245) (lf 11342766245)) (node (lf 5436432397) (lf 113257751363630) (lf 5436432397) (lf 5436432397)) (node (lf 16577781943) (lf 1098983324787834936) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956875) (lf 878301994438541356) (lf 828755795293700138) (lf 9731956875)) (node (lf 4362444817) (lf 8043537106642709839900) (lf 4362444817) (lf 4362444817)) (node (lf 12618104422856248672278) (lf 131948912230464) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056431) (lf 1062970471157170268) (lf 2056431) (lf 2056431))) (node (node (lf 10330428896601853558792) (lf 107214866939962) (lf 945857082321141816) (lf 10330428896601853558792)) (node (lf 1098979476296319140) (lf 774711501327269928) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1925315) (lf 860285394758287372) (lf 1925315) (lf 1925315)) (node (lf 3162411) (lf 6272559594774731063308) (lf 3162411) (lf 3162411))) (node (node (lf 2214830105) (lf 756683906530738192) (lf 2214830105) (lf 2214830105)) (node (lf 1126004372998078634) (lf 810742497369554988) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1135039063399416036) (lf 909832139095752740) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3490139) (lf 765693305882492948) (lf 3490139) (lf 3490139)))) (node (node (node (lf 22541666230281) (lf 13087014936) (lf 1062939679261245476) (lf 22541666230281)) (node (lf 1053936882281627786) (lf 1134999473395925016) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7315628045) (lf 9297978767246163886132) (lf 7315628045) (lf 7315628045)) (node (lf 16980599003) (lf 129757338239036) (lf 16980599003) (lf 16980599003))) (node (node (lf 87970662170764) (lf 1080971124496269356) (lf 1062942977796210730) (lf 87970662170764)) (node (lf 102816619602099) (lf 810733698323693596) (lf 102816619602099) (lf 102816619602099)) (node (lf 9224371956933029675162) (lf 1135020364117311566) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034753) (lf 1098959680723648520) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111115) (lf 138551552344128) (lf 990902974870536252) (lf 14698111115)) (node (lf 101717107859607) (lf 810740298346299432) (lf 101717107859607) (lf 101717107859607)) (node (lf 15906676901) (lf 1062954524816015372) (lf 15906676901) (lf 15906676901)) (node (lf 3506487) (lf 747674509326467084) (lf 3506487) (lf 3506487))) (node (node (lf 1351843) (lf 774698308798349328) (lf 1351843) (lf 1351843)) (node (lf 68723839311925) (lf 9297996777246626889772) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040943823) (lf 860288695038050342) (lf 16040943823) (lf 16040943823)) (node (lf 3285391) (lf 9002839851673342902292) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13624254603) (lf 107212853215260) (lf 8117369124431514189862) (lf 13624254603)) (node (lf 7315234829) (lf 98960341893144) (lf 7315234829) (lf 7315234829)) (node (lf 5436465169) (lf 1080962874669400116) (lf 5436465169) (lf 5436465169)) (node (lf 114852675792889672658419804) (lf 120952655151172) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1220629) (lf 10939531310) (lf 909824986230341682) (lf 1220629)) (node (lf 33538930286643) (lf 8855256896282189807644) (lf 33538930286643) (lf 33538930286643)) (node (lf 139103053766813) (lf 122606552866852) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293449) (lf 97860561813512) (lf 3293449) (lf 3293449))) (node (node (lf 88521223348365) (lf 131954482479200) (lf 115454224498756) (lf 88521223348365)) (node (lf 66524816023607) (lf 92365419708456) (lf 66524816023607) (lf 66524816023607)) (node (lf 1974441) (lf 105013293056020) (lf 1974441) (lf 1974441)) (node (lf 3522881) (lf 76971183144972) (lf 3522881) (lf 3522881))) (node (node (lf 125906229502117) (lf 8855247882485865283600) (lf 125906229502117) (lf 125906229502117)) (node (lf 516151) (lf 94566053838892) (lf 516151) (lf 516151)) (node (lf 16577896691) (lf 93464864358442) (lf 16577896691) (lf 16577896691)) (node (lf 3375485) (lf 909808493958610964) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 1062930883168305172) (lf 155653)) (node (lf 8412526040113556504708) (lf 837748699823554576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 96718788228421268288241696) (lf 819754091852234798) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577880243) (lf 1098983323848310826) (lf 16577880243) (lf 16577880243))) (node (node (lf 1155085) (lf 1080953531236483100) (lf 7453313359374526644262) (lf 1155085)) (node (lf 95119232770189) (lf 100062001020952) (lf 95119232770189) (lf 95119232770189)) (node (lf 7583965201) (lf 981884780365217846) (lf 7583965201) (lf 7583965201)) (node (lf 139105067245805) (lf 134153237332036) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10182836931263069331474) (lf 13087211566) (lf 8707773027779420438578) (lf 10182836931263069331474)) (node (lf 33538661834773) (lf 837755300651417628) (lf 33538661834773) (lf 33538661834773)) (node (lf 778327) (lf 122605478772744) (lf 778327) (lf 778327)) (node (lf 3277077) (lf 990889780730806280) (lf 3277077) (lf 3277077))) (node (node (lf 990879889489084564) (lf 702640708586242064) (lf 1098999263142838340) (lf 990879889489084564)) (node (lf 35737953542169) (lf 927833888658145320) (lf 35737953542169) (lf 35737953542169)) (node (lf 7181262891) (lf 122605479182356) (lf 7181262891) (lf 7181262891)) (node (lf 3260741) (lf 945832893065232396) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335443) (lf 878300893047848976) (lf 8707628904894762926116) (lf 1335443)) (node (lf 2751782949) (lf 981863890047156240) (lf 2751782949) (lf 2751782949)) (node (lf 6107521035) (lf 102262634922030) (lf 6107521035) (lf 6107521035)) (node (lf 139104664461493) (lf 105015708975160) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 774704907479523466) (lf 981891932425502760) (lf 1062940778772955174) (lf 774704907479523466)) (node (lf 3154485265) (lf 1135026961187029016) (lf 3154485265) (lf 3154485265)) (node (lf 1728661) (lf 1135009369000771642) (lf 1728661) (lf 1728661)) (node (lf 1007711) (lf 122609640030288) (lf 1007711) (lf 1007711))) (node (node (lf 5838921751) (lf 107214598504502) (lf 909828284765208632) (lf 5838921751)) (node (lf 101716973740197) (lf 85769960816668) (lf 101716973740197) (lf 101716973740197)) (node (lf 106994141370981130044981282) (lf 14965932040) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522847) (lf 134148203773960) (lf 3522847) (lf 3522847))) (node (node (lf 1826977) (lf 6862891436130552741904) (lf 1099008059235991632) (lf 1826977)) (node (lf 12416614568) (lf 94562295332908) (lf 12416614568) (lf 12416614568)) (node (lf 7584194605) (lf 860285396368900132) (lf 7584194605) (lf 7584194605)) (node (lf 3162451) (lf 6789140490831622602772) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11074183301) (lf 107213926793240) (lf 909817289648865316) (lf 11074183301)) (node (lf 32438747504683) (lf 1134992876326060056) (lf 32438747504683) (lf 32438747504683)) (node (lf 6241738765) (lf 119854821228590) (lf 6241738765) (lf 6241738765)) (node (lf 1693419988264583224) (lf 14965850172) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 927820697673220230) (lf 107213926957100) (lf 93463857561642) (lf 927820697673220230)) (node (lf 7583637521) (lf 774704900902060060) (lf 7583637521) (lf 7583637521)) (node (lf 50033349713947) (lf 119854821228608) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023615) (lf 1099008064269221996) (lf 2023615) (lf 2023615))) (node (node (lf 3959660571) (lf 10939449408) (lf 9003002001051137835064) (lf 3959660571)) (node (lf 1499191) (lf 819747494782418984) (lf 1499191) (lf 1499191)) (node (lf 1876069) (lf 122604942229516) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 7453151215494289850380) (lf 3178801) (lf 3178801))) (node (node (lf 4362346521) (lf 756683910288834576) (lf 4362346521) (lf 4362346521)) (node (lf 35738222026797) (lf 8043600165833586163756) (lf 35738222026797) (lf 35738222026797)) (node (lf 1135039063399366828) (lf 945860936114782244) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3473761) (lf 801722102096216084) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9740061028098951421958) (lf 878294296783290396) (lf 990882084149657636) (lf 9740061028098951421958)) (node (lf 4094009387) (lf 927836086473162776) (lf 4094009387) (lf 4094009387)) (node (lf 44535523106831) (lf 927840484519837748) (lf 44535523106831) (lf 44535523106831)) (node (lf 16846250171) (lf 14965850180) (lf 16846250171) (lf 16846250171))) (node (node (lf 3422724115) (lf 98966985670702) (lf 97861098766386) (lf 3422724115)) (node (lf 133602810945683) (lf 1080949679992455196) (lf 133602810945683) (lf 133602810945683)) (node (lf 68725987057755) (lf 138546787385430) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249042672) (lf 90165322481672) (lf 17249042672) (lf 17249042672))) (node (node (lf 33537050976269) (lf 1135020368882270286) (lf 1098999263142838332) (lf 33537050976269)) (node (lf 9076653869361651925158) (lf 8043600163634562908200) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6912794663) (lf 1099000914021089292) (lf 6912794663) (lf 6912794663)) (node (lf 3440955) (lf 801717704183922700) (lf 3440955) (lf 3440955))) (node (node (lf 88253503491431971867082756) (lf 79169132544016) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723570810925) (lf 1080958476085624876) (lf 68723570810925) (lf 68723570810925)) (node (lf 7584194641) (lf 945860936248999974) (lf 7584194641) (lf 7584194641)) (node (lf 3309941) (lf 945837291111677972) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 9003074038853966594068) (lf 1106053)) (node (lf 56628540203047) (lf 927820693310537744) (lf 56628540203047) (lf 56628540203047)) (node (lf 614467) (lf 1080962874132037678) (lf 614467) (lf 614467)) (node (lf 9224480056519836713138) (lf 105015306321970) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3020136461) (lf 1135014318951071772) (lf 909818389160493094) (lf 3020136461)) (node (lf 95119165653132) (lf 102262634922008) (lf 95119165653132) (lf 95119165653132)) (node (lf 63228026216531) (lf 1135007169977516086) (lf 63228026216531) (lf 63228026216531)) (node (lf 141304224653533) (lf 6375997510) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 99516339626131) (lf 98966985769012) (lf 1098976173398556722) (lf 99516339626131)) (node (lf 64324987412501) (lf 981870486714056732) (lf 64324987412501) (lf 64324987412501)) (node (lf 12987084341976450695248) (lf 122606686879752) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3408153) (lf 101159633616904) (lf 3408153) (lf 3408153))) (node (node (lf 270363) (lf 810727101253746704) (lf 129749620490310) (lf 270363)) (node (lf 66524279119897) (lf 981877084186689576) (lf 66524279119897) (lf 66524279119897)) (node (lf 15906726059) (lf 122605479264276) (lf 15906726059) (lf 15906726059)) (node (lf 3211591) (lf 76971183226892) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 107212047908880) (lf 8117369123332002562084) (lf 872488965)) (node (lf 2751782921) (lf 79172891050000) (lf 2751782921) (lf 2751782921)) (node (lf 981897982089117834) (lf 119852807749678) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023543) (lf 1004413779926663224) (lf 2023543) (lf 2023543))) (node (node (lf 3154255887) (lf 107213658980392) (lf 801734196187250730) (lf 3154255887)) (node (lf 7583686697) (lf 131949449314328) (lf 7583686697) (lf 7583686697)) (node (lf 2007261) (lf 9298239979323086733370) (lf 2007261) (lf 2007261)) (node (lf 115457138689183988937637950) (lf 129749620613200) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 13745439023113) (lf 927843788759089210) (lf 1098979471933341752) (lf 13745439023113)) (node (lf 134702322573477) (lf 774711497971826728) (lf 134702322573477) (lf 134702322573477)) (node (lf 1876163) (lf 134155384815624) (lf 1876163) (lf 1876163)) (node (lf 3260709) (lf 120952453726216) (lf 3260709) (lf 3260709))) (node (node (lf 1826971) (lf 702640714760290320) (lf 1826971) (lf 1826971)) (node (lf 67624059232307) (lf 1080958476085477420) (lf 67624059232307) (lf 67624059232307)) (node (lf 139104396091627) (lf 105014366797860) (lf 139104396091627) (lf 139104396091627)) (node (lf 3342675) (lf 8707601874500905631764) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2617319431) (lf 107214866432024) (lf 1098968476816998436) (lf 2617319431)) (node (lf 90068884532266470469812234) (lf 819747494782369816) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5436383245) (lf 138546787385390) (lf 5436383245) (lf 5436383245)) (node (lf 8389615731) (lf 115461539381308) (lf 8389615731) (lf 8389615731))) (node (node (lf 1140957193) (lf 981879287706239020) (lf 909820588183814186) (lf 1140957193)) (node (lf 11216124825265393434640) (lf 774704902110019612) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 104576584825607806998102042) (lf 138546787385408) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105473) (lf 76970377445384) (lf 2105473) (lf 2105473))) (node (node (lf 6107389979) (lf 10939531328) (lf 5369266236) (lf 6107389979)) (node (lf 65424633258023) (lf 92364748472360) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852564549) (lf 909832137485139980) (lf 7852564549) (lf 7852564549)) (node (lf 3195187) (lf 6272631652368769122316) (lf 3195187) (lf 3195187))) (node (node (lf 6510092321) (lf 6715389541134645952528) (lf 6510092321) (lf 6510092321)) (node (lf 33539064504349) (lf 9297978762848117375020) (lf 33539064504349) (lf 33539064504349)) (node (lf 7584211023) (lf 1062954526426628132) (lf 7584211023) (lf 7584211023)) (node (lf 3162467) (lf 9002812830075578630164) (lf 3162467) (lf 3162467)))) (node (node (node (lf 5033271307) (lf 107212853067804) (lf 9003001990056021557284) (lf 5033271307)) (node (lf 33538124898317) (lf 98959536537624) (lf 33538124898317) (lf 33538124898317)) (node (lf 100949364644900102929432590) (lf 98964100087860) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727732084797) (lf 12818448452) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10403094675) (lf 10939269166) (lf 1062947375842558002) (lf 10403094675)) (node (lf 133603213598867) (lf 6862999529118679597084) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725718605853) (lf 1135026961187078234) (lf 68725718605853) (lf 68725718605853)) (node (lf 3219847) (lf 909818389160312840) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736280084) (lf 131954482479190) (lf 115454224416836) (lf 85837127663781805736280084)) (node (lf 1515577) (lf 7600896320263237877800) (lf 1515577) (lf 1515577)) (node (lf 16040911015) (lf 1004393986301149204) (lf 16040911015) (lf 16040911015)) (node (lf 3277117) (lf 828739301277106188) (lf 3277117) (lf 3277117))) (node (node (lf 88255274414894044026257412) (lf 79171280027664) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 95509714830349899919687724) (lf 8855364991469339918380) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 140753663541484) (lf 860285396771553322) (lf 140753663541484) (lf 140753663541484)) (node (lf 3408249) (lf 909808493555908628) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597573) (lf 138551552344099) (lf 8117315080136474017828) (lf 1597573)) (node (lf 127005875314855) (lf 1080943082922835984) (lf 127005875314855) (lf 127005875314855)) (node (lf 1459221259480481796) (lf 100059853537326) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 112434676557187077582389300) (lf 122607492431922) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 95118293049483) (lf 819747502097350696) (lf 1098969576328626214) (lf 95118293049483)) (node (lf 129753983254668) (lf 131948912050200) (lf 129753983254668) (lf 129753983254668)) (node (lf 12470512451469747699730) (lf 100063611977782) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1153060609606975708) (lf 111057050402890) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10537312389) (lf 107214464008244) (lf 9003074055346641010738) (lf 10537312389)) (node (lf 31339638464533) (lf 1134992876326354972) (lf 31339638464533) (lf 31339638464533)) (node (lf 12987084341976450596896) (lf 14965768200) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3391773) (lf 111055640952840) (lf 3391773) (lf 3391773))) (node (node (lf 221199) (lf 79171279847440) (lf 990902974870585418) (lf 221199)) (node (lf 66524279021593) (lf 92367030583336) (lf 66524279021593) (lf 66524279021593)) (node (lf 16846250155) (lf 1062954525352886292) (lf 16846250155) (lf 16846250155)) (node (lf 3162443) (lf 9002920912068589207564) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409392645) (lf 107212048171024) (lf 828752496087728164) (lf 1409392645)) (node (lf 31338833158153) (lf 1134986279257047056) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436432453) (lf 138546787123246) (lf 5436432453) (lf 5436432453)) (node (lf 8121147447) (lf 990896933730746424) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154239495) (lf 810742501865848876) (lf 828755793951522858) (lf 3154239495)) (node (lf 4362444841) (lf 756690503600504860) (lf 4362444841) (lf 4362444841)) (node (lf 134155184259220) (lf 1135020364117164096) (lf 134155184259220) (lf 134155184259220)) (node (lf 2105567) (lf 1062964968028889170) (lf 2105567) (lf 2105567))) (node (node (lf 84626873552489231146975240) (lf 102265520914490) (lf 8117477220718175928376) (lf 84626873552489231146975240)) (node (lf 134702591025301) (lf 774711499179786280) (lf 134702591025301) (lf 134702591025301)) (node (lf 1892547) (lf 1004392886252634124) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 1062970465587003400) (lf 3211559) (lf 3211559))) (node (node (lf 1826959) (lf 6641584550441164013584) (lf 1826959) (lf 1826959)) (node (lf 94905178124557991190806554) (lf 810742495222071340) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 132507057823917) (lf 122606552907812) (lf 132507057823917) (lf 132507057823917)) (node (lf 3490135) (lf 765693304540315668) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11208417415) (lf 10939449368) (lf 1062939679261229092) (lf 11208417415)) (node (lf 129205167022219) (lf 92365419511832) (lf 129205167022219) (lf 129205167022219)) (node (lf 7315628101) (lf 6863008549512073887796) (lf 7315628101) (lf 7315628101)) (node (lf 8255135803) (lf 120952655151164) (lf 8255135803) (lf 8255135803))) (node (node (lf 87970662170764) (lf 94564442988588) (lf 1062942977796112426) (lf 87970662170764)) (node (lf 63225878470707) (lf 8855211860285916020764) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003542139035) (lf 113256140816462) (lf 138003542139035) (lf 138003542139035)) (node (lf 8658067521) (lf 81367887151112) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698127515) (lf 10939727936) (lf 5369282620) (lf 14698127515)) (node (lf 101717107957927) (lf 1134999473395974184) (lf 101717107957927) (lf 101717107957927)) (node (lf 2007269) (lf 1004418175020449804) (lf 2007269) (lf 2007269)) (node (lf 3424565) (lf 738667310071709708) (lf 3424565) (lf 3424565))) (node (node (lf 319523) (lf 774698306516647952) (lf 319523) (lf 319523)) (node (lf 68723570860061) (lf 837764095133827116) (lf 68723570860061) (lf 68723570860061)) (node (lf 16175194347) (lf 1099000915631702052) (lf 16175194347) (lf 16175194347)) (node (lf 3178861) (lf 7453313349478921994260) (lf 3178861) (lf 3178861)))) (node (node (node (lf 9597722763) (lf 837759151358033948) (lf 8707628905994274553894) (lf 9597722763)) (node (lf 7315234853) (lf 131948911902744) (lf 7315234853) (lf 7315234853)) (node (lf 130856783569038) (lf 981883681256456244) (lf 130856783569038) (lf 130856783569038)) (node (lf 68727329366077) (lf 115455096930372) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12013756563) (lf 13086933038) (lf 990889780730953778) (lf 12013756563)) (node (lf 8929061900174174208146) (lf 8855247889082935050268) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8389369885) (lf 138546787582048) (lf 8389369885) (lf 8389369885)) (node (lf 3178761) (lf 93463052107784) (lf 3178761) (lf 3178761))) (node (node (lf 86322065875085) (lf 119859854639194) (lf 990902974870536260) (lf 86322065875085)) (node (lf 66524279136309) (lf 927833887450071080) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892521) (lf 860288693830090772) (lf 1892521) (lf 1892521)) (node (lf 3408193) (lf 8117396131735627300876) (lf 3408193) (lf 3408193))) (node (node (lf 99517145063557) (lf 6715425569931664982032) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564735) (lf 1135001672419557420) (lf 1564735) (lf 1564735)) (node (lf 7852679251) (lf 105014769516586) (lf 7852679251) (lf 7852679251)) (node (lf 3539321) (lf 1098959680724041748) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1597575) (lf 774708755769425936) (lf 765702101170208804) (lf 1597575)) (node (lf 1035920284480454790) (lf 8855364976076177129488) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12027736550504384708614) (lf 1135007169977434158) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980549875) (lf 990896933328093234) (lf 16980549875) (lf 16980549875))) (node (node (lf 95118293049477) (lf 92369916002344) (lf 91264834388006) (lf 95118293049477)) (node (lf 7449468967) (lf 1080977167783411736) (lf 7449468967) (lf 7449468967)) (node (lf 133605361344659) (lf 981886979388473402) (lf 133605361344659) (lf 133605361344659)) (node (lf 1056891) (lf 1062960569982378058) (lf 1056891) (lf 1056891))) (node (node (lf 1237015) (lf 1135014320561684532) (lf 990893079265771576) (lf 1237015)) (node (lf 64325524299813) (lf 981870487116922908) (lf 64325524299813) (lf 64325524299813)) (node (lf 827459) (lf 6375915528) (lf 827459) (lf 827459)) (node (lf 3359007) (lf 111055641018376) (lf 3359007) (lf 3359007))) (node (node (lf 1319067) (lf 6346382602065745772560) (lf 9003074068540780544074) (lf 1319067)) (node (lf 101717040857256) (lf 1134999473396580392) (lf 101717040857256) (lf 101717040857256)) (node (lf 8389501035) (lf 1099000914557960212) (lf 8389501035) (lf 8389501035)) (node (lf 3457359) (lf 1098955282677628940) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630683653) (lf 1135014318145765392) (lf 8707691955289546227748) (lf 4630683653)) (node (lf 12416524455) (lf 85766202163224) (lf 12416524455) (lf 12416524455)) (node (lf 6241738821) (lf 1135020364117164078) (lf 6241738821) (lf 6241738821)) (node (lf 135805928259766) (lf 1099000916973879352) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 9731956871) (lf 837764099630121004) (lf 8707691958588081111082) (lf 9731956871)) (node (lf 7583834157) (lf 756690505747988508) (lf 7583834157) (lf 7583834157)) (node (lf 12618104422856248573974) (lf 8053768256) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056415) (lf 1062970465587028060) (lf 2056415) (lf 2056415))) (node (node (lf 10330428900450345598984) (lf 1135009371618508858) (lf 990893079265935416) (lf 10330428900450345598984)) (node (lf 1098979476296319124) (lf 8855211866882985787432) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1925283) (lf 1004400582834143244) (lf 1925283) (lf 1925283)) (node (lf 3244331) (lf 6567707499954620760076) (lf 3244331) (lf 3244331))) (node (node (lf 2214830097) (lf 7600815242275805528080) (lf 2214830097) (lf 2214830097)) (node (lf 1126004372998078618) (lf 8855247897879028072492) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298240007368016167084) (lf 1004413778584485924) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3318163) (lf 7748398204264028389396) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79790579942186610048679940) (lf 131954482479128) (lf 909817290051633188) (lf 79790579942186610048679940)) (node (lf 8633913990596238000266) (lf 94561087356952) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12249124504285802479628) (lf 837768491032854580) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16980598971) (lf 134153237332028) (lf 16980598971) (lf 16980598971))) (node (node (lf 10738606222) (lf 94568939716652) (lf 9003074050948594499626) (lf 10738606222)) (node (lf 100617462112403) (lf 837755296490569756) (lf 100617462112403) (lf 100617462112403)) (node (lf 9224371956933029609626) (lf 1080977168320561230) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657969249) (lf 747687700647411720) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698373275) (lf 113262784593998) (lf 1062960569982206012) (lf 14698373275)) (node (lf 100617327796375) (lf 8855247895680004816936) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443547813) (lf 1062926485121916940) (lf 16443547813) (lf 16443547813)) (node (lf 3522871) (lf 8707610877302113878028) (lf 3522871) (lf 3522871))) (node (node (lf 1368227) (lf 9297933711458680799248) (lf 1368227) (lf 1368227)) (node (lf 35738221912093) (lf 927836086473326636) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040911055) (lf 105014501015590) (lf 16040911055) (lf 16040911055)) (node (lf 3457393) (lf 81368424349716) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11476787339) (lf 927848736091652124) (lf 9002812839971183280166) (lf 11476787339)) (node (lf 59927477723173) (lf 98962489376792) (lf 59927477723173) (lf 59927477723173)) (node (lf 62128917192783) (lf 9298239976024551850036) (lf 62128917192783) (lf 62128917192783)) (node (lf 114852675792889672658419772) (lf 122610311200836) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15944596496403) (lf 13087014958) (lf 945853783786176562) (lf 15944596496403)) (node (lf 31339638579237) (lf 819740902141902876) (lf 31339638579237) (lf 31339638579237)) (node (lf 16980353181) (lf 105014367084580) (lf 16980353181) (lf 16980353181)) (node (lf 3326217) (lf 97861098684424) (lf 3326217) (lf 3326217))) (node (node (lf 121506840682645) (lf 13087211616) (lf 120952453726276) (lf 121506840682645)) (node (lf 31339772715033) (lf 1080956277062369320) (lf 31339772715033) (lf 31339772715033)) (node (lf 131956832239784) (lf 122605479100436) (lf 131956832239784) (lf 131956832239784)) (node (lf 3547567) (lf 1062926485121630220) (lf 3547567) (lf 3547567))) (node (node (lf 6641602578041397330052) (lf 9297969740255699828752) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 516143) (lf 1135001672419639340) (lf 516143) (lf 516143)) (node (lf 16846332147) (lf 945860936517435434) (lf 16846332147) (lf 16846332147)) (node (lf 3391869) (lf 8117477200926966628372) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 155659) (lf 3383707) (lf 1098959680724140052) (lf 155659)) (node (lf 1368103) (lf 837748701971038224) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 837768490630152238) (lf 1597507) (lf 1597507)) (node (lf 16846315731) (lf 860288695843356722) (lf 16846315731) (lf 16846315731))) (node (node (lf 1946296333) (lf 1080971123422527516) (lf 828753596270444582) (lf 1946296333)) (node (lf 130303739125925) (lf 1080963973643681816) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192721) (lf 100062001102902) (lf 62128917192721) (lf 62128917192721)) (node (lf 139105067180253) (lf 134148203995204) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10182836929063844724740) (lf 138549404860462) (lf 9002920932959310135346) (lf 10182836929063844724740)) (node (lf 64325524299827) (lf 9297996768450533867548) (lf 64325524299827) (lf 64325524299827)) (node (lf 778319) (lf 105014366601224) (lf 778319) (lf 778319)) (node (lf 3293461) (lf 1062947375842476040) (lf 3293461) (lf 3293461))) (node (node (lf 990879889489084556) (lf 756683904919994384) (lf 1099008059235991620) (lf 990879889489084556)) (node (lf 66524816023605) (lf 8855364989270316662824) (lf 66524816023605) (lf 66524816023605)) (node (lf 16040960235) (lf 909832138022010900) (lf 16040960235) (lf 16040960235)) (node (lf 3293509) (lf 990868890010025996) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597587) (lf 837759150552727568) (lf 6789203550022498926628) (lf 1597587)) (node (lf 31338833174565) (lf 8855419019271705673744) (lf 31338833174565) (lf 31338833174565)) (node (lf 99740291233317385788735498) (lf 1135009369000722478) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980549813) (lf 122607895019576) (lf 16980549813) (lf 16980549813))) (node (node (lf 774704907278172292) (lf 92369916264488) (lf 1098969576328790054) (lf 774704907278172292)) (node (lf 7583686701) (lf 131948912312344) (lf 7583686701) (lf 7583686701)) (node (lf 16443482323) (lf 1080966172667281466) (lf 16443482323) (lf 16443482323)) (node (lf 974959) (lf 120959097602128) (lf 974959) (lf 974959))) (node (node (lf 12282159251) (lf 1135014320695902262) (lf 101160439021624) (lf 12282159251)) (node (lf 101716973740181) (lf 1134992876326617116) (lf 101716973740181) (lf 101716973740181)) (node (lf 1892581) (lf 115455096930312) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 111056043720712) (lf 3178789) (lf 3178789))) (node (node (lf 1269911) (lf 702640711002193936) (lf 9003074078436385194076) (lf 1269911)) (node (lf 1531963) (lf 927836086473179180) (lf 1531963) (lf 1531963)) (node (lf 8389501029) (lf 1004400584444756004) (lf 8389501029) (lf 8389501029)) (node (lf 3195219) (lf 738671706776043540) (lf 3195219) (lf 3195219)))) (node (node (node (lf 90169886736517) (lf 10939121688) (lf 90165322678308) (lf 90169886736517)) (node (lf 90067113590792198824411146) (lf 774711497837576216) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7315480589) (lf 1135026961187029038) (lf 7315480589) (lf 7315480589)) (node (lf 1693423836756623416) (lf 111057050353724) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1187857) (lf 927836092177694764) (lf 1062942977796046890) (lf 1187857)) (node (lf 7583834129) (lf 6641602571436743295004) (lf 7583834129) (lf 7583834129)) (node (lf 104575551798932480008470554) (lf 1135026961187029056) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1958111) (lf 1099008059235991647) (lf 1958111) (lf 1958111))) (node (node (lf 6107144219) (lf 13086933056) (lf 9003074058645175894072) (lf 6107144219)) (node (lf 31339772796967) (lf 837761893560336424) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852630117) (lf 105012756250636) (lf 7852630117) (lf 7852630117)) (node (lf 3244337) (lf 666609716033650700) (lf 3244337) (lf 3244337))) (node (node (lf 6509830169) (lf 9297915697060171284496) (lf 6509830169) (lf 6509830169)) (node (lf 35738222026781) (lf 819749696624312364) (lf 35738222026781) (lf 35738222026781)) (node (lf 1957999) (lf 945846088077295652) (lf 1957999) (lf 1957999)) (node (lf 3490145) (lf 7453286327881157722132) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9740061028098951421956) (lf 774708756574732316) (lf 1062939679261327396) (lf 9740061028098951421956)) (node (lf 3020251149) (lf 94564442800152) (lf 3020251149) (lf 3020251149)) (node (lf 61028197556295) (lf 98961818386484) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846119099) (lf 111063492804676) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570207763) (lf 107214463729710) (lf 97861232984114) (lf 5570207763)) (node (lf 102816619585683) (lf 85769960407068) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555816989) (lf 131949449314390) (lf 53332555816989) (lf 53332555816989)) (node (lf 3162371) (lf 990882084149297160) (lf 3162371) (lf 3162371))) (node (node (lf 51131384569877) (lf 119859854393430) (lf 1099008059235991612) (lf 51131384569877)) (node (lf 9076653869361651925142) (lf 8855256902879259574312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1958119) (lf 860277698713649172) (lf 1958119) (lf 1958119)) (node (lf 3506491) (lf 801717704855011340) (lf 3506491) (lf 3506491))) (node (node (lf 88255274414894044227608610) (lf 927820693310390288) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 68723570810909) (lf 94566053576748) (lf 68723570810909) (lf 68723570810909)) (node (lf 13577380161132323242064) (lf 990896932522786854) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3342709) (lf 990873288056471572) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 6789149506826970382372) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 79170609086480) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 680003) (lf 98964099989550) (lf 680003) (lf 680003)) (node (lf 2007157) (lf 97862910705714) (lf 2007157) (lf 2007157))) (node (node (lf 80999653353768227677749252) (lf 774711505823563816) (lf 91264834306086) (lf 80999653353768227677749252)) (node (lf 129753983303844) (lf 113254932676632) (lf 129753983303844) (lf 129753983303844)) (node (lf 50033618214931) (lf 100062001283126) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104664527069) (lf 14965932102) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10537312403) (lf 98960543318068) (lf 8707809056576439468082) (lf 10537312403)) (node (lf 33538930286629) (lf 85768349941788) (lf 33538930286629) (lf 33538930286629)) (node (lf 12986944728738600452128) (lf 105014769303560) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3424537) (lf 101160438923272) (lf 3424537) (lf 3424537))) (node (node (lf 270359) (lf 819734300642705424) (lf 134148203872326) (lf 270359)) (node (lf 35737953443865) (lf 8855419032465845207080) (lf 35737953443865) (lf 35737953443865)) (node (lf 16040943819) (lf 945860935041040404) (lf 16040943819) (lf 16040943819)) (node (lf 3260743) (lf 909804095912099852) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409359877) (lf 927820693310300176) (lf 9002812838871671652388) (lf 1409359877)) (node (lf 31338833174537) (lf 1134986279256850448) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053955576127045770) (lf 6442975278) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8121147507) (lf 105015709139000) (lf 8121147507) (lf 8121147507))) (node (node (lf 5301739535) (lf 1134999476013858856) (lf 801734196724121642) (lf 5301739535)) (node (lf 4362461201) (lf 6346436651858344083484) (lf 4362461201) (lf 4362461201)) (node (lf 1810581) (lf 113256140750912) (lf 1810581) (lf 1810581)) (node (lf 2105595) (lf 134148203995216) (lf 2105595) (lf 2105595))) (node (node (lf 31337759301641) (lf 107214866661434) (lf 101160439038008) (lf 31337759301641)) (node (lf 134702322573461) (lf 6641602578033813061672) (lf 134702322573461) (lf 134702322573461)) (node (lf 1876131) (lf 860268902083624972) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 129749620490248) (lf 3309861) (lf 3309861))) (node (node (lf 1237135) (lf 9297861653864642740240) (lf 1237135) (lf 1237135)) (node (lf 32439015923739) (lf 94566053429292) (lf 32439015923739) (lf 32439015923739)) (node (lf 132507057873069) (lf 122606552842276) (lf 132507057873069) (lf 132507057873069)) (node (lf 3359063) (lf 9002749779680795328532) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4764803079) (lf 10939269144) (lf 909817289648930852) (lf 4764803079)) (node (lf 102815948431499) (lf 837761893560287256) (lf 102815948431499) (lf 102815948431499)) (node (lf 7315628113) (lf 131949449314350) (lf 7315628113) (lf 7315628113)) (node (lf 8389615723) (lf 115455096930364) (lf 8389615723) (lf 8389615723))) (node (node (lf 44531361882121) (lf 981891932693938220) (lf 93463857627178) (lf 44531361882121)) (node (lf 11216124835160998084624) (lf 774704903586414620) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 121510733439179) (lf 131949449314368) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067577) (lf 76971182751752) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361555) (lf 13087014976) (lf 120952453627964) (lf 10537361555)) (node (lf 93694038668630720082395158) (lf 92365419561000) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7852564517) (lf 76972189941772) (lf 7852564517) (lf 7852564517)) (node (lf 3227955) (lf 6789140486433576091660) (lf 3227955) (lf 3227955))) (node (node (lf 10805813393) (lf 6862963493724590800912) (lf 10805813393) (lf 10805813393)) (node (lf 68723570860085) (lf 837764092986343468) (lf 68723570860085) (lf 68723570860085)) (node (lf 7584210991) (lf 1062939679261450276) (lf 7584210991) (lf 7584210991)) (node (lf 3260771) (lf 828743699323617300) (lf 3260771) (lf 3260771)))) (node (node (node (lf 2885804043) (lf 878300893853155356) (lf 9003074047650059616292) (lf 2885804043)) (node (lf 59927477723179) (lf 100059182383128) (lf 59927477723179) (lf 59927477723179)) (node (lf 130856783569098) (lf 1135006070465888308) (lf 130856783569098) (lf 130856783569098)) (node (lf 70926889558125) (lf 6375997508) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12013707411) (lf 13086752814) (lf 1098976173398392882) (lf 12013707411)) (node (lf 6863008549520194945170) (lf 810733699129049116) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8389402717) (lf 1135026961187274842) (lf 8389402717) (lf 8389402717)) (node (lf 3285391) (lf 91264834125832) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736280076) (lf 13087211606) (lf 120952453644356) (lf 85837127663781805736280076)) (node (lf 35737953558581) (lf 837761896110571560) (lf 35737953558581) (lf 35737953558581)) (node (lf 16577781927) (lf 860280997248581652) (lf 16577781927) (lf 16577781927)) (node (lf 3326269) (lf 828739301813977100) (lf 3326269) (lf 3326269))) (node (node (lf 99517413531813) (lf 1080943082922688528) (lf 99517413531813) (lf 99517413531813)) (node (lf 95509714830349899919687708) (lf 927836089292013612) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 1990771) (lf 860288695306485802) (lf 1990771) (lf 1990771)) (node (lf 3424633) (lf 81369229721620) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1138823) (lf 107212047581200) (lf 8707610890496253411364) (lf 1138823)) (node (lf 127005875298439) (lf 79172890787856) (lf 127005875298439) (lf 127005875298439)) (node (lf 12027736550504854511682) (lf 100061329932334) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13724918087124272316468) (lf 1004413779524010034) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 86321394720901) (lf 878301994170105896) (lf 91264834371622) (lf 86321394720901)) (node (lf 3154468903) (lf 8053587992) (lf 3154468903) (lf 3154468903)) (node (lf 12470512453668770955282) (lf 1080963974181027894) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1153060609606910172) (lf 122609103142986) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12147990677) (lf 981891933230809140) (lf 101159633649720) (lf 12147990677)) (node (lf 64325255864357) (lf 927827291588378652) (lf 64325255864357) (lf 64325255864357)) (node (lf 843877) (lf 12818350088) (lf 843877) (lf 843877)) (node (lf 3440925) (lf 5369200648) (lf 3440925) (lf 3440925))) (node (node (lf 778267) (lf 1080943082922508304) (lf 1062960569982255178) (lf 778267)) (node (lf 94298575369917379513745432) (lf 1134999473396383784) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 15772246187) (lf 1062972117538930708) (lf 15772246187) (lf 15772246187)) (node (lf 3391821) (lf 945832893065330700) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483134469) (lf 1080953530431176720) (lf 7453313358275015016484) (lf 2483134469)) (node (lf 3825541129) (lf 756690501989793816) (lf 3825541129) (lf 3825541129)) (node (lf 6241787979) (lf 981897974504865838) (lf 6241787979) (lf 6241787979)) (node (lf 7986667575) (lf 1062954527768805432) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301723143) (lf 878300894926897196) (lf 828755794488393770) (lf 5301723143)) (node (lf 3020234769) (lf 7600815248872875294748) (lf 3020234769) (lf 3020234769)) (node (lf 65426781003847) (lf 119852807929920) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105535) (lf 1098993770618060882) (lf 2105535) (lf 2105535))) (node (node (lf 10330320810210796666888) (lf 107214866743354) (lf 8707773031077955321912) (lf 10330320810210796666888)) (node (lf 134702322458773) (lf 7600833269868454576168) (lf 134702322458773) (lf 134702322458773)) (node (lf 1892515) (lf 860278797688422412) (lf 1892515) (lf 1892515)) (node (lf 3227943) (lf 1098999263142838280) (lf 3227943) (lf 3227943))) (node (node (lf 8191210140627507527822) (lf 6715371526736136437776) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 138001260109979) (lf 7600869300864496861228) (lf 138001260109979) (lf 138001260109979)) (node (lf 139104396091565) (lf 105014366879780) (lf 139104396091565) (lf 139104396091565)) (node (lf 3359067) (lf 765693305077186580) (lf 3359067) (lf 3359067)))) (node (node (node (lf 91269532598407) (lf 13086933016) (lf 1098968476817063972) (lf 91269532598407)) (node (lf 837764100167843978) (lf 1080956277062172696) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6241689613) (lf 819754092523339828) (lf 6241689613) (lf 6241689613)) (node (lf 16980599027) (lf 129755190755388) (lf 16980599027) (lf 16980599027))) (node (node (lf 87970662170764) (lf 107213927219244) (lf 909820588586516522) (lf 87970662170764)) (node (lf 92487031301390908245950482) (lf 774704905868115996) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9224371956933029675210) (lf 1080977167783559246) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034801) (lf 81369229328392) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550627475) (lf 13087211584) (lf 129749620408380) (lf 12550627475)) (node (lf 101717107957911) (lf 6715425583125804515368) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876133) (lf 990896930777956364) (lf 1876133) (lf 1876133)) (node (lf 3359031) (lf 8707601870102859120652) (lf 3359031) (lf 3359031))) (node (node (lf 352291) (lf 774698307187736592) (lf 352291) (lf 352291)) (node (lf 35738221977645) (lf 8855274919476792344620) (lf 35738221977645) (lf 35738221977645)) (node (lf 16175194343) (lf 860280998456541222) (lf 16175194343) (lf 16175194343)) (node (lf 3244397) (lf 828743700665794580) (lf 3244397) (lf 3244397)))) (node (node (node (lf 10403029131) (lf 878304192388087836) (lf 801731997163995174) (lf 10403029131)) (node (lf 4094009357) (lf 8053440536) (lf 4094009357) (lf 4094009357)) (node (lf 6510223439) (lf 1080962874132398132) (lf 6510223439) (lf 6510223439)) (node (lf 68727329235005) (lf 122609640030276) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161436819) (lf 119857706909742) (lf 1062947375842623538) (lf 14161436819)) (node (lf 8929061901273685835922) (lf 9297969746852769595420) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16980353243) (lf 1135039055815180400) (lf 16980353243) (lf 16980353243)) (node (lf 3211529) (lf 93463857414152) (lf 3211529) (lf 3211529))) (node (node (lf 121506572230805) (lf 1135026965952036954) (lf 1062960569982206020) (lf 121506572230805)) (node (lf 35737953558569) (lf 92364748619816) (lf 35737953558569) (lf 35737953558569)) (node (lf 1974501) (lf 1004403881905946644) (lf 1974501) (lf 1974501)) (node (lf 3440961) (lf 8707691942095406694412) (lf 3440961) (lf 3440961))) (node (node (lf 125906229469349) (lf 810727102059282448) (lf 125906229469349) (lf 125906229469349)) (node (lf 532543) (lf 981879283209945132) (lf 532543) (lf 532543)) (node (lf 7852679219) (lf 909832139498405930) (lf 7852679219) (lf 7852679219)) (node (lf 3187075) (lf 81369229738004) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204363) (lf 878296495001272336) (lf 765702101304426532) (lf 1204363)) (node (lf 8486322021408760414342) (lf 927820696129224720) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663051) (lf 102258876825646) (lf 1663051) (lf 1663051)) (node (lf 139104664576181) (lf 1062972119552196658) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6346382602072256233604) (lf 107213658521640) (lf 909818389563260966) (lf 6346382602072256233604)) (node (lf 91277957943849737030778894) (lf 113257751363608) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1089990970752647314) (lf 102261024358458) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1056887) (lf 1098989367538212938) (lf 1056887) (lf 1056887))) (node (node (lf 1677910035) (lf 100066497396790) (lf 1062950674377441336) (lf 1677910035)) (node (lf 64325524299797) (lf 8855419025868775440412) (lf 64325524299797) (lf 64325524299797)) (node (lf 876647) (lf 14965850120) (lf 876647) (lf 876647)) (node (lf 3408159) (lf 5369266184) (lf 3408159) (lf 3408159))) (node (node (lf 1319063) (lf 702640709794234384) (lf 1062964968028782672) (lf 1319063)) (node (lf 12416630964) (lf 810742494416715820) (lf 12416630964) (lf 12416630964)) (node (lf 7584194661) (lf 860278799299035172) (lf 7584194661) (lf 7584194661)) (node (lf 3490127) (lf 8707854071681992327180) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4630814725) (lf 107212852920344) (lf 9002839860469435924516) (lf 4630814725)) (node (lf 12416524453) (lf 981870486713761816) (lf 12416524453) (lf 12416524453)) (node (lf 7315480645) (lf 119852807929902) (lf 7315480645) (lf 7315480645)) (node (lf 1693423836756623476) (lf 12818350140) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 13892722831) (lf 878304193461829676) (lf 93463052255274) (lf 13892722831)) (node (lf 7583670289) (lf 8855193845887406506012) (lf 7583670289) (lf 7583670289)) (node (lf 1794139) (lf 138546787303488) (lf 1794139) (lf 1794139)) (node (lf 2056383) (lf 1062972122370768988) (lf 2056383) (lf 2056383))) (node (node (lf 10330428900450345582600) (lf 1135014320964337722) (lf 1062950674377605176) (lf 10330428900450345582600)) (node (lf 9002839869819446395028) (lf 774711502937882664) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1990851) (lf 860288693293219852) (lf 1990851) (lf 1990851)) (node (lf 3309867) (lf 6789068428839538032652) (lf 3309867) (lf 3309867))) (node (node (lf 4362346525) (lf 756683908007133200) (lf 4362346525) (lf 4362346525)) (node (lf 1126004372998013082) (lf 9297969755648862617644) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1080994218402152620) (lf 105014366961700) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3375457) (lf 8117333085738890510356) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9739988966106397196292) (lf 13087211544) (lf 8117477209723059650596) (lf 9739988966106397196292)) (node (lf 1053944578863022218) (lf 810742494416699416) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1695823) (lf 837768493180338228) (lf 1695823) (lf 1695823)) (node (lf 16846315739) (lf 134155384815676) (lf 16846315739) (lf 16846315739))) (node (node (lf 10738606220) (lf 107213927415852) (lf 828760191998033970) (lf 10738606220)) (node (lf 133602945179827) (lf 85766202310684) (lf 133602945179827) (lf 133602945179827)) (node (lf 9224371956382669815962) (lf 119853210615894) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657969217) (lf 765702099425329160) (lf 8657969217) (lf 8657969217))) (node (node (lf 8043618171440365453450) (lf 981897981551394894) (lf 120952453726268) (lf 8043618171440365453450)) (node (lf 135801968418983) (lf 810740299956912168) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892455) (lf 1062972117002059788) (lf 1892455) (lf 1892455)) (node (lf 3309881) (lf 765688906493804556) (lf 3309881) (lf 3309881))) (node (node (lf 1400995) (lf 810727101253926928) (lf 1400995) (lf 1400995)) (node (lf 68723839311917) (lf 94563771875372) (lf 68723839311917) (lf 68723839311917)) (node (lf 1080995317913796814) (lf 105014501081126) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3482023) (lf 81368558567444) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11476885643) (lf 107212853395484) (lf 828753594928267302) (lf 11476885643)) (node (lf 59926403915789) (lf 1080962874132037656) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412305) (lf 837769590544482358) (lf 53331750412305) (lf 53331750412305)) (node (lf 114852675792889672658288700) (lf 129755190755396) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15944596496389) (lf 131952334995502) (lf 990889780730970162) (lf 15944596496389)) (node (lf 31339638579221) (lf 837755296893321244) (lf 31339638579221) (lf 31339638579221)) (node (lf 138553297944732) (lf 105014501302310) (lf 138553297944732) (lf 138553297944732)) (node (lf 3293453) (lf 909824986230177800) (lf 3293453) (lf 3293453))) (node (node (lf 121506840682637) (lf 138551552344160) (lf 129749620490308) (lf 121506840682637)) (node (lf 66524279136297) (lf 92367030321192) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925227) (lf 105013293121556) (lf 1925227) (lf 1925227)) (node (lf 3178821) (lf 76970512121868) (lf 3178821) (lf 3178821))) (node (node (lf 8412526040113757855906) (lf 819734301314039824) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564859) (lf 1080958476622889004) (lf 1564859) (lf 1564859)) (node (lf 16443662547) (lf 945849386612178986) (lf 16443662547) (lf 16443662547)) (node (lf 3416479) (lf 8707773011286746021908) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p31757 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x77410f421b83ba086a110c1dd044109760ef825c85df078417742f383c20bca24fc413093d08660ee821886c710041b1436788020d9a17bc1e105ed0bc60f082f085eb078417a425f83be097a217c411085d10c6208843089bf142426f44db8a12136a26cc50909b1137628484dca37710448dd526b8ab649aa92dc1df24b5062e0f0818aa54b155431552a3a4920422945d28b01b94a8609c929f8f861c3e3f8870e8e3f1c7c0cd529d807a105294dc10925331f1c20a529781ce2c123dac7c90f691d663f88758a52b054c0c152938c2e4a4620a87870fc94a3e0728b04a51b1c1c3f2528b80a60872944c5ad0b66150a0adc15b239d10562048414803b14d400e821ca50f14043708510a50b0adc15c8a14a507196c27d8694a50306fc1e3927f828a05b238dc77d0e3549f632e83ba8a2b140428a527b8bae17542a152798f861fbe3f887ee95072a0c93c8a5106f6293293cc39307022d8a541c39506fe0e445414841a4f221041c9889ea4f30e541c88850a4ef026c0c44f958ad615f25ecc43f08b23e525b4c0df0efd2c16204803d020e1f1c20a4a8996d22a2256bcbd916262c141e28ad6a4eb054404a8182a4e71b8c2db8692a4e322b442f805b107549be37192090ade150a936c8ad12ae0e3c42f52658822165c2a14bd9a4ca2f9c1e38bd8a4d7010c14580a8877b0ffc1de4b69a4d60e3c1bc8b68a4d72dfc1be8c8a95132a2452c8377152d15be2b7856d0d950b5e0ec82d6a4d3100c50b8ccf24cf0acc619526587a20f7465152638cba0ef2904c6e324111bee3de86faa4c307742b5821a877f0ffc1df525f87fe19741df525d82a6061a92dc5970106097292cc6cf0c2619fa62ccc5924b23e1c21f8f9ea4b3316492c843d1f1149662218c599f263e4422a8f8095031144226843b22e9034606880d31d9529e68e18a791502315c1c98c5895030de41c08c6c94f3470c5408a7906f629ea92bc0450235495622284412305494e0eb807304991e1e3de8786a4a31574315524f81ce00ec19091e723be041a383c7bd0e0d07f602181fc840b010c10247c78f121c263b887088e2b1b841e381bf029a0fe43df87c10f8e201c3ff87c90ec21c543bc920d02da46a416880fb06da0cf2926c6d508091a6e04d80950d36014c014524b8bca4142924c0df0e011d2e039824a81bf1fdc3a540d981be068406c524783b60cc40228202a48b0ab416189e4a48702fc06b5057a0ae153c2a59186a0af41542a39056a48349048bf854d234949062a38549230148fe07b849e86a30fec1a847818dee1e0291ec557015148ee01491cb05d60d9a91cc557246f0a1491ac043015148ce03d842ca46305540a8842c8e87201c3a1522f8a02144c0b5922d8f8248ae3ff8714a453196432b85428403163c2ef40a983b60802052c0a5001e02a210ec1dd0439489e03d842ea43f489c8bf921f22e5489e9138441087e3e6a913d19708b23e3a912c22920cd3c9e78f8f2f087e3c9a911c65b09f61a5a910c1470995487e223843f1f05487603d8430a437197c24c84daa4333c7c79784591d9d485e90b917f08ae3e6a90bc45508b63e0a90acf99234211648be52138aa6162c2df52118ef2483e3e487c6a41b19540a683b0a4170ffc33292098baa1b2a0c5c60b01ee0bca0c4c189033a062a903c30d01ca0422902c56500a21072901c229240307a48ffc06123fb1ca437bc7f90ded47ee18e827d03d947e632e86caa3ef074c01b827f03d947d60e9831d04d607b28f9c09f02ea05ec0db47838f061f5e3f487d6a3e30c748f7c6750c311bbe37787e30c3147b62f585e90d9547ae304866705e947a60738108a3cf153c19081eca3cb07040cd85110e3a201c3df51e3881e17d40738496a3c304248efc72d0e0b1f6c38251dd824618cc8edc13d23b3191c8ebc7110f921fca8eac5d90bd9474e1fd81210c6a0d4c32391d18eae201c3f551cf8cb6136a0ffc55703fd46fe03d858b085e142c23a86b30d7617a434a85baa35b10442cb8083085d433633283ba81db150c2ef85fd0d9503ae07680eb036d1a6e0ba817b012a06dc07590cc8d331a64357869aa19b0774050802902ea05ec8d6479583c20cbc8df44738a1611ca3c8c7bd0f211e2e3fb87948dd31ba43c5473b8fee1cea3d4c5830b0243323c6c6ef0f511bb6376878c8e6b1fe439a47338fee1cca8e6c74f0e7b1fa439e45c583b608122e0c5c50a5217028e5c129024e00a28e4c65b02aa136a8e3c5530bd947163b088070ff50dc619380ef05e50dbe1b8838706de0e0c5b44371a38a322c1b88b7ea38b0dd41c58b62a387470c8e2838d06ea2a0a8e2d1c319160dcc54b51c3870e0dbc1c28a88a383115479651bf81de180417951bd833e069c0c351bb82a2055421851b9882246e48ae8459229546e6223844122a146de0ee801d0a6a08828d8c1a10352061a86fc355073d07a60e981e88603409c18090dea1c343848d882fb061e40aa8d8d0e905fa411a180c301209a0bf48775027a04e0c4c17d830f205d0c061808317205120e641c8953105a0acc4774839a36224041578838a1bf437c813d1b7060e0c7481351b7a07e0c0c87151b585620b1c4f150dfa062437c1859120a3670e141c3885ea1c3438481c8303223546c615882c7104546be02991ad80aa06da8d5c2b1058e27c28d4c1cd0809) (ReplayFast.packedGroup 6 0x2912937c65124dd4d960e3813ca6c718cc321536198b2201c8ba84592335300e2d285a118052c8627784f109c62c829afc4ef09e229129aec00d002e029a9adc1c507b61b541c28404943f4d6c5168477143d4d6e241847b19b14d661ff8153036d4d5e0619220a6ab054c1df51c78d5e198433291c70a85337666e8cf0a66f049499b535386564c129a8c2f9267e0c029a7c7630ee94d360e792d2a697163412d40db84b601f403c80daa6931d841d94cdd88ee337209ac135145a1204518524582a6498a09ac483090a33c2065c5010246491428a40c9828a0fe40de80cb02d20324066871d0e1e04d2065c7170e261c3c37980cb02694d1e2ac862aa68b013410853438ca21a02998d33102d92c9627784f516494d06235879d8f3a1f1299fc0ef05dd4cf6953926d0cfd20163ae8804a4df1b4c937533ba4da144a99cc4130822136299bc63706a14cd600c811a8f431c843d05333a352150a96ad2d502dd4cc638c8766a5af051432992d702dd027e020809e8993051c264532f83521372996c66504a20efa983c3ff260d4c7693692a6a61b16dc9864c7b83520372636c5b70bd92d7e636931d16be31ea607c15d07792d7e60782a90af62d7a98fc24f263d4cae811827d21b54ca63dc87c0a64f05bc992c7190ef14bae9758414a647011410153218f5e1efc28a531f85ce00a298ecc6d0562303a98dc0fb02714c6612192f7828a4bda0a8c14f02a200a297bc3d525ed4c5e3dc879aa62b054c92f5313829e043c0c253118a2a4a7c09f530f8d621ae434b530d8cba1a5a985c4212613174c23553078cc20ef4302c6050d954c1602285c4a607165412f53018cca0efa97fc6e70e4e07b297ec145078e05ba97dd1cf0316498a97cc14525ef194c1d952f58b1a0962979c09b01b14bc634092ef8fc61dd2976c14502de48ac3e0850ea5d71cc43c452e98caa108426552e781320362972d1cb06d14b8e33384dea5c316d42a152df8132024c01452dd8082028296dc0bd01b94b660ae84dca5af1a0496ac71b10054b4e05f80dca5a3053432a83b2a59f47c40b752cd817e11d2937d26f0a254b2e2b5821ca593055426e52c78352035a962c14709da4b0e32884caa5831dc440052bf82ba199c26e52bd8ef24aee9078514a57348b40b752b7a422144a95ac14502dd4ace03d80a6a563196c26e52af8e221de2956c7090e494aae042859b05214aa63c68784a52719442645285a54e49be340926d8fc61f0292ac045249f155c101524d8f9e1efa922c6f30f7d48ee2a9857ca45f066c3e952218bb211d290bc54d252548562a98f94a41319443ef52078da613cc95352038ece1b4c279920f254d47d607b860b05e947ce3f18682a3e3021406c51e78cfe151c34051bf8aa646fa8f2c1dd24dd1a6e020869aa3a701048f9471589ce1c528d4c40124752a2628091e49507070491748418062480a288c6d90a21203e2a791f0901b0e048e9480ba42e4852404c2b52509201e22392548fff196490447fd908249b23fcca8315111fde16292448fe30fdc92647e983a6493a3a5c5850e951f7e28192208f9300ec8f347bd8a9e47d23ddc03d240d07960e981e48493075c124424d83ae0932125c1d70495109e20684268a27140428944178816105a20ec40b08390d4e1fd835284230754108420f83aa083a1a7c3fb069d0a7e1fe829e83d7074c0f541e783a6079a123c1d7048d07b60e981ec85b3076416c477d87ee46a2202c3f70809125620784948833102c20c441b8816106a248c40f0921124e2078492898f140c26344cb8a06132a235c50708d51c863be87208ef71df43bd475d8efa1d720cdc7c903351c663e487188f3f1f243cf47718f921eea388c7c90e21002e3b8800a8edf1dc43b747498ee21d22398c7710e611bf63b886fc8ea71dc43a946f18f7a1bc237fc7bd0dfd1eae3de87aa8fbb1f7c3ee479d8fbe1e723aac7f10ea91ece3f887b28fc71ffc3fe47b98ffe1ee23cbc7ff0f2d1d8e3ff87628f9f201c3e746f3900e1bca3dbc8070f6d1ebe40387ae8f33201c3cc4761900e1d823abc8070ead1f6e3ed87e28edb1f6c3b6476b8fd21daa3a3c7e90e8d1e8e3fc87a28f9b1fdc3e646e78fee1b9a3d2c7f70f491ab640586ac900b203c35647d3901a1ab23e8c8090d591f3e40286ac8a4b1f3c29247cd8f9a1492392c7d30a491c8e3e8852483371c8c0cd47218e4a066a38ec72103351bce38e819a80171bcc00546f18de2002a375c6eb00151b9e373800aa3f7074c2a391fa876b0fe41da43b187f20ec21d9c3f90765133628184cc8993140c26444bb8a0a12ea25ec505097911b6283846c892f103c24b52a78a021442286c5010a19143e280850e82b714240ad5287839a4a1a93ec3ff24f9473e28491cea4cb077c932526387fe498a102c1db040907f60ed81fca4a716149295231882248c2919c411246548fe305923ea43b104490e51f78a9647da8f5c1e123d548361fc920c83ff076c0ff52278822489a902c40b2409486e284921aa19b0ffc86651c989f64722101c1db0405095e0ef825684b7077c12d425983be096226bc50909ad10ce2088432885b1044216442b882210aa1b8c1e106e111c6285847088df142c23744758a1611d21b2c40106c90da6200836886d710041b543c187fe0f021ddc3ff07750ee61ff83b8843f)) (q (ReplayFast.packedGroup 6 0x489c22f841a9bc34bac0f44ddf87fe37762cb808304bd376e38381089bb34aec3ad4dd78a660bda3c7c78d0f1d367e8fe81e89ad7141c05c819a9a6f263c1bd8992943b28ac23b8a1c8faf14c400b822086fb162c90e427f84fe377a167c017014109fe13f8de70892378a13fc27f06fa367c9d282f91bbe154401f81ed0e4e1e946f18dd71ad60b3c226844b086a34dc6f48de10b16487425f84cf1bba37942018ddb066a0c9c6f58dd90fae03a424b539f899e48726ebd3a3278e1cb43ed93a505f20df46cf803b0e5e1c1c084939f274e375c6f553a7859e4e9417c87d70c320f846ee4dd79bae4e9a9cfc37d273e367a9e3c27f06fa367c01d93a505f24e7c0f64dd786fa367c01d82cf274a0be46ef85511bae1cbc0f682b503d5375e1be8d9f274600ec9d282f90e0e375c08453bd8eb61c4409c53bb88020e8a2c0c401182a0e04538427f86fa09fc6cf42cf86fa367c167827f8b0209841be8d9f27964efc13f4dd782ce3772167c37d1b3e4e7c6eb8deb06fa367c9d282f9059e00ec0f6872f0e0e4e8c0848ddd02ce4e9e2568de68faf17dc3eb8dd8a747039c0728de51a1637626ebc37d1b3e4e9417c82cf007607b439687db0e5e1c1c39380df1bae376407285f705ae18641be8d9f00764e9417c8617020e1b3c4064dd786fa367c9d282f9059e00ec0f6872d0fb61cbc38383ff08021f5c6858ddd1bca47a43f486190c2e19c41ea880d18fd342e1ff840101ef03dc30582f699ff162c2dd47d787fe10042f785f505ee03dc6f242cf859e35aa2c0c2631bad0b3e1be8d9f274a0be46ee8581059e37641978deb0a9e342c0f6872d0fb633fc3eb4d0b86fa4e9c6cf4cff8cee12bc6f347d787fe100407782f70bde0df46cf93a5065e37ac2a782f90c310b3e6ee8581059d178e3eb85aa8007000c002824d239a0b622c0c37d1b3e098413e826b278d0fae667838119110b3e1be8d9f1a1600c46ee93a505f233fc1ff81b307ea068c200823303ca1cac3a383eb1a6e03540668a0513fe279416783ad0b9e264c50b863526d21b5c40243eba74a0be41be8d9f1a1600c411981e50e5a1db4393873b1bba06cc0d180410b02375c1d483eb24a605846f0807b01ba02822c0cddd27464e9417c837d1b3e342c018823303ca1cac3eb83ff051201e46f4825f0a96160429885290bc64ef49dd8b6aa77b16ac2f0857ca7770f5433c8ab50302379a2f1c37d1b3e37a42a593a505f2342c018823303ca1cac3eb8ddd0d7e1adc2008241066a37ac34986751532334c64685ab0bc620329d1c3ff179e4f2c9d1437d86fa4ef49dd437d86fa4f249e58dd7279a4f3c1be93bd1bb610045e0838117cd4f3e1be93c92796375c1328ddca79b0ffc5458a71048a298a9e5c3ff27594f266ee837d1a6e4f249de8ddb0366068c68580d5080603344e853c9850209b49e34bcb97ce0de45e553bd86fa4e941998325066237746f58dd91ad64ef469b8ddf02ca17dc07293a505f21eec38080df05b211641d493c79bd24efc6eb53bd847e4ef29dfc3ff25e94ef6021923d06fb4e9435f83ff0d6e07bc0fd837d246e49ac6eb8de91bba4ef46ed8333064a37ac3498dd90cea0ea45b98c27055232929dec37d1bba4e940fd81ef246e375c93583ff08064efc1968dd907524ef45b553bf9bba100c6f486bf0d6e37ac349867517024ef611b8d0a86fb4e940f793bd277e0df46ee53c58bee03949e182d70ea2037c38387e1020e0e4c30b53c386f60de4083928d0c2d0df66ed8d6b1a6e068c0d5840102ca100c0c18ab515f20df451e53bfa77a35ac69b93a503de1afc1ff81a303560ccc1928ddd030637ac6ec816527862ad457f8adf07520ab46eb8b11050e49cc9df8de8a78737749d281ef07fe4f0c1438dd707522acc1548adca78737ac6ee86bf0d6e37a4349867527832ba41548ac2a77f19d458a53bda74a37741958dd90662376c19b83ff0802100c9de93bf050e375c1d48c7f06fa2a2a9dfcddd1bb637ac35f86b7080237a43498675191a0df454c53bda74a37741958dd9066e37ac0f786bf07fe1adc5b583a91bae0a1c6f486930cea2e029ddcddd0806376a9dccc6b055e30329dbc60105e14ed62ad828b04094ece1e38c628b030ffc2bf858104be020c6f053b188020e7a9d7caef15da0f2457b53ad80f2095a9d5c04f08394ea601d810723be07aa9d3c03f1bbd4e96200839f14f2376a13fcde904fe34da9d1c3a91bad4e861ff840105e20bbc295801104054e7e2a88ddea73b4e741bb837d14f54e76525837916b14e6e1ed87f0a7330fe432987cea72f1d5c3b946058c1218129cac6530d014e4e7eb9141064240e29c8c03b03c94e3e04381bd02dd4c2605c93088a4b1e34292538d8c66048c25e5341839602bc9a08514a3b318cc09186d9038e476409c538b82ba199c26d533d8da64cf29c4c0bb017a00a29c3c1450ca60ec29c2c63b06d54e0e271842108ee46529c0c637024a0d4a97cc3e9048a4be29bfc4f302dd4df6091863309754dee82582331e314de6168860f06811ab62f387dd0d594dde27992d6a6eb154420a52d787aa4b5a9b9c51526d21d763ae87caa6e3472c01482dd06cd4dbe17083bca6db01e4053536b8382051c27392b9a5724a9a9b4c381024218d41a95349828a0f54329934889931944264536789ca13cc5684a4589ca) (ReplayFast.packedGroup 6 0xfc6808d2f00e235841fa8d8f1a7d01c602e82cb1a0234bc6858d5101ce33e401f83ff08020c842fa879503d601c4397872d0e0e1f6c08381090c2e18640dd8eb69a0334046814d8f9bc24eda680c03f1b1e1e546808deaa777005c0514deb8f2a00fc6f08dea9bcf004400f80a09bc30ffc20082f9062a0bc43008e3a9b1f10041d18223007e10046f3839e9a0700fc2048d0b04fe07541ff84011b1e4fcc6ba83f51b3217d46f082f705e2038417c8d7b2776088c0f58d030e4e1cb402687a50dce1f6c24b880f097e10946ca837d1b0d378629c92691ade00fc13f822504c637829f9c03f04fe089c6bd830f1bd54fc60d181ab27df12b40c24d8b81c2362a75bc38107263adc1ea8c7e9d6f183c68582d107fe10041c0839318fe051425a84e102de1c4c3b083b1270e17cc30c4d01864237aa038c32100e207aa3cac22504fd0fd61ff84010c020ca4178405d8596342c168827f1a02351c7398d7f00763adc3ca93ef00ba4f8c038c5f501ce103c13f81d507ea1c9c397872d0f4a1c1c3ed8495092e47a408386170c3218cc091865109da051c0dd86cf0c8e47743f9804d0ee2066c373807109950176063803b00ba09fa9f7c0c705a23adc01d827f1bca3a141948e2900bb089c0f5872f0df6345c026813300b93ade17c83211bc91e5601d8d0b1ce6039c13f83ff080208943ca826103d21cbc3838eb71bea01e49348e3f0a720c6c17b80110142058408451ef8bea47ba75bc27f044a00ec6858e730f2a09840f4872d0fb61cbc38387270f4a1cec07381e303aa090c14b874b1cce3adc19085f523d2186424b81610cd212fc27684ff1cf13ade03d8d0b0d7e0ffc0d584011d0a180414782f706fa004426d84f901411e5613f8225279637d4131829713922cb45d282c70af62eb2165c1e304fe0ffc2008795279e4cfc29c852b05f20c9c75b8d471c5238fc0209269044e37d413581e70e4e1cac39d874724d237d471f827f0596031c9f6c29708060b22165d2691bea38fc9f692691bea38fc13f81d50d6e0a5c201828f0e960b2c73385e106fa01ec2dd928301414fb613f93eb852e4fa62018ba4a7c708940f5458184fe100c14b8580a76f089c6f542cb852e0b2a934c3ff1bc53ade20083ff267e0c9c17c803f1bd609fc11382291a21379e17c8dea9baf0a5c5a44cfd852e37d23f4c3ff0b1a378a394c01f05ed1be615282bb18611ab669c8ddf1a990eb615982c714e10d26073810685fb0de45d0427f84fe1004930823b27c61fa437c872905fa00fc0198d0685fb10042b58221002e0034930823b05fa37442aa87951b4a36b417d840306920eb406380a103021ab21d6c4010ad608840068017075a1f5e0d181b301b91ab620091b703ba1afc0d58dcb08aa10f46e68dbb06fa162c26d85ff0a850eb6050811713ed0d262018d0719fa0ffc0d983f50346100406a93ef1a6627fc4f28a05069215ec1d68459089a49a450a86d70b9e1ab217ec7d705f20c3c17e8de71c191f5e2a884011bae4982394c6f90fd212c474246f9a7c610042b5822100924984111823b0df236c468b8d7f006204cc18a80630dee1ca40f2826104c61f5c6fa4d8b81ce3ada37cc40124c215ac110804904461be42a8803f276e340c9f481eb0e5e1bec6c553e985f20bf46f38d70a76f00fc2a883151bd53ade1ff84011a160bdc3008eb68df310049308223047636dc6838d67006604cc9db86f90e0a4f9c08382f905fe379c6d253e781ca039c6d28d0b1b891fa69f184010ad6088400b8049001a4984111823b27d21fa42a693e71b6e341c6b3803302664f6c9db53e78a9a0c5c01f81eb0e5e1bec9f593e70266362e03080d31b154fae2a6803f062e07ac39786fb00c64f9a3f4cdb11a2e35fc2a78317006204cc0f5872f0e0e1bec02e80c7019a351c05180a104c205843f481031ce603946858e12a7d34f8c200856b0442005c024800d24c2088c11d93e91b62345c2a78317006207ac39786fb27d6018406380cd1a8e060405053eb8a9e345c018831703d61cb43b687db1cf20c5c2a793ed1c7e09c49f553ed9cf213d430c84a50bea39ca9f4c4010ad6088400b8049001a4984111823d04764fa42a693e7006610549ee8789018e1cc43b793ed27de0c5c0f553ef819a34ca9f6c60f07fe100405180a104c205840f493511b5a372c9f5c4030cee0fca9f3c54d27ce341a9f4c54d080215ac110801700920034930822304764fa40c080a70142098406393dd2746341a9eec03327b94fa62a693e91a0e34cc01980cd27b94fa62a693e7862e47f29f2c295051a163412f53e38802498411e8e290802498411e8d11047636a401f82230ad60884024855127ca07a49f1872ea7cb098413187d71bdd4f8e37d806101a638ba9f0c38107262f029efcb9f055e2ed219bc55d066e17129eec06127b71bf43c484148faf0ffc20082590fae095a9ecc287277d4f5e3ac871ca7ab2cb41578b34a7a714c42dd53d186860cec9e7c3ff080203bc17b53c982464d8c9e3d1d702714e762c5922696af4e745ab53b7809e018a9d3c5390c554e9617d8daca74700fc6f052bb88020e726ebc2231bd508661ff84010432086c00c8dd6a3fb00fc6f5d2eb03d537a6027813300c5379e1ff840105e20bbc2998019044137961ff84011d0a4edc7094de380f2097a22fc5310abe))) (q (q (ReplayFast.packedGroup 6 0xf8460f42cb88aa0b2a260c3ff0802315462b83c715d501c66d2827f068e34cc35f81ab00e2146c2a4854d1b9a37449d287230e7e1f9c6b384ab1b8a12cc0748dcb09b60b5c1be87511b761eac26084968fcf039401e810724920b5a39fc7e91b4209fc1a383ff08020e4c39f8c7e8e471fa46d087230e7f0ea46d6472387fe1004640458186da0cea038cda500e24e946b385810c2b03a42528dc480c71e0403145819ace34cc6df861504fe0d1c2fb82d70ea2037c3d587e10b0211242258435092e372c6e68dbb1b8a133c1be4615896237422c0c61909d212bc6e540719b4a09fc1a3827f04560db410384011a0e09040998a4c80bb017430a8db11a6629bc0388dd1065e0fd46d48dad0b0236849f8827f07fe0a5c2018c1f15be0f543138c3480e3017430a8d331b6201c430bcda10b03377c3f48dbb087e3732038c05d1a1618546e285f500e234cc53782f91b6216049e78d6707fe100417b80e10e46186430b86cf007a09fc35f81ab0e7e1f9c6e6837d097e136c24b84e10f5a1c24084810703764b5c6d683e1052e307a3f3c05d1a1618546e280711a6629bc17c8db10b024f3c6b3872323de36b239fcdc50bea1c8c30c803d0d7e06ac26f873f0f0a105239fc669007a1c143c68109092e058427684ff1b951c8e01e92908b03342c6e285f505f214e49348da10e4637342c0873f0c321f843d28497097e48746dd80730b0a318c1328dac8e7f14e49348da105ca14fc295827f07fe19a42e182971b5a19dc6e5873f00e636ec1be87e707920f8427c8adc8fcf0ffc60f83d509f22b7a39fc27f052e098417c840903c207541ff873f183e0f5456f8181012a02746b38029007a042402487498dce1c0239fc27f052e0be420183c907c236a412383270e7e359c383803d021116063918dcd1a16001c9f38d67064e36a46d6853924d236846e285f505f209943a485810c2d1d263f387490fc201049348da104fe1afc0d58c630b0a36ec03d837d09b6060405080c719f308ac9f64c638e7649a46d08c6304fd1c8e29c92691b42342c6e285f505f209fc2c18723000e36b433a826f0c321f8439d8c63852e092a391c53924d236842c18d0b1b8a17d439187ab18c6125a537cd0b07fe1004177933f05e2007c3008a6e8e47102413f81d50e4615946db4c63897e10fc90e8dba94df0ffc29c825f1b4237446b3827f1b5a0c7c14b83ff180e302425a83c9078e304427e8ada8c2b09fc1ff84011b16340467c82ef05e24e8400f853904be18546cc8e051cba0a5c48d823f1c75246e1888d0e8c2b362c6808a6f19f210041ff82f10a720bbc00f825f1a2635842f780e10b3601c468586bf0d6e1a4c30a8df51bfa318c6f84615863209fc2c186150cea38fc14b803d0632100460293c31811185613f81d5080230446378c5b123608341bd87cd0fc218526b0c59b04fe1afc35b8d6f0d2635ec1898d8e9a2733e49d08d8b1a2608fc6ba4d1387fe100467c82ef05e214e400f825f01c24e84537859b1a0201c4685827f0d7e1adc6898df50d26358471f4d8f8cea0a5c6084d138b3609fc35f86b70d26344c7268dfd1ac30a5c18f86751821344e2cd86bf0d6e1a4c631823f1c49318e01e83ff063e19d48f78c6318de1f941e38dda99f329bc6c580711a160be41928cf91a2638a46ba8e311c4a00f494891ee9a2733e45378d011b1601c46858d131a8e38fc6f58de51be9344e6898d2f1af637ac6f28d6e9a271adc2cd86bf0d260be46b08d1301ce17d401e81a30356350c0c191ef0fc21f943d28707092e47a425f816709fe355a689c27f1bd6344c6f886750456100c13c8be903de2e02689c0e70bea00f417c827f045609a414b8d8f2786344c5d24d8f88022d140f78ba09ac335447268deb1bca37f267cc3251a02358472e8e3b1bd637947024a6f9a0201745378cf89a030ffc2008601065a0bc2537cd8b1a0229bc6ca8d5b1b1e38dc18c8de11cae37ac6f28e029bd70a149e54de5880609fc11582971a2614726f0c27f07fe1004178853924d2380c72b82971a1f100c6044a6f9b1601c45378d0f1a7e363e192823f2741362e1ff840106564cfa687cd2f06324f6469c827f1a86343c115829708063024689c1ef1691343e9ec851d1a7129be9ec855b1a160a2c9da935305f20c945378d6f1bfa37bc01e80e71a26041c0998d0e9a27039c2fa87010f4a125c25f837d1bee10d46fc4a6f8516183c13f83ff14de38941328297174a2e8c25a83c9078e2ec427e8ac494df4ed417c828b1b1635ec726803d0bea039c6bd827f08020a5c6898133279a4f0c5374d8b85161472681c133160934066a38e7f27b20a2c9da8df5064a38fc714851d8f2a09fa038c05d04fe01c42a685471b62351c73f93b5064a4f641458e3f1c521e546fa407180ba342c1ff840100e2152467c860105ee0bc4196832f01c2371428e8d6699f309fc6e88d611d8a4ed419293d90516397471d8e050f2b09949f5451d807a152428d851d04fe07541ff84010c020bc417c832d1b5a34cc6e687e91b421e5438087a5092e12fc1be8dbb00e61b9c0268d068f2b04240b382cb895a372a038c2d11b6237941968e8480bb0b4413f805d0aa2153c2a58d471bca3a1473f82f906520cbc3f48e291c7e35fc6fa82270076362c13593910e5e1c1c08381331a2d017613f82cb00ba) (ReplayFast.packedGroup 6 0xb62a06d40d04f209dc7ab540d9ea209ec825540b97020fa455a540981ca4d4aa03c2c117c950161dd83bd00fe096a862d0c504f2099486d50c5a2c209a4862469b83ba1a6a3f4c0370fd14f1618c93c4a623071c98851c78d76471a065c1c7019546a629f91a8a3df0c7c8f742cd8a8e0b32937c4e524dd4d0623f9340a6ff07049bf53f38ace4fca42bc1c110ad4ec627393b09a5f0ffc6974d6b87fa35aa985c0b926154ba60a692e88a23140428854038db220329f8c12927e14aee19892baa70f0f549c3474b83ae1d2a3e4c1d30f911df6370877ca39302fc910493d8a124722445d403280a24f41e3888aa80b0f241f08874a80724a44ac83d510f15006138826321894ffe9ff82a30552223a9ffc89d054223029fec4cf08614fee2b385690d950d4631a8350a7f3155c12053f782aa136a9fac6c10d76183493d53f38b0e154c2a153f184260da29f7c1cf017a06da9f6d3ed06120c8488653eda00e0c2c7e453eb8a1602fc0db53e7838a04e242bc4e7254d215642a88570a854f8e0df81c9038a26129ecd3d908aa10fc8ad53d9a29e110c8a553cd87860f1c57944d38bb6150a040c08109a610c212ec07904b94f0e35986bb0d214ec60a393b0a76f07040b653b1838205ba97ec1bf25f94e961bd837915514e8636c9362a6a717dc16b53218db2071c990937ca3c31804315403b807647840f552c78aba0ccc11c8202a55f1b649b5528d88f22e12934c00d043937a60178de8a4930c7c92451df84720c941aa839c820f477c083524982ce19dc6e8523f81a64f72083c03b020d47e639986f49d8b16341448eb780f2096a759c2711c8539e61c28e738272393695784049c6f045c0524e3189c633ba70dc2970491380e00f811a908301344204dfd81de046a6fcc4611bb536262208d888f431e842354df781de0bd26f0c55b050e4d4a2dec58d0b790cbe30080ef065e0bd2135c55104d5377e284850b2465376e0288565083537462fa8aa323d1372e2a692909b8b071c6dfc6d91b774a9c6dbd2790c8d11a630c816108d1369609181c70da64a8495346ef8dde1e126d0c54d1609367e284850b0973020c2cb8432896f180417a44698cd213fa233c4b9096e11a4233922e953b12b434940b789022a72059c0b3016e1b9a6ccc7ef0c8d36562848d6095570dac1cf4aa3a51a186251fca3f15562a8c2798aa49557139c2768aaa866f011419b4d939b3e019a6c7c297041d355628480e101ce03946aa8d3d0c16127a6c3c0ef24ad359e2fb80e5082a1dfc3c4878501be1c246c94d61882648fa6adc5090a16355e2c5842a9aa31b4c3414d3b8cce05741df4a4589de190c93c92a6947f28fc5228a409a5f1b8c8fc4c63833a4b1a62dc2610b853156028820e8fd347848fb47d98cb6135a3d5c58d0b7d14662c5842e85ab165c21842cd863e47bc0b287e50e0e47a2165c6250d2509ae01f81ec849f093c0ac83b88493083c16687470e6d082e00f80a680e301c402e8249007e15443f4820b1a7634bc6a18c63061203940f687270e5e1cc406f87070212059c16a8d5705b2129c2fc8d508417316c1058303061235ea105cc5b0aa200fc1058d7b0fb20394393872f0f4a1c1c08484a3095a39346ad8e528417316c2a8803f04fe10043ec87270e5e1e94383820b18aa0d1c13580e502120e7c6b0426b84fe0ffc165420b807e15443ec872f0e0e1c9c39d873118b6082c3d58d6f04d60ea49298d870d7e06ac25184ad09b60df428c420b8c4e037c20480e50212059c25684a31d6617e416c82d707520f541e38e01041630d262dc551007e35c4706831b0fb21cbc3838d6702ce363a62ac3ff034606ac2008c548fd3154401f87e91b2931562608c5518ae061427e83c918b5365697587d885971eac1658d6e9b271f6c16c87bb07aa18626c7c4ad1c39359e08480e70946386a6b0c4a3095a38c471a8d5b89d61c9269cc6db080a34ce30a86429a1719ac33787cf15d71fac32347e99a1635c41908e208a33364c22a8d94849301c402e8d471c2609fc6bf8aeb068e38a40728309007638fc69987d90a32146c2a58e7f0fd237d413583a927220b64104874f0e7a0922699ce3f1c2635fc07283090076100439787070212059c73c84ad06820e7a575c27f044a0394184803b1a663a1471f8d3915d6079269cc0e50e4e1cbc06f870705ae04242fc81671ce6129c73c4d338a9e17dc0f582d71a27037c3934d0f887e356a685c30b06123662392c0e90bf2125a356cd6b0fa50b561d486ad1a720394204840102ce0f541e38d57087e356c3478c8d186a0b54105c27f03aa0ffc106820b0e4a1b9c2bf8c8180d2097a631c26104d609f469c93bf1ab52bae130826b14df4f2c6fa4007800e0b62526c58b0b851f669f1827e8f57377c3f48d87087e365230bc3c9176918563bd87f485970ea430a407180ba36c469980711b520b2c9d84615852e301a165cda50596359c30a86168e7f1f6c3ec46159b520cd46e8854d05f236b430a83a90bee0b643a8874f01be1eac39e87e10c3219a433a86771b9a372c0c0873f24a636ec1be84bf099e125c6e242cb9b4a068c0d580fb06824fbc165475385b21d4c392476981be1da239fc3ff0e7e2c1c1ef8afe8e7f0ffc1ee83e919491c8e1f08bda859736b4313827f07fe0b2c6e687e91b420ea414b8c2715ba)) (q (ReplayFast.packedGroup 6 0x23242a14aeb91a6235c2a144bb85be0d9a092c637024a1aec36087b30eb212ea34fc61d0d2919263d78aea897712ec99b848b05a21832322c6490d3e1912a74c6330c8d532ea748b3a93b7276c1578bae93af532c4eb5507884230b2a82d4d7054a30ba99dc6d32a09031606281b68d071b640e582bb186a13bc99d8682aa0b13bc28646418f861f043f787e30c81540e24194c6a763070428787c1011a48ac9d8550180fa096aa7fcbe317ba2f840e3949f29fb1e7498554fba9f653f415182a1170153f661a82b516a953ee5d88b4105522fa298bd2e9262e4c2a5dccbb726162ee28f9c6cf07be07148f994f4a9f3003400b81cf014d53c6a7c82a129e153e661782b5169d53de5af8c0929eb0f7c1c987f0a63b4c749ca52bd87264af2a46c08d291953cea7982b5054229c2a79ca4905462942a78c2a316f553bea7782b5054230caa77cb5305462dfaa76c38d07262d62a75cb3f17ce0aa45d754e997560aa45f154e789d213bc5fb54818aee5202a72c64f041a1d4aa20c6cf26b60f6c30991f294bf51041c9838714bd538e1f08ad2a9bb0aa45d554dba9ba0aa4a6d54e1948e0aa452e54df8d9e13bc0e3933d0d462912a6ecb3b08ee2cdaa6dcba708ee2eaaa6cc4771419535e50982a313d953564c582a31325534e5d28b9f07264af41e483e117462b140a983bd05a20b6ca4b8ba089f713ec96454d197ba0abc5d354cf97620abc5f454cd94ba0abc53154cb97c60abc5d554c993ce11dc4f654c793a611dc4eb54c5a78e190aa61c48308f630e2341c6d907ca16a430984ef0d0552f61c686d92979527e36c8514a7ab04041c686d9293e4a8215bc2b727aa530c15a82a113c9530e4e882a913914f5615b89b113660a8c4dd42b7a7aa0adc16082ab17494f569ea82bb054a2d22a60c4dd297f128426f4d5183761b3c279931d1aa148b691692b4a97b0f8c988c1c70a2a1f04915810125424c440c980cd02d152ee91692a6a7db4fb48348fa9061a40aaa5ccbbb0c262ff239cc73918a952de09086d726ca52d638887f3287d52ce16d8340a9630e4c1bc8c96a95f300456a94ad89e60f8490854ab89fa1a52a54c3990685529e0e39482a94b0deca1f54a381f612d2a50c2db24c5527e0c98a82a93b13c495a549ba4c652660d3836aa92f04841a846eb80c21bdc37552b583820f4495a549587ae513295bc6e1256e1df2a49c7730ef952460e39372a91f1b7428a5381824204e26eccdd9270152360808170a917298c52e82b114d15226a4482a7057a29c2a44ca95054629d2a43c0eb0255521631a83810c8d520e36e85e70a29364e0188d92a90315e40b94e4d838a04041ec8e4d027547ce8f98774a8ff18d409091da8cf319e433a9144a8fb0f64908547b97c651e61588baaa8ef2e941c98a5ca8eb1b64a39c13d23ae190a5d6cbad055e2f92a38c6d71019511e15f9446a86f09d413190c6a8571aec3598696a80f0afca23942b17c9178e2f1872a98ab159462a49f5837e1f161f087f0831b051c96a934282e70ae43e2417182e206340b947178c261b4438b87190fde2004320d2590d461902165c4e10d2d063e32887d0827f1aec35982ca827704fc0c7813a931f064c0b64809901250dc59e940713b11be637c89f5131a0dd44c749f587020e344fa46f994062d7c1b98998857f1be415e82bf054e2792a12d42528e2518aa12c2bd054e5092a38d47105460e1c6275471952a0e346675425a84a29c41c68c08970f2e1c23b8b92a8df0e5454a543994ae2df41bc8b669dbb08dc1158edc9eaf01ec0514809a872202415e82bf13753d4e7a99055089a3d5aa30d06704f63d5215cc2b928c151b66648477196151ae0ae83c0a0bf417c8309055087a41aaa30d46116fa0a8c5a853978db607149cb5469838a3662a33ca9524222a9aa32ccc905463122a31cc6b05463032a2fc1c728bd1be637c8a15054627baa2fc63502421b64a2f5461856a0a846185439a87220244e1545f8a2a1f0ca2ec70f0eb21fbc1a88139061a190aa2dc6cf0c26190aa2cc6cf28af18d4090922ea40b1b640e385148f2311dc95e47398e721e44902545594c60ac452e5453809e4f729cbd369272e1012a28c37b14c136662028d990eed4af60e292bca89f0404950d2a10a2951360e692bca89703bc1795449835e0352908d28724221df295ec6e1257a1df2926d2a70caa4932a23d44705660ac44e85447974a0b1c4e454458842466aa21cdb70a2951065da838d14c550fe31a8646a0bf417c8298443209d417e21f845520bd50f65f482b1176150ee0ae84dea8730aec15b8b7ca86f50dc4e882c3136150de16282c716692cb693c851493bb054c1de47dd93ba0f244e747c58f8a2cf45f282a917591f16a1b82c305622cb22f3c7c50fba179aa1bcb35055a2e92a1ac39314fd50ce6678c6b071a2a52a18ccd1199e184c635542f96fa2e641c98a56a85b0f6c600542b93b20abc5d654298c260e1c8905427a84a333a15cc2bd054e0ae45a45425857a0a9c61946178c2e2f6ea1283db07862f6aa12cbcf079e2fa2a11cbe728430ac45d7541f966a2d041e48b32a83b073c06e4f538896114c7a9541b80f2028aa0ccac505622b32a0bd187233a11047d05415877e4d540ac80a68c2f2efc30b8bb2a827073c0c15411807a17dc90b48058ca62012a07c5f701ca) (q (ReplayFast.packedGroup 6 0x2b425e6c6d9038e2b34a6784f313112ede36c8bb7179a2efc5f48ad917eb04847394bb78db2071c5db94ad15922b1c31a85dc88db0754a4086bb17ea524408b9541299a17542eb94d329f611b41cc82df0c420cf2a69c6c129b61aecaa086d9038e14042e389d529a622fc1e488cb0efa18cc9cc8772a9b722c4a9d839927fd534e35d9541022e5204360927b05be1884306849929a20f2419e8ba307320aa459954d1a9ce48424eac6d90a02171c2778bcf254e27543df54cd97ca30045eb83c9295f13bc908549183aa4f1c9ef81d517ea4f1c2ec94812922515430b92bd292715eca6d5491976a51545ed8738a88f0d9c1b2812904394f1e5f28c01177a0f6c39c4bf5815e07545d68bf5278e4f7e2bd94faa78f52043609279295a2b144348867055249ec5578399097627360cf89cca4f31b640e386bb0d8223044628acd24f613cc16f8621254e18343e18bdf09161ecc9be4bf58db249e45df8be915b239cc0918bf4a4f31b640e38bb7295a2b1c2ee8633159d34ce1749404976f1b645da952f15992eb6a578be493b74e64a4949d982a654fa4ead47b17bd274ea9f83bb13a3056412d49cf8da60404a2349cd835e03724e5c101278d272645d88b924f526263e192a6918711dc5db481f91860daa3eec4130822135c46747398c26537a236c8e111c6150a057c1d52902275c4ed898913aa02bc4ec89d10bb20e4c23689cd298e13122eec39326b6184c69944c5838e527c93c954288db1764a8189c90bb2274c05c8393103a207c93d83fd0d761acc360944d08da26744e7945513961f7430f94aa88db0e4ca2683d902c6272c08e84ba815f276c4c489d513ae071c15b822303aa52042e38bad0bb25344057847f293e1f0c3df87ef0f3211b42628bcb0e72550c1578bc0898b26244eb81c703aa2eb42ec94d108fe527c3df86d90b8e4d0420f80af0a02520435d86c12a7617741c98a5f174a23141fe927b097604740d386f317be4c8424584c52a151776360953b1312275c0e381d5175a1764a68847f293e1f0c3ac86d929021aec2ee93df055e22cc5cf94d3176249ec25d82df0c3e047419e80fb25414f7e360953b038e527c3e187ef0d7623145da927b05be2f7c99093a10916543a4c4d4cd1311276e4ed8be693ab275c15b81d529024f7c4ec881f103a27442ec927b29222734a63951f13a9058e36c81c70a02527ca2692a10f7e058c37954918bb20e644e59511133a273ca4855118bb20f64a48d5032579273e1e19455139d4f7e4eb86d9038e0db415b822303aa52042e38bad0bb25344057847f293e1f0c3df879908da4f7c39c82af299d1ce60e3949f0f861b6445988b1174249eca4895110e71533e46088c5178249eca888bdea7bf0db415b839927be17764eb85dd2a8a07545d685d929a211fca409455299e0abca2683c31745533e0ea8bad29021aec35988c1118a49ecaa394cf0d3f13f434f554783aa2eb40e385d929a211fca4f87c30fde1b64309936317bd548e5d183c3174951562ea86bb02a64d541de81df04b60ba4a9145dd83aa2eb42ec86d9038e0404a2a83d917ba11fc2ee8bdeaa8b2b341578ac4aa871b64a1f553f8baa1aec1de83bf03c20b8c12d9523804649eaa2ad503262150f6367943c83ab0754a2a54b581f605aaa3dc633273150f60e0952ea6e714ec2ef529f8d764d54a9e818297534a7c95348c3834e0f020eacba928462f2ca94947b0c6a1b5c2f094810d761acc0e381d5287a1204a4f87c30fde190c30795228c9b071c09086d7020252d409c41d5838e140431a812107f61b5c35d85c70902527ca2f92a126e61f0c3df81d50eb21fbc9cc87cf06a2534c321864d0c9e0394158820d0c22230c3a940fd838e140431a812107f61b5ca9784f3254e1f0c3df870f0eb24e643e7813906a24da432680fd005e0b6402680610df61d42a94cba105622f02a23c4f32a615066020811a97535064a1185e1290251eca23953f0d765504a94947b038e1b5c24085150f7e14042e393990c662ea2aa0c1532a6f0b6c1de5447838e508c36b94190bc2120428a87c30fde520435d86b314be511c27e8ba92742183ca908690a88f5494a1186d7287a184c9b18ba8a8335064a11947b288e54daa9fd43d2a6b189ca995447a88e50f43139534aa7707740f08364a88f17840b983990a0206ec36b94470d76171c36084f3254e1efc3b0953b06ce2ea40d3819f035e18cc9cc952901aa0f04a9ec5911d6d54ee16882db270e54a2a9bd41903761b5c52f9525020254dc30793c9175154e693c8644aa6f1b5ca0c81bb14be5494a97943d2a6b1784a4095338d761acca91552f87ce54baa98c1bb254e1f0c3e0870f2456263e4c78138aa5f13cc30986418c824a9aa96c14109bd2ea65d482b117bd54ae2b3857caa532f3c1588ba2a6634e1c1ea81452661549e1588ac4aa4b2ed41588b9eaa471a4ca90c5870b7d177609192a089a7177426954478bc2511aa8fc1cd0dc20dec28a95110f85547617183bcaa372b541f08c00aa330e14739551787ce2b32a8ac49927ed544e8eb93e69ce7071473955118fde04943079362916f22dc45a8542a89f04840e38373289d39ce08083d91ce5543e307860caa1b1aec3598692aa17137c5f04bcba7c22f2a305c1e10826182c2a14845908621142a148df91ba237c2a15509918e) (ReplayFast.packedGroup 6 0x71c2ec94d909e20234916949e98ff176450686c10d921b1c3ff86bb187e269c56884fd08564e0c5084c3f871a083636c820c981f303c4f882bb1865303e15282a3142d190630986d90c812fd624c93f497e3139c0a38a8897ab13cc36c92af04f64d0a5e9c413271625da5e8c42f09ad132693d93f5091612649be84c9187d2f360908635038e184ca2f80d328e92f1627994bb26fd168e05785e10b4652045e2953528492f1605782a7057a2f1456f8c33185e071c2f085a3290213f4a9093c30902183ca4787c30fde4e846154bc5815e0af41538c33185e168c2f09481178a54d46044bc58dae08361f1810104192f0e2c882588b4702bc15382bd0b8e30bc61a85a317731204a534bb7a90254824e5c1bb13952ece5d9827904ca42f25d9d0b504d2447a5d6c26920352a0e2788a8293bb0b8c4ee4ad189f2545207ec0fd296d2b2e35d86c1190a31fc24c8ac985c61832262c3810989276e090863528b92756a4f89d38c6636da4e4c4e1096926761548b9e931f1aec36082df06ca183411d84a5067d24f677788d78466404a46ac1bf07b2101245bc68f0b85207e0ee81db04811f760e5847f0a291df61c3947c8ed314cc29c85de8eab1a8c3f1925882c704041ec81bb02c6101238fd545133913365ee842117c107562ea86bb05c6274a0b1c7770ef21c3c38c898e828718d409083fd0d9e06ec3ab86f30f9e4da41a8814329c902be0ea80af14d2298c2bd94e0815f07540578bff0af653aa092c38516bd02be0ea94810d761acc09280af17f22f8c5d588d311ae532c93d81630d3e2b4a263c421029a195490687690999058e2ec8beb0172234c46b927b038a0e4c36d83f70d761acc0b18bbb0c3e1d545e381210d2a17645f5850711ae234c27084f717ee051c210871f0e3a1ee43ac84c706a21da624582d127e91d5646988d724f6187c2ec8beb0d820e6416f84bb27ea069c5f8848b0932498c9be8bf717aa1ec427587b925d1058e2ec8beb038a0f6408084050ef21c643cf81630282051c5fb83f189ee486a0b1c16d02d211442229308815f049435d86b302c602bc31394aa831f1da41f840af82c60494057948114be063c3aa85d50bae1f743be88d5103e187445b945f1391207e2ec85d5039e1acc941881f01b64c5246ac5d929251f76092816314be063c3aa85d70bb21754a4086bb0d6613f446a861d116e1f741e194550d2e22f445f928891ab13f4468c6bb0d661a5240fc1c7293e1efc3cc881f17722e7a40fd52307862f4c4658bd08eab520435d86b32a4211b627e8696831f0754a408ba517ca230446285d924f62f743aa893d08d9058e09280af031e058c5e5881f0c4e176436c81c70d761acc34a84e109ee4a9c3e187bf0fde1e64a1f8ba117862f14465c477261522ee1718c0e900b13c4953416383aa520435d86b30d82536c402881f0c4e058c16f860d0d2a12a419e8341073222ce91a80d882c7175c2ec85d507260fdca84927b116621a405c84771196048c0b1481fa90254d2402c6bb0d822e945f288c524f6187c16f860d0eab17645ee849908db11dca7f418f8db204940ea94810d921aec36386b30d82297c0c7846d0eaa1df4402861d23da1a4a402c5d70baa22dc40f88048efb1b64a40877d24221ddc27087ef1176183c30e86430c6a272245dc6c90d761b1c36091ed278520162eb85d5116e272493d81211ce6219a3aacad5177a2fd45e4446d97ca2ed45e085d928be11dc5ee418f94be1b6409281d52902063c23688050eaa193e3278ac7078e2eca3aac5d70baa1aec69988b70eaa207e1ec8868900b175c2ec85d50d761acc90884e10d2a18743eec7912a111d5636486bb0d8e1b0493d91e503be078440f464f87b20f0c565446d95aa2ef41ec832389e248420c7c6bb17ca23044628bb5159a175493d8101031e08362789530831f0f346998bce824b0754a4085c7024a2fe45f188d311ae532c5fe85d50bb21b6c1c981c524f62fac283818f041a27645ea83c9080a1dcc9cc863317e108365fe8be317764d6c3bb87ef29720e4c36d936317e1063e28385ef17c607141c986db07ee2ff45d588d111aa1aec2e38ad307c210143bb87790ee61d643f78743031e0be41918bc7024218d49cb83511ad64e643e7820d0286193c3a986110c850c8e05c86bb0b8e1b041cc82df09760d9408e81a7040e35ac14f814504860f045ea418f97c61b6c1c981c517fa2b4c1f084050ef21c643bb8755177652e4080832305a2063ca028bd4831f13d4940412583aa520435d81c7024a0e4c9f08a5f17ca2fa493c954113a9049605781d508da04940e7818f022e2624a6693df039e045c4c4948103aa1f7436c85010b8e2b2440288bb13b622fa564c6d90a0222e445e89db8c6a0f244ed480583aa073c08b8989299a52043ee880507922e8c154857b283d26260a9929e8fbb1b640e38be517d2533c2778988831f02bc092846d03aa0e7c9e393df03aa4f1c2ec818f29021aec56486172422138427287dd100a076c0f08541116a2b3e3158300959307549e385d5039e1aec06d9354900b1aec93d921129a21384a8a418f97ba2ed45e0847728bd049623681d529022eb45db93df0db214042e38bcd07ee52b4564886910ce048431a927b024a0b441718351100a2b2a092c86710d249ec31085c727ea2b3c24c8125031e))))) (q (q (q (ReplayFast.packedGroup 6 0x330c0ae842b09be107c04685a91aa21174307946d1592134a215c48b26fa32ea106c1a706cd07560ea80db015e056c15185a3011252041068ccf284a13f466481c7039e1aec35992d32a4251b4348949f0c1e1f0c3f793a11975083606d80af02b60a8c2d18ccf28c65094588820d1991075606d80af02b60a8c2d18cd1199e518ca12943107ca537c66440db81b62f0c05740db82b6036c0ea857b09fa17542ec80af05460a84a4086bb27fe2dd444f94f124f62b44215938316f107562ec80af02b60a8c150948111e615ec9ff8ab516ea227ca78927b0376023423b84f103aa527c9168b6a91e702bc0ad82a3054215ec55a94f1187e2d6239cc94f08ee250a264d401208e09948114143840a036206dd3df01125204057815b07fa0a84151814301b613222f7c4ad09424fd206dc5d52902170c0e785d9015e036c862857b29e211dc5ba44c98d9e21e443d927b161e071c2648aef0bde1ce43df92a709c21394586921b11d7067463d473990f621e493d86210bb22c2428385c727321f3c57f865105c62fd458645ef8c662c2a264c3e5071a1ce20a1c1bb02c217542ec80af02b60a8ca4086bb0b86050c666894d129e1b3c27a927b011a16a496b8c9f099212640ae84df235a0efa264ccaf09fe3304215944482875204057815b054613240dd85d90286256c4ac8cb524f611dc04684f12762527c9ea8cc70f8231bc24c922b0c424fd495a82e31949050e36c8501290202bc0ad82a3099206ec2ea85d90d76171c3ee84f3254e1f0c3df87c10f661f8c5ea89d915c249ec2f788eb139e23cc487890b18ca3174a6f80b91a6618440a18c5691e71aec4ec8ae124f606ec36c84f3254e1f0c3d9862111e627aa475c6bb13b22b8493d85d5071a2b2c4754ae1882610444a5943b12552b2e1c086bb13b249ec31089eb95960b7c9fa848b09324df465b49d983be07844a4946b125123ce3f7943e91d729e46998c5c8f2354ec48f44c98baa175c1f183d107d2256c4ac8c6f194a07542a1415b8b4652040ad84c915ca54843c886bb0d6611b23c8c15b0b46313c0578c5118620714a7a8779241e519434fc6cf09de4a9a264c5a302b6313c0578c3107ba5194191c3930645131e23b850e82b702bca4084c902b630cc625869f15ce131c1eb83c513d62d7a263c1c50bb230ec23b86e10a2a1efc3db8761120a240c93d86b3289a0e145af89d90c3e309494184c718891a7e2ec8c3b08ee1b840e28905120649ec1ee84f1011a144c3e0922b291a4bf45af81d51849056e264808929021aec359815b0d3e23ec47e8c0f15c51a7e5e8815b0baa02bca40879107ae0f1434f8bc511d6073c27e93151d6e497234fc6bb0d661a7c60547918726176435d92110f22138c4788ae111e630dc568927a981f1a7c93d48eb91d623a493d4c0b95b6075456e4bd182b62b7c617948111de23b493d85d91852175435d84fd15a210ac9c18c2c82b702bca4081bb181e1b6c1c983dd080a1de438c8c3d11f623f493d83dd0baa176435d808d02b6523497e8c0b03aa30820adc4e109d6310c24c815b17a130f61c980af07ba0c8a607c0af290230bc04688ef11da49ec2ec8c29037611dc278949f27aa1f04604922b03aa4ad460f4bc590d621b493d44c9815e13245e1c57b29dd27ae4ec8c2493cf067ca2444c9a7be520426480af0d9e279c61781c507be53d43ba87e30d762b8c47d88fd0b5249ec5688c4309d24d0a4f3c4c9015e279c1c983df295d279e0e385d9015e520435d88ed11de30a456f927b08ee13bc2d48ad1293e30b43e0842124de1e5c13b845c8993279c0dd80af290230bc47d8c4d11fa1b6c1ee94f524f61ddc3bc87b30e321dc42d4808d09ea523496b91f31816308430782e30991279e2ec80af13ce30f461a839307ba1e424f3c6d90376176405794810d760fa427992a70f821f2c3cb87e30ef62f54a7a8c2d11da23bc614927b08ee16a4046845d178a107c24c952c811302bc04488228fbb13cc97c87dd0ece09ec38c92b49047535415282bb14e102264f380888fbb0fa497c8683a38a4e52044c0af181e022415282a31426520405782a5054620ac15f882d24f617542ec86bb038e286450685c329b2527c3df879926164c24508841f0d062b444d346838b5213bc367816107d202345e18bc4811302bc15f8c0f29021aec044882313ca20844f9927b07be27b41c994ad2422267c2728ad113d5022605782bb185e02bc60782bb186a1b3c15f85d91852070c23f87dd0f961dec044868329ed02262e380af057e176415d8c29186a1b3c3ee87c10fc648ac9a081c3083e02bc15f85d9057630a461a86cf0baa520435d85c309de16a40448421185a31fc56f89d9183e0f4c9ca4c7f8b5205841f4816f178702940a094bf1f3d279e05794810d76171c15f85d9181e2f0c4f382bb185223b4477927b2a0a1b643ee93410f8248ac63f8c0903aa307c20f8089084230b427d949d15bd31fe36c85c70bb20aec6149341083e11fc35d94bd15be13eca8349e7978602bc60782bf0bb252044f3882313ca208493d839329ae31fc4ef81d513c60f143c84c7f93ca0e4c1eb8790978702bc60782a50546284ca4080af05460a9441582bf105a49ec2ec8a0d0d821b2436387ff0d6631fc4fb861f03aa28145e18245190a269c94194d9142210ac21090d6990b) (ReplayFast.packedGroup 6 0x34ce0df8d32a18b27944f7899f13be1b7c739c1011ce6064c5644a3993ca27bc4cf89e113e628e431a83e11b31272e15886d7134e27dc4e586468c9b27bc4cf89e10c9a277a6b5cc411447288c4f44cbd93ca07346b54a2b997a28aa65dc4872905310662082b3055e32ea718c6d9038e477431980d3288535ae2cd89ef19eb1204a414cbd997a0b1c7184c4198560b1c6204a2b99ea28aa511ca0f0562288a65eccc9055e3122627ccbd1ad6333c1578c4e9ad746ac9334cbd997a28c24c5caad14ee0acc4cc43ad9ad60eb44c982b11315235650a89fb11aa26aa718c2b3185d35ae54a8997055e29d2699c3d91b3133d64f682b1142532f68d58a169933004c01080a099270e7c35986c90d8e1aec9fd86c103be164403c8d510a860ba490681a7155532161f08322859f00341674c7f830e12bc0c1429f81720a7a51dca3d06f628ea632c6cf19990926028824898a713cc98e4c4585b6093a61cc2b1187130f62ac85ba984b187c16f833a981707bc14a4bd1a6921dca5e2c6df08092bee03f8d5095eb2bd457d4ae78db61012046c08d0d921aec36386c123da2b9a592cb0f193e0f546664afb964a33d257acb251c612b9e04685870ace177c04680bf11d603642c386bb131211c41be85790b7613dc8df89eb8946136a1a7c121069d23ce90d921c8fbb11047f942018562313206dc4f11a65023604480d90126080411d808d1aa20a3a046c7dd0af62624100823d03ba23ac4e680d901121aec35986c113d6036c00c808d0d26498c30082f2811b1b0404480d9139a08040ee823d0af626244f587dd0476081c049809b0af21acc36486c70d764fec479808c93d74fc41b382e725bd0236103808901b2026c53c89eb18ca2b9c649808d2806484457d84f3193127ae53c8c0b223523ce4c4808925ce1b041478591188a150c62588f313a72bd44878d6a91e727ac63f89d328e223cc2408bc48fbb15ec35982010476022406c809311d615e436486c70d764fec3ee828e931310444c48b0b817e11c24e9cc87184a120489f47dd83ba16446a8920d0bbe0b6c17191b709a5080604480d9013623ac4e685790d661b2436386bb27f615ec360922317a2076c0f7823f050a0da41df8a790fba080458589d30bca305c4dec9bd18d632841e68b10982f10e488c49d3a25610d489b47dd94f2022404d80850d76176c05f92d308e206e4208921d25be134c24e84db181e138425780f905a2274c5738c91245a1f744de8d9895cf431466749d394f22b9c36b87dd13d6305a3eecc3d0fba274c95349eb856227aa573c8f316be32145738c530202328c9988cd297a3022435986c90d8e1aec9fd857b197a2f42916c6d90db6332258bc479162d1926324937c9b331b6c6cc4a39856207140df8a38984b16846464c17856210143bb87790fde1c6460b8ae725fa309260bd4a50c8e18cc60b5223817a015a65ec2410112036447589cd0af21acc36486c70d764fec36085db017e11c402b8411197a310c1b54cbd811232f41cf520d8d760ef46a84cbd81260a3c86b81df25bd29fea198a7f197947ce02791c580624802543c3eb190a2a1c1bd8a9487d752c41f551b38db651a28d4c03123fe079286bc6bb051e4dbc6a84b1f89e2138c58f4c918c6618d464850c591e62b9ca568cf698a70ac4a568c52a17b073485e4c9399924e5c6494c6598ca4d7ca3350bd8382071c51e4ffba7e24dc26ecc50528f52aae11e8aaa9b6f446488f843f222d2bd657a8c6b07c231f26b5ccd107ce2c426a8c59104bd2f0e5e18b0e9a671b74a984cbf817a04a402b4cbd96be0e14642cc851559323e00d8017001a084c8e580569917334458883d519412b9e5738b12990b2a5c1588a7698ff29ec51e83e7153129fe1c9838714fe0ac45364c7b9ff6401421f8fee98cf1aec359861d0d2531965538a93056229ca630c61f24e5312e9f891a8988b29e448893f12665244648891b316be0e4c42549119222255c1c68850988707842a182eb25bd30fe1e183d907b62c1a61eca93161e31a46668c9f037604049984c3b952606ec5874c37824639ca616c1df03b60a42607c6bb0d6613dc34b4c0b8bca447a5fac633191d2f56a36848108f232ba5e8c5df165316441474ae795ce0ac45944bc5999e332c65e8b1319161b740e08dd897872c8c1588ae2961b41fc14b90b4961744fc8938ae1887e44ca565c3db28512b260df83d911aa4c940b449eb921e2b6c1f08c1093b30f641e18adc937b26f457a83c718c126f61ec83c31605262629a9372921f243c15883d907b62ba2487c3d907b62caa06dc6c90d761b1c35980da9217163c21748f399e2332c1588c4a8fbb32fc585943d18cd1a4630092508b4712b434b442b80ee01d40db41d5890611dc4de415b80fe06da06dc56f044102366358cd1287a2c42044c0af0112522404480af0af653ca044c1d501b602bc0ad82a30b46520435d86b3199e25444a9808d011254cc30f952109a6488c34b8cb1198613842108cc928da4c2436c81c70f3a4a9a044c089011a073c06d80af02b60a8c2d181d5199e33443678117131232841e98cc9038e13bc2d4869f24da4e52046c0db015e056c15185a303aa333ca408b11011a54d4668408d815e0a8c3608cc90db206ec4a9895129021aec1f484f30fba4a9c65087c30f821ecc3cb87e317aa)) (q (ReplayFast.packedGroup 6 0x26349288a15186e288a06dc08d01fa0eb409a808901da20e4341898d0c9a4944080871701b628aa38bc3ad24a2263432683d9079a28140808c4f011228ac415864d263a499c41c870d1422215c3e1870f0272048c511470d8d76303c27b8d3b02ba16e496c921b09a646b2341c6c103de0e6414a953b253e4fca09ac08d075a313c07e91b7026a263492886831356274c37cc8d514551a0e309931d24ce193408083e70d064cc438b816d032604e4a6287550e1904d6046931d189e499c1cc8b29131604d450a89ab13de28241c987f1269e273a09ac08d07322ca44c5931d189e499c4cf864d026a0e4c4f289cf0ec21fec99886f88c9b27844d34135811a02241cc8b29133e262c0f7931d189e499c07686c1028a04d44f2864d139e1d9c38c933102d9273e0a2865307f2171c360938725ee0b4414c83671ad604742828633245d19363608089011a03b462781ef07322ca409a9267263a262c4cf883901f6272c3b087fb0c9a0a442cd933127291936046898b189e499c121864c93971b041cc953b03de4e1c97b82d104860d9419f8291042a18a431085870a8504d64cf865313164c7493387f1026a1ddc3b9877504861c3c3b087e305224e1c2cd82d10cfa0d9c307811d26360cfa4d2c7612631267e8da8a04931726944d383d5140923561c689ce8df316849ca46838b420ac4a2084f5133d19362d08135134e2814998868325ed04d615887f1236a2f444cf40fd811203f40f78a79011a28ac04683ad0c9a04d404480fd03de023451c925d0906517a326c08d189d04d60468a2b011a022407e81ef0df204d436c83ad217a28e4928864d0c6a04844ed877711a904d604480fd03de02345af898b146228b45018135135903f604480ed051a077c14a8587011a088c2e385670aa6313c41c8a2b075a42f436c854314720e0431a8121287e1fcc3f587f5241e1c443ab877b293e4d9409c949701a603ec16880fd197a431446ac9cb11a9431630f8340947328e48625373879a0f3c58a5349906a23f4157894e98cb1b6c632533380f20a3a998c4f5134d26961e483e11349335e23d8cd6a64b0c6c8034c1b871a1b6c60d529f85be4a7a98ec1c50376269a97ec7eb28b5314650082af18a14be62c385ba993b194464e52af8396527a94fc621067549e60e68514a36f46dc50c526f8d761acc1458692a4db0f3c650524d8b72150a739d363188127fe0e386d913fe285450c86130d3e16842778a450f821a8c718c7e30cf527fe36c91b713fe1772513c4e1249a289a699c101038e1b6495081231881306e16382af1ce62b9251cca39058e306a649cc931075263e35d8c610b6e04fc93d42cb81de5062076c0ed011a15ec62782cb24ba263c67ac38d0759322692f8ca093ab1b644ea498f8af60b2c046898f189d27f66f3941885970234076898d05952786158899e859727f436082cb2a7602342bd83ad01da494441c85790b8e28ac0e389e10b36161c9f985bb19ea313c35d86b31ad618cc30e94ab1a652786046857b075a313c07692510b8e27845118a15038e499c31986470fe6483c67a85e50a2927862bd926713c227fe3198a2293c3071c35d86b30c8e17743f98e31236d0b2e046857b075a03b49288c4f13fa0224515857b24ce171c4ff89e10596500c1458207048127fe0e38a1513fe517c2f28cf48597071c35d86b313c218d44ed85dd0f860b2c8db498d931a322450b838d132532261c28387133126365af89f70726263251cca391911477658891ab85662b7a594c6bb0d82083616d820d0779280666882b3186918fe31a837b1b3103b604481ef13fa159c04686c10af215ec41c8c4f075a28ac0768b292a76120c50082df188218cc36c81c70d761b04a4f93210f86122c3f7860d0c1e18fa594c0ed011a15ec1d68c4f131e0e4c1c08a3907d5263e2bd91dc81db02342bd8c4f011227f407686c12a7602342bd88390af202240f78567131e28062a1859127e60a3a4c7c621131d03b62bd83ad1456071c2bc81ef0446171c076859b048233d41039403140103b61d6926d1072159c35d85c701da03f459491aaa18b27fc4f0c9e1140134de8628d3724db0e4c1c089fea18b285c4cc8379140528e61598c1493fb15ec51c49a193fa0f6c1f089a093fb26bc1ec89fc9927255c15789049557214415788489473023451c88390af2159c64985870b76177c35d86b30d8213f434a86270c3a128c9f993f703c20df455581af08e1324e11f8089051e02340448a39107215e411f85670d7616448d58c92826b1b7409a944e9c63483c165c2cb254d28e60468c4f1c620db404283ad147249448628a230c66048c4e58d329c6315e411f836d0ace02341118399189e49b42c385df1c6247761d68a39947228aa718d26710721aec35985c7145638c485e8cbd23ba134c30f869509c24a9c3e187ef287e27fc1588a00a4db313c41c836d0ace02242e380ed1c61499e36d86d71429477641b82b1105538c61d68a2b01fa28e67188c4081db1b2435d86c70d661b04147869303be187c269859101d903f61d68a3923ba28544d389ff01fa286260dc2af1835278615889e0a4a349444ef525da7720b1c1598c089a6726ac6998a14a4a327ec15889f6a3bb46dc15894ad135546ae8d5828ea37f254415988eca36f27cc1588a32a357077c6f189dd0a85) (ReplayFast.packedGroup 6 0x2daa592c3c91655267e4cf8b2497a31b743698cd091572f4445550838a8e47ba166c03505992ca62cd8b2898cb1b64632503383864c72348c32d0d21404e36b922c9b0f0cac6c344bb8c7212ea7c9c381292d22ee33388ba95a3197c56849dd8cc2277227dc65b09f5119e28384668f43141c3d0475383b21d4a522c6cf14893c0e90f8f030896114c21c8f809eef3ddc7c9844b08a63dba7c9cf7308b2449a7bbd13f225611347bb4f8f88724492794c45708923dca781cf03087611348bb4f039f1210d47c94e738ace177a6ecc5530b7d336621e8f8e98c300f401f8fa88c37153401e92910c3531262ad80a8970f2e1c240928c98370e445544bd198360aa41618c48915722ac5bd490194ae29441588a488bcf1b742f38512915b24045be489f966a291c1c98b3e912f155ca9547fda14a4894797456d88f2336209fc9d317c9007600e80d8811b077c0ed828e803b1b04044856d0d7649cc04988eb0b6e37644e6808d027e318400e83690bb21754913809b1ce6076c91c898f24be1ff444b8f03045a4224840843f2109225e4568865113e226c44b81bf17a139ce4e69223012623ac6ec809904c20be4063828f21ae077c01487fd1ce63c0e6628f0c9ce739cc4c49033207a10fc81b4e73809a013c841456d8c4e15b4a864da184d6154401f92ea976f039c6d04989846646a22b6cbb70b7202342b6862713122eda726c2ad058623b22b6c56d0af937661998329241a0a3a4c4c9890d761acc34a926f0126026404684af06860d041d181e105ba472c96f938900ad34ce1a1835506813316793843508963ca2661c4350896418265ec435214532ee2b6821c994f419c21f905c992b17d42fb8f02977308a45dc4c598bee1862105c011041531462fa861898830a8c5a54c3b855a29c260dccc9055a30ba480cb71078e2afa455cb9305622d3a449c8931156254c15688ee91570b0c1548900912722ac44982b1113d303e03b80a68d930dac1d1401d8d921aec36386c1003a47925e5cc0f18362f2c7724c1b845e08d48094c0fa10e40e41148f0e97a30f1c31f4bcd8bb648745854bcb844e3bba5dcc04d03d700c48ff81ea965b00f490b4b298a92415a57ec04f009a4272516d46104ea3e6c13994609397272c5164a859796298a521c1c125d928ee0ed81f50051289e5e5945114d5235651388d49463120458f4a2da17a30ea4e9c9d315aa0f145814a27872628ea511c0130042029a3fdd3a50ff60e4c5424a03828e139c9db4a0183de07dc2df49ff878e329a4e9c3dd078e2f5a4e8d27d13a2498a4e7c9cf089210dc8a549cfa2b610d48a749cba17a07140df8a40933f267c1e483e11601267e65583c7164d18562748614921f021414648d595fa0de45214807a5d233123fdd3a5192909262b282488f3b120466e4767888244ca3aac6d9165a4e8238bc98b14311c36341890f07ce477237cc6c90d8e164412f8afb00fa06da1d8c35103260ec2341cc51058e2802326cc5926c2201c22d845722ed185636a83c925d24b049ca44c7a6161e7426342118c264d6c30a864481a303447b980cd1e1d06360ef81db051904d650c83e713ed03b60288210819315ec06440db89ea0632064c0ed0192036c35d86b309fa1a54258818881b7023404483ad0c9a313c0768a2b0d06314406d925d14fe184c09a94df07b649b209ac08d011203241d6864d01b649745158c4f01da1a0c6288a7f0c261b640e186f9031203ec09a46f9811a022406483ad0c9a036c92e8a2b189e03b43418c5114fe2f3451c86bb02a60ef4174935503be184c36c81c31072138495387c30f821fbc3f1945b0d4619ec2cd829503e6134c24191ad243d1a0e36c81c3058e121c500949f0f861fbc341925d071a184c73946838386171c605859b197519360468a2b01921a0c046864d131a0eb407681c70d66313c93386bb09fa062434a80fb0c1e4f245114683811a313c326898d145649444ff83ac8c9b023404480c9075a20e462780ed03de302c14681df01b61a0c51c864d14551a0e0f78399184a4fca326c1c70a02166c93388390d761acc2e383fb0c6a2ee49f9861f13ba4a0c34a8a271411036e04480ed01b503f608b818881b7302c2a992f88193036c04480ed01fa023441c80c90d060eb437c864d189e49748ee8101237e0e3441c8a2b245a1c5c661870d09064c42386c70d13791c5e0e184e7028e215c3e187c10e1e48ac09d80cd02d51be6326808d075a313c06d808901da03f441c868324ba0e3436d82af15ca39340668c1a8c9b02341d680db011203b407e88390d06497416391dd189e0e3451584871a65032604683ad01b6313c07e80c924ba193462889d30e2e1be48ee47178d9e0e341578ae5186e3102326c3ad189e49741c681c3058e1b5c50091dd0c26040409ad3c9188103260468c4f01da02241cc8b29026a31440648c8b23ba32840468c4f03861b3c61889cf0ece1c6427a8145271d03261cc8b29038620e43608393055e2b9461183e10fe21dcc3b0938713960b4407d80c8826b0b1c50091dd011a313c36b81c307322ca416382b3183e171c09a84f5028a0f540b687131bb235aa09ac08907322ca460f808d107203b407d89cb0ece13d438c814507aa4e3a064c3671ad6047428280c881b7023441c80fd01da022434180db1356023462783ad24ce))) (q (q (ReplayFast.packedGroup 6 0x37d466a827b00ba384c68b822d003e38fc1d48c13168e0d1c11f8e28803f023c00f8247051d09ee123808f003e456a123c01f1cfe0ffc6ee8e67087239b2047c01f1cfe023c13d826914de351a047c01f1cfe091c66a808e848f0ffc123408f811e38a419a840117420de452e43f597920de4534433584fe0ffc2008ba5178233541a3825904ae384c29c8728811f0ffc00f8e7f011e091e92d93cb1a8e111c733408f803e39fc6fa8cd504d238fc1ff8ba3174a1afc35b83c907522ec470983f50d25007e1ff81a3035638fc00f93bf1bea3354132851d174a2e8c71483c307520f1c5cf8e13158a0c9c8f7805c803f38fc0d181ab003e0a1c1458df519aa351c0478e131a02362c7428d7f03060c7c0b28adf15b6100c1928e28811f351c13f83ff034606ac20083a918260d1c714823f257635fc0c1816515b9007e00f8cd50512351c1ff8cd51bba399c21d8e6c803f09fc6d8822504c238fc10383ff048e37d46ee858d0512399c12f8d4700da023c00f8e29080609045a4408f806e09fc112826107fe068c6bf9275063605940f28adf15ba0f240478ae9058e16dc572401f803e1bfc19a8e128dff0ffc200832705dd0cd66a3827f044a00dc18181e50e4e1ccc62a8e60811f1cac3a3872f0dfe0b241e3808e848f09fc6d8822504c20ffc2008243051a021402e80711c260ea41818c13180e0d1c71483351d0a153c2fb81e70e4e1cec06f8007048d335667e827e9543202c22684491f3d28860e281c9132927ae0eb806b0dcd0dce1b98a3892d312045f5478f8f1e39f23dec0d300c11e3e3c78eab0a12142c21a92331d311e3e73e8d5908823a6422c8d5b1d7d147e240926e876317d424b424b8a3e1cec12542d386ea0b4c31a865325fa1d5c3b083b08d4b13cc0e0933c8d43073c04d81868853070495c40018002373a0cbd2d50cfd064633f92ef15cd000600085050a0225ac4b4819719ca187431184d308ea14042828001032e33942818cdf0322196c0d489ea832f06440cb85010a0a33842428a210cd2140c66f8001161610a461e878e832f064428085050a06337c0008197163605543508117030a17640d084748d43155456886690c55065e2808505032e064427a8e5483231404282850319be13dc27c8ce5163606440cbc3e11971064600085010a0a140c66f84f709f2064458d8ce509c2183c35281970d4219fc4008719271e472451041918a0a14042818cdf09f22c6c27b8ce50002138430786a50d4233842d084850cf628844008719032e0644282850119720f84967479382ba199c1de478f8f1e1e4a3d6c9c1090a2e4a3c9cdd31cf51e3e224844f1d011e360e792428e634bc420246639a7e150a2a2c46f08e21aec997419982ba4b8a015d48523a23e4a000c0010056141c28185050a0225ac66f8cd512d2066435d84d30932137c0d48470833314142808ce31542141c66a800108e606840cc44178cbe198c2a140019b9e140c280850519be25a4000841100562a846718199033a068490d84d308e9066628285011972141428083930332034c9698a20800314142808dcf000247242bd8a2119c62e24550921f072a0662000c78d0a8a133c20f85070a0a10a40008e751a4e3a44019804f08321e4c398844b089a3ad46a992131d8a0a2c6c08dff0f7a371a000c78d082e1e3c00044179cc61eb468e40018a0e141420b84190a2e00040278d9b1a311eb601986a98a9a366a0ccc6a90322066435091da8f471b8c349478f8f1e34aa213c5070a0601cc2c284268a8b140c282850119bd122629885be86930604053402b8a521e3428385011aba39042a98e8108a610e46a48e69273e39d469587ad0f4e1e9438487310f461f842ab8db300561794244402b818e14a42a2807b273e39d46b180a1014a00ac1a4826103d2016c68c4e419aba154c740844f1cf5374e2258ebc9b9f141c282850119a93606723939f1c9d35763c68545089a112422584351b0235746cdc415255234aa6aec5290aa63af46ae8e9d273e3ad26c0c03f0aa6155c6e74d63830236048418e40869300ac0208d8106420d22695c5f50a061414248478d9a56366c28185051d0e00f42268449089610d46b18ec31d8e3a7c2c5922700f64e7c75c80e709261e343c284150aa2374c145804301464d34053529f846e0192948c07500f611ca749c04f083134ae74392911ba615446958e93009e113422484351ac63b0c74f8041030201ec1199200a52311346b180450892112c21a8ec31d8e3a7c145818125654a362a88229009a48fa16bc5f905ad4a0e143934aa40300c405380a104c2031c900526f8dba144a936c6750a8e16aa933c1cd256d49766ee8472a4a316bc97042d581060b52926c0130042028a8d7d1af044148be30282f08c0f402c7f9843d1ffd180e30386030d9548b62fe85fb0d95489690e86650b2e0efa90fc05b1541280e1f08a02a41b07bc1a151ff8b6249328f7c085030534fe010843080cf38bc69f844d1c510196033800100c947768ee8b5113860abc5be51e5a4ba49428eed1dd058e0ac44d951dd96920acc4dd51bf89fa1a628d4c5710aee48a28adc085052544ce35d86af0bd9042e2a880e7275104160858005020911ae2a985310af906560ca846aa1af2ac455f82b115692ace1e48ab2a13b2c2464d83d51969421655a8b8107aa) (ReplayFast.packedGroup 6 0x19ec351865112ea233c32188a5072a2162452cff105f222946c581ef1f55254e20884130332254c43b8e9d87c209ea740c83d0d3a259273fc46f10a535fe47e82b112f533f61598832925f0f244974c7f906611fc4ae4c57817e11ca61fc3fd11f9256e2e788fc92af11f42e685e692a70f2413d494f884248220b6c1bf028e05b24a5c6510daa19fa473c3fd11cd251e0d686ca92871ccc076492b81d20b661d482d9239a494a489c1530771074e0e9803700da4bfa477c97f09d225ca43dc87b11cd231673f8c3e90f702b405c88250d3a244a428c23b043d20b616d836506c61ae467e47df8a9a4f72076c56501d91ee615789088f3711dc48944c789c64c5a13dc4c704f61a762088b0a84f709ec4ad869d12961ce627b87d88d3b1ce44a1894f098e09ec4ad88ef004614ec271842126164c5c3cd879912561ee43df869d10f64c540a9825b09fa1a8234ec7df0d3a315a263c839118a20b44a789530396255c270894711de3a0442884c71295214613d895b0b6e008c29d8411082606644284957928e09ec4ad8f710b6e3a024a3c27b12b620b401180150142028c2db84fd0d32183c313894f12a6255c4a3827b12b6104427d894b0396138c36c85130f861fbc488864284f731fc13d894f1f4221ec27084e51d3931fe4a7841112a620b4585873892a7121c23f8953118b3a644a1485184be0a4a13dc27b1f4221ec477841110a213e44a585a112a623144168d81128653f46bf48c5929e3e8443d885109f2252c47786d30396144c3df87992616250c13d85a11d32254a428c27b0b36253c7d0887b11de3a147b8894b10a220b41598c7f12a5214613d8fa110f6026c2d488c484f709ec4a988511d321ce2428c94f04f6254c7d0887b10a23a144a58c7f88223a649c1894290a3253c277827b12a623bc4288c7f010a3a644a1930b08421e6c3cb845c9d3310447434c7f98fe35fe99d894e98ff09ec4a98fa110f623bc3df87992616250c6bf81a9034231fa428cfa110f613e44a5427b929e09ec2708fa31f8623bc2e786d30a023a641fe8851038e49bc3df87cf128e255a13dc5e11f4221ec33488ef1f4609ec7b8809b054e23127e1c41108fa2c2c4a14fa38bc220e274cc4110826194c74c4fa18cd23e8413d84111d0e3f0a7d0cfa31f863e848e489529f87253c0e086d309ea23bc208841312861ce428987bf0f821e6491587e326164c244a58199125605bc2238e9a9f47253c0e086d309ea05843348023002a1044209882d0142120c326851309fe1f040cc922b1d5624aa7d0c8ef08220acc585882c9f3f10448c4916b087e4632273ceb509ce22327b8c4110c99354e6a98d489d8f058427f4ec3824625aa75fd1a122fa3af621f919489cf139c4bf4eb992f626043aa896c89cf139c4bb47d98822104c3ec4eb59d6a13b427989729d6b220c27288809d57021c0b749478c66251a74fc11709693a76742894a9d370f549ca4e99925619440cc894a9d23069c0cf81849aff10446bf4e878bb211ba742c15526713a0641688c5054a23ba73fc3e11a7d30fe69f8c3f27652a661ca8391153139f695484969cf74504834830f22c539d673a831d1a9139d673a8faf060e3e8a73ac305063e40ba736c68d0d0e1b2a734c9c11ccf2d3c1578b7a9cc70b6c1d24e6185b64f9272ac3c92729393e22c84411d35267615a899c96872d645ae82b11685161e2c385890d95391e090838126c939065aa82af17012246a56899a9037227440d82af1121031621580c49c7f0c04714cb59136a0abc5a14cad871a2d62645c52727a52de62a893a2946728cc1608cd0964b2de45b592e916e92abe59d8b35155e52b45a04b0399162c9458183e119592c961e38b249c2737fc82a843520c137fe2258439209d37d629493a6935726ac1578ae49ba7261c52882c714ad27ee63b848313f530c61f38ca486e70dcc1d649ef88f632ba3fbc7f713de0aac1548a1493df27bc1608c309b9f4ccc14a4dc7850a3ada6d9c5b7051d001e1d48007049936c61d48ba29b3708c46c5c55123f9360605f8d7f8bb211ca62bc1c109ce144a1bfc37f18ad041694c81049ac709c4a064d5d88b2114c8794d598b2613442184d5386160c741908fc29a933524184831b21dd35267f583031f99351e3339536934b04849eb8f928e2713d496b816f0b361c4c4d2828e82df05141ea816e858b0b0c1628a189a7f4ebc61f937315fd34ae6f580709a4f06eca2c4d1d810a4dfa68cc60505ed345e29585ba9a0315642df4aa7839e061254dc04f045a159403091f926891c861fd81210e4102de05b8aa708f22a6a05bc477016d33f60d383bc99ef138c2108ce099c718e41b4836b05be0e92670c5132652132a66fc6612a390b4e1e782d282b7095c03e815a98ab31547d08f8b08963e7266ac9cf27b24582667c451089e3e2216bc0e905ad315662a844d08b2469262ad18708a64602616c58b08612a86a4381b68ecf14f429785c2887710ec7b78f73086a3dc221dc767224e10ec8924767889a1d9a542c44b1541289e5138a8498270cd46164c03889a2e7e22c906695b7154c39485ba955b0e44a374a6f955a0e3c667472b98062ffc2d48cf68e5314c4294857c8dff14dc297857c866b14f429785ba84f714ec29685ba848f0b741b1408f8db6048ca8994e8803f09fc1ff8401048e)) (q (ReplayFast.packedGroup 6 0x140c4bf8ec3187e204c17c8407106a02c40ca82c1115207bc1a094a905a2248c7c989a50eb605240a587110ee204f409c802f00b21d244024195906a14fc296853b0a6a0aec575416f9256194428181950d9e30fc32187eb0fda1f3c3f1867b0b4e16740b783f9838a09ea0b7c1950c861fcc3da8ec310260be4a3994c5005e25ac203937d097a123c246856107f1047e043897d032a25fc36785e1023e13840b741958c6625aa0b7c6510a06256c61f87d3026e258434e88fd056620d209bc79f0ee211e421081952585047e043808b1106045c4bd895b12fe25f43678c3f10b6104c74284b512e6183c4b5811f0ca218cc3e887ef125d047e282850312cd022e043808b12fd02c605688fc8117021c13d83e10daa06fc27a816110b625f41c984050ef21dd438c87e30116151449b408b8822104c0cc84ff12e64f649a140878822104c27380b1023e0584043808b033213fc25a80fb026e25d4642827a8117021c058811f09e61b4c0e092a70f821f8c91587bf0ec2058413d83e1295a0c8c49d865302de4e1c940895323ce022c9e2454587aa05bc74d859b237114961ea927e826f13cc36981c1254e1f049158a0304f5021e058811f09ce13cc36981c1254e1f0491581610822104c09b88171d56021c426819910b213fc0a394b5096904de09b84638d3a214a09bc4f30da6070495387c10fc648ac3df87b70f3210442098477129e21640cc884d02de3a6c22393091091047e05886d309ce104c08f883f022e12d427084f910b2194409b885308ee14343df879908474c2c424413790be140429f852d0a7614d4208884907fa1a7442a88170c66072c95384230f7d047e05884e70826047c4448117096a138427c897512de071c36992a70f7e1e643e1870f0ca2048c09b86a70d5618dc492846312c611dc67b84210329118e0e385010d3a241441d80ad0de6053449d82db067a0db41cc927126c904de36992a70ca21efc2808411026e258c48283fd08471f3c2e3846e826f1b4c95387bf0f3211dc9858904823f071c05886d309ce14042088413023e1c2c38787af0f86481495384e1096a045c46d8eb50332151443b887d2732118c9c6887e823f071c05886d309ce0be42038411082624ac09b8117096a138427c92a70f861efc3f787b70a4a18bc31886331022259c3228611023e4d9409c802f100a1c0438286e90f9a1e142118415275645a2402c10923d205249494525838e1b4c6dd43f9a55a042208fc4070326048c08f896725264b0c24a84230a4904de0e386d30826236c43f8123016b04e407d84b509c236ea058c4e710c2260c0e386d90162138495387c30f7e1fbc09b888d09f225dc05a888d022e1b640a6893f12e20fe449382db067a0db4a7443f98db2521209bc411082604dc0a3814512ee066449f413790c2071c4c186d90162138495387bf016b218446481c70a0224241fe86f3015a02e474040b190c223244c186d9038e20542738501080e104c25a80fb022e223440287c30f821c3c3d9922b129620cc0b583f9027204dc1ca802d12120ff44b88bf126fa02c405680b5091e1baa464c12312e10fe64a58411082625dc5e9933909ae24fc0d4864b0d760fe4239897112ca2324484494b8282051c99c8976906713c444644e78c1e139c4308983038e1b6441984ad1d0a25dc4a584e3254d252e3e187ef12562292419c4e713062184307888d095a20cc13d48058db2071c40248338db2071c1c98833114b4e844b848338fe61fd4907877b10ae10145e983c7127d139e41984ad0da6183c2088413114a135c273827b217a4a1c3e187c10f961fbc3f1877b155622244ba83e112952aae555883f11b60e4c3214aab87c21f144a5839310b12296307864b114a4ce4273895315563a7441f4aab8c1e192c4a986d3038e4a9c3e187ef1d3a222446d892f8c8624ae1c9827a91b718cc43f48a58d76192c3698501082205040d48473114a13cc41f888910da21fc43e81c707fa232609186330d592296325860f12a609ec94383e10f8620fc444887f0fde0e4c9d046ad8ba61ab2419c8a50c1e12b427788331192236c943827a91b73a1436987c10f961f8c3bd88db038e09ec1ef94f5129625d246dce8510b219446bc867e906703ec93b8833119f2aac40b483381f649dc3698411038e4a9c3e187cb0fde1dec41988cf0352054c2388a1f04f60e4c5739363125d233e93b8411030a068413d8471143e0e4c9b18c7e906703ec93b8c93038e49dc13d83930eaa20cc15788f491933a1407d86d30a7e14b4011853b0a6a005442288cf038e194495387c10fc6062433d85a10146236c8e481cf11920614210847702823382452c4ad114a045c49584ef1fcd3dc69e48966925735e44954e319c621f02495cfa31d0a183c17c8f710312104420984ef20123ff47d08fcb050a17e44958fbe9f470be43488d7909de3e867f88da11f553dc6369853f0a5a14ec29a8411108a233c0e3865109ca4a9c7f88f711ff935e61ef827a914b12c445249538d4a4cf40e3883e914b1b4c2088413114a3f847ef8d791fca3f9c2798eb5107e4ce426b81c7028206a432586bb08e621fc233887c914b1b4c307841112a6139c7f88ffd114a20fc44081c70ca24a9c7b8c7c10fc610fc33d48a588223ff47f886d30c1e07041f492a70f861f043f787e3087e) (q (ReplayFast.packedGroup 6 0x13cc3e5837a8827057420944e783c2077c93e44c38376480c9c344bd802a318c04b8150891f18d4090870f0eb21fbc09c8f930c8603ec9bc448d877a0ee42ca8eb6890f060423ec07b25b911960278565045a386a231c1a10352061222ecc951e1217e4799442387aa31ba209c1e103be199c1e0441189e61a02203c7f723b90fe62a985ba87ef153420a438983de09021bdc6d3254d0aee31a837b0c8509ee35c8694829700742f640b5a82e2f648bc84471f1502c628386ac8157070c390405988ee131a00ac27b002a241400a8059055e20ea02cc01512fa241400a80590e7225d4055827b0dc249e43df8799056226048e4930b12c502ae00a8411161611dc4b1408b838e4a8200ac08b0db2005402c87390a7e14b429d853510aa259c0e380ab12da224c24084e3044648143e08797016225742e68421268202d42cd8956816b120420880b112ba10848b98f031f3e3c9c042804f016a167c9ee40b589c61174210895d01631a7467e88f48157022c29d8535002a14b429f8855038e016439c89670db202ac27084fd254e21fc3e181470fde071c36c8e9912ba15ec23b8cf711421a8c1ca864681571ce44b384111d324e0c4ae408b802a25aa013c0c908dd008e27e84b4802b016439c8411002a008c013884b10b220fc045879910b6233c00e80b10846315c429408b80b21ce442c87bf10b61b6442b40278046016439c84130246009c313808b110206ec055870b0f7e02d425a80fb07f102d639c84e10a2225ca055c0590e72008c04588810376009c09185050eae1ebc05588f907fa1bcc0a0814512665284931892105a20e041a840aba71a016439c808b12e6052c055841108ca11c44af408b81164d240458059004e189c09180230c6609ec36d81c51106051c34e896107ee141429f852d0a7614d447e86ad0c9635fc151927315d5022e02c80270c4e048c011863308261b640e3808b0d3a0aec49580b48577071c36c81230a0a1c2c38787af0f864df49c68511240a215c261838910fa119438e408b804e008c02c81c70db2048c15d80fb011624ac950408b880e022c40c4407838e1b6409188570f861c3c1fcc92b02710aee0e386d90c4e048c2828413096a138428887c30f664e341fc814b05761044055846508e2120c41843f98f861d643df881907120fe437980ad10d90fe60a0814d10ee498ca5082d11f2621ca1c4c3fd10d90aee5f883f704f506560e389d48297071c49589d4804f048c011801500b21ce4473886f122e246436c887b17e1008e00a80590046212c48880271232052c2418824829724642088b0b0f35009e02c802309fa246409184130db2071c3aa92a10c1e528a011c4fd0826189c74f401580b20be4488801510b61b6401187d910b214fc296853b0a6a138c058850d0f8609ec3f794952742211430780270d3102c6241847708c6205a013c0590b6e217413d82b11091008e00a805909c213f441f885b0efa09ea00ac123071a0be4319805904f61b6c0e28c3705760f5c1e183890f86065405883a5002a0fe443282c3110d005613d80150046224a00ac2f90a5a005410183c307ae14fc01382f5117e226c81382c10962052a058c05904f61b6c1c68c370c66048c0e282bb07121f0c0ca83c307ae02c437180c907f2008c63688be80471b8c01180150cba054c34a8697096216dc0c48aa701450fe63718869261a21da1c4c38d0e1e1fbc09c831f0c850aee0e286db071a104c2028e790eee1de407d87ef241e190c30784b5032b138427e9287110502c613d86db071a30dc04780fb01620aec2568194857720e434e88eb154e221c441847d10f9065613d86db071a30dc02c84130162065425a84fd110e1204441419584f60e3407d808e829749dc41440b18246016405886db071a30dc0e28123032a183c0a584fd056221b20cac7551afd052e0e28413096a03ec9508d7e8163071436d838d12f63ae4950831f2579022e243847f0116221a02cc0b10296238c02c891d130621841c688c90a7e14b4315841304f61b6c0ca81c5111a0aec25a80fb1cf20f0c49f81530d421ee441e42bb838a0e3446484e112fe484428887c30e1e1fbc09c831f1149052e02c80b1123a260c430838d119214fc296862b082609ec36d81c507ae101473c877901f6483c25a84e1250e25fa058c3890576016448883f910be216c0a5945b0fd61b3c1fe84110a0250f441f80b110b219443e785c70ba639fa1fcc27b091a016415d89110a7e14b431583db07f2101c444448d80b20aec488853f0a5a18ac13d86d503290e2615d838910920e34482438987122412203c0b112ea25f4272921087130e2415d43f987b6184c36784130bba06540e286a311b6064405884e1096a03ec2748f708713184c42488fd11ea071c3198a4485770164425827b00b22d7c1c9891905761f0c3f789150d9e53a215dd28709ca52b448b80b110dd06560138015082605840b1811b139105be09193e6829714fc296853b0a6a18cc42a414987120e545af411f85b60ce2045ce9910f9021e1c894ac80b3021c045888300b225cc058c4f91d09016604580871106045c4bf897d10b612fc08f897b11de05bc441827b10b6104402c8d8112c21084058809b027b318ca0940b192fe14fc296853b0a6a104457585c30b520f7c8ae405987f2183c25f88ef1256) (ReplayFast.packedGroup 6 0x14bc17c8ace866b15ec19a40db82d2076c0ee81df01b5079e0b481dd03be2c320a6c14d0c5605a40ee81df06a5053614e816903b607740ef830b01b7406c14b9010815b05a40ee81df1f6a0a5c7d840ab891e1dda001c41112b2230400180ab1252104c2d3894910f2213c4aa81bb0d9e036a055c95901561b3c4aa40ab92b2079c4a484e906a2247c0a6850303b6077c147859b2686200c055887901b606ec42740ab831a05a404d882b015a02ac427435183c2076c1be8399067212c419d41e783ce0d441bec90d12b205a42a0852f03ba077c4aa862b0c260d4e84a829721910d460f081dd123e076c1cc879106c60ce419d86b9034e12ac25984da853b05a40f081dd03be42b414b907683cf25540c6884f03ce070c0dd882b013621e20f3c9590d9e063404281db03ce20ac04d871310f1079e4ac80c703ce0a72169c0011c950a76169890d0d9e194c0ed81df051e166c0c681e1100219f43078341022e3262001c1db03be2304147818d12b210440b483fd000624a44458653079e026c486882b0bf202b41b68399109e255448f812103861b3c31a81e70eb60d4c1a8829d0756515c280894c83cf070c907869f1299000e4ac8411044605a41fe81e103be0e9c20983bb077218442d3837d1292192c0a0891f10f2140c27683e709fe000c14e829b109e349c4aa400383c2076c0ee81df21424054839858524a61cec39381e703ca146c001907a8bf307840ed85f88b3b1674460453f88863c82208c16927fe10440b4853f113a21e4155818d013620aa29fc4110a1b05a4154881b031a026c43144118a7e05a420881450c89104629f8161111618c431786551002198c4a6850d0821198e0b481db03be1b540df82a9031a0a3c44c88a7010a166c9bb441183b6077c494894d0ca61b4c9bf92ab0821195638c853f02c2222c318862f03b6077c32a894d121e4dfa32ac7190c5e05a4154818d1a3a229a19ac1db03be0cd2322c92905522262318c63102d114fe0b4853f0c63256415488ae8a7f07840ef83b902a605a431886550c8a05a40f081df0772054c31886550c22199c104841303b60f841f388c1129213b429f828d082625240b481dd0cc60df427f90a105560ab441589511b0210844a0466388260e9c0ed81dd03be405c83a86632146494c39d872704d6426229fc3e10a7e2302331c0150a8214bc29e85370cc5199e48f83e110e1195644e83e110c518c60b486670c62082432a888e8ccf18440b4891f05522252318c62f0c6219560f081df0772054c209889d1146218c36a81bf01b518c60f081df0772054c0b486310c8b0aa443c463183ba077c0f083b902a6104c27a84ff212118be9ff81688c2307840ee81df07760ee435c94988b8f048c36983950c6651d49b28677175116a63138698823b07840ee811d069622e41cc83628b3b0f2445e452d8a5a219c1e388bc8a5b0f141ee887489cf23044ac83d3125105a627381691162077c2c0852d286e076c0ef8bad209516060ed81df0a7615867a88267203514ee13182731ebd14b60b4852f0a7a14b42df44e782d222c447683c507be23a427389068a5b05a447681e1004214f4296886b0ece49344e891c911d223ec478842f0dc2073423b84fb11ee053432a8cf68a5b05a40b08a2282d323b40ed81df0a5a21ac0df8169120e1b541f0828d01b6021447b84130e2623a20b4c54502d1036e0ed81df051e0a342cd808501b5143638d850c8a5b23ec29684e102d213bc271890711ee1b8c2db865b0d2d14b62d388e902d223b40ed81df0b3e20840e488fb0dc2120c28987c10fc60a3c2cd85b71caa241a0b4c8ed02d221ac2ce88fe832f1204933416da2ca412418590ea82d305b427388e9032e23b447f86df03c2076c0df81450a5a0f1c1a0833b01f60db420287790e3205a2296c8e50a5a0404423452d82da139c47488ed11ca0f640df88ff0dbe171c20287790e324a0427888fa82db065c47689070a7621ac1f0816d11ca16a43bc87730e321d842b088f7082623a49c3858101f60c34296456191da16a43ba87e307c213b43289259120505b648388ed0a7621ac1f081bf032e07840ed85610f8a1de438c834101f61604474841311ee13b40b6458191da0f840df814502d305a4042818c8ac3065c0f081db0b0114ee0cb81e103b615841b6853b0b8f23b41c288468ac3241c47f856111ca23b40ed81df0b8e18bc9cd45c78b42169c474865311da0f2436f87750fc619f430989028ac3065c0f081db022e0d020cbc8ed0ac2241c0cb83e1079221ac2d388e8832f23fc2b085c7120e183c47686df03b6077c0cb886b0b4e23a42d086530cfa200c3bd86110fe218be0e4882101360a32308c1e103b60db42fcc1170671065e47f8561120e183c47686df037e17e447b814709da19440cb45f991da06fc47f8561120e183c36f841311d2051432984f5032f065c0428c128b8f1504297862a8b5323b49ad88468b4f07840ef89128ac3169c43581e103be49f4474814511fe16a447686df03b60a34042884711da06fc2b0816924561dd420283931205169e2d388fe8b5323b40f081df24fa23a41e3886b0b4f23b42cec59d0b3f026c0c6459d858e20822b0c1010c4e23922a2c1db03be36ca29fc59b011914ee19d88e4866b0cd41474535861a40a2296c1e103b63524826450d8382)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ce62ab823b26451c760998d2c8e371c6c01e80331a091c6e6c1802f1a351c4e2b588508e1708b491f47058e0a397c1818e22820b00f4082470586160c7470846f3989e0eb451591d91ad51aae2fa85f71b9236546d3408b8246022a353c1c7071a1d5234fc5390a5616fa22dc45b0d3e39ac2248e968d3f10f421b8e708d3b0ac44ec445b9ab6116a34dcb970c262e5233dc00d2775199e2fa85f71cee365470a466389de311a22dc5090a1648cc3318e8308b6352a331c45508ae357a108c38d042119563718c6c8c8b0f249084631a51653e410e45858dc616dc2c285ec8c5f0abc1608b4e8a6f155c29b46118bee151c33a85830c321f8439d80df000d125607384948bf334ec17b415d82ba351a2f7c15d25f5179e041859704b5174e2e98b768a6b14d482645dd818600a22e9c2af169914de11f924680af14dc2b5805700510a7e2e9829e802b00548ff4417802a105a0a8c01502a1173600a92e48b4f00548d4459f802a49422cec0151475161600a898e8b03005498f4545802a323a2a1c0151ff5150600a8c4289a70054269452f802a17ba296c01527e5143600a938889f700549b844ed802a471a273c01525bd131e00a92888957005493d4421802a1a6a209c0152451104600a91ca805300540144405802a150a09bc4e90b9a16843688651026e200433d43e781ca17dc3a941ab8356251a0f3c1c103cd0f0e36a8e54823b150408e41cd839a2882123c127048d0ebe3708bd080030004737437d8002348a1bcc0011d510dd60008dfa86a700046e043518002353a19ac0011d590c260008e94854b0004751429d80023aba14cc0011d19079e3698c5283370dd44ed4163979a4b320a6c3932365047631c8c4a81b71b542ee40cb870a058a055c26519f102361e19372804b030c02b402186f24e5a009c6db2949000e0b480ab004a02340098003004214f415282a3105625348e4842f128213ec02c8948804b02340b4802523920df4001854501190096046800303b6077c6d98003002614f4010842f09f600940b481dd03be231c466842121860a5c846408d81960234009859f03362362065c02503be05a4055824503b6406c04680130b3e14bc29e85bf066902ae0f081df000649f406581e103be000c93e801302d2167c1a888bc804b07840ef800324fa0094055814d01b60f1408e91c903cd036e01280ab01b625348e484771281079e49a847712590536055814d11a60094240847711b24724463418d9aba3d8a055c14d031a02ac0cdc169056223020c6c0ab054e05a2055c14d03c2077c001927d015606340b481db0a5e14f40ef89390b7e0914995418d8156004c001802503c2077c93e80210a7a472421784fb031a24d4496893109fa4e0a0c6c169078a25344a084c7129102ae0a68025002607840ef800324fa05a4010853d117a23648e488d3118e10bc27d84c701550536012859f0025047649c84811269036e4a884811299009608e802501b502ae05588cc823b036c046816901560a9446040db81b6000c04681db03be20ac1e28db31039036e0f081df000649f4065c82702d20abc49440ada40a0e0424787c2811b02340b482af056220da046c16910560acc4a84025855e05a2009c0cb004a077c0b481db002625344a8808d0b9e0a3c2cd80db0335004e0b480cb015a07840ef800324fa004c0658169078e0532065c0ab004902360e681c110f1004e012816900262534055811c80270234012801303ce0ebc14e408d802605a414c8025000605a41fe808d0b6e0c240c6894512a21b7424080cb109d063601283530dc20634042842886a702b40b44309804a000c04685b702d2036c27880ac81b713c443c408d811a0092055c54500050096009802504ca098c06d402583c2077c001927d10ce234c460852d0a8214bc29e853710860c8c46f4013802605a49ff80130006076c0ef828f0b6e009444e8e4d12a1009600181db03be0a3c2db818d010a004c1a980ab004a0f1c28640ab9156004e055800302d2076c0ef801311a6253414785b7023b0ac44bc401386a6000c0b481db03be004c0c6828f0b3616dc08e887912a207042e784f1033712042f3411d810a05a401283c7015b0ac444240258dc205a41588885028a13c4214401381560d4c28081e103be000c93e816907fa076c0ee88c110ce14b40e686e1028a41c4856901b0536004c0cd8779080a0db41204013804a004c08e88b50612046c056437d91820abc40e4353815607840ef800324fa22f40f3c1e103be000c93e892903c2077c001927d02d2076c14785b7029b0ac449c40ab83c2077c001927d06a6077c0ed80ab07a2406c1308a230a7502ae0b482a310f1000e0b48003029a0914055826103be1d9c0f390c6829b0534001835382d20d46151892883cf077c0ed8003015605a41228275203505360f3814c866b09d486341e783c2077c1dc815300060984511414d8156160400140ab8156000c13081e103be0f7c1f484e7122621e2055c00302d20a8c4ac400383c2077c001833511c202ac2ce83e10772054c43340ab83ce0cd4470800308221504297853d0a6e05344228399117223741b686d503b6071405587f0829b0cd42a0852f029a22d20f3c3351086238400181e103b623741a88393116a079c19c83e1022e219a19ac33508210d462a081e103b6) (ReplayFast.packedGroup 6 0x125a0e9c2611ac601e413c82711b9a067c0d081d31f5a04cc41147d98f8a09c413c87ed0fb21fa23f6c2371dd11fa613082b68fb31f1420187d10572502c37185ec8f8b1f14138826504f209dc80c903d1d8a3d3a3e8c7f90fa2000ca7781cf01b2025c048841106c6037428682dd29da53ca3e9c0ef00511f460e7856b25151f3e55a82a315611f1e3e28231046e3b8a3e2d03104c609d413990b5223e3b147b647bbaa4a2ef212ac2e704aa00a2083c10727211ee6128859889af105c26b47b58d621b042f6479f862a0c64834479d85560b04604479b93da0aa450942b5a7163772150c2b5054230a23cbc2c3055a30d23c8c3211fc51e3e21082f28efb100c6464773882e13723b8c1590ec3055c014446988d24d723a9c1f703de170a3a4c3dd18dd14d66a985351f4d1c7602a8053019d176e0d492312376176c23a44958bea125238dc47912d11c2e2a6929c8d970c34a0446c78f761f1c1fb46c39cba0c2c70646ab8db252148eb8e468d4b194c1ea86a48ccf0c846d045438732150a302c42f085a164c26d460386de2d5a016c02d245d031601680c48b0f00b42c3456f805a39b22b6c02d1541056e016815a8a1700b468c442b805a10aa284c02d0c05129e016922c892f00b48d74469805a4fba233c02d27f5116e0168d2e884300b4302426b805a4d620f5c02d260d074e01691d2836f00b43ff41b5805a15ba0d8c02d084106b601691ec834b00b490540eb805a03aa06bc02d0d95033e01681b6816b0aa41558a0e80db1e742b6402d835a06c46da81ad036234240f58d351b72013c3b88d69081200b467d80b508b61e3c0da81a50a1612b42508dd51b92153435583f701ce4a5c596877f0f121e144f581310f4a1c243ed8da3092a125c8f48c511b3e051c32886cf1b7a370c06b806d08ce033c41786e6836309ac0d881d30ee2360a0e9c26b03d606b422d878f08d2352c25684a11d1239dc2a780e70a1614246ab8e6b081a02d4732804f04e6074a234c0b508b61e3c28484ad0942352c7418e8920ae39dc8fb866701ce1cb43f487db08d109ae1358d1a83d707ac68d81ad1a1209ae05a8d15094e1cbc138826a894f00fc3c3937483d71b0c0d68dc31ce215443b880b50d8e07ac6c684a700b6362a253c0b508b61e3c94b8ea5094e365475887051c311b1e0278e8e83d702d42a8823303d51b0e3618ddf1a4206b46de80b51d16013c069898904e23922361c1ad086a346c6da8e65009e02d40698eb313111ad60e386331b7d17161a283a2886714ac2be41b1816a08cc6c541ad835a116c250878e835b06b40d88e3308b61e3c28480b50ec206b40d88e3d0bea38ac2a684af0e360fdc3c287db0c3219a42e28d7683631c2c0d686c703621ad43618557086649ac2f687f91f2a0da2219c76108b61e3c25084af0e3a1d24219870b036a069406b8753019e261c3aac9990722264a3a9c0b51a62352c6b28d550ea91d2605a8d8d1d623a945db8e708e3b116c3c784af0e3612842198761035a02d4099871d1b0636442a685f51b0a013c90b839527ba034c6c644338ec234b438580b508b61e3c0da81a50a161284257871b1a3634a4682854d01ce17d4582843301ba34941ca839313762dec23f8b748e1708ec3858d0d0ec234b411180b508b61e3c25084af0e36346c6948d051a3e039c2fa854d07ee2c143a48b2c8e1708ec3b0845b0f1e1d4c2578d9d1b0a360c6b6804f0a9a1c2c6c6475382661d4a3aac54d1a051d4e11d81ad0d8606c41b4875303de289c2bd94888ea706b40d886c314f208ec1b441ad847e06b235eccdf0809171607387890e123b1c084455d9f2a0daa0d6c3a5064a0ccc2ab853703b61714021926b247248d435a86bd0d26116c3c786c7036a06c40d281ad0d861424285923309fe166493a84a10c1a03e42ae45c5874a069429b81ad03060ccc0da80d50b891c162a687528b8b116c3c786bd0a120adc203927309fd157602b8404886702d468d92171a5907fe00692ca816b1d8405a81ff1baa397c18d87711b3907fe0ff80b51b5e0c843b88d7c83ff02d418e831f0ee235a205ac7730e0a02d4711855d0eaa1c1417c823f040638540218d3d0a12142c22c8e1f1aae110470b40b58ee61d5417c86bd035a142428580b5077e08fc2ab8203001e004402182f5096e14e46b28e890866110475040b58b8a367c3b9875505f208fc0ff82870ec202d23b9c7550a6e14243be8d610ee5171602182f9050a17142948dc68efb1c14708831f1ae51dce17c85570eaa08fc10180430a6e1c6c3b9831f1ca234547218d451c8a103c073854d009e10543bf877d1cb627ac6f98d9f088e39223bec5090a16355c2208e488ee70be42ab8755047e080c02185370a12142c6c18d3108b2365c6ab8d888eab1c143aa82f90d7a06c40d686c31c121d8471e8e27063a0c7c6d58d770aae4c1439c8369267e0efc6cf8de1050a38b471c84471a811c16382830506061d5418387610ee63672382c705061a1d8472f470585a21c123bcc00d26691dce71e85371ba91dc622d84af0f1d1c163aa8e271afa1dc438285371b5d1dc62588d7c8eab1d542ab82f90ee215ac11d926904051dc60d8836d0d860da48e147558eaa1d8622d84ad0f1d1d563aa8dd5062636ba3aac317061e397a3a9c30d251d1c7671e871d1b391d263bf83811285)) (q (ReplayFast.packedGroup 6 0x3dc25a41a38856029a06ac1a3036603523f4c6050c991f7624b80d68333066427f47d9841650623e7cf551b163e0a0ccc4a103311d066668cb52706331a191cac31702296c5ce8323172d118681c903508c240da38cc5890d7b19842024269990e09a466545098a1212d2214c14508511696021941a8ae71f747ff45179e863d2421f8f44892f18ec31c8404854f120415343978b26035a153c48314390a8e294825c825704ac067426987022a4a09ecb1107a23282054caa30211027e054809f0aae098445982b68153027c130826901520a8c2ab82a1260a04f2151c0a9013e09842ab8204815309a404f800304c207d405482a1039e125c09e4265821a1432054c261054209a415382a3000615ec0549489039e099404f81f511d60374553850d048e0e5c28b83eb0b4a1af228bc2610546447c88d8bb30bce305a1cbc2610af609a427e85c08507445c88c84352235099613082a104d20a8c001857b01520984a4481cf0122099404f81f511d6037405e850d048e0e5c28b8bb31d6e165414145179d8a484c18c439788060e5c1f54319a17242dc21a90ba857b281402c8a10854f045c13442a3847e027a141c59d26de095a134c2610542098404f855702860364130809f03ea0c642ba857b047e088c15182bd054e0bb4053807b01521f3c13480850ae60a0c28b42699e3209a477942bd813e15ec13081f5063215d415382bd05db0efc33282ec854f09849b642a384c20c649598ec50b82497c15e8ec50b36021405487d90506145c7898f15086a3c5a141c09f03c60a9c15182971622328414190bf21861d0421e8719256a332228bc0c704c6522428b9117026612bc7ee4517809a00cc03086f50e66083c28b93dc8fb3422c8468435211d0af613082bc8fa346b478147cfa0e209a484947c780f2123412b4319981e318a15ec319057a274a054c09f04c202a23c8cb6907ed1d7e00186e30b4e1a4a35ecfe902663c622b9c269217e10fc8614561840e09fc210835f0b0e1012054c557047615ac93480a88a7713fc20b94be89930e4c5ea44c783ee150c20286b90d821662131c9cf04c6453224bc10d0a1a035218cc319054e125a18cc3191621125e60f83d115bd116e313833c872f509c153838118290c661f483d119123342176c00303ee1af215fc17f02f2033a15cc79f1f5109e6a0583dd07be2b0a13bc559116d09d689083211f9d098e4e7826284e70bb420242718f22458a131d15f087a456212cc689094d074e0018572813f074c130809f04f2098404f81d304c5027e22d8271139a03642bb85710af6074c04f80031d8a132413982771b02096413a845b04e215ec001809f0ae215dc06c89cd04e609dc76284c903a60e5a13bc58b080a338c1d1427388b609c406c8ec5099215ec965805304e509c60e9826104e209dc13cc26504f240942f3906120ce10d482a427783a609dc138c1d3057215e41388ec5057e0994264901d1d8a0984909843520410afe0e98261208e410421a9213208909c63e7827085430adc2bd940684ef0984131d04b208e09a480d843904c509ce76281d3057248849ce825904e609d6132901f08c24082139c75f208909c62b0826504ee3d32131c5e720890966150831883a709d4138809f04c2074c12c8223047a15ec15f80c704c6179c762915d1e3245848498031009a018437a86e91bf2455a131c27504c609c413090c7099242fc21a9213218509660e9827504e2098415b82b904b2179c762915d1b0245849bd8497063109662b8826304e209842648ef30c6241c494690be83a709cc13a827104c214ec7be934b0b1a01fc12c80d9056e501c2f481d2848b19841de409f898e027c12287c70af215ec3e78ec5209609842f390450872411a3e7c2610f5650323e3c261048a179c04f84c7208a116c3e382b91b02411c18c875f88c2410a263c261048a179c04f827504e6131c2bc857b0ebe3b148ae827522c21f1621a91508ebf1eac7be44c7813e1f1c122845b04ea09842f382b91b02036418c8ec522ba458424bc46122ad0c666208b7484cf0c64826424584c209140448497013e406c1338f5104d2412c82392cd273a0e5e8228435208109161cb8244892f027c13182450af60afc130808904ea431c29d84c9217e4b349ce843521850916263809f20361fa415c87c70f8a000c2b894ef11d6125c5a4824516d615ce27683be898f027c3e387c504c609d429d90c709921fa415c94ef092e4724860939d16ea11848614497872653ca04fc49708b60994138809f04ee3d3413c90250f8a100c2bd82610112408c80f92cd273a40842308c29054e32c224bc27104ca027c22d87c508063b7c47582370fa21f3ca0583d124be2daa22dc7e9072f15ec15f409f84c20e5c04f858d04b24d2c03f82610112000c2a98c5b0dc6116c0f58569098d0e5e04f826104ab16346ec41d3800615cc2a985eb03d6101204fc2611ac654f43ec82611ac601e412b8eb70a6254f43e2827104f21fb42f38403013e031c1208ee903a6003402082211f5a0d141888133072e1d7c37d806483a709e413890611ac6100c13081d3017a084c239905b20ce11846598c8307022a3a0e9c003005208840ab82e70919027e1308d6300f2095c75b853104f209c46e687c50006090477481d3104604cc7d6809f008205d4246871d04aa) (ReplayFast.packedGroup 6 0x5a2437cc670809074e81882331e1506663fc81d30332498400980d90132024c04d876710ce217c8998003002615c42bb88eb139a488c139802890cf447c88d844b222d09ce0018273077d074e00980d910de0a14930809b0ece15c44758877063247240e9886686333c3c116908682d314f40b49227063121f631a8dc490f7450c894844b227921be93087670c6106663fc8198850703d4067419990f6004c06c82890516498404d876723924e741418d3b033221bc89a9129086a44f243dc7f90ece0364009828b24c218c243cc27f045a344243bcf0b045a41fa43ac2e3077521ce430899f10ca30d489f867522810c6618c8297210e4224225908085070a0c42f899f10ca2f2a438c22b04fd21be590884690db000c2864867933e219623b909d10c3219c432485f90c2217a435c845225121a6434886b18d20f3464f486ba79a0f6462f4869961e4f34580486785520f841e38c2690cb0aa456e83c915d1218684283e1078e2dca42fcac315662ad2429c85310bb1ab44fa81bf09ea4c9a42bc5710b3d21563ab81992605135629d84d503551cc636a873090a70aa462646ad95c60aa455e46538ca61ab2421c071104509ce12882730779205e3f6834089ab135427f442388463172046c08d186120366ee8cdf24c9201e25588168fff328c4038cb28fe701fc12f4757a97e13fa22dc4ef08b613c49e0445b89de13c458a421190ae2a043ff402187b62d02009c021013e004c2bd889e815f210c46e83931181004e2bd8021013e004c598888f042215c40574013813e00845238b3f101a2cd40e282110242004c31f87f30fd61c443ab81391f2603ec168830508b62cba316ca5f14d604945f344ed94ce2fec1c98be284930a5c1244211901a008404f85710af6223c59a8a4716822cfc59d84ef072619146e28211166618b431a8b2f09da083459845b39e5a04cc80140af815e16ca406c57b101916ce20086e30b6617b240acbbf10c22ed2406c3a5013e00843b38399148e2cd40e28b3f06da2cec8e48b3708ee275459c47678af60e8a34bc85d2a2e2fa20f3c3d503cd18c60438ee1045a403a2ebc6e30d2d021e112823304623baa010c0870446008406c880d0bae18c40108087139a1d9c406c6e3080217b42b880030b65021e04380d9139a175c01082230c621d9e2eb85d50d82088c1b58ce303c21ad62bb84048d570b741d245c38122025c01443778a76417c1198247906a3c9c66284391e39021e12391330f6a15c42bb89cd01b2008420088eb08d2088c408809f043a338c1b4836b10760e9400193ad05ba10142cc807b0052025c1bb808688c3205477882251dcd0dde1bb899f09e213bc56c4377a6f6113c104c4552299021e2f186b50412021c4cf42478ae2273406c8021080223ac23485770b86088c10e85890b163b143b3809f1022091c29d94c129f60efc1318377133e4d9c40a4247804217ac20085c30b0e214c3b3809f0bc6273406c88eb08d2088c4088091012e00a40878aa710aa13845e582470d6a53ec23083db041111864618bba86ef272c4cf8ad7010e298c5f485c717bd082690894dc8043008404f8a6317822f9c5f19403045a1aaa010c09f06ee088c1d180210dc6520445980890bda0aa48e480d9273a2ebc5d08a5d174e1b6c406822508c1021e1548223010d008601082090446027c1548087a9f62ebc0438ac48043082404f885f0041214e6c08a4d23a9082611183a30412000c0e792db0aee22cc06c80dd012e143408784bd095a214c4ce83db29f5214e00188530685082604f820906ef0e3c1bb8a6084130084908822309de53ea010c09f14ce2fec5e3802104122eaa431c3d5179d1c8e1e3872290c30f8456346ad828a1ab242fd4e317f921761ed83d915b1216e8b08f7b08b2453242cc44b08a63de2113c27f10b208bc1138d0690b309fc68882291b51178e2f18be7071e29aa2f1c391072a298a0f6c5e303d906d613f81b48d6b2f8c5ef8be70d6a298a42bd17d15023e1a42ac359094203e2429c11304c921463cf8aef07be2bda427c4e309e22aea25ec003097a06121e8c3d115dd123616d848c909b0b6c1dc438389de0e0a1e2c3c507ba2bb23c7c3bf02ae1e3c1dd484b8da64a12424cb7508ee2dea21bc451086e11247c04847971a13ac55e438389ea2af20a4c149108e0e0c1c58a96908f2d7c1ca839114f52116794913d089a3dd224ec49d239d0dfe1ff80ce86df0dbc1bf483f9e363c4c76a94111df520f61b4836b064a0e9241dc3691cc60daa41cc411074520de65e9098906b33147914827889610e48a543e9a12e10fc84f43d387d2209c57f83d3162920ce1378f609063100420284970842511a417c5f720d120ae60d8a928c07292c528838714b10dfe3018b5f07220dfa414c5690c79209e1e283df160d0fa61ee83e907a23292412d3b501b11d261f487489047129c21083408f3f0f5c1f183e5162916ce2d685b308261f720a5c6e302950ae615c879f062e401a410c49706cd207609093bd26d1206e3168dc49033125c1b54509894e142240bc59908092056119822d2029204e5b78653172d20462ab9234900b1b5c32348038a9a1544594906e8c571554253862a8d7b155c982410b8266042a0d2c1a50d7920060888028878319841e047f18d721fc23ffc4351f211fc62cc84968fdb))) (q (q (ReplayFast.packedGroup 6 0x21e31880871db9228e233840491431fe424b8368913f261c4e283931375057e00b815f0e392276a23926091373c44898912b228e013c3ef48018232200244cc31d223522562698c5691271c74965427584ea40c2422c0f305e906660cc8845224d1216242848113f1223e269846e911b11348a84761988a1d841dc480b863a4c92138c271208d10de4058a85086d222e2428cd690eb21d424194d890eb27bc5094445945e0f245034437999e460c2298f868423084421b8875088922262c383f890ff21fc8294881890211e4638482f905e40aa43fd185061643d243dd34f25a114d673a853490e73d4c439487985be431243ac45719b11fc6240899e8e8f1b043f84573807a4a6a28bc9010a2e29d41548a94850711dc5f64173802605ca079c0f3050504fe00985c0827b274c09e813e827713cc09d4517858630ea164c74705910ab61568b4286ff145c2b9844708b23fb207ac0f501e60dfc1784873a0a2300c7aa46038cce463a156c60305860ab460443978b1e0e5a438cdf5187911167c1844522e51eb63d684830902270a09dc13b038e2ea2301cc6b055230320a4cc7708ee31ca092c1490c0621c41c9812490e332b45bf486b88e211bc0d081af0df121965b582b1168d1f7620087dc8f3f1e4c16a47578f3e1d5c16190d690c350bc5568a6e897312e46ee485d85aa1e4c6ee479f8f3e2c4225cc7930971215e68986ca886714cc2194853906a2e02424c3c916dd20de52783c914b520d61588b54905748445ea4821851a16341fc446b88d63762162c2c51465079e55f8b9b1726079c5b8480789a611d23cfd0d705522b923abd0d7055a2b7a1dec2db077a1ae441d44898a4e1222363c5391a2d184618386108c9f027c4c443c5878a193a34bc79f0d2d0f161eb83c48d5b00f436342bb8db60aea330c6010bf1023e1c9808e8593027c164460b90e221e22f1c66110e9169614285a48383070490341b5840e06d2058c3fd0161119604f84648b0307842c044fbaa7613ea28cc013056d135604f837683ab0754734445b85be0ce2220c395142d10a618d831d1fb50dde2f1889e865b0cb42258ae0865b44dc21a913e84e700a40abc15704e50c8e08b92dc8493092443d40f781ee094430542b98006201a0a5c2b92725048e18e83072059004e196801301b2048c14488eb0772024c2bd814b0132000c20885af0b6a125c8e4851903ba0e941b6926b0b6e026c20085e90bd606b42b884d5082e167c41180fb04c6217c4cf8b2110c242743a080592706369465b41238296004c06c80990126000c208832d0f6a0dac2b8857b0aee23ac899821d26ae1d0c1d2858505f2081c1b683bd0136272c042809f06ee0a3c963812310be267c22d8861213a11dc28787bf06461e643ab841f26121fea191d0d92342442c30891a2824744cc1de800305a60c8c214812308b611048af4429864644cc270852f0eae17b421786cd0852048e35681228853272c220944d0a2a10a43fd87fd853e1efa1bbc14b0026036404c809300060cb43da85710af615dc47591330e860e942c283bd01360a14406885519aa0ddc42f4123999a332c36781228ff730ac4ea8c328ecf3cb411990648883116c908844118ca1b4c669474386ce54ec208465390561fea191c8490645110623b842883bb20840ee83628247272c5498cb9185e332c64f8caf161e3334319812307fa194a21bc211232a3e64220917c842310dc108473f8e7e16aa1f4c3e910fe20dc116883487d33c9c3fe822d07d10cb68e4832c8cab20ec6ee828e865b004c0f080d90296195416e80990a1a024c20887671102015c16d82df01360214168857b22661ed42c28369040e15dc25584050bda1b3442e8743065a214c42b85ed0d9a44cc4e5899f10ca145443088730f7e0a7c84e48578ece219a3a1c57b03c20b443b380d9010a004c04d80990126052c20888810caa0b6c89987b50b0a0da410382dd0a1a015c47582df0aee12ac202885710b90a7e3a18799053d215e0f0828f101a0dda429c9cb1056215c23b85150f7e1d0c3cc829f10d6307c56f8c35098629c2214d211161210a464d46ad8552214c35681451841217642f832313960e0c42487fb06f61efc3a1879910ba11dc444829f853e4c24121841f0b3122265248ab109862d1a42eca5316da130c55b484987062174908884916d6290c55a485d957a2dec5b7814510b919560a5876701b2004c0f080990af615c42bb82030caa0ba4202888784a20a3a442cf0f046640e2124c2490892113c89546558026036404980990ece15ec2bb820311d644cc04d8dfd23ea0a3c8d68d5109be195427f91e10969220e1c98ab49103004c06c81e102960d5443b82dd197e139a43fcdff087208cc1128eec90ef15ec1d2486f8bd217ac2b5883090d70e441c78a7690af215c65a8b091936130c547485787220e3c54f482b90560e3c1ca8cca8ff72dec5ca839314a91e0e81c8b79224d1d9e0a5801303c210042f485eb0842215a2e6cced19b6313498b8caa83231b3c0c8436faa76173202cca9115162a4c5388059151d09a63c185aa83bf077c85b414b8af6052a124d13f224e115489e41dfa24609248404199908a21ac2288f6e82d31fec134414b8332004c2db816902960dba0b4c01301b2066493085b70dc647543b385710aee19542ea886f03be) (ReplayFast.packedGroup 6 0x23ac4e687d72446139c1f884a1095e058c40580f90a820e7a1abc0d900fb01f4362865d26aa0a241ab924507fe154c90a923b2a5610cc2b4856f031246f441d837086af1b1403e8003047a16c42a98575002a27741ab839e8d8b101c03e80030b6215d400a86c5012a000c1b6862309fa2b444688c2d08de02b237cca2b189e0eb446e8a388d8b08fc1b6828d1bba21ac056c2a7015915b65158c4f075a28e480988dc815b28ac6278d6b032a0eb203ec407047a01f400185b10aa615d400a8357015a0a242f1839e815b16c4001807d0aea005411f828d0aa6000c11e8357047e313c0648a39073e404c5158cdf1176272c1d681a905aa02b423982a686af125c174949a80fb101c0018575047e16c42a9807d05f215b4200849706ae27f4311853523ea230c25a43578ada074403e82f90aea08fc00185b10c46108c1ab870d0a690d5e11f828d000616c42a9849708021a3c2b7853506ae1be22b6c07d02570be41cf407d80fa0e648f2407da3ca000c2ba8015047e187c32b80030aea005403e808503a208fc2a9868d0256032442141978c9e41443ef906882570b3c6f38003002a187c19392dd095201dc03a88c50d8a04aa03ec0030aea005430f823f0cae08fc14681d1000615d4111826106da138427b82d500fa0c9c43582a71092222c3e788b502ca21f40cb407d851a005430f85b10aa6431425488c50d8a4f943f9801700fa15b243ec9ad135221f44d14197932a26144c8899713260f1c0cb48e1946e2af49908ab891bf2e745ca84f3158123760e380ac8e1b47d425a46438db2190a09ad1e50e1a04d2461c0c90add22d645a88da8fe3081c13f88c285871d5c1e382c3115a0aa461142c38586219234ec69d137908061008cf2818711c423780c319750a9e15387f0918b0054209860c916b03343e74731916a21a2218c4fd0311108e07d836d0de5022e51583ad011635aa0c1c1a90342060a0e6c1cd0e61093e69d824f086106ae1ab8359076e06ac067408d884634fc462808c91b73b946d08f1e884723142118d3e91173fbc5bc8fa88fe3222c50d8479143917763f88b02818303042ee48c980a611d245bc0030d4204540a842299e6208a485348b5890226f243cd17d16f24192423c6270749205e42788468caf195c13d88b510f2205a45ac4a5064e183213dc6b104f51b0e9c283a28c6f324464b863719cd05f63618dac82ef05f40bb80ce91630c6c18e8ff4913f119c91d489b88261a52304c60926a921168a68b79208d0ede06783b710892246208836a9093411c6d0914c8f1f41245bc914e8abb125c2ae4769a3d64fda0b6cb9710922dea091c12302d903ce07982f10ed200b2079c3bf0f1e06a43b480f290171da4411430380723d52091c12320da0c0c88940f581ea0bca138c80b04e1121624289fa9017202c834831f1f510316103827f02fe05e438e80c4906313bc2718cc7072633ba1c6cc0918660e3453840c582fe05e406245ed86ca17b226fc41709bd19e603e80ce8c630abc5aa45198b6e14622ccc8c92239135646089c48973104c349444588420cea220c441113d089e6ee82928043089c5978021166910ee33c91470cee450a1bdc6d31c620dea1b2c9c713760f244dc41df8526377417184b8836745348ac843f22c1019e0d98067000615ec3fc81df0ae215dc2f485eb0b5e20c20efc1b300ce000c09287f90ae215dc2c291330f6a0da41b281af05be4884255840503be0f063e8829283bf04943fc836505b60da409488cf0b3213ec0218087051e234c42f91ad04c506ce03381598af61352068c4451425019e0ef8013000617a42f5857b0ae205640d980d103d616bc2db859f0332019c21d84e1010210841e086310f4727044dd89c70c8a26e2318c8b50c62113418c46319d9608b47ac41b38af6077c93586310ae217ac2f48013000607ac2cf81b30842129c19d8e3e83d715ec28c415983be17ac2a985e900061634202815900ce10ec210885c82b317ac2f4828925ea07ac0ac934a8bdb26eca2689c084f326ec4e08891138d077e7bb857b03bd04d64d08135134d077e13c801303be449c787913f223600cc12488b11fae152425684a1082a450489d87850fb6420a0efc1df01a63c342258f1083bf09848998249065a219c03d80130bc212b43d185ed09f20b540ef844b116e226a0efc8b503bd17b605080430c62234c4d089ba84f33ddc2bd9133102218c42bb8571013e219c59a85ed0dc609e45a083db07922cbc59989dd26aa499419645ed811217b246ac8d515f228f41c08b1284f309e45574227844e2e041eb8b6087bf236c46e83df152523761c683851995232e5ee8ba511962f8246dcb5f18d20e4c53e43df870e2aa2113c3e507be2d620d9c0130366089c717922103a923666c5917e91a712bc25683428c4718743118404919f027404a836e918f074421580a0906f20dc5284755918e261a220c755071e1102466c5990141232688b8455223d231e52882af1491230e08681b091832dfc1578b528b3301ec1298598917f21d445ec2a9299108c611882371dc922e6021924e84d315241348414916322c47bb8181049122de788822d211122d6786822d210122c6196847d1eed22be33a8dd0865b0cb48958f8f224d22a60228c4882bf00640af48a783020292079c0f305e5229623a80c32595)) (q (ReplayFast.packedGroup 6 0xc64592f919fe195c26b846f10f21e0c42484030e82086441883ac85c7008c25882f9039a04442ac826105c60a2c04387ad0f06236c44581331ba50b8e01184ad02221564108ccff04210736088807c835b2e0431889c68223008c08893470bfa17ec0e68067040e09fc0d641cd8af604441d2418387061b1c56141118046000c2b886210b3d01662a08b21164e13a458e402380b216dc01140b5816a27a202cc003004615c42cf85e90bd6197408885af0ea616d41e1849705be511c2008003004616d42d787dd0cbe192c32e82870bc61d4c935859b06da0cc428484e109fe060c91081cd00b20754171405985820aac43a8059185d07363d188bf03990f0e93082bd8746019a0e5c2af168901660e5850f0f7e1f043db87e305821ffc15580591856016c61a86d3090a1a020e6c2bd142603440e685cc857b0af41e182a913e50af64f282bd14190f0e32282a913c50b8e3d182e30b9a2dbc5c68b850c2a2dea171c1cb0a1e1efc3db8b25055e2d540e5850f0f821f8c15783c3168d044632e8023000604441a183410af615c42cf82df074508662748cc083a30744277874083a30abc0afc4e30cc504663088a2509d228ba088c65d004616bc2da80030af615c42f585e90b3e045c25781190222177c0af871905c61f741d1833a82bf07442f485eb01f616bc2da8261000608641d184010fba105c0af870d08c2150451f8b2115ea2c3c0478b1a8e1b217c2e542198676019c10c849f0a151be627784f515e51bce46f88e107061b1e2788b968cbb19741d28023000616bc2da806710de498233dc79d1c5119e64da89f70552277a32ec57b004518e6a6182af10e9184627784e31451182696580668bdf21d416088bc8b97075442245c9933e120c38645c7963e2c8a2dcd35f148111a6234867a8b234d44045454189e215022b7c26f0c210f961f28bda8ac31644a8044c783c21f4a247c1db098d0e061c0848e897b073c25e449f83c21582242c1c70b8d0f9e18683e688a317242e587cc8853154c2624301811637f418043e382a2061a1e5c3e3078a0f2c57f400f801e380a1f2c3d707960f9465243d1822a043c0144361830a053c0aa849e85df03bca25860905dd0c5e2758ad285e716344e892f484eb00bc6f4878107ed09ce04f862c84cf0f1462e83d11769008ea03807d004504862998639288d008e0118267022e0482133c023241a101a011c07d0045052e1598a04804704840a582870046156c2dd858926aa0a2c13391e504ea1f3c51580ad04e613bc8a2427581f613843e78a2b075a02b46d28d6a84cf166c0c491e509c21f3c51583ad015a313c13984f9038e1904a2083cf193a0dea0d8c20704fe06c20a5d1e50296008c3638121060237dc077944b279e099c144882084cf0a349aa81b10d72233a0cdc76116bd06662718aa482974794045c08b0cba052c1338fa682970c4c1888fae811709d4214903f063e3e92011c07d0242008c145808b0296066421840238116052c011819981f61bca0a5c3df09062632011c08b02421214180843105124c548fa8022811747940a58121051610c407d8c4f0f9e404c045414ba3ca052c73d8313062e411a0c5d25f05ed04860908406810f3e54043414b9cf6226481c412180fa000c1b081210802052c0f9828b0e2e032417985b1092e15bc0cc414b80fa0d840a5845105e5052e03e818b03360c04001812106c216c42dc84c505d211440a58274898b15d4202414b8e62052a228c3610e2d066e1b089fd1042048403e836103160c042ba8dfd001e27f4001801505d24f920c5c36123c904861b0807d139629e4090828b23ca28ac6278a39075a0bcc80984c503361f0c28884e11462114424085ef137a3db2090c36114f2272c03e91e5060228ac6278a39075a0b440c58f9302421d6c90787110a2204e427094a28cbb0c5418783171fd511d6064847486c301f40f7920d06761be436386e527a2197416d811903a20d84463828d27ca16343f986788df307bc03e80030cba30942ba80148cbb01f490680fb0df219721b0c361111119761c482070cb91be60f781691a6e2a1c24186dd0df10bce139813522410bc6179815705e11c5e4c687170f9f33d4627471796be1c5c1598761871a0e4c5364717a86a31aa2a0c4f50a811c3638b898b14160f1c4d743219fce412419091648d8b10041ac85868d57138c2788af08d070b1c8d542178bc61d8410b84048cbb0eb451c8c4f2066207232bc0030d8e33fc44782a68bbf030423a42eb9fba0c848a9415f82be0872162c2c516aa2e6c15989c684e7313c8f28613015b1a0c8db407d80fa322c91d855300fa09cc0568cff00060fe4645809b05121b94175839f0802161c1ac90cd011a23ac29d826285d701f437280ad07321f5c17540ad80fa0db4056454189d633b224ec8db044a235a1abcf31045a429a112c22d044a3b92056c0030aa61b1c67f888f015909ce03e827315b50bae3638829111109ce11f807d1041020e0018ddd010609ca03ec2eb00fa0d5c04980990006485491d88392446139c1d186ab2709126e2a7920085d701f4175835705120dc6475925e85d708fc11e807d0b62154c2ba8357000600541b888eb139a1f5c91184e7093a058c2ef825904f6195c24d839f05d623121b8c57506ae000c00a8553047a01f411f85b10d1a) (q (ReplayFast.packedGroup 6 0x60426385c327d61f1c07886050af208661cf874706d5071e11e803b014e088c020809b283203c46fe8537051e217413089cd11d60e7c1b586c10966315c10c40a780760cc41cc80030082004c12282430342073c053807b013e071c2388282848b08f401d8093139a000c9118800848701044e680dd04ca068a10cc00f0026031c25784610c0a13ac02c82188317004c1e281010c9500ee06c823f0af200ec0cb88eb139a11a412288eb002654841cc83410316082c25e84e10026027c12186c70d2d071e009809f0d2e0f1427886c7038d065e009807c807700ec0cb823f048b004c04492cd0bc500ee0cb85750af2000c11f839900761a64a8684b909c21b34121c013013e071c9668282838f004c04f86970c96071c28983810f8500ee11f823d032e0e641b682230af215d42ea89cd11d611a400986e506820be4001809f0112208c34b864b080a0ebc121824502c2073c2e192d301c20a0c2e5888b0bd615cc01d924a848b08fc044882306820e64001820b09fe17e42f3853a8487192c0448013018e2a9c10583c50a1613c4332865f01ae206c3954197847e0a3c04c80930aea15e4001823d032e090c34c950d0972104c1cf84e10d9a104412280250106315a122c8eb0126000c04c839f082208fc04d82610aea15e411e822306da004c911824505c209c45ea80b701961a749088bc285c3004c063867a8487065c4e6823f051e026411e839f048621748d68ddd004a1602121c39f047e15d42bc823d139a23ac04c809b0006004c29d922316161dcc275824500b202341904197847e0a3c121809b04c215d42bc8003047a088c1b68013018e0be41cc8341139603dc36486992a1a138447589cd101a315c26f819724462f5405b84e705c218dc5ea882b06b61a0231bc47919ba18dc6e289ff17851b2614785750af20d0407b809b012623ac4068855096909161478003110e160412284048d8f404c36e8bfe870317aca1183812a511aae931879309fd1a5e04f8be328f22fe2340cccb19e232a4675887b17890b266c7829705921cda275c4eb02923afa33dc149032f236c57e81968cf316fc2c5889485d70bac82043dd87ba2f52331c0c92599197e79a906b177242a232ec0130c19195ea0a8c628bd72f245ff88dd17f1171e5d88be9056230022dad51b17c90f2e1588be286c3171c58f8360862f13c418b43c5813e17ac566420184023332133c3c5079616d4133465590c62fa2325c09f0026522a1e3c09f05622b141e38ba28c7f05947c446318816013c375461d9d9235747834615802629a45fc8bff257a2f922f1c09f0bc5184604f860d05064fb20bbc86d02ed0896112893c8c1b027c3dd4479890211e461c45fd83522bec92e45fb994e4142036c06d19b9153e027854e8bdb21945b845ebaa4e2b522f1c28304e21eea2eac80320ad174e58b8b228b9b1ac435c8a9d261d121634b848489d71be427545cb91b2419a185cf311dca0c2c780449d96f247147904219893a0864027887f04322de49ee8b2920d516f625180f885e70bcc2de4485890a20522e4c7ed067916d65e783cd159912ce35886b9261e12cc34945af8a9a1bba1e5c3cb04cd153e2a791c48ab31d5c27888aa8a5f304463e82b118dd13ae57b84f118f105264408148862f0c5c5fb43c18d560f0224ed0ff20b20c2c8c944998b82122444d446f8006337c92f932d191610120c5c5c10d3e1eac0c542838e360a0c5fc43c195e613ac63a436189d633a21adc63f17ea3662191cb930b422e5a14fc9c30b42271a104c1af01f203020e8c67b0cf102d605a887682db010c10140b58af602d2068c85901a1057e4198f88816b02d415b40d1911a3df205ac57b07061ed405a815f07460824001858504c20be40ea88db03aa0e8c130836d052a373c2e580d106460b6c4458365106e05b409888c113aa174a0afc3830f6a15dc2b885370746057c9ab9221035e4b2c41e415f8006161419283a3080207e43da913303aa0f0425a843709160a141dd835b0de63a4404a883d053e12ac4858ad104c604640e8816c816b0e0c3da80b50746057c104d3571d0e48840d792cb0ca9057e1d1826105f203441aa85ef0939034614a8dcf06460d0205ac3830f6a15dc2b88325016a4d5c91092cb035e1b2205ac32503f214dc001858522660db41e08437050a0eec25a815f2466489c24c85d5119a0d840b081b90bde11bc06880b504124582068c2ab05821fec61740b5816a03444ea84ef1469057e1dd84b50572098c24c852f02c217bc793846f02320aac02d815f14e514be2e4805906b50f063da913300061284297860d080a0f0414288cd057213e4919435ba2be468c8d0910b0ade436214fc3a306b6081c19281f906da15648d682930776489c3aa85ed1182399c95793210f7e2e0c14f8b4c8ab3193466a88c7050a244c1b2883702da230499085d28a8315bc77a453f9e0e115478245099e4614fc78e449788aa10fc7fe44858e9221421c1c3830046501a237d003221645f435691a2870715ec1c144618c0a136220bc05908c10f0e01185c08707008c15b42e38032177a118d3e3147908667738f3706163c120e6c231110904461558c328047000c0118111039a16c430e8428839b04442db840682230734011811110e1073601182f9039a04442ac84a3095a0b8c11181ef04c2) (ReplayFast.packedGroup 6 0x5ce2a493dc823b194c240886081fb00540b980d9012602640cb88d100060a2c07e85b104c2004c4758289044615d4214824107e20474110818700920adc0b48a8711aa120427891a31e5a126c83242b78026031c3c18bd508f20d848a2903b2252153424e4289939a154c0098289010e4b345c3855922790a262a98013242a22820b9c01505da1ac435786b700261a7c90985530f560a2400182b701b200ec24488eb139a137492f846902e6209411d83690b92045c1714173939a088c001824104420d9c6b084b501de170c0b942e3813e0f1418b82e285db154c00980151bb214f424c4289802611aa0dac54d0c3105ce009809f0d2e0f1414184f110f100560b98015040e09fc343868d002608f444f40158aa61a1c3468173036a000c27e8013002a1a7c6ec82b70e52004c2a99521047603649ae8221093e0cec3ec8610802b1a342a98173040e09fc34381b5000613dc0098261002a3e54111823b25ce0bb406c88eb0512024c92f811d14f216440b181490f050bb600e8444856f004c33c417380260adc24484fd09ee1a1c270817305924fe43d595212426315c171c2411396004c04f86970c960a0c28782ed0f7e18b45138799105a232c17192bd28421852176c64b00260f1404f850f0f7e1e6446592670dc2032c30681f505c6195c17642e3878e04f2164c7d7007505ce0b982b78d1a1a1c15b80130fae227a15bc01300fa09041c48824850f18fc7f940f5884203d2125c1bb037e298a11ac77124bd085610a838f072a328a10aca8d07222a2a090c2df02410346068885a83bb287c43a839103a9054606f85c50d95042e04f8233238902ae11a83150215029e2ab8f9480ff027c06991c480d73c2487c806b205e08cc04f8551221a440c06991f280d701ac877807f02a2438c04f8403176a0c4435e8fcc80d743e403f806b1ed64ed415b911480d73c2413090ef02a2438c6ae9115050e42cc0668237080601ac05382e3080608dc02680ab052e0b241258744814f156c03f815121c64c8c7e6831116b101fe03f9115042a077411d815121c6029c7848237013e004c03f9115221a23ac2f28b3d01360a141dc88ad21dd07760ee80a7002601fc88a815121c643bc04f840317ca179488641dda0fa054487181ef050a42cc877840305e1029e0a890e3014e07bc14290b321de100c0ee907d05e308ac6eb41dd814e054419e81ef0fe24b7400b92ca814f054419e804300fe445405188a700f6444c221910680ff054403f8f6b05160cf405380131c6d029e03f8f6b24d608ec03f8f6b0516156c0a8907d05e642cc877879521c501fe04f807f014e0774859815121c643bc2018ba5052e0b8e11d907c83bb029c0a882e2814f054487190ef08060cf40f7807f010a156c7108f09019a08dc4dd8c6313ce0ee4053885f0b6207743fc407f82a216341788753250601fc143926325e90bc614382e391520cf20a8c151047e49ac06c838302a10ade225910c84a708fc92742159aba3daa0dbc4cf05a905468869115089643e20a7c173056d015e07e805709fa092202bc05714f2015c07e8003080213f48df930f024a053c10a8623036e054404d87168337066c1c68387070a29da0a8c0fd237e12c4218414f919e46f41b4405789fa03f42d4402581fa46fc07e84fd00ae0b8c0a791bd047607c40018575031212e414981510c1e11b4311810f04a600a4012859485c703f40a7829482a3053c2898056829f000c07e809d012a13f498782f7029e05444488627073d0686a9c920482a311b430780570136000c07e84fd034207bca158595013a0b8c27e809500060f447488003029e025404e815100520f442de41a185ee090402b414f85ee03f427e930f0aaa000c02b8575082618040a781ef047e233c178414f85ee000c2aa80570aea180420280fd09fa50ac04d860f08da0a3c4439265065e090419484b7029e06140d084730b2b0a9c6278a2b23ca0eb43538d6a85ef155400180570aea03f427e942b261e025404e809b08da08f411d828f0b2a18042029265110e0cbc17b8019029e08840c28543034211cc1538717223640e47eb831b23c90bde014821305ed165602b80fd04760a3c11e857509fa50ac9878095013a026c23687430442217400c8053036211cc19c82a721c24792289cc0b01fb4bcc011405780ae026c236840680af015c2a985570529015e23684fd086246c48de8115021e03f445b801700ae15f207ec43109fa03f492a846088db000c37185b70b4e11b2285cf23045a4262175c8b105d5091611f824489d707bc3fc44978c0e125c7f884431fd9137e7e3843f1f8912e6350809b18c50f5e7838efb0cea3c220d5c3d907ae0fd207ac1ab01e9096637185550d0a16b42f48259114512ce00980b488c3008c14a40a98bee039405443f58e3e004c1e243af8b163402086c10d01ad0dce03e85c0849b160c12642fd86e60ac417e43819c9e343c6a6437380260fd21add17f064345cc221917c85c3115475e426597122ae42798b8a84b70dcc8f2402d81ae0d6401642458476019a121c30d281d071e0098382830f2324110417783520822089c173007700ec06c410d8b2a096a053c1cf030e04340898176807700ec00180a711d627340e381970fb211a404883d0838f2734475823d0076029c0018041038e1f6423481cf0122))))) (q (q (q (ReplayFast.packedGroup 6 0xc94199806b00160be41b6807301ce382c707802f0a8e10543bf86e921ce013c20c93ab0ba214842b18b2d1a160c52073c081064a0ccc035802f0016151c20a877f0f4a01cc24a86e9047e0be433a83150a4614849d590fd08b23d94408826104d210fc22a85e121f643fc071c729273d01ce192833300d60204017800b0a8e10543c287db00e6038c841816708960c9488584a1221101ce040802f00160c94199806b05f20db403980e3864a002c22590e880e7151c2b980e3020a10543c4870923d21dbc33a861b062a18cc9be85230be61ec43d787630fd6201432382690db609bc1da83ee80170c94199806b05ee020417c8f0721ee002c0218f6906fe0e3c22b911080170bdc192836d05f20204199806b21da3c1c01790f72202013c11f923d04c20e34888854d082a1e243bf86e90812155c1c7816106fe0c5c85881d700e6002c073838680e701a403980a1220a004c22f857c871f00bc2a684150f121c248f48386871b153420a87890ede1dfc374867702ce492430d8315020a0fcc29085f10db6192420e43878942443a1c2c53f1df901be35687050376037c12181450d9603940ec803d08120e141d983690097012c03786e6870b1d943f79484831f063c121437fa1da05947b443698e421fd4a424367986a2e041558a1886c33e0c0b2914c86bb0b648bb42f786660bdc164838285ef0bdc2ad88b307050cde78d8f130d5a3bea17bc28b05ed0c562d783f685ef036401142a3802616fa104c285054502062ab823f05ee0ccc198832503b60c5419b9005086a11342248fff1e92402c02184b308661ca49138081273e082440343378aae08fc0e3832f8afa01f424443159fe6071c7f983830aae08fc03e88b285ef0c5422c82f6862b0cdc17bc331062a0ccc02882f7064a3cf42b7832f1e750cde19884531fdd0cbe197832510b90cbe18a83310b360dfa18ac31506660cc402882f7064a0c5c26f856f1f7210fc7db40078e76037c0034317847e48e2003c5f7000d00ee14285a5279600ec91b431585ee027c199833100a20c9417c825d062e15bc18a85e51f750c5e19883251f92112c7e243158cea151c2fb856f0c320bec3f0857f0f4a487425f87251f7a133c7df84551f6d0bee2a3873f0c31097614285970f3e097217bc3311fba0bce2258fe285e33c4c1378ef485df3b647838f390d5a3c8a176c08d03de217a141c7db101d0886141801304410b960508dcf01490b6618f80e50bee0b62170c133253d08d60018234802b1a3c00a428d88960b8200dc01b05190b8e0fa848e857b233405240878446021a146c00d0bbd09ce00183e2849f4334127425b8d1e3f9a11cc29503320a3210cc5d3090211dc58c42178896112421a919a840315e426241bd837606f40df899283fb00ec1cd41f385ca0cea0e1cb81106a2e6a0cccec501b1061e31380fc801f003c2634051a00e0144806844b1fe901467fa80511f5e00fc2a8809f030e07a439786fb1db6401c0698061009e3fe20c3c0511f5e08cc76d4051830e3d2c935828b00a1061e7fa844d200d015617c83a480a3401c11180511f6608ec76d8faf1ff23fd4027855100fd01467fa8ff900a2015437a8edb044600cc3de40558aca014411186e90e6637e480085e71b1e3f02029c20704fe0b3c0298055057d05ee18b83f480eb1944272884a80af015c03a80a4826f0914a0340b582520d8a03ac1170b4a01d402b8337016a501a03ac057066e4ed4982852b026e06040fe93f900ea09cc0cc4075824605d40bd871d0082244c0c39355098e0d7403a83b683331a6404f86170b3104de02b80a4821f13bc0cc40cfa19a085c4164057819e015a06dc2cf2595033e06785570af6045c0b640cf93fa07bc29b80c1859e182202bc0cf00ae101c1b680ef03de4794142828b0006010407d84b1095e12941d69257237e1da404a82ef07a202b42a28c4f018235ac31986cf0c26036c9e481c3026d015e06780ef080e07bc8f2828b24ae015c0c086910f9e1a6415b80ac81d72c4434189a6819f12bc20381ef0516000c0918041057a05d40bd8095021e03ac0678029096246fc09480ad04b60e7c15b410f850a02540ba840703de07cc1458041040208e408781af094a000c06086050431080620381ef23ca0a2c02b80ad0962080215ec40703de27f2100c7cf056d048e257812282fb0d1c2604123896205f417182bd1ca6021402e8e1d1d82048c35b86bf0d2a0bb410080ad23ca19d419d807d1d75080604d820085db4f2c2e08e011d7619d417642019ca61adc35f869507fe1774753417d8d6e12c435f8695057a0bc40be86970402026c27a8bc282fb0af404282e30d6e12c435f869505e2027c02e84ef09e20bcc04d811702fa2efa179cae9162a0ac459542f1945613bc05642ed84fe0ffc17842e385c637ac042805d057a12c413f86bf07fe1adc29b869505da38ec7128def1c0e19dc178c2970752309a176cdeb04fe1004178834705da0a5c7028df10cee1df2178c06b1c1a37b433b8de5062614ba176c401183a13bc60c42e39bd6021402e827f07fe380470e82970a6e38d472982fb07523794603417d87fe0f940be42bd8af609fc103840105790ade21d9121223a19cc88f428983a2004c5a14221a98e11ec2418bea826f285450881371419065e27184e9172d061e0a982ef0771) (ReplayFast.packedGroup 6 0x1a602f827f040e10040348085024601bc02e8d7b00e237c4706804b052e3894115834705fe2d141c48c0480d3017c00f80d51a8611640118e5680bf02040398085024601740388e0d009601a402f8e2481030ffc039808502464eb402e8071013e012c03480811bda017c6f7408184fe0ffc28e82971b62381a039c0d5054101be04281231a5501ae13f829707fe01ac6ba8e07060a0ea4603406b84fe1004201891b182a0d1c6b84061809637b40308dee80d304dc0a7406184fe10041158347147209145b181cb136d017e325809f04fe10041a382fd1781012e11f8401000e0e7201dc56b113900d60b68292805f001c1d2400b800e08fc1d24009819a034c7cd400780d200ec040800b009601ac01783d504861d3439a8009000e155c11f82f706620a1c01a9239002643547ca917101ce4262017c009000e0bdc8b8803b009e012c034806b0ce219b40048007010200bc00582f700be04c4096917f01a601bc84c850b15360d342b280610dea1ba439980df1bb6083c12183ab016101be040803b005e002c07282f9254615ac11f80690016020436583450435017e034804b010200ec017800b01ca0be408187010e06037c37b824300be0ea4003803b05ee033406990db062e3e6a035c06f05ee00240038105013e08fc034804b00160204192833105f205841439239102201ac86a824305b21d3c8bb876b049e0b0c1f6406f85ee002400381050aae08fc034804b010200ec00582f900de0c5c7c480cd01b20b140398f950a16266a039c025101101be86a83a9031e0984136881102bd00d60b08287008648e440880a121aa098403d835c801301a40258081007600bc00582f90a9a359a003c00b00d217dc025808105f219d40eb800b00960204034806f0fc2037c12183ab0d960fec3f287070dd20be411f8557000e1784004803b005e03940ec80350afa3e542af80730bca3e0c1b08afd22d6425c22381030836102c1a5813101661e82039d2390bca433a01ac06f0fc20be4040800b009601a411f8557000e1784004803b0a8e00bc03985f703b21144207803480df0be4005804b00d2151c33a8c58806b102c2068151219500262a3826f0752160c121874f0e7a0934004857d0abe0f9a003c0690096002c17c803504de160c003806e806b0be4040800b00d2012c33a85f703ae0be4040800b007601a4025802f00e6038c01a816505020b34223810902a345bc8b481b722d904260408069001608fc0a8803b009e102c17c808100d2012c33a800b031e0e9c2a3823f005e03940ec87d50b5615fc1d1834526a61d4464086f0806b0be4040800b009601a401d8317005e01cc7c38317009601a433a8547001617dc040803b005e03940ec82f9094200d430c8f851efe1f84207804f0f4a1b9c1d884bf084a0b547c040e385f20204005804b00d219d42a380e3006a3d82071c2f90102002c01d802f009601a403990d30cea08fc2fb881104c2151c30c82fb0fc215fc3d487a5243a01ec9fe84bf23c64342068c01314ad01ce33a854702ce02a2035c04b00160bdc1d383a900d64352037c7d524d901a617b833318aa0ccc17b8069234a01bc8ce8435230d01be17b833300d2469403791a70892461a037c2f7066601a48d2803b01a6012c005832504ba43741d4807b1ab20eec11f806f137208b48558053259501be0098729112e4b342174069864a08fc2ab8069002615f47ca89cd0d8501a619982f70016076404080e5007600bc037823f0966155c7ca8069045a0d5c225909a80d3027c4e189b1053e17940fc8c55004a463c05080690c6101be01d833301a603347ce8043018e00ec06980810016039417b833305f24604920843f233201ec037404b80960ccc17b916722a6112c8b1406f814205842b9404b80960bdc04280d080970bdc03791511efa396401d800b01020be418b90c7081217dc01780e503b21ab4382870b165a0c54098877f0d9e037c02586cb048605141b4406f85f20204005803b05a601bc2ab823f01c6058401d8333031a3de403990be80df17dc01783150e162cb4337866b00de1dfa071c557047e038c084803b066606368a680d30bca4524232908b09663e52084c00b0d5a0202071c00b01021ab4040803b005e002c07282f902121c0406f8243074e3de403590be8077002c17b8081066600ec79c8f1901c63be41d482430ea21e1c3858f2281c70bdc01d8f1901020c94199833105de05840b280731da100ee199803b1e36002c2fb8081064a0cc417c836d1e260cdc41f870b0e0a075c3bf81bb0cde037ca3f86ca8077002c04082f901c617dc2a3867503ae00ec01a8ecc80770be404080e3001617dc33a81d7007605840c641d7807a0c520c6c0730a8100ee07186750016020417c86ad031a00ec77a82f10752063a01dc0430666076c01d828500f201ac039852903ee05fca80883904d5063600582f7064a15bc77a825d0a11038e1998f2508963cc2039c043050a4db2035c33300d500d601a8165015101ae104803a80170bdc040832506660be411f800b00e60f5c0358efd007a187418a88110a4611741308269087e0e142f080e31dfd01ce0828073064a43c4199806b001643942ab823f031a0c5c8578583013e075c93685e521e5075e3ea873301ce3e5483c4105866612ca073c04f0aca08b46c740738102)) (q (ReplayFast.packedGroup 6 0x1c3c9158139032605aa07fcb9916fe0ac45a9404581fe4f12007c779008a003a0eec4d32599075e84b80ed22d506f61088436808b01140de41c98b2e3c0a0ddc045037606f602082950376011402081e48377053c2bd9407008203620d7c09f0b8d067e25882c8833b15c435a403f84a20eea01bc19d007e00dc7c1419d86064142082c557020a15f20cbc6db0dae2f920bbc88f08e217fc300817681af1a1406b418b863e075a028c313062201420c4d477175d04960928e8682f713bc320415989b6136435d807b259a181206ec19701ba2e4209bc27120d23ea48339047115e418a092c2d5271637742fe84d8822b337c980820080733f5c7e8809f00723e942a88ed301a604548f98fd28073113479f8043089610d47ec8fd50516156c01c40d78d12035a08fc04d02e502c604f801317ca06740e783f50b6a04f405894a10cb9045611982371f49020e5f78a6507262f72023c0030c4218a4255402982b2004c1b6857b024a00a401184410ff2019c2b581a5043a04849ab80470526014c3da803b0ca607740168691026e13bc8af91a10cea468a023c57b06da019c2b5812503f6004c0119265246e3c0a014c57b06da04940ac87f9022a019c2b580130006011c22d811f1a660ce42cf82dd1b9e0a3c14a80291bba014c9ab81dd0946020c05541379532296c1c98b80822b15ec1b6812500ce1fe40ac801300461ed408a411b8fe20a5208ac56b0af61fc410e803b002e0cac73040b5842602d2088c1cf2626000c2e18189022a09ca083c48d252903d60de879b138103ce164824081c3072469c40dd89de2e3205ec45508964192023c09d008d020e03e832080d701f41ad405f8d062782016c8c105820442008c5550652004430081e10cb208041d2401186520e9411f832900be0e9411190df0d161acc0168011033e06740d2801301b2020425191cf0aea4b34911806b051e0264041905f092e335418d814907823afa035c6b3259a027c03540bb829202dc5ea821902020f64037406b834a088432e818b1115017e2d1802d80220674194860103c21a243428199077e14b4016401180260ca430080110d121a140cc80f501e60d643628e7301ad004606e809f06520694009836d03c2183c05e80bb017e004402f806b0132139c14791ad1bfa03841cf83a506b20b9c1118d512606035c345905f092e335418d886916be041c0a481a080bf004405e832904720a4c02f839f074a07c42c0405f80220a4c05d83291aa24c0c6ee802d0d161932008c1a900be497c008832923ea02fc05d81a9095a1fa2008c601065206a402f925f05ea00440d281af026d017e05f80bb035e027c19481a50bce046c1cf835900be1a2c95f822102f63afa07ac1e109a602fc07a41b186b20d7c12040aba33e419c89f900522fe02ac79741a5834a00940a7400180021c820d2c57b034a0094a034187830e16a20d2c0d9283a02f4001809107a213f425e410d8aaa0434202400180020a62078c01306e500e62c582a31ead001602080f125ba06c405140018072000425182a480030004002877f0dd20692002c5030a0a06ec2498491000a146c20a41bb8f4e1bb40d2c1a506f900e60008039053a0df401984a10d520a9201cc039066a0de422a800080730a740dd800106a200e435482a50942115c1bc41e58472008a0ecc40307e5072e2758a788377072c01181cb051609840dd8ec5053a0dd41a982d3063a154c1be823300620794393878b084e0c2407e8cfe839706ec2e080fd280e06ee0098023037506f63178b7b055630ba0ddc09f002614044eb41a58a0e141474941a3813e08cc0f4407f809e01fa0c7c09f044106360f7828e82fb01cc033416d82da113422c90a482db3d742258f5a803f007c0fe4167803e0962016c01f005903d600f80f481e7007c0794165803e0afa0afc01f1125056e00f839682a3007c3154137803e068a096c01f08d1048e00f85868237007c0ad4113803e10aa086c01f094d042600f93ea820b007c23340d7803e035a081d24f001a1822077c22b1ddd039e1e983f50e461952067c1ef0ff203bc0f7801310c2026c067875709ea039a067c00703f2076c0f787f90026218404d8285010a07ec08280cf0205041643087f905b6040e28b875701ce06ec2d086d125ae08542f640ef83f2024c00981ef000e0a2c0fd85cd1f2a0dba073c79710a5039635c81a481c706ec9c040d587262b9a059c61f0c4a1012058c1012a32064c8f88ac8810303bc0208327023501f61469197087a4682030c061068101ce2ec88a480df3f7403782f31fd101c611d8f9480df01bc01180d900de008c76a80c705163f747d385510216013c7ef406f9fc601bc7f084351fb901be038858b1fba01bc2248fcf1fce09dc0398d9b1f4e010c93593b51eae004c500407385f24ed404540719e823f8c2268fdc80df007c1c1801300fa01bc1d7811280df007c1c1801300fa17047ee8fe1087a096c089406b808601a6003825280c3001c19e405f803e1584086405d837a40cc118404b8472118200fc05f003e0ffc025805d044e0e0202ec04b01aa008c02f404b80d2017c13f83ff010a048c037805d00e2012c0398061052e01ac0f78de51c0e0ea45a38c1f0582278a039c04b0516048c35f83ff0d6e026c30582ed0d26189c13f806b1ade37b46f7830502f9) (ReplayFast.packedGroup 6 0x942518047078606f41508003013a034420381230222176c0804123896205da068c2a701a104060c692a51bea23ca023c1c7086e15ec023814e81a301ac03d8100808f011c068411980520922023c029049212c443b84632442011a080c5db0c09034605284a3059e15c42bd821d00ce0e94003828f024a044403583e903a90096001802502ce169c2eb4025814a0344073802500d6009c153402581a2039c21b8575000615540808025080a48742ff91cf021f06a423a402581ce10dc05282a1004a01ec05080430b2e0a3a080c0a5054200940738437235a029403d80a100860a3c15040d1814a101a065c2a7244e01aa062c1632465029606c80a50cc612b400880c50026034406540f988aa4012071d1c11e5d035e78f81331fdd034605b8bd500da0e4c2568248818b029411e84b101b2273447580c5013e198c91183290006034411085bd09cd0346052866301b2004425680cb91d601ac91984a302b1029600880130aaa3e54a958729095a1bfc9668437244e01f405284b107460e9466a8cbf065212f442381290946069c093815909ce016406b917c814b01f40098249023a0d6a01cc101007101d60738f111e1a112c787405d80060672011c011004501160b080a50b1e164c2c582bd03e2098423e805d054e0114111878314560eb427885b2808b0db46278d6b13aa28aa000c40716fa01140008123157e03445c986e10036032c0c38b5c808b048c55f80d1038a2e6c36a8b9309e60704a5680cb0f8250e45ae922b00ea2e3c0ae8b7103ce1a9429284c30a8e011203ac1c10f7e1edc1f086d5038a01d49b58447258900062708123157e03445c986e101962d7409e84f7171e043c0918abf0dc203440658b5d250e189c38a8b7116a2051c3e187590e1e1f2c0e280f90806038c07d806105a20b6c5b3800105360d3a071c0d101c60464541413d82462afc5c984e1250e1f2c3bd8b9b10c227d2091d2f3029d04660428b6718c65282087c7ad170e007496640f994ae4af407f400f801e00e2075c2dd01f1017e075805f135503268da8c23055e2822062c8eb01b20b2406480e7018a12b403540c58af6027c06280c980f6032496684ad09461812062cb0b17aa08840a4809b04320f640104047838e001c14791ad1b9e0a542bd80130006161413087b522660be41b6860f06520e8c023809d1122104406292c9021e04640ea80e08233048c087c11903c203d401681a1021d048e2f78766808f15ec2bb85710026000c16792cb06d6069c023853b09ba105a086c53905d2097a07ec1eb000615ec2c283a481e3001c43b40e780220e0a046c09f0161021e00985170eae0404156404b81ce213424240118096154c009801105920cba008c04b01e2189c001801300960234438808700220e7c0cc927d0d1e06944e681750b62162c1338262811b012c1648087874a012e0468015034a004c0259213010e0664131837104cd035e11083dd0431023609f804b810e154c0cc8013018e098406b8825021a03f435885692476054411192e7009623ac2dd8cff01364c0462b8301011a05248aa91631e2e153c823410d81ae154c00992f881fb035c00980fd0dca048a07ec0d700260fe206bc0150b62043407e80d6821b00542d8800311a2159c31140fd80061ac42b4810d04f5021e0438627010e03f400a827a81fb021c00e80d781ae03f2043c0130b820be42a981990026098409e88d301b2026c47585bb19fe11bc2c484dd010e016407085dd0f1d04f60f7926b01b102d62fb83070cea06d2058cbf917ca2ffc05894070726192a058c0b1016a13c41fa40b5834a13bc60040b18dc2000c9439211029e1f0c09e870f0fde05045de815702aa2f2416d8bf3016a501c32580b102de03ec19c81f50ee2528408385b482ab29a40aa8bfe82af053c1cc940702ae2f220a0d211028250b20abc2c90c1e0aec5ff413d827a2f5c0d283c91801055694387c30fde1b84a424141a42206940d54117a66e1d7428840e58522053a070d0651b4245f206ec06703fe48f2010c1b3104e1f148ae401b81c20694010801b09de03d2010c1ad0037039406e80e109c213bc0098b930da22954191815516f6008407f801b0eee1dd43d987e302824e2c409867d0c1e1a6c74f8b5a81cb004c0e14021839e06143508117004103860c184e101c2205c5bd80e51382055c1638b9282af196c0a785b70bad0506245937d1711039600988aa81c31384278884f0cb628dc07080ff0bae2afc240888301fe28dc0ca8ab881c3146451b8abf09022ae455a80ff07260652023c62701fe319400186290c42101402380130c1e09e407081f90f861efc3e087ef0f6e1f8c32193630d4618d41328e411396000c307837b0cfe166c42f80e5029e00fc0ab825102820b6c3304141807e4cb40d182db0282107c2658b6481c32af45bd8b97037e0f8407086a309ea06420fcc01304f2272c241851483ef07ec7ca41e583de08e20bac23d0af22062094c7290ab9044615a82d4803f12c42598423022e12c40c08175013604440968129003d07262c681c8834719943dc40738af601ca072c6af01c901f610b807c8327149c0c9403f8cca00fa06ac031034501c62ab80708037071406a40198032006a0f0c0c70c71064e299880680ff08cc03f416b85b60d8a07fc0ff0026135209cc7c30f82))) (q (q (ReplayFast.packedGroup 6 0x67201ec57b020500de2bd80dd038e0a4a019d1fb008a1cb42918282801b039c0128f9d006e018c0068f5b00663b3c11f8007007a08b45254063806614dc7a3802500ca3e72006cf83006614dc7a380251f3a01a4006803d23be1c4c7b383450bee0c343f34033804a3e740198f471ee63e0c767823704ea3e32019c0251f3a3e0c767803300c608ec39c8f7b06563d9c6e58f83016a3e6c0e3921480c73e0c7b98ecf006600f47ad822f009a018c7c180251f3a3b3c01983f6807b00f4038c4af00e100f67a3803d00e3039c21b403d807a01c411f8f7302663b3a01ec0711f063b3c0998f73000e0e841a284ad1f3a00f47b391df1eb63e34385877f0e6608b4076403d9f063e7476781331ee601c400383a1068a00f43c886ca80e3039c0128f9d006f3e6c7bd86751f0600dc7aa91fb0aa20c7439687db18a23e5c250843680cb0c7c7bd404989a213fa023c44b19861124439906b090e3eb2022c27d0cea011a00bc01101b2026c04980171e5e23ac0228ee5050a3c5c77b804900ca3cac00a824701c635641df82ed0cd201c40128f3080e317d42b78f011b0e062c76b4065802e005400884a101c5012600b80451dca036404c8223014e3c3c067924e808b005c06c809b04c2009400a8f3103c6199c6d08ed705f20b2c1854017802e129425788eb01b20044022806a802f020400b80d9012609840248025002a0044009872900ca08cc83385fb27fa02f2032d241002a031c00d806500e24e7c2fd91f30c0501c6063906523e6462a032cc7b27fa400a024c01704c201240e68025002a00440558549018e0192024c0250102000c00b80d911d6273403880150066004406383a3074a0be407584e70092193c833906920c6168406540818102005c00a801101ae419c25780bc81af088c00a826116f102060918223002e005400880c704c20094920806581c201940998fa923e63fda032c0c700ca364c37e8fa920d21e24385401781b201c400a809b01320044063855700d2005c04082030476035c0cd85cf13960f7c57e81732905035e063913f023e421a040c0d9013201a42ab81db0126004400981ef019e0cb4394843303ba10ba00bc0d9013201a40098223002e07dc92740718026035c0008081039a01c400b40818102004c06b8001002a03640088233014e3ea42fd90670e52009405e921d20d24e7c25f870b20c61dfc3d291e2814f026403440818026035c00080150066036404d80990022029c1198069002a004c2fd90670e5200942a480bd243a12a425f808120c620bc81580e91cfa1052053c01301ae00040e680a7002d035e06b80d9004a02640cf822301260044009826101be0e240f78783150e084c263833a81bf004c2578a7f0491035e091802501be004492080d9044603840498099002629fc06780d707d5038600a80c728a644ba06fc0112482088c00a8033018e4f6c03240d787120cfc10981b109f5035627f921d19a903368a3912d087e44e201dc5a101ad00d636f819717cd00c6119809f044607341128ed7004a4984798834506aa1f2442b8f00802f0c6411b80ee802b00c40858407002a3c7c07080252482460401883a500160e8c17c9051068a08cc06a87270e66037c0eb812506aa3fbc87984a5021d005603380312596005c00680e1224e042c00a80350aae049c14a403581c2019c01892cb002e00343da803b24c215ac893810b0006005401a8405019a049e01480a0819b0724149403581c200c400a810d05be00d2018c57b006200540f7823f224e042c8f2802523020c4c8a6403181c245fc8b58f1f009e088c04f90510a9600c406691c480633e0c11180e122fe41442a5809f1e3e00c40f487270e6615ec0858015229a373c0939127047a00940eb9181068a0c742b691e4824f152c04f803103d21cb43b6872f0df645ac085830f004a460433a81d902c237a496e8fee824b0d141aa86cb21e5043e16b917a8217043c82880c702163c7a091c0250591042e008810b0a9645fa085c10b009e45aa087c10f002a036404c812300d2449a091c0cf1171043e11d801503de036414290cf212e0a5c11f819b224d038601180158246053c2bd809f22fa00540d283f509e21a5a00ac01522fe027c0a7857b016216840d74015802a45f409290cf029e038411d90511e3e043c393873b013e15ec05885c1242606948b983f50e9613c41e54015829e15ec2e08015280d04960a7857b04aa179c0358123854212bc063814f01c208ec828823d224e3c7c087872f0df60b847f7410f81aa152c073917e820300941a140e1829e15ec070940701e7009407940e18af608fc2ab810101c21eac8bf4101a24e425c04f90cf052e4fa48a640e18b3603842ab823b047e15ec03c820504ae449c04f9407139a05ac51340e18bce3c0a06bc013035d03260648c1f0296032465040d1855a004c0e84035806a0a3a065c5f5062902960c08338813b132403640478a9607b2022c1590189009625680a50aaa00942518047078606f437282a104c2027406882a7019601ac29885390e5237d40ad804508fa0be40f7863d01c20e642dc82490156115406b40d1813a02940128047078615542518003080e15d4068806b00fa135c02c91750872460a068c0a5008e101c08780250aaa011c0de80a50946044420383c302020a8204ec0a50aaa) (ReplayFast.packedGroup 6 0x940338acb0f6a44cc9308289006a08343198077029a0042007c06500120aa404a8073000d002601980630012003c01480150722004c00e8015007a005c00c83db03a5004e031802900ce018c004800f006600a400a8391038e498400b8019004a0adc27087b52266083401b8645002500a604880628013018c048800900ce018a004c063006600b4004803f005203441c58074807f034c003402980660b040318009007e2b7c0148074807f006c01982c1029e018c9308009002e021c09083d5183e0b6c01f805c801302240a7806324c200b436c80330582071c1b680fd004a21dc0788355010e018407d811b00122b7c02d813a80672d3c0198063012e001c031409788fe02545a5400d97022d54157800c801300241558a70812b15ec048817c8127384c2fd4091804a12ca023c049010605ec02240038006011a047c00305c9023600180c88113000c07a400580060012043c00306cd017e001805e80af000c02b408580061f3a041c00301590206001813480ef000c1b24073800621d2036c003280d019600187f680c7000c2034059800628e2029c00323c9013e00182ce809b000c6b5404b80060eb2024c003145501160018c4e8077000c05140398006028201bc00313c500d600189be8067000c4d9402f800626ea00ec00313bd006600189f2802b000c4f24013800627b2008c003130d003e00189f0801b000c4e340099326000e06c8003039e026c00740038006048c47589cd000600bc1d183a51396036404280e706da002400980250e52053c1478de302ba52841de94b300b2035490e80fb01862f5410c80b700da0f8409c808f250e3392001c0030cc60032001c003031e0022007c009139a23ac04f8109044100360a78003801a00d406c809b001a000c008800900260054475824910ce17743558087001d005606c809b001a00441248663095e0052006c019003a46b4006801106590076006800301b2026c00880090026092427f8d3b003900660098003001a1b9400c801104920cb40248663020a234a00ec5dd10cd006604d878c801b273400c8579103e00340048033090200740b44033803215e40068013150e007625d81dc80330024009811c800700cc01a80090026003408e801d18ae006405f8003032600440f281ef031a15e4273859724ca02cc0f940358012004c1ef848114fd00ce0088f7704920cb427b80c480630094030401b81ce3c4c78c844b1e2d005e01281c70ebd00560048013001a086405b8039029100360048013013a02da004c0170012048c0a74009801a005c06c89cd013e0022006c00d002244fc2a3802522810036006801b04463c3c063823b210e01349ee8014801b40e400685510029003678790390036088c063809f238a013c8974009802602c40428a2706ee00341118189006201dc03c807b0122044c1fa81b909da1204278851f001246543e08089056203ec9159291099a05c4958804a806323ac1bb8223144e0034057862d002602c409688010012120427640098c9600442d98009026603e400a400d8c5a02bc018800d006606040b28179012e02fc2869233099e03aa019c3770062003420f84e10312004c05883f5049613b428f84810f7e1e649848663010500c6270818907fa0ddc11180af0c5a004c058803500ee01e404883f509da1204044864b05624a445ee8009017204bc5448145022a2f3a006c00d00820d22006c62d06ee12ec0578013001a073c0d2816502f2025c08385c10a1a150c9d682dd0c760b8c052400d89c218b41bb8189097602bc00980b104164d741fa859d049600442ba88eb01e61a5c04482b10af20804103851f0902315c5ee853b0cb21ff2004c0311dca003400b801b03ea00240d28011048e4acc90c40098012005c00985c100763cba018c015013e2de200dc017029d003678b8017001a3b940a7865d02460c3c787400d8aae050a004c013002e0232003c007001201140e381eb0af6004c14a80db0449001e004857b002600dc45c80070181002601280090036003401891a302f205fc022857b02be08a2018c01503d6014c130800d006600c4333806e806700540e381eb00a609840068667200900c600a857b00a600c400488b904e2003463085e1006500360e3857b00a600c400488b904e200549208c6102c2006c832906920ce411c7d4813702f219d421f80a920ba40ac27c922523e9002600a81c7001a00dc0048b9e80a7018c014801b0302007c89e4031804a07ac01880370086001c0e387b5012a15ec009802900ce09242b5805309f6087a018c1eb02c201140e3828f0062005463081c72482006c8328137036e17ea022c0250aee15c40e3913303d601142bd84b300ca00dc14288b900c201cc19682b905be072a039c4b300ca00dc021801300f602840e3857b02fa00a421684f904910196022857b04e20d0c144404583d6071c022801500e612bc146807b00c901ce0e3801b095e4682032c041038e004c050801f0231006e03184e1038e004c00a807d08aa01ec00d90670016010c09382488037005422a84e10035018e0e381eb008b00dc14a401b838e15ec8d0801b04663cba004c57b008a15440e3800d24321164031816d00122102031c1c7006e01cc3e880e4808b00dc0e38a2c806f03c42bd80dd007a00dc00181c700ce0724781807303be)) (q (ReplayFast.packedGroup 4 0xaa017c1e300430094010402d83c60baa010c003004100a603080188043022c1a18018800f001c149401f83de0062007c00f0175007600780848037003c02c4019801e014a00bc00f00990056007804a8027003c0244011801e404a006c00f00890026007806c800f0a3c002c005034a00040218285009e08d4004828b004206940f7800f00a6017c1e6808c800b001400081ef00860a2c02b8011001e014c00380851b6e00348908df524390046007806f06da006c02580530262011a006cdb70b3213e40044005800207bc006800f00a60014041400d801a00040f78285051634ec4898153244a003c029804300ae001c348805100d20332006c00f000207bc0404005879e0232001c00300ae01c2001c0e70006003c14a806c8007003c07380250baa000c03c800d095e004408880050482018a008d05f00d601f4009844f0029000e0dd80e7000612bc035807b051e00ea001c4af01ce00942ea80110006005400b84491e69005e03f844923210056791807f22e1000e07380fb00064152008c0e7002200942ea844b089e004e790807f22dd0046225844f20a5003e2bd8000801b007c0208057011d002603d8038800f014c0418613008900060148009001a0aac1598001055e02545ba847b000d00360078063002e003407f802f038e) (q (ReplayFast.packedGroup 3 0x400380050046000c00e8f76800f0004010400380320054000c0030016009401180071b9e000429a8055025615d42bc8013002100060068023000e00042ba85790022165c8dd802c801b0004012823f001a09c429a80231b9e001c2bc85750256003c0138013821a4992006c023004a15d40038579005200ac07b82d113960db425a84e1001a006c0098117002d006600f8000802b005400c400f85f2003a008c011012500b6406801880570e6400c4011800600ac00880308057006400881e3004a000c29a401580060402008c0010006088c0088019013e00945bc802c80230004017839905a20054006801b0022) (ReplayFast.packedGroup 0 0x12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31757 : (runProg 6 (evenMask 217) (s31757,get4 s31757 0) p31757).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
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
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h87 h88 h94 h96 h100 h102 h106 h108 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31757 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,Z7151,(R u1 Z3 1)⟩,⟨Z913,Z4835,Z913,Z913⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5416,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2947 113),Z6334,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4172,(R Z7333 u98 98),(R u65 Z238 65)⟩,⟨Z1096,(R (R Z4977 u76 76) u124 124),Z1096,Z1096⟩,⟨(R u38 Z2044 38),(R Z5596 u124 124),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z3201,(R Z6563 u98 98),Z3201,Z3201⟩⟩,⟨⟨Z471,(R Z4360 u87 87),(R Z7603 u99 99),Z471⟩,⟨Z1292,(R Z5134 u112 112),Z1292,Z1292⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5915 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3412,(R (R Z6811 u68 68) u104 104),Z3412,Z3412⟩⟩,⟨⟨Z715,(R Z4724 u124 124),(R (R Z7753 u98 98) u104 104),Z715⟩,⟨Z1404,(R Z5267 u96 96),Z1404,Z1404⟩,⟨(R u49 Z2706 49),(R Z6131 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3633,(R Z6993 u98 98),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3990 u87 87),Z7194,(R u65 Z29 65)⟩,⟨(R Z969 u87 87),(R (R Z4890 u107 107) u112 112),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u38 Z1873 38),(R (R Z5450 u87 87) u112 112),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u106 Z3001 106),Z6446,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4232 u107 107),Z7373,(R Z295 u102 102)⟩,⟨(R u24 Z1183 24),(R (R (R Z5043 u76 76) u107 107) u112 112),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5660 u96 96),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u63 Z3235 63),Z6628,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4452,(R Z7642 u94 94),(R u15 Z518 15)⟩,⟨Z1308,Z5186,Z1308,Z1308⟩,⟨(R u49 Z2515 49),(R Z6000 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3463,(R (R Z6844 u68 68) u98 98),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z744 79),Z4754,(R Z7828 u104 104),(R u79 Z744 79)⟩,⟨(R (R Z1444 u76 76) u124 124),(R Z5314 u87 87),(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩,⟨(R u38 Z2767 38),Z6174,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3688,Z7036,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4056 u76 76),(R (R Z7238 u94 94) u98 98),(R u65 Z66 65)⟩,⟨(R (R Z1017 u68 68) u88 88),(R (R Z4917 u76 76) u112 112),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R u38 Z1931 38),(R (R Z5496 u87 87) u107 107),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z3093 u52 52),(R (R Z6495 u94 94) u98 98),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4270 u96 96),(R (R Z7435 u94 94) u99 99),(R u79 Z341 79)⟩,⟨(R u24 Z1199 24),(R Z5071 u124 124),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2300,(R (R Z5743 u96 96) u112 112),Z2300,Z2300⟩,⟨(R u127 Z3257 127),Z6698,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z618,(R Z4522 u96 96),(R Z7672 u104 104),Z618⟩,⟨(R Z1339 u94 94),Z5207,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u113 Z2538 113),Z6056,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3533,(R Z6890 u94 94),Z3533,Z3533⟩⟩,⟨⟨(R u15 Z762 15),(R Z4780 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1499,(R Z5341 u96 96),Z1499,Z1499⟩,⟨(R Z2803 u102 102),(R Z6207 u104 104),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3759,Z7081,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4120 u76 76),Z7270,(R Z164 u36 36)⟩,⟨Z1076,(R Z4939 u76 76),Z1076,Z1076⟩,⟨Z1978,Z5529,Z1978,Z1978⟩,⟨(R u127 Z3163 127),(R (R Z6534 u98 98) u99 99),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z406,Z4310,(R Z7571 u104 104),Z406⟩,⟨Z1267,(R Z5094 u87 87),Z1267,Z1267⟩,⟨Z2348,(R (R Z5857 u107 107) u112 112),Z2348,Z2348⟩,⟨(R u63 Z3274 63),(R Z6752 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z671,(R Z4636 u112 112),(R (R Z7716 u94 94) u104 104),Z671⟩,⟨Z1383,Z5234,Z1383,Z1383⟩,⟨(R u49 Z2606 49),Z6098,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3589,(R Z6936 u98 98),Z3589,Z3589⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4800 u87 87),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1516,(R Z5368 u96 96),Z1516,Z1516⟩,⟨Z2859,Z6262,Z2859,Z2859⟩,⟨Z3842,(R Z7120 u94 94),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3883,Z7159,(R u1 Z14 1)⟩,⟨Z922,Z4846,Z922,Z922⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5420 u87 87) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2956 113),Z6404,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4184 u124 124),Z7341,(R u38 Z263 38)⟩,⟨Z1112,(R (R Z4989 u76 76) u124 124),Z1112,Z1112⟩,⟨(R Z2055 u36 36),(R Z5605 u96 96),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3214,(R Z6568 u98 98),Z3214,Z3214⟩⟩,⟨⟨(R Z484 u42 42),(R Z4368 u87 87),(R Z7612 u104 104),(R Z484 u42 42)⟩,⟨Z1296,(R Z5140 u96 96),Z1296,Z1296⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5964 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3420,(R Z6817 u68 68),Z3420,Z3420⟩⟩,⟨⟨(R Z722 u94 94),(R Z4735 u76 76),(R (R Z7769 u99 99) u104 104),(R Z722 u94 94)⟩,⟨Z1408,(R (R Z5299 u107 107) u112 112),Z1408,Z1408⟩,⟨(R u113 Z2731 113),Z6140,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3641,(R Z6999 u98 98),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4004,(R Z7216 u94 94),(R u65 Z34 65)⟩,⟨Z973,Z4897,Z973,Z973⟩,⟨Z1911,(R (R Z5456 u87 87) u96 96),Z1911,Z1911⟩,⟨(R u106 Z3011 106),(R Z6454 u98 98),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4240 u112 112),Z7393,(R Z299 u102 102)⟩,⟨(R u24 Z1187 24),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u106 Z2169 106),(R (R Z5703 u112 112) u124 124),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3242 63),(R Z6639 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4470 u96 96),(R Z7648 u98 98),(R u79 Z555 79)⟩,⟨Z1318,(R Z5190 u124 124),Z1318,Z1318⟩,⟨(R u113 Z2526 113),(R Z6008 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3489,(R Z6861 u68 68),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z748 79),(R Z4764 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1452,(R (R Z5321 u87 87) u107 107),Z1452,Z1452⟩,⟨(R u38 Z2773 38),Z6186,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3703,(R Z7046 u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4064 u76 76) u87 87),(R Z7244 u94 94),Z88⟩,⟨Z1045,(R (R Z4922 u76 76) u87 87),Z1045,Z1045⟩,⟨(R u38 Z1935 38),(R (R Z5503 u87 87) u112 112),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R (R Z3097 u44 44) u52 52),(R Z6504 u94 94),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R u24 Z356 24),Z4284,(R Z7443 u94 94),(R u24 Z356 24)⟩,⟨(R u24 Z1203 24),Z5075,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2318,(R (R Z5747 u96 96) u112 112),Z2318,Z2318⟩,⟨(R u127 Z3261 127),(R Z6718 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4534 u96 96),(R (R (R Z7688 u94 94) u98 98) u99 99),(R u15 Z631 15)⟩,⟨Z1345,(R (R Z5211 u87 87) u96 96),Z1345,Z1345⟩,⟨(R u49 Z2547 49),(R Z6063 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3551,Z6899,Z3551,Z3551⟩⟩,⟨⟨(R u15 Z766 15),(R Z4784 u87 87),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1504,Z5349,Z1504,Z1504⟩,⟨(R u63 Z2808 63),Z6212,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3763,(R Z7100 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z194,Z4128,(R Z7277 u104 104),Z194⟩,⟨(R u24 Z1080 24),(R Z4949 u76 76),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z1990,(R (R Z5538 u96 96) u112 112),Z1990,Z1990⟩,⟨Z3177,(R Z6539 u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z426 1),(R Z4322 u87 87),(R (R Z7581 u94 94) u104 104),(R u1 Z426 1)⟩,⟨Z1274,(R Z5101 u87 87),Z1274,Z1274⟩,⟨(R u38 Z2356 38),(R Z5863 u112 112),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3318,(R Z6762 u68 68),Z3318,Z3318⟩⟩,⟨⟨Z692,(R (R Z4678 u107 107) u112 112),(R (R Z7733 u98 98) u99 99),Z692⟩,⟨Z1392,(R Z5245 u124 124),Z1392,Z1392⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6104,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3598,Z6969,Z3598,Z3598⟩⟩,⟨⟨Z887,(R (R Z4807 u87 87) u107 107),Z887,Z887⟩,⟨Z1520,(R Z5372 u96 96),Z1520,Z1520⟩,⟨(R u116 Z2886 116),Z6286,(R u116 Z2886 116),(R u116 Z2886 116)⟩,⟨Z3854,(R Z7126 u94 94),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3950 u107 107),(R Z7177 u94 94),(R u65 Z21 65)⟩,⟨Z941,(R Z4854 u96 96),Z941,Z941⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5430 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2976,(R Z6408 u94 94),Z2976,Z2976⟩⟩,⟨⟨Z275,(R Z4194 u87 87),(R Z7349 u94 94),Z275⟩,⟨(R Z1125 u88 88),(R (R Z5007 u76 76) u96 96),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R Z2104 u42 42),(R Z5640 u107 107),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3224,(R Z6579 u99 99),Z3224,Z3224⟩⟩,⟨⟨(R u106 Z495 106),(R Z4380 u96 96),Z7628,(R u106 Z495 106)⟩,⟨Z1300,(R Z5145 u96 96),Z1300,Z1300⟩,⟨(R Z2477 u44 44),(R Z5982 u68 68),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3437,(R Z6827 u68 68),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z730 15),(R Z4739 u76 76),(R Z7792 u99 99),(R u15 Z730 15)⟩,⟨Z1412,Z5306,Z1412,Z1412⟩,⟨(R u113 Z2739 113),Z6148,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3649,Z7012,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4020,(R Z7227 u94 94),(R u1 Z38 1)⟩,⟨(R u24 Z981 24),(R Z4901 u124 124),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R Z1922 u102 102),(R (R Z5461 u87 87) u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z3023 63),Z6470,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4254 u87 87),Z7421,(R u15 Z314 15)⟩,⟨(R u24 Z1191 24),(R Z5058 u87 87),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5729 u96 96),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3249 127),(R Z6652 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z576,Z4494,(R Z7658 u99 99),Z576⟩,⟨Z1328,Z5195,Z1328,Z1328⟩,⟨(R u113 Z2530 113),Z6032,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3496,(R (R Z6868 u68 68) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z753 79),Z4768,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1470,(R Z5326 u87 87),Z1470,Z1470⟩,⟨Z2788,(R Z6194 u98 98),Z2788,Z2788⟩,⟨Z3718,(R Z7057 u94 94),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4080 u76 76) u96 96),(R (R Z7250 u98 98) u104 104),(R u1 Z104 1)⟩,⟨Z1058,(R (R Z4926 u76 76) u96 96),Z1058,Z1058⟩,⟨(R u38 Z1939 38),(R Z5507 u87 87),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u63 Z3127 63),(R Z6512 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4297 u112 112),(R Z7447 u98 98),(R u24 Z369 24)⟩,⟨Z1235,Z5083,Z1235,Z1235⟩,⟨Z2329,(R Z5751 u96 96),Z2329,Z2329⟩,⟨(R u63 Z3266 63),(R Z6729 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4542 u96 96),(R (R Z7695 u94 94) u98 98),(R u79 Z646 79)⟩,⟨Z1364,(R Z5219 u87 87),Z1364,Z1364⟩,⟨(R u49 Z2551 49),Z6078,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3560,(R Z6906 u94 94),Z3560,Z3560⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z4788 u96 96),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1508,Z5355,Z1508,Z1508⟩,⟨(R u63 Z2823 63),Z6230,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3773,(R Z7108 u98 98),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4138,(R Z7296 u94 94),(R u1 Z207 1)⟩,⟨(R u24 Z1087 24),(R (R (R Z4955 u76 76) u87 87) u96 96),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R (R Z2025 u99 99) u104 104),(R Z5562 u112 112),(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,⟨Z3190,(R (R Z6544 u98 98) u104 104),Z3190,Z3190⟩⟩,⟨⟨(R u65 Z441 65),(R Z4338 u87 87),(R (R Z7588 u98 98) u99 99),(R u65 Z441 65)⟩,⟨Z1283,Z5110,Z1283,Z1283⟩,⟨(R u38 Z2363 38),(R (R Z5869 u112 112) u124 124),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3325,(R Z6775 u68 68),Z3325,Z3325⟩⟩,⟨⟨Z696,(R Z4692 u107 107),(R (R Z7739 u98 98) u99 99),Z696⟩,⟨Z1396,Z5255,Z1396,Z1396⟩,⟨(R u116 (R u100 Z2679 100) 116),Z6118,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,⟨Z3613,Z6974,Z3613,Z3613⟩⟩,⟨⟨Z902,(R (R Z4811 u87 87) u124 124),Z902,Z902⟩,⟨Z1525,(R (R Z5404 u107 107) u112 112),Z1525,Z1525⟩,⟨(R u49 Z2914 49),(R Z6306 u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3861,(R Z7133 u98 98),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3980,Z7190,(R u65 Z25 65)⟩,⟨(R Z964 u87 87),(R Z4858 u96 96),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R Z1787 u36 36),(R (R Z5439 u87 87) u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2990 u42 42),(R Z6424 u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z285,Z4206,(R Z7360 u98 98),Z285⟩,⟨(R u24 Z1132 24),(R (R Z5011 u76 76) u96 96),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R u106 Z2115 106),Z5651,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3228 u94 94),Z6616,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4408 u112 112),(R Z7635 u94 94),(R u106 Z505 106)⟩,⟨Z1304,Z5169,Z1304,Z1304⟩,⟨(R u49 Z2510 49),(R (R Z5991 u68 68) u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3456,(R (R Z6837 u68 68) u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4749 u76 76) u124 124),(R Z7802 u104 104),(R u15 Z737 15)⟩,⟨Z1422,(R Z5310 u124 124),Z1422,Z1422⟩,⟨Z2750,Z6166,Z2750,Z2750⟩,⟨Z3680,(R Z7018 u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4040,(R Z7231 u104 104),(R u1 Z42 1)⟩,⟨Z998,(R (R Z4906 u76 76) u87 87),Z998,Z998⟩,⟨(R u38 Z1927 38),(R (R Z5484 u87 87) u112 112),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 Z3057 127),Z6488,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4262,Z7426,(R u15 Z320 15)⟩,⟨(R u24 Z1195 24),(R Z5067 u107 107),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2204,(R (R (R Z5739 u96 96) u107 107) u112 112),Z2204,Z2204⟩,⟨(R u127 Z3253 127),Z6671,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4502,Z7666,(R Z588 u44 44)⟩,⟨(R Z1335 u94 94),(R Z5202 u107 107),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u113 Z2534 113),Z6042,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3505,(R Z6883 u68 68),Z3505,Z3505⟩⟩,⟨⟨Z758,Z4772,Z758,Z758⟩,⟨(R Z1494 u94 94),Z5335,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2797,(R Z6200 u99 99),Z2797,Z2797⟩,⟨Z3735,Z7074,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z146,(R Z4104 u76 76),(R Z7261 u99 99),Z146⟩,⟨(R Z1071 u87 87),(R (R Z4935 u76 76) u124 124),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨(R u38 Z1943 38),(R Z5519 u124 124),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z3152 127),(R Z6527 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z4302,(R Z7470 u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1260,Z5087,Z1260,Z1260⟩,⟨Z2343,(R (R Z5833 u112 112) u124 124),Z2343,Z2343⟩,⟨(R u63 Z3270 63),(R Z6746 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4550 u96 96),(R (R Z7705 u94 94) u104 104),(R u79 Z658 79)⟩,⟨Z1371,(R Z5224 u96 96),Z1371,Z1371⟩,⟨(R u113 Z2572 113),Z6088,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3575,Z6920,Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4796,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1512,(R Z5361 u124 124),Z1512,Z1512⟩,⟨(R u127 Z2840 127),Z6242,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3814,Z7116,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4146 u96 96),(R Z7322 u98 98),(R u65 Z226 65)⟩,⟨(R u24 Z1091 24),(R Z4966 u76 76),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u38 Z2033 38),(R Z5583 u112 112),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z3197,(R Z6554 u98 98),Z3197,Z3197⟩⟩,⟨⟨Z455,(R Z4352 u87 87),(R Z7596 u98 98),Z455⟩,⟨Z1288,(R Z5116 u96 96),Z1288,Z1288⟩,⟨(R u106 Z2381 106),Z5879,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3355,(R Z6791 u68 68),Z3355,Z3355⟩⟩,⟨⟨Z706,(R Z4710 u112 112),(R Z7747 u98 98),Z706⟩,⟨Z1400,(R Z5263 u96 96),Z1400,Z1400⟩,⟨(R u116 (R u100 Z2689 100) 116),(R Z6125 u94 94),(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,⟨Z3618,(R (R Z6982 u94 94) u98 98),Z3618,Z3618⟩⟩,⟨⟨Z907,(R Z4822 u112 112),Z907,Z907⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5412 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2932 49),(R Z6322 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3868,(R Z7144 u99 99),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R Z7154 u104 104),(R u1 Z4 1)⟩,⟨Z914,(R Z4836 u124 124),Z914,Z914⟩,⟨(R u24 Z1617 24),(R Z5417 u124 124),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2952 113),Z6342,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4176 u112 112),(R Z7334 u99 99),(R u65 Z239 65)⟩,⟨Z1101,(R (R Z4980 u76 76) u96 96),Z1101,Z1101⟩,⟨(R u38 Z2045 38),(R Z5600 u96 96),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3203,(R Z6564 u98 98),Z3203,Z3203⟩⟩,⟨⟨Z480,(R (R Z4362 u87 87) u124 124),(R Z7604 u99 99),Z480⟩,⟨Z1293,Z5135,Z1293,Z1293⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5958 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3413,(R Z6812 u68 68),Z3413,Z3413⟩⟩,⟨⟨(R Z718 u94 94),(R Z4732 u124 124),(R Z7764 u98 98),(R Z718 u94 94)⟩,⟨Z1405,(R Z5286 u107 107),Z1405,Z1405⟩,⟨(R u49 Z2707 49),(R Z6132 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3635,(R (R Z6994 u98 98) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3992 u87 87),(R Z7195 u104 104),(R u65 Z30 65)⟩,⟨Z970,(R Z4891 u107 107),Z970,Z970⟩,⟨(R u38 Z1879 38),(R Z5451 u87 87),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u106 Z3008 106),Z6448,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z296 u102 102),Z4234,Z7375,(R Z296 u102 102)⟩,⟨(R u24 Z1184 24),(R (R Z5047 u76 76) u112 112),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5661 u96 96) u124 124),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3237 63),(R Z6631 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4456 u112 112),(R (R Z7643 u98 98) u99 99),(R u15 Z519 15)⟩,⟨Z1311,(R Z5187 u112 112),Z1311,Z1311⟩,⟨(R u49 Z2518 49),(R (R Z6003 u68 68) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3465,(R (R Z6846 u68 68) u98 98),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z745 79),Z4755,(R Z7829 u104 104),(R u79 Z745 79)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R Z5315 u87 87),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨Z2768,Z6176,Z2768,Z2768⟩,⟨Z3690,Z7040,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4058 u76 76),(R (R Z7239 u94 94) u99 99),(R u65 Z67 65)⟩,⟨Z1023,(R (R Z4919 u76 76) u124 124),Z1023,Z1023⟩,⟨(R u38 Z1932 38),(R (R Z5499 u87 87) u112 112),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z3094 u44 44),(R (R Z6496 u94 94) u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4271 u96 96),(R Z7436 u94 94),(R u79 Z344 79)⟩,⟨(R u24 Z1200 24),Z5072,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2302,(R Z5744 u96 96),Z2302,Z2302⟩,⟨(R u127 Z3258 127),Z6699,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4524 u96 96),Z7683,(R u15 Z619 15)⟩,⟨(R Z1340 u94 94),(R Z5208 u87 87),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u113 Z2540 113),(R Z6058 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3536,(R Z6891 u98 98),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z763 15),Z4781,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1501,Z5344,Z1501,Z1501⟩,⟨(R Z2804 u102 102),(R Z6208 u104 104),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3760,(R Z7096 u94 94),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4122,(R Z7272 u104 104),(R Z165 u36 36)⟩,⟨(R u24 Z1077 24),(R (R Z4941 u76 76) u96 96),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z1983,Z5531,Z1983,Z1983⟩,⟨(R u127 Z3164 127),(R (R Z6535 u98 98) u99 99),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4312,Z7577,(R u1 Z411 1)⟩,⟨Z1268,(R (R Z5098 u87 87) u112 112),Z1268,Z1268⟩,⟨(R u38 Z2350 38),(R (R (R Z5858 u107 107) u112 112) u124 124),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3292 127),(R (R Z6753 u68 68) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z677,(R Z4644 u124 124),(R (R Z7717 u94 94) u104 104),Z677⟩,⟨Z1388,(R Z5236 u96 96),Z1388,Z1388⟩,⟨(R u49 Z2608 49),Z6099,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3591,(R Z6961 u98 98),Z3591,Z3591⟩⟩,⟨⟨Z864,(R Z4801 u87 87),Z864,Z864⟩,⟨Z1517,(R (R Z5369 u96 96) u112 112),Z1517,Z1517⟩,⟨(R u24 Z2874 24),(R Z6266 u104 104),(R u24 Z2874 24),(R u24 Z2874 24)⟩,⟨Z3847,(R (R Z7121 u94 94) u104 104),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,Z7168,(R u1 Z18 1)⟩,⟨Z934,Z4848,Z934,Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5427 u87 87) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2958 113),(R Z6405 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u38 Z265 38),Z4186,(R (R Z7343 u94 94) u98 98),(R u38 Z265 38)⟩,⟨Z1121,(R (R Z4991 u76 76) u96 96),Z1121,Z1121⟩,⟨Z2083,(R (R Z5606 u96 96) u124 124),Z2083,Z2083⟩,⟨Z3215,(R Z6572 u99 99),Z3215,Z3215⟩⟩,⟨⟨(R Z485 u42 42),(R Z4377 u96 96),(R Z7614 u104 104),(R Z485 u42 42)⟩,⟨Z1297,(R (R Z5142 u96 96) u107 107),Z1297,Z1297⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5966 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3432,(R (R Z6818 u68 68) u94 94),Z3432,Z3432⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4736 u76 76) u87 87),(R (R Z7778 u99 99) u104 104),(R Z723 u94 94)⟩,⟨Z1409,(R Z5302 u107 107),Z1409,Z1409⟩,⟨(R u113 Z2732 113),(R Z6142 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3642,(R Z7000 u98 98),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,(R Z4006 u96 96),(R Z7220 u104 104),Z35⟩,⟨(R u24 Z975 24),(R Z4898 u112 112),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z1918 u102 102),(R (R (R Z5458 u87 87) u96 96) u107 107),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z3013 u124 124),(R Z6456 u98 98),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨Z300,Z4244,Z7397,Z300⟩,⟨(R u24 Z1188 24),(R (R Z5053 u76 76) u112 112),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u106 Z2172 106),(R Z5704 u112 112),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3243 63),(R Z6640 u104 104),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z4472 u96 96),(R Z7650 u98 98),(R (R Z562 u76 76) u107 107)⟩,⟨Z1322,Z5191,Z1322,Z1322⟩,⟨(R u113 Z2527 113),(R Z6027 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3491,(R (R Z6863 u68 68) u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z749 79),Z4765,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1453,(R (R Z5323 u87 87) u112 112),Z1453,Z1453⟩,⟨Z2775,Z6188,Z2775,Z2775⟩,⟨Z3704,Z7049,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4068 u76 76),(R Z7246 u94 94),(R u1 Z89 1)⟩,⟨Z1046,(R Z4923 u76 76),Z1046,Z1046⟩,⟨(R u38 Z1936 38),(R (R (R Z5504 u87 87) u112 112) u124 124),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z3124,(R (R Z6507 u94 94) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u24 Z359 24),(R Z4292 u107 107),(R (R Z7444 u98 98) u99 99),(R u24 Z359 24)⟩,⟨(R u24 Z1204 24),Z5076,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2319,(R (R (R Z5748 u96 96) u112 112) u124 124),Z2319,Z2319⟩,⟨(R u127 Z3263 127),(R Z6719 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4536 u96 96),(R (R Z7689 u94 94) u98 98),(R u15 Z633 15)⟩,⟨Z1355,(R Z5214 u87 87),Z1355,Z1355⟩,⟨(R u49 Z2548 49),(R Z6064 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3553,Z6900,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z767 15),Z4785,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1505,(R Z5350 u124 124),Z1505,Z1505⟩,⟨(R u63 Z2811 63),Z6218,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3764,Z7103,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4130 u87 87),Z7288,(R u1 Z200 1)⟩,⟨Z1081,(R (R Z4950 u76 76) u124 124),Z1081,Z1081⟩,⟨Z2001,(R Z5539 u96 96),Z2001,Z2001⟩,⟨Z3182,(R Z6540 u98 98),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z434 65),(R Z4324 u87 87),(R Z7584 u94 94),(R u65 Z434 65)⟩,⟨Z1277,Z5102,Z1277,Z1277⟩,⟨(R u38 Z2357 38),(R (R Z5864 u112 112) u124 124),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3319,(R Z6767 u68 68),Z3319,Z3319⟩⟩,⟨⟨Z693,(R (R Z4680 u107 107) u112 112),(R (R (R Z7734 u98 98) u99 99) u104 104),Z693⟩,⟨Z1393,(R Z5247 u96 96),Z1393,Z1393⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6106,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3601,Z6970,Z3601,Z3601⟩⟩,⟨⟨Z888,(R Z4808 u87 87),Z888,Z888⟩,⟨Z1521,(R Z5393 u112 112),Z1521,Z1521⟩,⟨(R u116 Z2896 116),Z6290,(R u116 Z2896 116),(R u116 Z2896 116)⟩,⟨Z3858,(R Z7127 u94 94),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3958 u112 112),(R Z7181 u104 104),(R u65 Z22 65)⟩,⟨Z951,(R (R Z4855 u96 96) u112 112),Z951,Z951⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5431 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2978,(R Z6410 u98 98),Z2978,Z2978⟩⟩,⟨⟨Z276,(R Z4196 u87 87),(R Z7351 u94 94),Z276⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R (R Z5008 u76 76) u96 96) u112 112),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R Z2105 u42 42),(R Z5647 u112 112),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3225 u94 94),(R Z6599 u99 99),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z502,Z4392,Z7629,Z502⟩,⟨Z1301,(R (R Z5146 u96 96) u124 124),Z1301,Z1301⟩,⟨Z2478,(R (R Z5986 u68 68) u94 94),Z2478,Z2478⟩,⟨Z3451,(R (R (R Z6829 u68 68) u94 94) u98 98),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4740 u76 76) u96 96),(R Z7793 u99 99),(R u15 Z731 15)⟩,⟨Z1413,(R Z5307 u112 112),Z1413,Z1413⟩,⟨(R u113 Z2743 113),Z6154,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3651,Z7014,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4028 u107 107),(R Z7228 u98 98),(R u1 Z39 1)⟩,⟨(R u24 Z982 24),Z4902,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1923,(R (R (R Z5462 u87 87) u96 96) u124 124),Z1923,Z1923⟩,⟨(R u63 Z3024 63),Z6472,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4256 u87 87),Z7422,(R u15 Z315 15)⟩,⟨(R u24 Z1192 24),Z5061,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u106 Z2181 106),(R (R Z5730 u96 96) u124 124),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3250 127),Z6658,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z579,Z4496,(R Z7660 u104 104),Z579⟩,⟨Z1329,Z5196,Z1329,Z1329⟩,⟨(R u113 Z2531 113),Z6034,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3498,(R Z6873 u68 68),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z754 79),(R Z4769 u87 87),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1471,Z5328,Z1471,Z1471⟩,⟨Z2790,(R Z6195 u98 98),Z2790,Z2790⟩,⟨Z3719,Z7067,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4092 u76 76),(R Z7253 u98 98),(R u65 Z126 65)⟩,⟨Z1059,(R Z4929 u76 76),Z1059,Z1059⟩,⟨(R u38 Z1940 38),(R (R Z5508 u87 87) u124 124),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u63 Z3128 63),(R Z6518 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4298 u112 112),(R Z7449 u98 98),(R u24 Z372 24)⟩,⟨Z1236,(R Z5084 u112 112),Z1236,Z1236⟩,⟨Z2330,(R (R Z5752 u96 96) u124 124),Z2330,Z2330⟩,⟨(R u63 Z3267 63),(R Z6736 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4544 u96 96),(R (R Z7696 u94 94) u98 98),(R u79 Z647 79)⟩,⟨Z1366,(R (R Z5220 u87 87) u124 124),Z1366,Z1366⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6079,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3561,(R Z6907 u98 98),Z3561,Z3561⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4791,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1509,Z5358,Z1509,Z1509⟩,⟨(R u63 Z2826 63),Z6231,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3774,(R Z7109 u99 99),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4140,Z7303,(R u1 Z213 1)⟩,⟨(R u24 Z1088 24),(R (R (R Z4962 u76 76) u87 87) u112 112),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R Z2027 u104 104),Z5563,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3194,(R Z6546 u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z446 65),(R Z4340 u87 87),(R (R Z7590 u98 98) u104 104),(R u65 Z446 65)⟩,⟨Z1285,(R Z5111 u112 112),Z1285,Z1285⟩,⟨Z2364,(R Z5870 u112 112),Z2364,Z2364⟩,⟨Z3327,(R (R Z6782 u68 68) u94 94),Z3327,Z3327⟩⟩,⟨⟨Z697,(R Z4696 u112 112),(R (R Z7741 u98 98) u104 104),Z697⟩,⟨Z1397,Z5257,Z1397,Z1397⟩,⟨(R u116 Z2680 116),Z6120,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3614,(R Z6975 u104 104),Z3614,Z3614⟩⟩,⟨⟨Z903,(R Z4812 u87 87),Z903,Z903⟩,⟨Z1526,(R Z5405 u107 107),Z1526,Z1526⟩,⟨(R u49 Z2917 49),(R Z6308 u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3863,(R Z7135 u98 98),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3982,(R Z7191 u94 94),(R u65 Z26 65)⟩,⟨(R Z965 u87 87),(R Z4879 u112 112),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨(R Z1788 u36 36),(R Z5440 u87 87),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2991 u42 42),Z6426,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z287,Z4208,(R Z7361 u98 98),Z287⟩,⟨(R u24 Z1135 24),(R (R Z5032 u76 76) u112 112),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u106 Z2119 106),(R Z5655 u96 96),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z3229 u94 94),Z6622,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R Z506 u76 76),Z4419,(R (R Z7636 u94 94) u104 104),(R Z506 u76 76)⟩,⟨Z1305,(R (R Z5179 u107 107) u112 112),Z1305,Z1305⟩,⟨(R u49 Z2511 49),(R (R Z5992 u68 68) u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3458,(R (R Z6838 u68 68) u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z741 15),Z4751,Z7813,(R u15 Z741 15)⟩,⟨(R (R Z1441 u76 76) u96 96),Z5311,(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨Z2753,Z6167,Z2753,Z2753⟩,⟨Z3682,(R Z7020 u104 104),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4044 u124 124),Z7234,(R u1 Z43 1)⟩,⟨(R u116 Z1000 116),(R Z4908 u76 76),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u38 Z1928 38),(R (R Z5486 u87 87) u124 124),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z3062 127),Z6490,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4264,(R Z7427 u104 104),(R u79 Z328 79)⟩,⟨(R u24 Z1196 24),Z5068,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R Z2212 u44 44),(R (R Z5740 u96 96) u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3254 127),Z6694,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4508 u124 124),(R Z7667 u104 104),(R Z589 u44 44)⟩,⟨(R Z1336 u94 94),(R Z5204 u112 112),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u113 Z2535 113),Z6050,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3517,Z6886,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z759 15),(R Z4773 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1495 u94 94),(R Z5336 u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2800 u102 102),Z6202,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3739,(R Z7075 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4108 u76 76) u112 112),(R Z7263 u99 99),Z158⟩,⟨(R Z1072 u87 87),(R Z4936 u76 76),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u38 Z1944 38),Z5520,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z3153 127),(R Z6528 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4304,(R Z7472 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1262,(R Z5088 u87 87),Z1262,Z1262⟩,⟨Z2344,(R Z5834 u112 112),Z2344,Z2344⟩,⟨(R u63 Z3271 63),(R Z6747 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4552 u96 96),(R Z7708 u94 94),(R u79 Z659 79)⟩,⟨Z1375,(R Z5231 u112 112),Z1375,Z1375⟩,⟨(R u113 Z2574 113),Z6094,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3578,(R Z6925 u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4797 u124 124),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1513,Z5362,Z1513,Z1513⟩,⟨(R u127 Z2846 127),Z6246,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3823,Z7117,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4148 u96 96),Z7328,(R u65 Z227 65)⟩,⟨(R u24 Z1092 24),(R (R Z4968 u76 76) u96 96),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u38 Z2034 38),(R Z5584 u124 124),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z3198,(R Z6555 u98 98),Z3198,Z3198⟩⟩,⟨⟨Z459,(R (R Z4354 u87 87) u112 112),(R Z7597 u99 99),Z459⟩,⟨Z1289,Z5124,Z1289,Z1289⟩,⟨Z2384,Z5886,Z2384,Z2384⟩,⟨Z3357,(R (R Z6807 u68 68) u94 94),Z3357,Z3357⟩⟩,⟨⟨Z708,(R Z4712 u112 112),(R (R Z7748 u98 98) u104 104),Z708⟩,⟨Z1401,(R (R Z5264 u96 96) u112 112),Z1401,Z1401⟩,⟨(R u116 (R u100 Z2692 100) 116),(R Z6126 u94 94),(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩,⟨Z3619,(R (R Z6985 u94 94) u104 104),Z3619,Z3619⟩⟩,⟨⟨Z908,Z4823,Z908,Z908⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5413 u112 112) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2940 113),(R Z6323 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3873,(R Z7145 u104 104),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R Z7156 u104 104),(R u1 Z5 1)⟩,⟨Z915,(R Z4838 u96 96),Z915,Z915⟩,⟨Z1629,(R Z5418 u87 87),Z1629,Z1629⟩,⟨(R u113 Z2953 113),Z6346,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z247,Z4178,Z7335,Z247⟩,⟨Z1108,(R (R Z4987 u76 76) u112 112),Z1108,Z1108⟩,⟨(R u38 Z2046 38),(R Z5603 u96 96),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z3208,(R Z6566 u98 98),Z3208,Z3208⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4364 u87 87) u124 124),Z7610,(R Z482 u42 42)⟩,⟨Z1294,(R Z5136 u124 124),Z1294,Z1294⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5960 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3417,(R Z6814 u68 68),Z3417,Z3417⟩⟩,⟨⟨(R Z720 u94 94),(R Z4733 u76 76),(R Z7765 u98 98),(R Z720 u94 94)⟩,⟨Z1406,(R Z5288 u112 112),Z1406,Z1406⟩,⟨(R u49 Z2719 49),(R Z6136 u99 99),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3637,(R Z6995 u98 98),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3996,Z7200,(R u65 Z31 65)⟩,⟨(R u24 Z971 24),(R Z4894 u112 112),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u38 Z1880 38),(R (R Z5452 u87 87) u124 124),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z3009,(R Z6450 u94 94),Z3009,Z3009⟩⟩,⟨⟨(R Z297 u102 102),Z4236,(R Z7381 u104 104),(R Z297 u102 102)⟩,⟨(R u24 Z1185 24),(R Z5050 u76 76),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5662 u96 96),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u63 Z3239 63),(R Z6632 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4464 u124 124),(R Z7644 u98 98),(R u15 Z531 15)⟩,⟨Z1316,(R (R Z5188 u112 112) u124 124),Z1316,Z1316⟩,⟨(R u49 Z2524 49),(R (R Z6004 u68 68) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3467,(R (R Z6847 u68 68) u98 98),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z746 79),Z4756,(R Z7832 u104 104),(R u79 Z746 79)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R Z5316 u87 87) u96 96),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨(R u38 Z2769 38),Z6182,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3697,Z7041,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4060 u76 76),(R Z7240 u94 94),(R u65 Z69 65)⟩,⟨Z1025,(R Z4920 u76 76),Z1025,Z1025⟩,⟨(R u38 Z1933 38),(R (R Z5501 u87 87) u124 124),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R Z3095 u44 44) u52 52),(R (R Z6500 u94 94) u99 99),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4272 u96 96),(R (R Z7437 u94 94) u104 104),(R Z349 u87 87)⟩,⟨(R u24 Z1201 24),(R Z5073 u87 87),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2313,(R (R Z5745 u96 96) u124 124),Z2313,Z2313⟩,⟨(R u127 Z3259 127),Z6710,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4530 u96 96) u107 107),Z7684,(R u15 Z621 15)⟩,⟨Z1341,(R Z5209 u87 87),Z1341,Z1341⟩,⟨Z2541,(R Z6060 u94 94),Z2541,Z2541⟩,⟨Z3545,Z6893,Z3545,Z3545⟩⟩,⟨⟨(R u15 Z764 15),(R Z4782 u124 124),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1502,Z5347,Z1502,Z1502⟩,⟨(R Z2805 u102 102),Z6210,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3761,(R Z7097 u98 98),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4124,(R Z7274 u104 104),(R Z166 u36 36)⟩,⟨(R u24 Z1078 24),(R Z4944 u76 76),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z1984,(R Z5534 u96 96),Z1984,Z1984⟩,⟨(R u127 Z3165 127),(R (R Z6536 u98 98) u99 99),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4314 u87 87),(R (R Z7578 u94 94) u98 98),(R u1 Z414 1)⟩,⟨Z1271,(R Z5099 u87 87),Z1271,Z1271⟩,⟨Z2351,(R (R Z5859 u107 107) u112 112),Z2351,Z2351⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R Z6757 u68 68) u104 104),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z688,Z4648,(R Z7729 u94 94),Z688⟩,⟨Z1389,Z5242,Z1389,Z1389⟩,⟨(R u49 Z2610 49),Z6100,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3593,(R Z6962 u99 99),Z3593,Z3593⟩⟩,⟨⟨Z885,(R (R Z4802 u87 87) u96 96),Z885,Z885⟩,⟨Z1518,(R Z5370 u96 96),Z1518,Z1518⟩,⟨(R u24 Z2875 24),Z6270,(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3848,(R Z7122 u94 94),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,Z7172,(R u65 Z19 65)⟩,⟨Z935,(R Z4851 u96 96),Z935,Z935⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5428 u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2961,(R Z6406 u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u38 Z267 38),Z4188,(R Z7345 u94 94),(R u38 Z267 38)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z5000 u76 76) u124 124),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2095,(R Z5607 u96 96),Z2095,Z2095⟩,⟨Z3217,(R (R Z6575 u99 99) u104 104),Z3217,Z3217⟩⟩,⟨⟨Z491,(R Z4378 u96 96),(R Z7617 u104 104),Z491⟩,⟨Z1298,(R Z5143 u96 96),Z1298,Z1298⟩,⟨(R Z2475 u44 44),(R Z5968 u68 68),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3433,(R (R Z6819 u68 68) u98 98),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z726 15),(R Z4737 u76 76),(R (R Z7780 u99 99) u104 104),(R u15 Z726 15)⟩,⟨Z1410,(R Z5303 u112 112),Z1410,Z1410⟩,⟨(R u113 Z2733 113),(R Z6144 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3644,(R (R Z7002 u99 99) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4008 u96 96),Z7223,(R u1 Z36 1)⟩,⟨(R u24 Z976 24),(R (R Z4899 u112 112) u124 124),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z1919 u102 102),(R (R Z5459 u87 87) u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3018,Z6464,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z308 15),(R Z4248 u124 124),(R Z7412 u94 94),(R u15 Z308 15)⟩,⟨(R u24 Z1189 24),(R (R Z5054 u76 76) u124 124),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5706,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u63 Z3247 63),(R Z6647 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z567,Z4482,(R Z7651 u98 98),Z567⟩,⟨Z1323,(R Z5193 u87 87),Z1323,Z1323⟩,⟨(R u113 Z2528 113),(R Z6028 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3493,(R (R Z6865 u68 68) u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z750 79),(R Z4766 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1454,(R Z5324 u87 87),Z1454,Z1454⟩,⟨Z2781,(R Z6190 u94 94),Z2781,Z2781⟩,⟨Z3706,Z7051,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4076 u76 76),(R Z7247 u94 94),(R u1 Z91 1)⟩,⟨Z1048,(R Z4924 u76 76),Z1048,Z1048⟩,⟨(R u38 Z1937 38),(R (R Z5505 u87 87) u112 112),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u63 Z3125 63),(R Z6510 u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u24 Z365 24),Z4294,(R Z7445 u98 98),(R u24 Z365 24)⟩,⟨(R u24 Z1205 24),(R Z5077 u96 96),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2321,(R (R Z5749 u96 96) u112 112),Z2321,Z2321⟩,⟨Z3264,(R (R Z6721 u68 68) u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4538 u96 96) u112 112),(R (R (R Z7690 u94 94) u98 98) u104 104),(R u15 Z634 15)⟩,⟨Z1356,(R (R Z5216 u87 87) u107 107),Z1356,Z1356⟩,⟨(R u49 Z2549 49),Z6070,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3555,Z6902,Z3555,Z3555⟩⟩,⟨⟨(R u15 Z768 15),Z4786,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1506,Z5351,Z1506,Z1506⟩,⟨(R u63 Z2814 63),Z6226,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3765,Z7106,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4132 u87 87),Z7289,(R u1 Z201 1)⟩,⟨Z1084,(R (R Z4952 u76 76) u87 87),Z1084,Z1084⟩,⟨Z2002,(R (R Z5540 u96 96) u124 124),Z2002,Z2002⟩,⟨Z3184,(R (R Z6542 u98 98) u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4326 u87 87) u96 96),(R Z7586 u94 94),(R u65 Z437 65)⟩,⟨Z1280,Z5103,Z1280,Z1280⟩,⟨Z2358,(R Z5865 u112 112),Z2358,Z2358⟩,⟨Z3320,(R Z6771 u68 68),Z3320,Z3320⟩⟩,⟨⟨Z694,(R Z4684 u107 107),(R (R Z7735 u98 98) u99 99),Z694⟩,⟨Z1394,Z5250,Z1394,Z1394⟩,⟨(R u113 Z2633 113),Z6108,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3602,(R Z6971 u94 94),Z3602,Z3602⟩⟩,⟨⟨Z889,(R (R Z4809 u87 87) u112 112),Z889,Z889⟩,⟨Z1522,Z5394,Z1522,Z1522⟩,⟨(R (R Z2909 u88 88) u104 104),Z6298,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3859,(R Z7129 u98 98),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3970,Z7184,(R u65 Z23 65)⟩,⟨Z952,(R Z4856 u96 96),Z952,Z952⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5432 u87 87) u96 96),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2987,(R Z6412 u98 98),Z2987,Z2987⟩⟩,⟨⟨Z281,Z4202,(R Z7352 u94 94),Z281⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z5009 u76 76) u96 96),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R Z2107 u42 42),(R (R Z5648 u112 112) u124 124),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3226 u94 94),(R Z6603 u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4400 u107 107),Z7632,(R u106 Z503 106)⟩,⟨Z1302,(R Z5147 u96 96),Z1302,Z1302⟩,⟨(R Z2479 u44 44),(R (R Z5988 u68 68) u94 94),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3452,(R (R Z6831 u68 68) u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4747 u76 76) u112 112),(R Z7799 u104 104),(R u15 Z732 15)⟩,⟨Z1414,(R (R Z5308 u112 112) u124 124),Z1414,Z1414⟩,⟨(R u113 Z2744 113),Z6162,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3661,Z7015,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4036 u112 112),(R Z7229 u99 99),(R u1 Z40 1)⟩,⟨Z984,(R Z4903 u124 124),Z984,Z984⟩,⟨(R u38 Z1925 38),(R (R Z5463 u87 87) u96 96),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u63 Z3025 63),Z6478,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z317 15),Z4258,(R Z7423 u94 94),(R u15 Z317 15)⟩,⟨(R u24 Z1193 24),(R Z5062 u96 96),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z5731 u96 96),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u127 Z3251 127),Z6667,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z586,(R Z4498 u112 112),Z7663,Z586⟩,⟨Z1330,(R Z5197 u96 96),Z1330,Z1330⟩,⟨(R u113 Z2532 113),Z6036,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3500,(R Z6879 u68 68),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z755 79),Z4770,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1473,(R Z5329 u96 96),Z1473,Z1473⟩,⟨Z2792,(R Z6196 u98 98),Z2792,Z2792⟩,⟨Z3722,(R Z7071 u94 94),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4098 u76 76) u107 107),(R Z7255 u98 98),(R u65 Z128 65)⟩,⟨Z1069,(R (R Z4933 u76 76) u112 112),Z1069,Z1069⟩,⟨(R u38 Z1941 38),Z5509,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z3140 63),(R Z6519 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4299 u112 112),(R Z7451 u98 98),(R (R Z400 u68 68) u88 88)⟩,⟨Z1248,Z5085,Z1248,Z1248⟩,⟨Z2331,(R (R Z5824 u107 107) u112 112),Z2331,Z2331⟩,⟨(R u63 Z3268 63),(R (R Z6737 u68 68) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4546 u96 96) u124 124),(R (R (R Z7698 u94 94) u99 99) u104 104),(R u79 Z648 79)⟩,⟨Z1369,(R Z5221 u87 87),Z1369,Z1369⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6080,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3566,(R Z6910 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4793 u107 107),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1510,(R Z5359 u112 112),Z1510,Z1510⟩,⟨(R u127 Z2834 127),Z6232,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3810,Z7110,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4142,Z7305,(R u65 Z221 65)⟩,⟨(R u24 Z1089 24),(R (R Z4963 u76 76) u87 87),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R (R Z2028 u99 99) u104 104),(R Z5577 u112 112),(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,⟨Z3195,(R Z6547 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4348 u87 87) u107 107),(R Z7593 u98 98),(R u65 Z449 65)⟩,⟨Z1286,Z5112,Z1286,Z1286⟩,⟨(R u38 Z2368 38),(R (R Z5871 u112 112) u124 124),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3351,(R (R Z6783 u68 68) u98 98),Z3351,Z3351⟩⟩,⟨⟨Z702,(R Z4704 u124 124),(R Z7744 u98 98),Z702⟩,⟨Z1398,(R Z5260 u96 96),Z1398,Z1398⟩,⟨(R u116 (R u100 Z2683 100) 116),Z6122,(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,⟨Z3615,Z6978,Z3615,Z3615⟩⟩,⟨⟨Z904,Z4813,Z904,Z904⟩,⟨Z1553,(R Z5407 u107 107),Z1553,Z1553⟩,⟨(R u49 Z2920 49),(R Z6310 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3864,(R Z7136 u98 98),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3986,(R Z7192 u98 98),(R u65 Z27 65)⟩,⟨(R Z966 u87 87),Z4880,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z1789 u36 36),(R Z5442 u87 87),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u106 Z2997 106),Z6434,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z290,(R Z4210 u96 96),(R (R Z7363 u99 99) u104 104),Z290⟩,⟨(R u24 Z1136 24),(R Z5033 u76 76),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2128,(R Z5658 u96 96),Z2128,Z2128⟩,⟨(R u63 Z3232 63),Z6623,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z512,Z4420,(R Z7639 u94 94),Z512⟩,⟨Z1306,(R Z5183 u112 112),Z1306,Z1306⟩,⟨(R u49 Z2512 49),(R (R Z5995 u68 68) u99 99),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3460,(R (R Z6840 u68 68) u98 98),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z742 79),Z4752,Z7817,(R u79 Z742 79)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5312 u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u38 Z2761 38),Z6168,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3684,(R Z7021 u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4048,Z7236,(R u1 Z44 1)⟩,⟨(R u116 Z1005 116),(R (R Z4910 u76 76) u96 96),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u38 Z1929 38),(R Z5487 u87 87),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R (R Z3068 u107 107) u124 124),Z6492,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u79 Z331 79),Z4266,Z7432,(R u79 Z331 79)⟩,⟨(R u24 Z1197 24),(R Z5069 u112 112),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R Z2214 u44 44),(R (R (R Z5741 u96 96) u107 107) u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3255 127),Z6695,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4510,(R Z7669 u104 104),(R Z590 u44 44)⟩,⟨(R Z1337 u94 94),Z5205,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u113 Z2536 113),Z6052,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3521,Z6888,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z760 15),Z4776,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1496 u94 94),Z5337,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2801,Z6204,Z2801,Z2801⟩,⟨Z3756,Z7076,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z162,(R Z4112 u76 76),(R Z7265 u104 104),Z162⟩,⟨Z1074,(R (R Z4937 u76 76) u87 87),Z1074,Z1074⟩,⟨(R u38 Z1948 38),(R Z5521 u96 96),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u127 Z3154 127),(R Z6530 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R Z4306 u124 124),Z7488,(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1264,(R Z5090 u87 87),Z1264,Z1264⟩,⟨Z2345,(R Z5835 u124 124),Z2345,Z2345⟩,⟨(R u63 Z3272 63),(R Z6748 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4628 u107 107),(R Z7710 u94 94),(R u79 Z660 79)⟩,⟨Z1381,Z5232,Z1381,Z1381⟩,⟨(R u113 Z2576 113),Z6095,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3579,Z6930,Z3579,Z3579⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4798,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1514,(R Z5365 u96 96),Z1514,Z1514⟩,⟨(R u127 Z2849 127),(R Z6250 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3829,(R (R Z7118 u94 94) u98 98),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4160,Z7331,(R u65 Z232 65)⟩,⟨Z1094,(R (R Z4975 u76 76) u112 112),Z1094,Z1094⟩,⟨Z2038,Z5585,Z2038,Z2038⟩,⟨Z3199,(R Z6556 u98 98),Z3199,Z3199⟩⟩,⟨⟨Z460,(R (R Z4356 u87 87) u112 112),(R Z7599 u99 99),Z460⟩,⟨Z1290,(R Z5125 u124 124),Z1290,Z1290⟩,⟨(R u106 Z2393 106),Z5887,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3359,(R (R Z6808 u68 68) u98 98),Z3359,Z3359⟩⟩,⟨⟨Z710,(R (R Z4716 u112 112) u124 124),(R (R Z7750 u98 98) u104 104),Z710⟩,⟨Z1402,(R Z5265 u96 96),Z1402,Z1402⟩,⟨(R (R u116 Z2695 116) u124 124),(R Z6128 u94 94),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩,⟨Z3620,(R Z6990 u94 94),Z3620,Z3620⟩⟩,⟨⟨Z911,Z4825,Z911,Z911⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5414 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2943 113),Z6326,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3874,Z7148,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R Z7157 u104 104),(R u1 Z12 1)⟩,⟨Z917,(R Z4845 u112 112),Z917,Z917⟩,⟨Z1659,(R Z5419 u87 87),Z1659,Z1659⟩,⟨(R u113 Z2955 113),Z6402,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u38 Z262 38),Z4180,(R Z7336 u104 104),(R u38 Z262 38)⟩,⟨Z1109,(R Z4988 u76 76),Z1109,Z1109⟩,⟨Z2050,(R (R Z5604 u96 96) u112 112),Z2050,Z2050⟩,⟨Z3211,(R Z6567 u98 98),Z3211,Z3211⟩⟩,⟨⟨(R Z483 u42 42),(R Z4366 u87 87),Z7611,(R Z483 u42 42)⟩,⟨Z1295,Z5137,Z1295,Z1295⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5962 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3418,(R Z6816 u68 68),Z3418,Z3418⟩⟩,⟨⟨(R Z721 u94 94),(R Z4734 u76 76),(R Z7768 u98 98),(R Z721 u94 94)⟩,⟨Z1407,Z5289,Z1407,Z1407⟩,⟨(R u113 Z2727 113),Z6138,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3639,(R Z6997 u98 98),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4002,Z7215,(R u65 Z32 65)⟩,⟨Z972,Z4895,Z972,Z972⟩,⟨Z1897,(R Z5453 u87 87),Z1897,Z1897⟩,⟨(R u106 Z3010 106),(R Z6452 u94 94),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4238 u112 112),(R Z7382 u104 104),(R Z298 u102 102)⟩,⟨(R u24 Z1186 24),(R (R Z5051 u76 76) u112 112),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u106 Z2168 106),(R Z5702 u112 112),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3241 63),(R Z6638 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4468,(R (R Z7645 u98 98) u104 104),(R u79 Z550 79)⟩,⟨Z1317,(R Z5189 u112 112),Z1317,Z1317⟩,⟨(R u113 Z2525 113),(R Z6007 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3488,(R (R Z6856 u68 68) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z747 79),(R Z4757 u96 96),Z7851,(R u79 Z747 79)⟩,⟨Z1447,(R Z5319 u87 87),Z1447,Z1447⟩,⟨(R u38 Z2770 38),Z6184,(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3699,(R Z7042 u94 94),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R (R Z4062 u76 76) u87 87),(R (R Z7241 u94 94) u104 104),(R (R Z87 u68 68) u98 98)⟩,⟨Z1044,(R Z4921 u76 76),Z1044,Z1044⟩,⟨(R u38 Z1934 38),(R Z5502 u87 87),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z6503 u94 94),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨Z353,Z4282,(R Z7442 u94 94),Z353⟩,⟨(R u24 Z1202 24),Z5074,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2317,(R Z5746 u96 96),Z2317,Z2317⟩,⟨(R u127 Z3260 127),Z6711,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4532 u96 96) u107 107),Z7687,(R u15 Z622 15)⟩,⟨Z1343,(R Z5210 u87 87),Z1343,Z1343⟩,⟨(R u49 Z2546 49),(R Z6062 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3547,(R Z6894 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z765 15),Z4783,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1503,(R Z5348 u112 112),Z1503,Z1503⟩,⟨Z2806,Z6211,Z2806,Z2806⟩,⟨Z3762,Z7099,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4126,(R Z7276 u104 104),(R Z167 u36 36)⟩,⟨(R u24 Z1079 24),(R (R Z4948 u76 76) u112 112),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z1989,(R (R Z5536 u96 96) u107 107),Z1989,Z1989⟩,⟨(R u127 Z3166 127),(R Z6538 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4316 u87 87),(R (R Z7579 u94 94) u99 99),(R u1 Z415 1)⟩,⟨Z1273,(R (R Z5100 u87 87) u124 124),Z1273,Z1273⟩,⟨Z2352,(R (R Z5860 u107 107) u124 124),Z2352,Z2352⟩,⟨Z3317,(R Z6760 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z690,(R Z4676 u107 107),(R Z7732 u94 94),Z690⟩,⟨Z1390,Z5244,Z1390,Z1390⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6102,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3595,(R Z6964 u104 104),Z3595,Z3595⟩⟩,⟨⟨Z886,(R Z4805 u87 87),Z886,Z886⟩,⟨Z1519,(R (R Z5371 u96 96) u124 124),Z1519,Z1519⟩,⟨(R Z2880 u52 52),Z6278,(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨Z3849,(R Z7124 u94 94),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,Z7176,(R u65 Z20 65)⟩,⟨Z940,(R (R Z4853 u96 96) u107 107),Z940,Z940⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5429 u87 87) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2965,(R Z6407 u94 94),Z2965,Z2965⟩⟩,⟨⟨Z268,Z4190,(R (R Z7346 u94 94) u104 104),Z268⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z5004 u76 76) u96 96),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2096,(R (R Z5639 u107 107) u112 112),Z2096,Z2096⟩,⟨Z3220,(R (R Z6576 u99 99) u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u106 Z492 106),(R Z4379 u96 96),Z7621,(R u106 Z492 106)⟩,⟨Z1299,(R (R Z5144 u96 96) u112 112),Z1299,Z1299⟩,⟨(R Z2476 u44 44),(R Z5970 u68 68),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3434,(R (R Z6822 u68 68) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z727 15),(R Z4738 u76 76),(R (R Z7781 u99 99) u104 104),(R u15 Z727 15)⟩,⟨Z1411,Z5304,Z1411,Z1411⟩,⟨(R u113 Z2738 113),Z6146,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3647,(R Z7009 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4017,Z7226,(R u1 Z37 1)⟩,⟨Z978,(R Z4900 u112 112),Z978,Z978⟩,⟨(R Z1920 u102 102),(R (R (R Z5460 u87 87) u96 96) u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z3019 63),(R Z6466 u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4250,(R Z7413 u98 98),(R u15 Z309 15)⟩,⟨(R u24 Z1190 24),Z5057,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R (R Z5728 u96 96) u112 112),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3248 127),(R Z6651 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z573,(R Z4492 u107 107),(R (R Z7653 u99 99) u104 104),Z573⟩,⟨Z1324,Z5194,Z1324,Z1324⟩,⟨(R u113 Z2529 113),Z6030,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3495,(R (R Z6867 u68 68) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z751 79),Z4767,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1464,(R (R Z5325 u87 87) u124 124),Z1464,Z1464⟩,⟨Z2783,(R Z6192 u94 94),Z2783,Z2783⟩,⟨Z3716,Z7052,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4078 u76 76) u96 96),(R Z7249 u98 98),(R u1 Z92 1)⟩,⟨Z1057,(R Z4925 u76 76),Z1057,Z1057⟩,⟨(R u38 Z1938 38),(R (R Z5506 u87 87) u124 124),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u63 Z3126 63),(R Z6511 u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z366,Z4296,(R (R Z7446 u98 98) u104 104),Z366⟩,⟨(R u24 Z1208 24),(R Z5082 u107 107),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2326,(R (R Z5750 u96 96) u124 124),Z2326,Z2326⟩,⟨(R u63 Z3265 63),(R (R Z6724 u68 68) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4540 u96 96) u112 112),(R (R Z7693 u94 94) u98 98),(R u79 Z645 79)⟩,⟨Z1362,(R (R Z5218 u87 87) u112 112),Z1362,Z1362⟩,⟨(R u49 Z2550 49),(R Z6075 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3557,Z6905,Z3557,Z3557⟩⟩,⟨⟨(R u79 Z786 79),Z4787,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1507,(R Z5352 u96 96),Z1507,Z1507⟩,⟨(R u63 Z2815 63),Z6227,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3771,(R Z7107 u94 94),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4136,Z7292,(R u1 Z206 1)⟩,⟨Z1085,(R (R Z4953 u76 76) u87 87),Z1085,Z1085⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5541 u96 96),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z3188,(R (R Z6543 u98 98) u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4328 u87 87) u96 96),(R Z7587 u94 94),(R u65 Z440 65)⟩,⟨Z1282,(R Z5104 u96 96),Z1282,Z1282⟩,⟨(R u38 Z2362 38),(R Z5868 u124 124),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3324,(R (R Z6772 u68 68) u104 104),Z3324,Z3324⟩⟩,⟨⟨Z695,(R (R Z4688 u107 107) u124 124),(R (R Z7737 u98 98) u99 99),Z695⟩,⟨Z1395,(R Z5254 u112 112),Z1395,Z1395⟩,⟨(R u113 Z2635 113),Z6110,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3604,(R Z6972 u98 98),Z3604,Z3604⟩⟩,⟨⟨Z901,(R Z4810 u87 87),Z901,Z901⟩,⟨Z1523,(R Z5395 u124 124),Z1523,Z1523⟩,⟨Z2912,Z6302,Z2912,Z2912⟩,⟨Z3860,(R (R Z7130 u98 98) u104 104),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3976 u76 76),Z7186,(R u65 Z24 65)⟩,⟨Z963,(R (R Z4857 u96 96) u124 124),Z963,Z963⟩,⟨(R Z1786 u36 36),(R (R Z5437 u87 87) u107 107),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2989 u42 42),Z6420,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z284,Z4204,(R (R Z7355 u98 98) u104 104),Z284⟩,⟨(R u24 Z1130 24),(R (R (R Z5010 u76 76) u96 96) u124 124),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2108 u42 42),(R Z5650 u124 124),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3227 u94 94),(R Z6604 u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u106 Z504 106),Z4404,(R (R Z7633 u94 94) u98 98),(R u106 Z504 106)⟩,⟨Z1303,(R Z5168 u112 112),Z1303,Z1303⟩,⟨(R u49 Z2509 49),(R (R Z5990 u68 68) u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3454,(R (R (R Z6832 u68 68) u94 94) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z734 15),(R Z4748 u76 76),(R Z7801 u104 104),(R u15 Z734 15)⟩,⟨Z1415,(R Z5309 u112 112),Z1415,Z1415⟩,⟨(R u113 Z2745 113),Z6164,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3672,(R Z7016 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4038,Z7230,(R u1 Z41 1)⟩,⟨(R u24 Z987 24),(R Z4904 u76 76),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u38 Z1926 38),(R Z5483 u87 87),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u63 Z3037 63),Z6486,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4260,(R Z7424 u98 98),(R u15 Z318 15)⟩,⟨(R u24 Z1194 24),Z5065,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2203,(R (R Z5738 u96 96) u107 107),Z2203,Z2203⟩,⟨(R u127 Z3252 127),Z6670,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4500 u112 112),Z7665,(R Z587 u44 44)⟩,⟨Z1334,Z5200,Z1334,Z1334⟩,⟨(R u113 Z2533 113),Z6038,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3501,(R Z6880 u68 68),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z757 79),Z4771,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1492,Z5332,Z1492,Z1492⟩,⟨Z2794,(R Z6198 u99 99),Z2794,Z2794⟩,⟨Z3733,(R Z7072 u98 98),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R (R Z4100 u76 76) u107 107),(R Z7256 u98 98),(R (R Z139 u68 68) u99 99)⟩,⟨(R Z1070 u87 87),(R Z4934 u76 76),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u38 Z1942 38),(R Z5510 u96 96),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z3151 127),(R Z6526 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4300 u112 112),(R Z7461 u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1259,(R Z5086 u124 124),Z1259,Z1259⟩,⟨Z2342,(R Z5832 u112 112),Z2342,Z2342⟩,⟨(R u63 Z3269 63),(R (R Z6741 u68 68) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4548 u96 96) u124 124),(R (R Z7703 u94 94) u99 99),(R u79 Z656 79)⟩,⟨Z1370,Z5222,Z1370,Z1370⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6086,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3572,Z6915,Z3572,Z3572⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4795 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1511,Z5360,Z1511,Z1511⟩,⟨(R u127 Z2837 127),Z6234,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3813,(R Z7111 u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4144,(R Z7321 u94 94),(R u65 Z225 65)⟩,⟨(R u24 Z1090 24),(R (R (R Z4964 u76 76) u87 87) u124 124),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u38 Z2032 38),(R Z5581 u112 112),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z3196,(R Z6548 u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z452 65),(R Z4350 u87 87),(R Z7595 u98 98),(R u65 Z452 65)⟩,⟨Z1287,Z5114,Z1287,Z1287⟩,⟨(R u106 Z2380 106),(R Z5872 u124 124),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3352,(R (R Z6786 u68 68) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z704,Z4708,(R Z7746 u98 98),Z704⟩,⟨Z1399,(R (R Z5262 u96 96) u107 107),Z1399,Z1399⟩,⟨(R u116 (R u100 Z2685 100) 116),Z6124,(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,⟨Z3616,Z6980,Z3616,Z3616⟩⟩,⟨⟨Z905,(R Z4815 u96 96),Z905,Z905⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5408 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2921 49),Z6318,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3866,(R (R Z7138 u99 99) u104 104),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3988,(R Z7193 u99 99),(R u65 Z28 65)⟩,⟨Z967,(R Z4881 u124 124),Z967,Z967⟩,⟨Z1871,(R (R Z5443 u87 87) u96 96),Z1871,Z1871⟩,⟨Z2998,Z6444,Z2998,Z2998⟩⟩,⟨⟨Z294,(R Z4212 u96 96),(R Z7370 u104 104),Z294⟩,⟨Z1155,(R (R Z5034 u76 76) u124 124),Z1155,Z1155⟩,⟨(R Z2135 u107 107),(R (R Z5659 u96 96) u112 112),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u63 Z3233 63),Z6627,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4426 u96 96),(R Z7641 u94 94),(R u15 Z513 15)⟩,⟨Z1307,Z5184,Z1307,Z1307⟩,⟨(R u49 Z2514 49),(R (R Z5996 u68 68) u99 99),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3462,(R (R (R Z6841 u68 68) u98 98) u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z743 79),(R Z4753 u87 87),(R Z7821 u104 104),(R u79 Z743 79)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z5313 u87 87),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u38 Z2765 38),Z6170,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3686,Z7032,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4052 u76 76),Z7237,(R u1 Z45 1)⟩,⟨(R u116 Z1011 116),(R Z4916 u76 76),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨(R u38 Z1930 38),(R (R Z5494 u87 87) u107 107),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R (R Z3092 u44 44) u52 52),(R (R Z6494 u94 94) u98 98),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z335 79),Z4268,(R (R Z7434 u94 94) u98 98),(R u79 Z335 79)⟩,⟨(R u24 Z1198 24),Z5070,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2295,(R (R Z5742 u96 96) u107 107),Z2295,Z2295⟩,⟨(R u127 Z3256 127),Z6696,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4512,(R Z7671 u104 104),(R Z591 u44 44)⟩,⟨Z1338,(R Z5206 u124 124),Z1338,Z1338⟩,⟨(R u113 Z2537 113),Z6054,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3524,Z6889,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z761 15),(R Z4778 u107 107),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1497 u94 94),Z5339,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2802 u102 102),(R Z6206 u104 104),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3758,Z7078,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4116 u76 76) u124 124),Z7268,(R Z163 u36 36)⟩,⟨(R Z1075 u87 87),(R Z4938 u76 76),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z1977,(R Z5528 u112 112),Z1977,Z1977⟩,⟨(R u127 Z3162 127),(R Z6532 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R Z4308 u124 124),(R Z7567 u94 94),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1265,(R (R Z5091 u87 87) u96 96),Z1265,Z1265⟩,⟨Z2347,(R (R Z5853 u107 107) u112 112),Z2347,Z2347⟩,⟨(R u63 Z3273 63),(R Z6749 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z669,Z4632,(R (R Z7714 u94 94) u104 104),Z669⟩,⟨Z1382,(R Z5233 u124 124),Z1382,Z1382⟩,⟨Z2594,Z6096,Z2594,Z2594⟩,⟨Z3586,(R Z6935 u94 94),Z3586,Z3586⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4799 u87 87),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1515,(R (R Z5367 u96 96) u107 107),Z1515,Z1515⟩,⟨(R Z2855 u87 87),(R Z6254 u98 98),(R Z2855 u87 87),(R Z2855 u87 87)⟩,⟨Z3830,(R (R Z7119 u94 94) u99 99),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4168 u107 107),(R Z7332 u94 94),(R u65 Z237 65)⟩,⟨Z1095,(R Z4976 u76 76),Z1095,Z1095⟩,⟨Z2039,(R Z5587 u96 96),Z2039,Z2039⟩,⟨Z3200,(R Z6562 u98 98),Z3200,Z3200⟩⟩,⟨⟨Z470,(R Z4358 u87 87),(R Z7601 u99 99),Z470⟩,⟨Z1291,(R Z5127 u96 96),Z1291,Z1291⟩,⟨(R (R Z2398 u102 102) u112 112),Z5891,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3378,(R Z6810 u68 68),Z3378,Z3378⟩⟩,⟨⟨Z712,(R Z4720 u112 112),(R (R Z7752 u98 98) u104 104),Z712⟩,⟨Z1403,(R (R Z5266 u96 96) u124 124),Z1403,Z1403⟩,⟨Z2700,(R Z6130 u98 98),Z2700,Z2700⟩,⟨Z3632,(R (R Z6992 u98 98) u99 99),Z3632,Z3632⟩⟩,⟨⟨Z912,(R Z4827 u96 96),Z912,Z912⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5415 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2946 113),Z6327,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3875,Z7150,Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31757 ok31757)
