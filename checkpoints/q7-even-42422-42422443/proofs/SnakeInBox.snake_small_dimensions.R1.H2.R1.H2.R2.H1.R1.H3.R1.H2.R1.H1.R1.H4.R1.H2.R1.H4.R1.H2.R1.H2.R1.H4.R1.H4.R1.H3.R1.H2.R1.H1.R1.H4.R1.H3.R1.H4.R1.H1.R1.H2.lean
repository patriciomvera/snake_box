import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s36049 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 1098986069003108364) (lf 57349)) (node (lf 1269903) (lf 6420169578360718196752) (lf 1269903) (lf 1269903)) (node (lf 100949364644900102929432590) (lf 7084369475098456277038) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 891794096455729172) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731907717) (lf 3318163) (lf 1098959680724369428) (lf 9731907717)) (node (lf 101716168335497) (lf 927820693713305616) (lf 101716168335497) (lf 101716168335497)) (node (lf 12544308438262509879364) (lf 8265123229802647207990) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8121147507) (lf 101167015911474) (lf 8121147507) (lf 8121147507))) (node (node (lf 3422740499) (lf 1080971122617221136) (lf 127555697705008) (lf 3422740499)) (node (lf 11437512784544503480342) (lf 9298023787849274884120) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123709890977949) (lf 131955220676686) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067245789) (lf 1004423677142073424) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12416393367) (lf 12885426211) (lf 9002902928456405270596) (lf 12416393367)) (node (lf 581699) (lf 131951865233436) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 107764958093380) (lf 7986815079) (lf 7986815079)) (node (lf 3318163) (lf 990866690986606600) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 3522881) (lf 81371108556820) (lf 1204363)) (node (lf 6509830169) (lf 756683907872915472) (lf 6509830169) (lf 6509830169)) (node (lf 53331750412305) (lf 7896071250339426730030) (lf 53331750412305) (lf 53331750412305)) (node (lf 70926084153425) (lf 105015709843494) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 15944059559947) (lf 3342697) (lf 909828290939273254) (lf 15944059559947)) (node (lf 91276186993368266130636814) (lf 9298140877041540218896) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15101255833) (lf 123157785346106) (lf 15101255833) (lf 15101255833)) (node (lf 2039929) (lf 12348915807) (lf 2039929) (lf 2039929))) (node (node (lf 15944596496403) (lf 1134990677303123992) (lf 108858899480624) (lf 15944596496403)) (node (lf 136901614297241) (lf 1116976278525345816) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827031) (lf 136354072559706) (lf 1827031) (lf 1827031)) (node (lf 909407) (lf 120953527591004) (lf 909407) (lf 909407))) (node (node (lf 3959644179) (lf 14362001443) (lf 9003056050843736145988) (lf 3959644179)) (node (lf 47834057990151) (lf 9298140883638609985564) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642341) (lf 1004410478170505224) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408145) (lf 8560172030501967134728) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1613957) (lf 3244363) (lf 882806691967041556) (lf 1613957)) (node (lf 352291) (lf 7084369458605781860368) (lf 352291) (lf 352291)) (node (lf 1080987069898670224) (lf 1116988373153251374) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8255332435) (lf 14966784042) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892722831) (lf 3309941) (lf 1098969576329019430) (lf 13892722831)) (node (lf 62126769446953) (lf 9150287705672744402968) (lf 62126769446953) (lf 62126769446953)) (node (lf 104576584825608357357895706) (lf 119859653066816) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712114409) (lf 107764958199876) (lf 16712114409) (lf 16712114409))) (node (node (lf 85771907383428) (lf 864786790463569966) (lf 120953527566384) (lf 85771907383428)) (node (lf 12550824091) (lf 95667980976156) (lf 12550824091) (lf 12550824091)) (node (lf 876645) (lf 8265123242996786741326) (lf 876645) (lf 876645)) (node (lf 1827007) (lf 990866690986311688) (lf 1827007) (lf 1827007))) (node (node (lf 18143888187405) (lf 117660831105108) (lf 1098992666073202768) (lf 18143888187405)) (node (lf 15637995657) (lf 8264961092519480180776) (lf 15637995657) (lf 15637995657)) (node (lf 136905372803241) (lf 105014500835340) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440925) (lf 1098953083654602760) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7305658333200028598407) (lf 3227987) (lf 7674755343157132083220) (lf 7305658333200028598407)) (node (lf 100616656707719) (lf 105562780467216) (lf 100616656707719) (lf 100616656707719)) (node (lf 133605361344659) (lf 7896071254737473241142) (lf 133605361344659) (lf 133605361344659)) (node (lf 7852679253) (lf 107764957872176) (lf 7852679253) (lf 7852679253))) (node (node (lf 44532435656713) (lf 3359103) (lf 120953527566378) (lf 44532435656713)) (node (lf 133603213598867) (lf 8264961083723387158552) (lf 133603213598867) (lf 133603213598867)) (node (lf 1810525) (lf 8855401031261475225664) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 122608834936902) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159251) (lf 1008913531129298998) (lf 1098987173078532166) (lf 12282159251)) (node (lf 516151) (lf 8264979100320919928860) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 8265123247394833252438) (lf 1990851) (lf 1990851)) (node (lf 17249050817) (lf 7748380183268449107976) (lf 17249050817) (lf 17249050817))) (node (node (lf 990879889489084564) (lf 1135030264486920288) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12175328513094792527882) (lf 138549740404776) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788193594314408036) (lf 127558314950668) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162411) (lf 108856349163532) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 90119) (lf 3522871) (lf 1098992666072973324) (lf 90119)) (node (lf 1564823) (lf 85771570872336) (lf 1564823) (lf 1564823)) (node (lf 114912858300559) (lf 8855256906177794457646) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943791) (lf 1004417076045676564) (lf 16040943791) (lf 16040943791))) (node (node (lf 11342585993) (lf 3473761) (lf 801731996492890150) (lf 11342585993)) (node (lf 15637881001) (lf 8855364976076177129488) (lf 15637881001) (lf 15637881001)) (node (lf 65426781003847) (lf 9298239977124063477814) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986896951) (lf 1044940128856637490) (lf 7986896951) (lf 7986896951))) (node (node (lf 5570453523) (lf 878297595049787416) (lf 909834881834975280) (lf 5570453523)) (node (lf 135802102669479) (lf 119856968712216) (lf 135802102669479) (lf 135802102669479)) (node (lf 123160135155868) (lf 14630469716) (lf 123160135155868) (lf 123160135155868)) (node (lf 17249050869) (lf 1098992666072973375) (lf 17249050869) (lf 17249050869))) (node (node (lf 10268876937) (lf 105558753935395) (lf 7748569367438147846212) (lf 10268876937)) (node (lf 1630403) (lf 8265069172313467502620) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 120959097626716) (lf 16040927463) (lf 16040927463)) (node (lf 3211529) (lf 7748434226463977652232) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3227973) (lf 882786895388868628) (lf 1089541)) (node (lf 10805813401) (lf 9297915697060171284496) (lf 10805813401) (lf 10805813401)) (node (lf 1513262256791076880) (lf 9298023799943902789678) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 111225898279995991998988336) (lf 1004413778718703654) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1206973497100812292) (lf 3260781) (lf 7748515307749944885286) (lf 1206973497100812292)) (node (lf 131403384938639) (lf 9150666003643397701648) (lf 131403384938639) (lf 131403384938639)) (node (lf 1843353) (lf 8265069188806141919290) (lf 1843353) (lf 1843353)) (node (lf 13872528070710259515496) (lf 1004411581708681284) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1677893637) (lf 13087506460) (lf 111057922768944) (lf 1677893637)) (node (lf 136901614182553) (lf 8855446045267516456984) (lf 136901614182553) (lf 136901614182553)) (node (lf 12987084341976450695248) (lf 138553498501216) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105583) (lf 127556167499880) (lf 2105583) (lf 2105583))) (node (node (lf 10537361555) (lf 16107044899) (lf 9002956972751445442630) (lf 10537361555)) (node (lf 12027736550504384708614) (lf 9150666010240467468316) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196222757368004648) (lf 1004418174752014344) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522833) (lf 8117504215927661133832) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764803079) (lf 3359055) (lf 1044936278552674324) (lf 4764803079)) (node (lf 1876101) (lf 8264961079325340647440) (lf 1876101) (lf 1876101)) (node (lf 63228026200147) (lf 8265123225404600696878) (lf 63228026200147) (lf 63228026200147)) (node (lf 16846332147) (lf 122609103093802) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706439) (lf 3424633) (lf 114354578391082) (lf 13892706439)) (node (lf 11216124835161333678120) (lf 92369177608216) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 138003542139083) (lf 138551351017536) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712016057) (lf 1099000917779185732) (lf 16712016057) (lf 16712016057))) (node (node (lf 1677910023) (lf 963877534318641198) (lf 134148204101680) (lf 1677910023)) (node (lf 12953542813) (lf 8855220867485170778140) (lf 12953542813) (lf 12953542813)) (node (lf 876611) (lf 9298239990318203011150) (lf 876611) (lf 876611)) (node (lf 8658067569) (lf 666607514862911496) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127537679366701088780) (lf 136352529055828) (lf 1098999263142969436) (lf 85837127537679366701088780)) (node (lf 1908933) (lf 105564391079976) (lf 1908933) (lf 1908933)) (node (lf 1925227) (lf 12819300364) (lf 1925227) (lf 1925227)) (node (lf 3359007) (lf 81371108376588) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13745036271621) (lf 3359063) (lf 8117504222524730900500) (lf 13745036271621)) (node (lf 1035923583082487942) (lf 8265006115321614434320) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1089990970752647314) (lf 9298023804341949300790) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121131093) (lf 122609640030256) (lf 8121131093) (lf 8121131093))) (node (node (lf 82209907429036952849072136) (lf 3506559) (lf 882803388063301680) (lf 82209907429036952849072136)) (node (lf 133053390676114) (lf 102264782405656) (lf 133053390676114) (lf 133053390676114)) (node (lf 68725718605909) (lf 9150566950839874437184) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250171) (lf 1004417079669555274) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429905047) (lf 864793387331960867) (lf 114361558204496) (lf 14429905047)) (node (lf 1564855) (lf 7600923335263932383260) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 9298167937122211463254) (lf 7852597349) (lf 7852597349)) (node (lf 17248952545) (lf 9002758780282980319240) (lf 17248952545) (lf 17248952545))) (node (node (lf 778273) (lf 6420151563962208682000) (lf 778273) (lf 778273)) (node (lf 129207314768011) (lf 1008898681950863400) (lf 129207314768011) (lf 129207314768011)) (node (lf 1639378441399517284) (lf 134153237331980) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3326251) (lf 7248150540) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 134148204101644) (lf 77978150488493595035746308)) (node (lf 8191210140627507527822) (lf 8264843985735028801552) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131405532684431) (lf 102266258800686) (lf 131405532684431) (lf 131405532684431)) (node (lf 8855513644349823500462) (lf 1044916484390510612) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1812045835) (lf 3162467) (lf 936839987327270950) (lf 1812045835)) (node (lf 32438747488267) (lf 1008885487811330064) (lf 32438747488267) (lf 32438747488267)) (node (lf 12618104422856248573974) (lf 864793388674187322) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130791) (lf 1099000916571226162) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 927848735823216664) (lf 1044942872669356080) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 138548666662936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553499295900) (lf 16912449620) (lf 138553499295900) (lf 138553499295900)) (node (lf 1056891) (lf 1044950569250971730) (lf 1056891) (lf 1056891))) (node (node (lf 12416458905) (lf 1008913531800387648) (lf 8117513256112264724548) (lf 12416458905)) (node (lf 1459221260487139394) (lf 1008892084881096732) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040911015) (lf 860278797419986952) (lf 16040911015) (lf 16040911015)) (node (lf 3326217) (lf 936849886690279432) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 945837291111579668) (lf 1409392645)) (node (lf 10805780625) (lf 95667175669776) (lf 10805780625) (lf 10805780625)) (node (lf 16174948559) (lf 123156980039726) (lf 16174948559) (lf 16174948559)) (node (lf 132507124957392) (lf 1004423674323501094) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 3154255887) (lf 3375473) (lf 7674737338654227218470) (lf 3154255887)) (node (lf 1071961176664227982) (lf 6715317487938654404632) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1794139) (lf 8855401027962940342330) (lf 1794139) (lf 1794139)) (node (lf 1693423836756607080) (lf 1004417079266902084) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 5704491029) (lf 1008892084880957468) (lf 1044949469739221040) (lf 5704491029)) (node (lf 1116994424628641944) (lf 9298239960631389061144) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 12987084341976450596896) (lf 963883575726997582) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056431) (lf 1099005867393450088) (lf 2056431) (lf 2056431))) (node (node (lf 12550627475) (lf 16913031292) (lf 9002947967751213940810) (lf 12550627475)) (node (lf 14027382981) (lf 95668786282536) (lf 14027382981) (lf 14027382981)) (node (lf 16175145191) (lf 1044909887320743944) (lf 16175145191) (lf 16175145191)) (node (lf 3408153) (lf 8560235080896750436360) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9597689991) (lf 3490127) (lf 7748515297854340235284) (lf 9597689991)) (node (lf 56628003282983) (lf 7084387473004291375120) (lf 56628003282983) (lf 56628003282983)) (node (lf 102158438020456222141603906) (lf 9298167915131978907694) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 127556167467050) (lf 16577880243) (lf 16577880243))) (node (node (lf 9346855575561) (lf 3187075) (lf 134148203610154) (lf 9346855575561)) (node (lf 3691405331) (lf 7084333434206809341976) (lf 3691405331) (lf 3691405331)) (node (lf 120410684874907) (lf 9150512907644345892928) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615707) (lf 945864779774967878) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838659603) (lf 1080971124630487086) (lf 990889781804892210) (lf 5838659603)) (node (lf 16980074653) (lf 100066027552796) (lf 16980074653) (lf 16980074653)) (node (lf 1925349) (lf 1008926169741606996) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 8117233999950018412552) (lf 8658034785) (lf 8658034785))) (node (node (lf 10478164982626875768844) (lf 1080981571400237142) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1712265) (lf 9150449844055423057960) (lf 1712265) (lf 1712265)) (node (lf 7315742763) (lf 107758515421196) (lf 7315742763) (lf 7315742763)) (node (lf 3522847) (lf 891803990382395404) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740061023700435124228) (lf 3539287) (lf 8117513229723985657876) (lf 9740061023700435124228)) (node (lf 26940786663433) (lf 113259361976336) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132995624981) (lf 123157516910646) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028069) (lf 127556167467056) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 114359947894926) (lf 878294295977984016) (lf 97863783039024) (lf 114359947894926)) (node (lf 20670480434) (lf 9297996766251510611992) (lf 20670480434) (lf 20670480434)) (node (lf 53332555767837) (lf 9298167925027583557696) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727732019293) (lf 1044946171204460618) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10330320810210796666888) (lf 927848738104918074) (lf 1098999267706437724) (lf 10330320810210796666888)) (node (lf 1441222253865320496) (lf 8855301932278463594524) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 7852564549) (lf 9150593986731289870426) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 74774038790152) (lf 3162371) (lf 3162371))) (node (node (lf 778263) (lf 83572547584016) (lf 778263) (lf 778263)) (node (lf 1053962173196812426) (lf 8265105207707556298792) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211047) (lf 122605478952980) (lf 7584211047) (lf 7584211047)) (node (lf 3244337) (lf 107764488110092) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 8560036929110215540756) (lf 1597573)) (node (lf 4362346525) (lf 6420223621556246741008) (lf 4362346525) (lf 4362346525)) (node (lf 8781650092566125265038) (lf 9297996778346138517550) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 70926084186217) (lf 1099000914557960212) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5033385995) (lf 3342691) (lf 1098969576328527910) (lf 5033385995)) (node (lf 26941189349415) (lf 8043744265628499492880) (lf 26941189349415) (lf 26941189349415)) (node (lf 135804116164807) (lf 9150449853951027707962) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880247) (lf 111063493705802) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161240211) (lf 1008913529116033048) (lf 936857579513495600) (lf 14161240211)) (node (lf 106115288719513) (lf 9298086838244058185752) (lf 106115288719513) (lf 106115288719513)) (node (lf 778327) (lf 136353804124246) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 1098993765584617535) (lf 1007727) (lf 1007727))) (node (node (lf 1946378259) (lf 13826023502) (lf 8560280149878373056580) (lf 1946378259)) (node (lf 11953940565910645915652) (lf 8043744272225569259548) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870068535266164902) (lf 860285394489851912) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260685) (lf 101164197445640) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1122437) (lf 3293511) (lf 1098959680723877908) (lf 1122437)) (node (lf 15100813457) (lf 8855220860888101011472) (lf 15100813457) (lf 15100813457)) (node (lf 132505178595473) (lf 8265069182209072152622) (lf 132505178595473) (lf 132505178595473)) (node (lf 1990771) (lf 1098983323579875366) (lf 1990771) (lf 1990771))) (node (node (lf 5301985295) (lf 3482023) (lf 8560280133385698639910) (lf 5301985295)) (node (lf 35737416622097) (lf 7895909108658213191704) (lf 35737416622097) (lf 35737416622097)) (node (lf 67626206978123) (lf 9298239979323086733370) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130745) (lf 1004423676336767044) (lf 16712130745) (lf 16712130745))) (node (node (lf 702645114753925252) (lf 878297596123529256) (lf 1044950569250865200) (lf 702645114753925252)) (node (lf 11584834533905444192282) (lf 92369446043676) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 141302345474257) (lf 8043744299713359953998) (lf 141302345474257) (lf 141302345474257)) (node (lf 2023647) (lf 74770012012552) (lf 2023647) (lf 2023647))) (node (node (lf 14698373275) (lf 1008919579315667022) (lf 8117513262709334491216) (lf 14698373275)) (node (lf 1712327) (lf 9150368779262130241576) (lf 1712327) (lf 1712327)) (node (lf 136905372803301) (lf 1099000913752653832) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522841) (lf 990866692060708872) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208351879) (lf 3244369) (lf 9002893894868871446548) (lf 11208351879)) (node (lf 88859811120685952352403462) (lf 8264979093723850162192) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 102158438020456222074355730) (lf 7084387493895012302902) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9224480056519836713138) (lf 97860763140144) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 18143082815497) (lf 3416479) (lf 134152767569962) (lf 18143082815497)) (node (lf 92487031319406406267060242) (lf 8855220865286147522584) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8191345281055680184474) (lf 1080969471202066496) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255266875) (lf 1044943978019749958) (lf 8255266875) (lf 8255266875))) (node (node (lf 10268893331) (lf 13087719478) (lf 945863686236028996) (lf 10268893331)) (node (lf 2072733) (lf 8855256896282189807644) (lf 2072733) (lf 2072733)) (node (lf 1990887) (lf 1117015860944044116) (lf 1990887) (lf 1990887)) (node (lf 8657838145) (lf 747672307753074696) (lf 8657838145) (lf 8657838145))) (node (node (lf 10805813397) (lf 1080983770423492698) (lf 10805813397) (lf 10805813397)) (node (lf 1663051) (lf 117659019165736) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 120952655151116) (lf 16040943819) (lf 16040943819)) (node (lf 3309863) (lf 7248101388) (lf 3309863) (lf 3309863)))) (node (node (node (lf 92918464454791) (lf 3490139) (lf 990873289130475540) (lf 92918464454791)) (node (lf 1333122667527872550) (lf 123154966773776) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 64327672045637) (lf 8265069186607118663734) (lf 64327672045637) (lf 64327672045637)) (node (lf 136355885498596) (lf 7248535600) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1543675923) (lf 107212048072720) (lf 111063023042608) (lf 1543675923)) (node (lf 1499191) (lf 8043645190834743672856) (lf 1499191) (lf 1499191)) (node (lf 12839492374438441861148) (lf 13825114190) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 14020102025499227619436) (lf 1099000918181838922) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1261025489527668744) (lf 1008913531397734458) (lf 7453376426261984362564) (lf 1261025489527668744)) (node (lf 12953526433) (lf 10469670940) (lf 12953526433) (lf 12953526433)) (node (lf 16443547845) (lf 9298240000213807661152) (lf 16443547845) (lf 16443547845)) (node (lf 3227907) (lf 891787497708060680) (lf 3227907) (lf 3227907))) (node (node (lf 1319055) (lf 8855121781696298680336) (lf 1319055) (lf 1319055)) (node (lf 61028331806795) (lf 9150666016837537234984) (lf 61028331806795) (lf 61028331806795)) (node (lf 7449927759) (lf 105015709696020) (lf 7449927759) (lf 7449927759)) (node (lf 3391797) (lf 945863679390810124) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 90117) (lf 3408183) (lf 108858899480588) (lf 90117)) (node (lf 1564827) (lf 6715317483540607893520) (lf 1564827) (lf 1564827)) (node (lf 100949364644899552838074382) (lf 100067235512366) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194319) (lf 1004411578487455764) (lf 16175194319) (lf 16175194319))) (node (node (lf 10268778629) (lf 3375457) (lf 91262686674982) (lf 10268778629)) (node (lf 128105521160359) (lf 7896134284241535614992) (lf 128105521160359) (lf 128105521160359)) (node (lf 12544308438262509879316) (lf 8855446061760190873654) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121147495) (lf 1004410480989077554) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570224147) (lf 1116999919636250640) (lf 12348915760) (lf 5570224147)) (node (lf 101717107957927) (lf 113259898847256) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766813) (lf 136353267253326) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599029) (lf 1044949469739343952) (lf 16980599029) (lf 16980599029))) (node (node (lf 101715631349909) (lf 12885450816) (lf 8117477227315245695044) (lf 101715631349909)) (node (lf 614467) (lf 136349911810076) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 122609103093823) (lf 7047274567) (lf 7047274567)) (node (lf 3326211) (lf 1044909887320358920) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597579) (lf 3547567) (lf 1098959680723828756) (lf 1597579)) (node (lf 4362346513) (lf 8264898028930557345808) (lf 4362346513) (lf 4362346513)) (node (lf 62127843434513) (lf 8265006131814288850990) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129454063665) (lf 882810541465698342) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 15944059559941) (lf 3178861) (lf 936849888703545382) (lf 15944059559941)) (node (lf 91277957943850287122169870) (lf 8855446040869469945872) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 2040023) (lf 131953878499386) (lf 2040023) (lf 2040023)) (node (lf 66528440393833) (lf 14966784108) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1946329107) (lf 1135014318682636312) (lf 1098987168514752560) (lf 1946329107)) (node (lf 106115288604825) (lf 1134990677303263256) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827023) (lf 138553095848026) (lf 1827023) (lf 1827023)) (node (lf 115457138689183988937637950) (lf 122610311331932) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107127819) (lf 14362894422) (lf 1098986069003436100) (lf 6107127819)) (node (lf 12027736550504854511682) (lf 8855446047466539712540) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66528037642281) (lf 891787499385962504) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440913) (lf 882780301003620360) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1105927) (lf 3260747) (lf 936849887495585812) (lf 1105927)) (node (lf 417827) (lf 100065222246416) (lf 417827) (lf 417827)) (node (lf 1728595) (lf 1135002771931168814) (lf 1728595) (lf 1728595)) (node (lf 8255332403) (lf 107764957872170) (lf 8255332403) (lf 8255332403))) (node (node (lf 11745222795) (lf 3252619) (lf 97859890708522) (lf 11745222795)) (node (lf 62125695639569) (lf 9297861658262689251352) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510733439179) (lf 123158187999296) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905641238713) (lf 107759388057668) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85772108734596) (lf 878307492130979886) (lf 1098999263142838320) (lf 85772108734596)) (node (lf 16845856947) (lf 783712102706954268) (lf 16845856947) (lf 16845856947)) (node (lf 876647) (lf 9150593980134220103758) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 1044909887320064008) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51129505521677) (lf 119859854393428) (lf 9003002015344788996178) (lf 51129505521677)) (node (lf 1712325) (lf 7084387486198430908456) (lf 1712325) (lf 1712325)) (node (lf 16175145129) (lf 12818137100) (lf 16175145129) (lf 16175145129)) (node (lf 3473693) (lf 81367081844748) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122313) (lf 3277139) (lf 7748542319452104507412) (lf 1122313)) (node (lf 127005875314855) (lf 7600923328666862616592) (lf 127005875314855) (lf 127005875314855)) (node (lf 1089990970954113218) (lf 8265006136212335362102) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867093) (lf 107758515421232) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44533509398537) (lf 3383707) (lf 127550597431338) (lf 44533509398537)) (node (lf 102266796662930) (lf 8855256894083166552088) (lf 102266796662930) (lf 102266796662930)) (node (lf 53332555817045) (lf 9150548936441364922432) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846315739) (lf 1098987168514957382) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642899) (lf 1080971125167358006) (lf 945870283305795664) (lf 14429642899)) (node (lf 516143) (lf 8855274910680699322396) (lf 516143) (lf 516143)) (node (lf 1089999768121016514) (lf 9150566962934502342742) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 17249018097) (lf 8117315064743311228936) (lf 17249018097) (lf 17249018097))) (node (node (lf 270363) (lf 1135039060579942512) (lf 270363) (lf 270363)) (node (lf 12175328519691862294538) (lf 8265069178910537269288) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314408036) (lf 12818677772) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195179) (lf 114354578391052) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 155655) (lf 3359035) (lf 1098993765584617484) (lf 155655)) (node (lf 1826967) (lf 7600761199080276983824) (lf 1826967) (lf 1826967)) (node (lf 131405666967695) (lf 9150404811357684154414) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911055) (lf 1004418175557320724) (lf 16040911055) (lf 16040911055))) (node (node (lf 11342651529) (lf 3490145) (lf 101166210220070) (lf 11342651529)) (node (lf 15637749897) (lf 9150512881256066826256) (lf 15637749897) (lf 15637749897)) (node (lf 47834326425623) (lf 9298276005921082507318) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798679) (lf 1044957721042681906) (lf 7986798679) (lf 7986798679))) (node (node (lf 10134659219) (lf 878301993096364056) (lf 936856480001851440) (lf 10134659219)) (node (lf 100617327796375) (lf 123155503644696) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135030266232520860) (lf 15033172052) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050845) (lf 1099000918584492112) (lf 17249050845) (lf 17249050845))) (node (node (lf 12416393365) (lf 105558753960000) (lf 8560226106682844512324) (lf 12416393365)) (node (lf 1663171) (lf 8855364982673246896156) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 127558314950719) (lf 16577798375) (lf 16577798375)) (node (lf 3227913) (lf 9002812823478508863496) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3260741) (lf 891794094777827348) (lf 872488965)) (node (lf 10805813393) (lf 6715398548333900709904) (lf 10805813393) (lf 10805813393)) (node (lf 1513271052884099088) (lf 113261375242286) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 111225898279995991730552880) (lf 936853736994242598) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1206980094170578948) (lf 3309933) (lf 8560172046994641551398) (lf 1206980094170578948)) (node (lf 104465350049934) (lf 9298239956233342550032) (lf 104465350049934) (lf 104465350049934)) (node (lf 16711950489) (lf 1008908577555513402) (lf 16711950489) (lf 16711950489)) (node (lf 1693423836756623476) (lf 1004413780731969604) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 46730922074117) (lf 107212853379100) (lf 1098989367538040880) (lf 46730922074117)) (node (lf 864792845495894168) (lf 9150593950447406153752) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 12986944728738600452128) (lf 136355548954736) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105567) (lf 127550597431391) (lf 2105567) (lf 2105567))) (node (node (lf 10537361547) (lf 16107044931) (lf 990900776921169990) (lf 10537361547)) (node (lf 14430101703) (lf 9298239962830412316700) (lf 14430101703) (lf 14430101703)) (node (lf 13282196226605860044840) (lf 990866691188293640) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3277077) (lf 936823496532164616) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764852231) (lf 3408207) (lf 101165002752020) (lf 4764852231)) (node (lf 15302197380) (lf 8855256889685120040976) (lf 15302197380) (lf 15302197380)) (node (lf 63228026216531) (lf 9298140893534214635566) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662547) (lf 114355585286186) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892968591) (lf 3449251) (lf 120952453464106) (lf 13892968591)) (node (lf 11216124826914795094032) (lf 8855193843688383250456) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 121510733373595) (lf 927847081992372288) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445854497302812360888) (lf 909835982755938374) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3691192343) (lf 1008901980485435427) (lf 1098979476094484530) (lf 3691192343)) (node (lf 16980123835) (lf 9150368772665060474908) (lf 16980123835) (lf 16980123835)) (node (lf 876579) (lf 981902372551442516) (lf 876579) (lf 876579)) (node (lf 8658067553) (lf 828743704423596040) (lf 8658067553) (lf 8658067553))) (node (node (lf 10478164982626875818004) (lf 138551552344148) (lf 1099005860212736104) (lf 10478164982626875818004)) (node (lf 1613961) (lf 864783493069537320) (lf 1613961) (lf 1613961)) (node (lf 7449976939) (lf 12348809228) (lf 7449976939) (lf 7449976939)) (node (lf 3408159) (lf 1098959680723648524) (lf 3408159) (lf 3408159)))) (node (node (node (lf 22541666230281) (lf 3408215) (lf 8560226080294565445652) (lf 22541666230281)) (node (lf 1035927981128999046) (lf 8855301925681393827856) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8929206034056095482002) (lf 12214501430) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389566549) (lf 120952655151152) (lf 8389566549) (lf 8389566549))) (node (node (lf 87970662170760) (lf 3539327) (lf 909824986230177840) (lf 87970662170760)) (node (lf 1089973376620322962) (lf 8264979098121896673304) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 51133398294557) (lf 9298140903429819285568) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846119099) (lf 1004418179181199434) (lf 16846119099) (lf 16846119099))) (node (node (lf 7896026202252887867526) (lf 864793387533336634) (lf 1098992670636671056) (lf 7896026202252887867526)) (node (lf 1564847) (lf 864776895999770652) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 9150666042126304673878) (lf 7047258181) (lf 7047258181)) (node (lf 17248952513) (lf 74770012258312) (lf 17248952513) (lf 17248952513))) (node (node (lf 221207) (lf 6715299469142098378768) (lf 221207) (lf 221207)) (node (lf 1053962173398212802) (lf 1080956277062533160) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1639378441600868452) (lf 134148203995148) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3359023) (lf 134148203610124) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 747678905225494548) (lf 1106053)) (node (lf 1318945) (lf 8855139796094808195088) (lf 1318945) (lf 1318945)) (node (lf 8781650092566125297862) (lf 8264979110216524578862) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 1044957719029415956) (lf 1974385) (lf 1974385))) (node (node (lf 2885787659) (lf 3195235) (lf 945847186716229670) (lf 2885787659)) (node (lf 10994736874783047434250) (lf 1080943082922999824) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14430134471) (lf 7896071256936496496698) (lf 14430134471) (lf 14430134471)) (node (lf 16712130775) (lf 107764958822468) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 107212584943640) (lf 107759387836464) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 7896134288639582126104) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 119861129461846) (lf 1826911) (lf 1826911)) (node (lf 1056887) (lf 1044957723190165586) (lf 1056887) (lf 1056887))) (node (node (lf 12416393353) (lf 1080971125838446656) (lf 8560235113882099269700) (lf 12416393353)) (node (lf 1459212463387459588) (lf 1080949679992766492) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16577781959) (lf 105012487602184) (lf 16577781959) (lf 16577781959)) (node (lf 3178765) (lf 945857085945036808) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 990873288056373268) (lf 4630618117)) (node (lf 12953329817) (lf 783705505637187600) (lf 12953329817) (lf 12953329817)) (node (lf 14027448465) (lf 131953073193006) (lf 14027448465) (lf 14027448465)) (node (lf 140753663541456) (lf 1044940128051331110) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 5301739535) (lf 3408241) (lf 891803992932794406) (lf 5301739535)) (node (lf 35737416622121) (lf 7084252369413516525592) (lf 35737416622121) (lf 35737416622121)) (node (lf 51133398278219) (lf 8855446063959214129210) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554793) (lf 945863680263340100) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 83418980732527781374738436) (lf 1008913529384468508) (lf 114356457701424) (lf 83418980732527781374738436)) (node (lf 9150449853405433495704) (lf 9298275989428408090648) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 15101305041) (lf 1008919572671791182) (lf 15101305041) (lf 15101305041)) (node (lf 2056415) (lf 134148204101727) (lf 2056415) (lf 2056415))) (node (node (lf 14698111123) (lf 113262784577614) (lf 8117513259410799607882) (lf 14698111123)) (node (lf 1630405) (lf 783718699776720936) (lf 1630405) (lf 1630405)) (node (lf 132506789404841) (lf 1044957718224109576) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424537) (lf 945830695786921992) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134560903) (lf 3539279) (lf 8117450179329202356244) (lf 10134560903)) (node (lf 30239724199943) (lf 102264245534736) (lf 30239724199943) (lf 30239724199943)) (node (lf 102157552558725185994768402) (lf 9150666020136072118318) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315731) (lf 12818677802) (lf 16846315731) (lf 16846315731))) (node (node (lf 26939175854093) (lf 3219847) (lf 1098976173398310954) (lf 26939175854093)) (node (lf 7718002739) (lf 95667712540696) (lf 7718002739) (lf 7718002739)) (node (lf 138003407855771) (lf 9298086860234290741312) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615675) (lf 1004418178912763974) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691175943) (lf 1116999921649516590) (lf 9003056040948131495986) (lf 3691175943)) (node (lf 1581213) (lf 7600878299267658596380) (lf 1581213) (lf 1581213)) (node (lf 1990885) (lf 1117012562409111636) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 8559955857719852957704) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537361557) (lf 1117010368419266646) (lf 10537361557) (lf 10537361557)) (node (lf 15638077577) (lf 9298023796645367906344) (lf 15638077577) (lf 15638077577)) (node (lf 7449960523) (lf 108858027065356) (lf 7449960523) (lf 7449960523)) (node (lf 3162407) (lf 1044926379994693644) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740061028098481635332) (lf 3359067) (lf 8560235087493820203028) (lf 9740061028098481635332)) (node (lf 57727649128487) (lf 9664364560) (lf 57727649128487) (lf 57727649128487)) (node (lf 64327135158341) (lf 131953610063926) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982863588) (lf 127550328922160) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 936836693155233928) (lf 878297594512916496) (lf 1098976173398310960) (lf 936836693155233928)) (node (lf 169332575715348) (lf 105563317338136) (lf 169332575715348) (lf 169332575715348)) (node (lf 68725987057693) (lf 9150666030031676768320) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889492573) (lf 1044957722653294666) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1261025489527685140) (lf 107214866645050) (lf 127555697737832) (lf 1261025489527685140)) (node (lf 1441222253865320480) (lf 9150449837458353291292) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16443580645) (lf 9298167939321234718810) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 801715503818473480) (lf 3187075) (lf 3187075))) (node (node (lf 86441664369572614215221262) (lf 7600743184681767469072) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 8855446054063609479208) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 81370236190740) (lf 7584211023) (lf 7584211023)) (node (lf 3309873) (lf 114361557975052) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 747678909252026388) (lf 1138823)) (node (lf 6509830173) (lf 7084306408210998558736) (lf 6509830173) (lf 6509830173)) (node (lf 8781650092016033906830) (lf 105564793733166) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695761) (lf 105014500868134) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5033517067) (lf 3178857) (lf 801732000385220646) (lf 5033517067)) (node (lf 26941189349391) (lf 8265105194513416765456) (lf 26941189349391) (lf 26941189349391)) (node (lf 9076798001593970114710) (lf 113262180548666) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 115461540216914) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161436819) (lf 1080971123154092056) (lf 945864778902454320) (lf 14161436819)) (node (lf 136902151184567) (lf 963853888913047576) (lf 136902151184567) (lf 136902151184567)) (node (lf 778319) (lf 138552827412566) (lf 778319) (lf 778319)) (node (lf 1007711) (lf 1099000918718709842) (lf 1007711) (lf 1007711))) (node (node (lf 1946378251) (lf 688163) (lf 990899677409542212) (lf 1946378251)) (node (lf 125357547602052) (lf 8265105201110486532124) (lf 125357547602052) (lf 125357547602052)) (node (lf 1908841) (lf 105015709597704) (lf 1908841) (lf 1908841)) (node (lf 3293453) (lf 1098979473275912200) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221568645) (lf 3342663) (lf 828760197903564820) (lf 13221568645)) (node (lf 15101075617) (lf 9150368766067990708240) (lf 15101075617) (lf 15101075617)) (node (lf 16175079633) (lf 9150512897748741242926) (lf 16175079633) (lf 16175079633)) (node (lf 7852679251) (lf 1099000915765919782) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956875) (lf 3506545) (lf 990883184735125542) (lf 9731956875)) (node (lf 62126769446959) (lf 8043483061248158040088) (lf 62126769446959) (lf 62126769446959)) (node (lf 51133398212635) (lf 113262583201856) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303956283625) (lf 1044942878508122180) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 702645114753925252) (lf 11274616867) (lf 115455969345584) (lf 702645114753925252)) (node (lf 11585104751532957909034) (lf 8855193845887406506012) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101206689) (lf 8265105228598277226574) (lf 15101206689) (lf 15101206689)) (node (lf 2023615) (lf 101164196659208) (lf 2023615) (lf 2023615))) (node (node (lf 8043618171440365453450) (lf 1080977173353726030) (lf 9002956978249003581520) (lf 8043618171440365453450)) (node (lf 14027382921) (lf 9297942731852075089960) (lf 14027382921) (lf 14027382921)) (node (lf 16175145189) (lf 105013292728332) (lf 16175145189) (lf 16175145189)) (node (lf 3244315) (lf 9003001974662858768392) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13355835527) (lf 3293521) (lf 7674737328758622568468) (lf 13355835527)) (node (lf 100617059377319) (lf 8855274904083629555728) (lf 100617059377319) (lf 100617059377319)) (node (lf 133605361377491) (lf 102266795671606) (lf 133605361377491) (lf 133605361377491)) (node (lf 2007157) (lf 12348547120) (lf 2007157) (lf 2007157))) (node (node (lf 26939175837705) (lf 3441021) (lf 1044942872669356074) (lf 26939175837705)) (node (lf 102816619585683) (lf 9150368770466037219352) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029675162) (lf 1116998268757901376) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255135803) (lf 1044943972181205062) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268893319) (lf 927848737836482614) (lf 990899682509815876) (lf 10268893319)) (node (lf 138551351525532) (lf 9297978754052024352796) (lf 138551351525532) (lf 138551351525532)) (node (lf 1892547) (lf 1135030259721961556) (lf 1892547) (lf 1892547)) (node (lf 17249050873) (lf 747672308155727880) (lf 17249050873) (lf 17249050873))) (node (node (lf 121506840682645) (lf 1135026965952036954) (lf 121506840682645) (lf 121506840682645)) (node (lf 58829979639883) (lf 123156577386536) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846250187) (lf 122610311200780) (lf 16846250187) (lf 16846250187)) (node (lf 3326247) (lf 97859890708492) (lf 3326247) (lf 3326247)))) (node (node (node (lf 92919001325703) (lf 3539291) (lf 9003001981259928535060) (lf 92919001325703)) (node (lf 12416524455) (lf 131951059927056) (lf 12416524455) (lf 12416524455)) (node (lf 51132995510293) (lf 1008906378532257846) (lf 51132995510293) (lf 51132995510293)) (node (lf 138554908754148) (lf 134148203733040) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1812111379) (lf 963877532305375248) (lf 114361557975088) (lf 1812111379)) (node (lf 11437260579116744491030) (lf 8265006119719660945432) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12839492372788973043740) (lf 117661569302606) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 14020102025499227619420) (lf 945870277333106768) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10268893333) (lf 1080971125435793466) (lf 8117459212916736180292) (lf 10268893333)) (node (lf 17248559289) (lf 117658213859356) (lf 17248559289) (lf 17248559289)) (node (lf 2007269) (lf 9298276029010826690656) (lf 2007269) (lf 2007269)) (node (lf 3252619) (lf 909801896485978120) (lf 3252619) (lf 3252619))) (node (node (lf 1564833) (lf 9150269686876188377104) (lf 1564833) (lf 1564833)) (node (lf 61028197556295) (lf 9298239969427482083368) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449927727) (lf 101165002645524) (lf 7449927727) (lf 7449927727)) (node (lf 3424565) (lf 990899676335603724) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 990906273405468684) (lf 155653)) (node (lf 1826971) (lf 6862891436130552741904) (lf 1826971) (lf 1826971)) (node (lf 114912858300615) (lf 819750795330633774) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194287) (lf 1004413777510744084) (lf 16175194287) (lf 16175194287))) (node (node (lf 92919001391241) (lf 3408225) (lf 101166210170918) (lf 92919001391241)) (node (lf 128104447402121) (lf 8043708236831480463376) (lf 128104447402121) (lf 128104447402121)) (node (lf 12544308438262509764628) (lf 9298167919530025418806) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8121147479) (lf 936846585403932722) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422773267) (lf 1135014318145765392) (lf 134152767569968) (lf 3422773267)) (node (lf 135802102669491) (lf 10201235480) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218653) (lf 138552290541646) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599005) (lf 1044957723055947856) (lf 16980599005) (lf 16980599005))) (node (node (lf 10805780629) (lf 13087801408) (lf 909834884116725828) (lf 10805780629)) (node (lf 680003) (lf 138548935098396) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 122609640030271) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 74774038839304) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3178821) (lf 801722100888240148) (lf 1597587)) (node (lf 6509830161) (lf 8855193839290336739344) (lf 6509830161) (lf 6509830161)) (node (lf 62128917192721) (lf 8855301942174068244526) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225898279995991999184976) (lf 1004410480183771174) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9887580933094851559428) (lf 3195245) (lf 1044936279760633894) (lf 9887580933094851559428)) (node (lf 91277957943850287122137102) (lf 9150593946049359642640) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1761433) (lf 136351925076026) (lf 1761433) (lf 1761433)) (node (lf 70926621122665) (lf 891820491177246788) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1946361877) (lf 878301993364799516) (lf 936859778536783920) (lf 1946361877)) (node (lf 136902151184553) (lf 8265123213309972791320) (lf 136902151184553) (lf 136902151184553)) (node (lf 1843297) (lf 131956428636256) (lf 1843297) (lf 1843297)) (node (lf 2105595) (lf 1098999263142838335) (lf 2105595) (lf 2105595))) (node (node (lf 6107389979) (lf 14631329882) (lf 9002947965552190685254) (lf 6107389979)) (node (lf 12027664488512300269574) (lf 9150593952646429409308) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282196226605860044900) (lf 1004413776705437704) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457297) (lf 9002893888271801679880) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1543577607) (lf 3293515) (lf 945857086750343188) (lf 1543577607)) (node (lf 1384581) (lf 819734302656217104) (lf 1384581) (lf 1384581)) (node (lf 50033618231379) (lf 8265105211006091182126) (lf 50033618231379) (lf 50033618231379)) (node (lf 7718199347) (lf 107758515421226) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706443) (lf 3375481) (lf 12348424234) (lf 13892706443)) (node (lf 62126769446929) (lf 6420223625954293252120) (lf 62126769446929) (lf 62126769446929)) (node (lf 138003542139091) (lf 131954281152576) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712114361) (lf 122608700719172) (lf 16712114361) (lf 16712114361))) (node (node (lf 1237015) (lf 13087653934) (lf 127550597431344) (lf 1237015)) (node (lf 1126004372998078618) (lf 8043564128240474112028) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 843811) (lf 9298167932724164952142) (lf 843811) (lf 843811)) (node (lf 2105473) (lf 74774038544392) (lf 2105473) (lf 2105473))) (node (node (lf 51129237020685) (lf 123158389325908) (lf 9003056058540317540434) (lf 51129237020685)) (node (lf 15638077637) (lf 102265856147496) (lf 15638077637) (lf 15638077637)) (node (lf 16712016041) (lf 6375735308) (lf 16712016041) (lf 16712016041)) (node (lf 3490077) (lf 882786895388639244) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13745036271623) (lf 3391829) (lf 9002920916466635718676) (lf 13745036271623)) (node (lf 819750800968704134) (lf 864770298930003984) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 981902380672499858) (lf 8855301946572114755638) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389599349) (lf 122608700391472) (lf 8389599349) (lf 8389599349))) (node (node (lf 82209907356971112272592904) (lf 3408255) (lf 134148204101674) (lf 82209907356971112272592904)) (node (lf 133053390700723) (lf 9297978751853001097240) (lf 133053390700723) (lf 133053390700723)) (node (lf 68725987057755) (lf 9298122889031309770816) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315707) (lf 1099000917913403462) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159239) (lf 1116999922186387510) (lf 990906279579582544) (lf 12282159239)) (node (lf 1581247) (lf 9297996768450533867548) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 8855446079352376918102) (lf 1876069) (lf 1876069)) (node (lf 17249018081) (lf 8560036922513145774088) (lf 17249018081) (lf 17249018081))) (node (node (lf 270359) (lf 1135043458626453624) (lf 270359) (lf 270359)) (node (lf 129207314800843) (lf 8855364989270316662824) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639371844329750628) (lf 7248535564) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3244331) (lf 120952453464076) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155659) (lf 3391803) (lf 1098999263142838284) (lf 155659)) (node (lf 1564815) (lf 702640712344371216) (lf 1564815) (lf 1564815)) (node (lf 131405532717255) (lf 9297978763947629002798) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911023) (lf 990873288258060308) (lf 16040911023) (lf 16040911023))) (node (node (lf 6198790635083801870468) (lf 3514795) (lf 882796790993518630) (lf 6198790635083801870468)) (node (lf 128105521160329) (lf 9298086833846011674640) (lf 128105521160329) (lf 128105521160329)) (node (lf 12618104422856248672326) (lf 105565599039546) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986667575) (lf 105015306715186) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 878304192119652376) (lf 945863679390810160) (lf 10403094675)) (node (lf 135801968418983) (lf 131951596797976) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135030266232520860) (lf 16107044948) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980549853) (lf 990907373118521426) (lf 16980549853) (lf 16980549853))) (node (node (lf 101715631349897) (lf 963877535526600768) (lf 936856481880997956) (lf 101715631349897)) (node (lf 1728707) (lf 9298086840443081441308) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 105012487356424) (lf 15638257831) (lf 15638257831)) (node (lf 3260681) (lf 882806691161735176) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 909808493555744788) (lf 1409359877)) (node (lf 12953329821) (lf 6862972500923845558288) (lf 12953329821) (lf 12953329821)) (node (lf 1513271053890756624) (lf 11677630510) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1153054011731804368) (lf 1004418176765280294) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1206980094371930116) (lf 3342701) (lf 882796793678037030) (lf 1206980094371930116)) (node (lf 130854635823270) (lf 9298275985030361579536) (lf 130854635823270) (lf 130854635823270)) (node (lf 2039961) (lf 1080966172667183162) (lf 2039961) (lf 2039961)) (node (lf 1693419988264583272) (lf 936856487451033668) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5704458261) (lf 981891931620196380) (lf 945870276460675120) (lf 5704458261)) (node (lf 1116998273120780456) (lf 9298167903037351002136) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 12987084341976450695200) (lf 138554572243056) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105535) (lf 127558314983528) (lf 2105535) (lf 2105535))) (node (node (lf 12550643867) (lf 16107724912) (lf 9003002008747719229510) (lf 12550643867)) (node (lf 127008023109831) (lf 9298275991627431346204) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860028456) (lf 1004423672310235144) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326229) (lf 9002947931467330224136) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764917767) (lf 3440975) (lf 1098979474081218580) (lf 4764917767)) (node (lf 1368103) (lf 9150404794865009737744) (lf 1368103) (lf 1368103)) (node (lf 50033618214931) (lf 8855446057362144362542) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662515) (lf 122609640030250) (lf 16443662515) (lf 16443662515))) (node (node (lf 7600842263877932630150) (lf 3506553) (lf 127550328537130) (lf 7600842263877932630150)) (node (lf 1466419) (lf 6715398552731947221016) (lf 1466419) (lf 1466419)) (node (lf 138003542139035) (lf 8265069192104676802624) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056315) (lf 1004413780866187334) (lf 2056315) (lf 2056315))) (node (node (lf 5838675991) (lf 1008901980485607470) (lf 882803390747803698) (lf 5838675991)) (node (lf 1532061) (lf 9297942725255005323292) (lf 1532061) (lf 1532061)) (node (lf 106994141370981130044981282) (lf 1008923970718318676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067521) (lf 7231790284410349322248) (lf 8658067521) (lf 8658067521))) (node (node (lf 10478164982626875817996) (lf 981902379597906006) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15637979273) (lf 8265006128515753967656) (lf 15637979273) (lf 15637979273)) (node (lf 8255283307) (lf 14966784012) (lf 8255283307) (lf 8255283307)) (node (lf 3440927) (lf 91262686642188) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79790579942186610048679940) (lf 3424599) (lf 936830093601931284) (lf 79790579942186610048679940)) (node (lf 1035927981531652230) (lf 9150449830861283524624) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 51132995625029) (lf 117659958689846) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676557187077582389332) (lf 122610311200816) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 936836693155233928) (lf 878285499884830736) (lf 936846584397054000) (lf 936836693155233928)) (node (lf 7852154901) (lf 8855274908481676066840) (lf 7852154901) (lf 7852154901)) (node (lf 68725718605853) (lf 8855446067257749012544) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298289549712696230074) (lf 1004423676739420234) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1253401) (lf 878307492936286266) (lf 1098993770148298834) (lf 1253401)) (node (lf 1581121) (lf 8043645193033766928412) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 9298239994716249522262) (lf 7852630117) (lf 7852630117)) (node (lf 17248821441) (lf 101164196904968) (lf 17248821441) (lf 17248821441))) (node (node (lf 778267) (lf 6862873421732043227152) (lf 778267) (lf 778267)) (node (lf 981897982089117834) (lf 1116985074618368040) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1957999) (lf 860278798225293332) (lf 1957999) (lf 1957999)) (node (lf 3506479) (lf 97863783038988) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 7231871355800711905300) (lf 1138821)) (node (lf 2214830105) (lf 9150287701274697891856) (lf 2214830105) (lf 2214830105)) (node (lf 8191291231262545068174) (lf 8855274920576303972398) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946281) (lf 81371108990996) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033271307) (lf 3228003) (lf 1044926379994775590) (lf 5033271307)) (node (lf 10994736881380117200906) (lf 1116971880478834704) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16577650899) (lf 8265006138411358617658) (lf 16577650899) (lf 16577650899)) (node (lf 16712130743) (lf 107764488331332) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 963877532842246168) (lf 1098986069003108400) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 8265069170114444247064) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 123159664394326) (lf 794719) (lf 794719)) (node (lf 1056863) (lf 115455969452114) (lf 1056863) (lf 1056863))) (node (node (lf 6789122479188201341064) (lf 1116999922857476160) (lf 945863681135755332) (lf 6789122479188201341064)) (node (lf 1459221259480481796) (lf 1116978477548601372) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781927) (lf 74771018940424) (lf 16577781927) (lf 16577781927)) (node (lf 3195149) (lf 990893082218823688) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 1044916484390125588) (lf 4630683653)) (node (lf 15100813465) (lf 7895990169053459496976) (lf 15100813465) (lf 15100813465)) (node (lf 132506252353743) (lf 136351119769646) (lf 132506252353743) (lf 132506252353743)) (node (lf 1153054011731804368) (lf 105014501408806) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5301723147) (lf 3441009) (lf 8560235097389424853030) (lf 5301723147)) (node (lf 26941189333009) (lf 85772107743256) (lf 26941189333009) (lf 26941189333009)) (node (lf 67626206978131) (lf 9298167921729048674362) (lf 67626206978131) (lf 67626206978131)) (node (lf 16712130805) (lf 1004418178778546244) (lf 16712130805) (lf 16712130805))) (node (node (lf 86321931657363) (lf 1116999920441557020) (lf 1098992666072973360) (lf 86321931657363)) (node (lf 1116998273120665752) (lf 6420223628153316507676) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 17248821469) (lf 1080977167783460942) (lf 17248821469) (lf 17248821469)) (node (lf 2056383) (lf 134155384815724) (lf 2056383) (lf 2056383))) (node (node (lf 12550627467) (lf 963883583041880142) (lf 9002956974950468698186) (lf 12550627467)) (node (lf 15637995717) (lf 8264925063722461151272) (lf 15637995717) (lf 15637995717)) (node (lf 16712016103) (lf 105012488142856) (lf 16712016103) (lf 16712016103)) (node (lf 3473689) (lf 9002956938666584981512) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208302727) (lf 3178833) (lf 8560172037099036901396) (lf 11208302727)) (node (lf 88859811084653856798556166) (lf 837748701165731856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102158438002440724053245970) (lf 9298239972726016966702) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 14966161450) (lf 16846315699) (lf 16846315699))) (node (node (lf 26939175854089) (lf 3375485) (lf 114361557975082) (lf 26939175854089)) (node (lf 63225610002451) (lf 7600842268271616311320) (lf 63225610002451) (lf 63225610002451)) (node (lf 138003407790235) (lf 963875879145603136) (lf 138003407790235) (lf 138003407790235)) (node (lf 8255332411) (lf 990900776048754758) (lf 8255332411) (lf 8255332411))) (node (node (lf 5838659591) (lf 1135014320159031342) (lf 1098976173398786098) (lf 5838659591)) (node (lf 2072769) (lf 819740899725983772) (lf 2072769) (lf 2072769)) (node (lf 1876163) (lf 1135026961187029076) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 666607518889443336) (lf 8657969249) (lf 8657969249))) (node (node (lf 121506572230805) (lf 1135024766928781398) (lf 121506572230805) (lf 121506572230805)) (node (lf 1908873) (lf 113260972589096) (lf 1908873) (lf 1908873)) (node (lf 8255266891) (lf 114355585286156) (lf 8255266891) (lf 8255266891)) (node (lf 3211559) (lf 91266713174028) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740061028098951421958) (lf 3391835) (lf 9002956945263654748180) (lf 9740061028098951421958)) (node (lf 57727112241161) (lf 117657408552976) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734814781461) (lf 136351656640566) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982863588) (lf 127558314950704) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 114359947894920) (lf 878307490117713936) (lf 107764488110128) (lf 114359947894920)) (node (lf 169332575715348) (lf 7600923333064909127704) (lf 169332575715348) (lf 169332575715348)) (node (lf 68725718556701) (lf 9298239982621621616704) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329366109) (lf 111057922941002) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1261021641035644936) (lf 963877535123947578) (lf 1099005864776204392) (lf 1261021641035644936)) (node (lf 11806492703664705503264) (lf 9298023790048298139676) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 15638241477) (lf 9298239996915272777818) (lf 15638241477) (lf 15638241477)) (node (lf 3195139) (lf 101164196954120) (lf 3195139) (lf 3195139))) (node (node (lf 1319067) (lf 684626313834856464) (lf 1319067) (lf 1319067)) (node (lf 1695823) (lf 9150593959243499175976) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 122605479002132) (lf 7584210991) (lf 7584210991)) (node (lf 3162419) (lf 127555697704972) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 9002758786880050085908) (lf 1204359)) (node (lf 2214797329) (lf 92368640737296) (lf 2214797329) (lf 2214797329)) (node (lf 1712209) (lf 7600923345159537033262) (lf 1712209) (lf 1712209)) (node (lf 62129722695729) (lf 105014500917286) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13624270987) (lf 3211625) (lf 9002812839971183280166) (lf 13624270987)) (node (lf 61026184060971) (lf 8855401004873196158992) (lf 61026184060971) (lf 61026184060971)) (node (lf 1843415) (lf 12482936890) (lf 1843415) (lf 1843415)) (node (lf 16577781943) (lf 127558315606120) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 1116999920173121560) (lf 990900775847247920) (lf 7748434236364146507923)) (node (lf 101717107875993) (lf 981868287690965016) (lf 101717107875993) (lf 101717107875993)) (node (lf 1843423) (lf 123159932829786) (lf 1843423) (lf 1843423)) (node (lf 974959) (lf 1044956066809110620) (lf 974959) (lf 974959))) (node (node (lf 3959660571) (lf 688195) (lf 9003002007648207601732) (lf 3959660571)) (node (lf 1630279) (lf 8265123215508996046876) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 882810539452432392) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326221) (lf 7748515291257270468616) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1220741) (lf 3162443) (lf 7305712375291212873748) (lf 1220741)) (node (lf 8265006124671490523280) (lf 9297942718657935556624) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 15101206673) (lf 1008901980485746734) (lf 15101206673) (lf 15101206673)) (node (lf 7852679219) (lf 105015306240042) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956871) (lf 3539313) (lf 1044926380263669798) (lf 9731956871)) (node (lf 62125695688721) (lf 8264843990133075312664) (lf 62125695688721) (lf 62125695688721)) (node (lf 67626072694859) (lf 12885590080) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249018101) (lf 1044942872669577284) (lf 17249018101) (lf 17249018101))) (node (node (lf 85772108734610) (lf 11274838056) (lf 1098993765584617520) (lf 85772108734610)) (node (lf 11585104751532957909018) (lf 6715398554930970476572) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9445746397716005126304) (lf 9150548944137946316878) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1958111) (lf 882780298318807048) (lf 1958111) (lf 1958111))) (node (node (lf 1286173) (lf 1117005970372755534) (lf 9003002014245277368400) (lf 1286173)) (node (lf 1908935) (lf 7084369471799921393704) (lf 1908935) (lf 1908935)) (node (lf 132506789388457) (lf 81370235961356) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375389) (lf 1044909887589253128) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3342673) (lf 7748524305053594992660) (lf 11208417415)) (node (lf 96218610196615) (lf 9150422809263519252496) (lf 96218610196615) (lf 96218610196615)) (node (lf 120410953375891) (lf 105565330604086) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867123) (lf 12819300400) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 44531361882121) (lf 3506557) (lf 107759387836458) (lf 44531361882121)) (node (lf 133603213631667) (lf 9297942723055982067736) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029609626) (lf 1135012667535818816) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599027) (lf 1044957722384859206) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282175639) (lf 107214598209590) (lf 1044942878038360132) (lf 12282175639)) (node (lf 532543) (lf 7084387479601361141788) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 1117024657037197396) (lf 1990891) (lf 1990891)) (node (lf 17249050865) (lf 828753600028393480) (lf 17249050865) (lf 17249050865))) (node (node (lf 14832378013) (lf 1080987068958376032) (lf 14832378013) (lf 14832378013)) (node (lf 12175328519692063694914) (lf 131952670539816) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 137454927306954) (lf 127556167467020) (lf 137454927306954) (lf 137454927306954)) (node (lf 3424553) (lf 12348424204) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10268778631) (lf 3244381) (lf 1044916484659019796) (lf 10268778631)) (node (lf 11342766217) (lf 136349106503696) (lf 11342766217) (lf 11342766217)) (node (lf 64327672045589) (lf 8265105215404137693238) (lf 64327672045589) (lf 64327672045589)) (node (lf 138555110105316) (lf 134148203995184) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 3422724115) (lf 981891930814890000) (lf 115461069619248) (lf 3422724115)) (node (lf 11437512784544503578662) (lf 8855301930079440338968) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12839492374438441811996) (lf 119860592590926) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 14020102025499227553884) (lf 1004418179583852624) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 101715094462601) (lf 1116999922454822970) (lf 8560181070686570725444) (lf 101715094462601)) (node (lf 1153027620231119008) (lf 119857237147676) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876165) (lf 9298276037806919712880) (lf 1876165) (lf 1876165)) (node (lf 3285391) (lf 936823494652854280) (lf 3285391) (lf 3285391))) (node (node (lf 1826977) (lf 9297843639466133225488) (lf 1826977) (lf 1826977)) (node (lf 43435743043599) (lf 9298275998224501112872) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449731119) (lf 882786897200971796) (lf 7449731119) (lf 7449731119)) (node (lf 3506485) (lf 1044942872669356044) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 286725) (lf 3506487) (lf 114356457701388) (lf 286725)) (node (lf 1237135) (lf 7084252365015470014480) (lf 1237135) (lf 1237135)) (node (lf 131405666967755) (lf 8264961095818015064110) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943823) (lf 936830092729516052) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268844169) (lf 3440993) (lf 1044926379994726438) (lf 10268844169)) (node (lf 12416524425) (lf 8265069165716397735952) (lf 12416524425) (lf 12416524425)) (node (lf 1761367) (lf 9150666024534118629430) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 1004423675128807474) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570256915) (lf 878287699444989976) (lf 891820483057057840) (lf 5570256915)) (node (lf 101717107859607) (lf 117657945423896) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553499295962) (lf 14362001492) (lf 138553499295962) (lf 138553499295962)) (node (lf 141304224719069) (lf 114356457824336) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 101715094446217) (lf 927848738507571264) (lf 9002920942854914785348) (lf 101715094446217)) (node (lf 1614019) (lf 7896134290838605381660) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 122610311200831) (lf 6912794663) (lf 6912794663)) (node (lf 3178761) (lf 1098953083654111240) (lf 3178761) (lf 3178761)))) (node (node (node (lf 873778601320824964) (lf 3195205) (lf 101165002260500) (lf 873778601320824964)) (node (lf 6510092321) (lf 9150341744470226436112) (lf 6510092321) (lf 6510092321)) (node (lf 1513271053890756686) (lf 9150449847353957941294) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 111225898279995991999184944) (lf 1004411579695415334) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 9887580933094851559428) (lf 3244397) (lf 101166210711590) (lf 9887580933094851559428)) (node (lf 91277957943849737030778894) (lf 9298167898639304491024) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 2040033) (lf 138550948364346) (lf 2040033) (lf 2040033)) (node (lf 13872528070710259515496) (lf 891820484734795844) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 46731190542357) (lf 878304192388087836) (lf 1044946171204288560) (lf 46731190542357)) (node (lf 136902151184537) (lf 9298140881439586730008) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332555735073) (lf 136354475212896) (lf 53332555735073) (lf 53332555735073)) (node (lf 2105591) (lf 1099000919389798492) (lf 2105591) (lf 2105591))) (node (node (lf 85232590957988797898440714) (lf 15033983072) (lf 8117513257211776352326) (lf 85232590957988797898440714)) (node (lf 12027736546106338197510) (lf 9298167905236374257692) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282160193960349040680) (lf 945830694914506760) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3490065) (lf 8117477194329896861704) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617319431) (lf 3342667) (lf 990893083024130068) (lf 2617319431)) (node (lf 1876137) (lf 7896026197850478526480) (lf 1876137) (lf 1876137)) (node (lf 47834460741651) (lf 8855401021365870575662) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577896691) (lf 122608700391466) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 3408249) (lf 107756703318058) (lf 11745222791)) (node (lf 11215908654132681310224) (lf 7084306412609045069848) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 121510733439131) (lf 136352327729216) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249018041) (lf 1098986069003329604) (lf 17249018041) (lf 17249018041))) (node (node (lf 1677910035) (lf 107214061338670) (lf 1099005860212703280) (lf 1677910035)) (node (lf 1581243) (lf 8264925057125391384604) (lf 1581243) (lf 1581243)) (node (lf 942187) (lf 9150666037728258162766) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 6124985639985762959368) (lf 8658067577) (lf 8658067577))) (node (node (lf 10477894764999764770828) (lf 131954482479188) (lf 9003056064037875679324) (lf 10477894764999764770828)) (node (lf 14027366537) (lf 8264979106917989695528) (lf 14027366537) (lf 14027366537)) (node (lf 9150666052579048063144) (lf 14965669900) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3522845) (lf 945837291111350284) (lf 3522845) (lf 3522845)))) (node (node (node (lf 22541129293831) (lf 3424597) (lf 7748569341049868779540) (lf 22541129293831)) (node (lf 1035927981531660455) (lf 7896071233846752313360) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1089988771729391762) (lf 9150449851752004452406) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121131109) (lf 114355585286192) (lf 8121131109) (lf 8121131109))) (node (node (lf 82209907429036952849072140) (lf 3441023) (lf 101167015542832) (lf 82209907429036952849072140)) (node (lf 133053122240658) (lf 7084387477402337886232) (lf 133053122240658) (lf 133053122240658)) (node (lf 53332555816989) (lf 8265123235300205346880) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250203) (lf 936859779543466058) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642887) (lf 1135014320695902262) (lf 1044949475108126800) (lf 14429642887)) (node (lf 1564859) (lf 105563585773596) (lf 1564859) (lf 1564859)) (node (lf 7315726437) (lf 9150593984532266614870) (lf 7315726437) (lf 7315726437)) (node (lf 17249018049) (lf 747672312182259720) (lf 17249018049) (lf 17249018049))) (node (node (lf 270351) (lf 5756068777307456864272) (lf 270351) (lf 270351)) (node (lf 120410416439435) (lf 963862685006069800) (lf 120410416439435) (lf 120410416439435)) (node (lf 1639378441600868458) (lf 14966161420) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3309867) (lf 127550328537100) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 286739) (lf 3440955) (lf 127550597431308) (lf 286739)) (node (lf 1826959) (lf 8043483056850111528976) (lf 1826959) (lf 1826959)) (node (lf 113813078204559) (lf 7084387489496965791790) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 1004423673115541524) (lf 16040714415) (lf 16040714415))) (node (node (lf 1138699) (lf 3539297) (lf 891803990382477350) (lf 1138699)) (node (lf 1044936279962468488) (lf 963849490866536464) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12618104422856248672278) (lf 7600923351756606799930) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130803) (lf 122607492759602) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013707411) (lf 13087473688) (lf 990899676335603760) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 136349643374616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553297944732) (lf 16643981396) (lf 138553297944732) (lf 138553297944732)) (node (lf 1153060609606975708) (lf 1004423677276291154) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10805780617) (lf 981891934036115520) (lf 9002947964452679057476) (lf 10805780617)) (node (lf 1613893) (lf 981870486714220572) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1004384089891045384) (lf 16040911047) (lf 16040911047)) (node (lf 3293449) (lf 909828288926007304) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 936830091722620948) (lf 4630585349)) (node (lf 15100813469) (lf 7084333429808762830864) (lf 15100813469) (lf 15100813469)) (node (lf 15101206735) (lf 117659421818926) (lf 15101206735) (lf 15101206735)) (node (lf 140753663541480) (lf 990896932522786854) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1171471) (lf 3285391) (lf 9002893904764476096550) (lf 1171471)) (node (lf 130854635823246) (lf 6420169582758764707864) (lf 130854635823246) (lf 130854635823246)) (node (lf 136354475983000) (lf 8265105217603160948794) (lf 136354475983000) (lf 136354475983000)) (node (lf 1693423836756623464) (lf 936856481008582724) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 1946329093) (lf 1008892084880695324) (lf 990906273405468720) (lf 1946329093)) (node (lf 1116998273120780440) (lf 9150666008041444212760) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 106390194929471084095471648) (lf 138555109113976) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056439) (lf 1099005860212703327) (lf 2056439) (lf 2056439))) (node (node (lf 14698127515) (lf 16644595832) (lf 1098987168515063878) (lf 14698127515)) (node (lf 8486466157489704943750) (lf 7084333443002902364200) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803303) (lf 1044940126038065160) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375385) (lf 8117513223126915891208) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4765048839) (lf 3457359) (lf 7674728321559367811092) (lf 4765048839)) (node (lf 30239724216359) (lf 9297978747454954586128) (lf 30239724216359) (lf 30239724216359)) (node (lf 63228026183699) (lf 9150593962542034059310) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880275) (lf 122610311200810) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187857) (lf 3539321) (lf 7248150570) (lf 1187857)) (node (lf 3959873587) (lf 6862972505321892069400) (lf 3959873587) (lf 3959873587)) (node (lf 138003407855819) (lf 8855365002464456196160) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615731) (lf 936857580520210502) (lf 8389615731) (lf 8389615731))) (node (node (lf 3691175955) (lf 1008913530592428078) (lf 9002893911361545863218) (lf 3691175955)) (node (lf 2072763) (lf 7084369465202851627036) (lf 2072763) (lf 2072763)) (node (lf 1892581) (lf 1117010363385823316) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 7748299118475156291592) (lf 8658034801) (lf 8658034801))) (node (node (lf 10478164980977407000588) (lf 1008923977362178134) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1908945) (lf 8855301938875533361192) (lf 1908945) (lf 1908945)) (node (lf 7315742795) (lf 107764957872140) (lf 7315742795) (lf 7315742795)) (node (lf 3490079) (lf 101166210138124) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9739988966106397196292) (lf 3490135) (lf 9002947938064399990804) (lf 9739988966106397196292)) (node (lf 1384489) (lf 9298023783451228373008) (lf 1384489) (lf 1384489)) (node (lf 64327672045651) (lf 119858981978166) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028083) (lf 127550328660016) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 114358941237384) (lf 878287698908119056) (lf 1044932977064558640) (lf 114358941237384)) (node (lf 20669939732) (lf 9150422813661565763608) (lf 20669939732) (lf 20669939732)) (node (lf 68725987057749) (lf 9150593972437638709312) (lf 68725987057749) (lf 68725987057749)) (node (lf 2072701) (lf 1044946177043005514) (lf 2072701) (lf 2072701))) (node (node (lf 10330320810210796666888) (lf 13087752250) (lf 1044956072177893468) (lf 10330320810210796666888)) (node (lf 1441187619047604256) (lf 8265006121918684200988) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7315693637) (lf 8855446081551400173658) (lf 7315693637) (lf 7315693637)) (node (lf 9482761497348356702400) (lf 1044909887320309768) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 188431) (lf 7084234350616960499728) (lf 188431) (lf 188431)) (node (lf 1053955576127045770) (lf 1134999473396285480) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211051) (lf 1004393986301149204) (lf 7584211051) (lf 7584211051)) (node (lf 3211569) (lf 1098976173398310924) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 7748380189865518874644) (lf 1204357)) (node (lf 2214830097) (lf 9297861653864642740240) (lf 2214830097) (lf 2214830097)) (node (lf 8781650092566125297806) (lf 9150422825756193669166) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856913489) (lf 122605479493652) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2885902347) (lf 3309923) (lf 91266713255974) (lf 2885902347)) (node (lf 1433647) (lf 1134986279256752144) (lf 1433647) (lf 1433647)) (node (lf 14430134423) (lf 8855301948771138011194) (lf 14430134423) (lf 14430134423)) (node (lf 16577880279) (lf 108864470450246) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013756563) (lf 981891931351760920) (lf 909835981346619440) (lf 12013756563)) (node (lf 106115288719529) (lf 8855364980474223640600) (lf 106115288719529) (lf 106115288719529)) (node (lf 778331) (lf 131955757547606) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 122609640243282) (lf 1007735) (lf 1007735))) (node (node (lf 1269787) (lf 1135014321366990912) (lf 9002956971651933814852) (lf 1269787)) (node (lf 11953940565910645915652) (lf 1134992876326518812) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15503777959) (lf 105012487651336) (lf 15503777959) (lf 15503777959)) (node (lf 3244301) (lf 1044936277747367944) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3260743) (lf 81371108605972) (lf 10000343173)) (node (lf 12953329809) (lf 8264925050528321617936) (lf 12953329809) (lf 12953329809)) (node (lf 123709085573265) (lf 138550143057966) (lf 123709085573265) (lf 123709085573265)) (node (lf 140753663492304) (lf 122606687453222) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 5301723143) (lf 3457393) (lf 9002956955159259398182) (lf 5301723143)) (node (lf 62125695688745) (lf 7600761203478323494936) (lf 62125695688745) (lf 62125695688745)) (node (lf 51133398278171) (lf 9150666026733141884986) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775554745) (lf 990899676537126980) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 86321931657349) (lf 1135014318951071772) (lf 990907372917112880) (lf 86321931657349)) (node (lf 1531963) (lf 7084306414808068325404) (lf 1531963) (lf 1531963)) (node (lf 15101304993) (lf 1135020364117213262) (lf 15101304993) (lf 15101304993)) (node (lf 2023663) (lf 747672307484426248) (lf 2023663) (lf 2023663))) (node (node (lf 14698111115) (lf 981897981551394894) (lf 9003002010946742485066) (lf 14698111115)) (node (lf 13356277897) (lf 8855220874082240544808) (lf 13356277897) (lf 13356277897)) (node (lf 136904835915945) (lf 1098953083654496264) (lf 136904835915945) (lf 136904835915945)) (node (lf 3490073) (lf 8560280116893024223240) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355786375) (lf 3211601) (lf 882786898073387028) (lf 13355786375)) (node (lf 88859811120682653817520134) (lf 7896044212248988041232) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102158438020455122562727954) (lf 9298276001523035996206) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 134155384815658) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361898505) (lf 3391869) (lf 127555697705002) (lf 44531361898505)) (node (lf 63225878437907) (lf 8264925054926368129048) (lf 63225878437907) (lf 63225878437907)) (node (lf 9224371956933029675210) (lf 1008911876090396736) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255266907) (lf 1004423676470984774) (lf 8255266907) (lf 8255266907))) (node (node (lf 5838921751) (lf 878304194132918326) (lf 936856486981271620) (lf 5838921751)) (node (lf 16980123805) (lf 8264961085922410414108) (lf 16980123805) (lf 16980123805)) (node (lf 1925351) (lf 1080987063388209236) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 9002677715489687502856) (lf 8657969217) (lf 8657969217))) (node (node (lf 14832345243) (lf 1008926176385433690) (lf 14832345243) (lf 14832345243)) (node (lf 1044949476048404616) (lf 11274977320) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7181262891) (lf 115455096930316) (lf 7181262891) (lf 7181262891)) (node (lf 3227943) (lf 3221569548) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740061028098951421956) (lf 3440987) (lf 8560280123490093989908) (lf 9740061028098951421956)) (node (lf 57727649128457) (lf 119856431841296) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327135158293) (lf 138550679928886) (lf 64327135158293) (lf 64327135158293)) (node (lf 138555110105330) (lf 7248273456) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1204243) (lf 13087408144) (lf 108863999754288) (lf 1204243)) (node (lf 20670480404) (lf 864774696976515096) (lf 20670480404) (lf 20670480404)) (node (lf 12839492374438441861204) (lf 9298276011418640646208) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672658419804) (lf 122609103372362) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1261025489527685128) (lf 981891933633462330) (lf 134152767570028) (lf 1261025489527685128)) (node (lf 11806492703664705503264) (lf 113260167282716) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1908965) (lf 9150666047623862812768) (lf 1908965) (lf 1908965)) (node (lf 3219847) (lf 882780298319101960) (lf 3219847) (lf 3219847))) (node (node (lf 1319063) (lf 8264825971336519286800) (lf 1319063) (lf 1319063)) (node (lf 44535523139655) (lf 9298167911833444024360) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449960527) (lf 1004400583371014164) (lf 7449960527) (lf 7449960527)) (node (lf 3375413) (lf 134152767569932) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597575) (lf 3506497) (lf 81367082024980) (lf 1597575)) (node (lf 4362346521) (lf 7600815242275805528080) (lf 4362346521) (lf 4362346521)) (node (lf 62128917192783) (lf 864786791604420654) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722499121) (lf 860285396503117862) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13624369291) (lf 3309929) (lf 882806693175001126) (lf 13624369291)) (node (lf 61026049810471) (lf 8265123208911926280208) (lf 61026049810471) (lf 61026049810471)) (node (lf 16711950551) (lf 119859250413626) (lf 16711950551) (lf 16711950551)) (node (lf 16577650871) (lf 12819300460) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 1134990677302861848) (lf 1044943972181000240) (lf 1220629)) (node (lf 136901614297257) (lf 1008889885857841176) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827035) (lf 131956025983066) (lf 1827035) (lf 1827035)) (node (lf 974943) (lf 1044957723861254236) (lf 974943) (lf 974943))) (node (node (lf 6107144219) (lf 1597524) (lf 1044942872938086468) (lf 6107144219)) (node (lf 56630687948871) (lf 8855419025868775440412) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243881) (lf 882780300131205128) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375377) (lf 8117450172732132589576) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221666949) (lf 3195211) (lf 9002812830075578630164) (lf 13221666949)) (node (lf 319523) (lf 6863008529720864587792) (lf 319523) (lf 319523)) (node (lf 16174948497) (lf 1080959575597416494) (lf 16174948497) (lf 16174948497)) (node (lf 7986896947) (lf 12819300394) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745239183) (lf 3277173) (lf 9003056034351061729318) (lf 11745239183)) (node (lf 35737416572945) (lf 8855139800492854706200) (lf 35737416572945) (lf 35737416572945)) (node (lf 104576584825608357357961242) (lf 117660629778496) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283577) (lf 1044957722250641476) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 83572884127876) (lf 864786790262095907) (lf 1044956066809086000) (lf 83572884127876)) (node (lf 11585104751532957843482) (lf 7084333436405832597532) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 843877) (lf 9298122896727891165262) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 891787497707765768) (lf 1958079) (lf 1958079))) (node (node (lf 15944730714125) (lf 1135020368882270286) (lf 9003056057440805912656) (lf 15944730714125)) (node (lf 1630345) (lf 100066832859176) (lf 1630345) (lf 1630345)) (node (lf 16712081641) (lf 122605478772748) (lf 16712081641) (lf 16712081641)) (node (lf 3391773) (lf 9003056017858387312648) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13356032135) (lf 3162451) (lf 9002902902068126203924) (lf 13356032135)) (node (lf 127005338443943) (lf 9297996761853464100880) (lf 127005338443943) (lf 127005338443943)) (node (lf 133605092909203) (lf 864791189650931766) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121131123) (lf 107756703440944) (lf 8121131123) (lf 8121131123))) (node (node (lf 44533509398541) (lf 3539325) (lf 1098986069003108394) (lf 44533509398541)) (node (lf 133602945163411) (lf 100065759117336) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956382669815962) (lf 8043744292016778559552) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599019) (lf 108858899685446) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429659287) (lf 963877534855512118) (lf 1098986073566904388) (lf 14429659287)) (node (lf 516155) (lf 102265050841116) (lf 516155) (lf 516155)) (node (lf 1925315) (lf 1135039055815114836) (lf 1925315) (lf 1925315)) (node (lf 17249050849) (lf 7231871349203642138632) (lf 17249050849) (lf 17249050849))) (node (node (lf 14832345237) (lf 1117015865977405536) (lf 14832345237) (lf 14832345237)) (node (lf 12175256455500754599946) (lf 136350717116456) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727060930667) (lf 127550328922124) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506473) (lf 107756703318028) (lf 3506473) (lf 3506473)))) (node (node (node (lf 92918464454789) (lf 3277149) (lf 9003056024455457079316) (lf 92918464454789)) (node (lf 15637749927) (lf 138548129792016) (lf 15637749927) (lf 15637749927)) (node (lf 64327135043605) (lf 8855401025763917086774) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 105015709941810) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 1008913528579162128) (lf 120958627840048) (lf 5570207763)) (node (lf 11437512784544503578646) (lf 9150449835259330035736) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 139103322218715) (lf 123159127523406) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020102025498824900700) (lf 990906273606893648) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10268893321) (lf 1135014320964337722) (lf 891820485607211076) (lf 10268893321)) (node (lf 565315) (lf 123155772080156) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 122605479125012) (lf 1892455) (lf 1892455)) (node (lf 3293443) (lf 945830694041813000) (lf 3293443) (lf 3293443))) (node (node (lf 1269911) (lf 6198808649475800924176) (lf 1269911) (lf 1269911)) (node (lf 100949364644900102929465358) (lf 6863008546213539004462) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194347) (lf 1004410478975811604) (lf 16175194347) (lf 16175194347)) (node (lf 3522869) (lf 107759387836428) (lf 3522869) (lf 3522869)))))))
set_option maxRecDepth 524288 in
private def p36049 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x148424d431186d20c421d7c389075d0fbe1c583ee87e30e2c1f84469871a11a226fc51f09bd136e28f84da89b3147c26c44dd8a3e137229ec51d0a7942a61c492fc86430c8485452c3871a4b0a98fc57b24d9485e1b49216a63b00fc422531b8ae619d298cc3c301dd483e28a835f033a483c05780eaa62f05cc98ac8870f67232c3d953138556031c05f808c8f971f2c0f9531183a60842987c035072d4c369428396a61715cc2e393098ab219d23eec8cb0fb921be446886e900b232c40253078c0a18ba982c23101e5407613282670026153c12548c1905a230280ad01520394c0e02c92fb04d14c062ca858d0d954bfe3a182a904214bf602f8597075d4bee06380c3004d4be692b92e0872f0dfc1cb52f78ab6007c13450a986d21a540ae8310a02f14543ac852c88cf0e342335015a02a405c23f90a8a02b11dc2399014a5eb0864979c19d03954bc623b9190a32711fc23b9192a5df1d4428c92e7088a21cc43a88e311b2220c435852d03ca123a976c75109e24b84975c21b25d3223c0e587c790461f1a96bc22725ad4b9e0d286db088a12fa298c5150a614b9630085ff0ac54b8e44388c991962322970c515043613c429652df8b1a171a85bd07b233a11d48e144678cae119a80ed01d216e11d485752dda22a40e423a913c88cf046c23352db97da2c840358a94a5b31d7491d92c10ac54b5e28a87590a5a490403f52d583ea07fc0ca52d38072015404652d18ba2024c2a6829311321fa640a87e8a59f07f41058194a59b01041cd52cb822211a2964c019003e0232963c01d01194b16290851d095d4b0e28f852108c54b062ca85910e854afe1148194a57b0af461352bb871a0444233523b8eba48ea95cc38d08cd4ade2c180490b524ad603992b3913e1e3e440878ea31f448c89583f7226946068c0918707ee463a958c58d04cd4abe05882a4a55b1d1c33286faa55708ac07842b186d60ac2954c56b0b5146162e885d723094a9e15692a58c1a18242b1439386fe0e4a951c24101260a521bec76d06f94a862b58396a53f09ec188826ca53b4a747ba80dd1fb94a7606f80e31e754a6e01e8138a533347c69684e51a493f4e13b82711fa54a5e7b38f8504e63ef294ac7490df54a4e846827522214a461b386490c9a0d12947c03307314a36120809b05290e662b783988fc315bc2e8837f0482024c01982950fc20e62416c88110594a2e2be804104954a262bd8674a50f1c3433b5285905e1eb640a87aca5073ebc7dd84731f3d1bb62a885530dd919f62cb867ca50304c40e5527f8bea0d8c15e80b1054522ce46b88d9116549f605f80f0a4f71d341b952798a2a1d54212852ea4ef0dfc2b78394a4eb037453c52738126229a938c6dd0eb61d0a937c3890a4614841d75251847249423fac09b052503d646887f481df03d40fc80eea4db00f41254a2f856e0b04517526b818203b2934c11b08d50bfe1b082fea4cf00bc1ca806f24cb1e24413437786ba0dda931c02f0729016e1c4805b01960eba930c3030cf9497e013816105be0c4292ec425083e29c292dc8170fd7238c3f552598a2a14bc0e49257910a495646c87be8dbb1b7c36e8562a4a708dc928c0bf01e5493e2ec8610a49b0d943b3831b06f9492e2ed83eb0dc6158a924c36506f9491e2b986c30b8d491611b80f4a48717d415b862aa483207c445c88d111548fe11b80f286ef089c1bb523d8db6069419e523b8bfe1d0a91cc23b06f948de32b811b05cd48d605f9233846e03aa918c6470ac61a4433c52238a9a488c2f4522f8b0e013c1d4478991a61e22916c6050c6548ae3ae870ea4531bd42f448a780560374054477b8ef6229c2f252278ee62092912c54d2447228c4688890a443173c2f2521f8ba2179290ec395243717a490cc829242b230c45347e1a42a1f8290bc69f02d20c4241ec83d242b234441252138ae200d423f8398a423195437582e8a41f086c0f9852d0f92238c44147a181d2235c46c87a08f5722bc3d5520d8d661aec3a1520b829a1a14904c1770d5e481e3db888d119948163018632a40707e40fb82b10e6e0c4a900c605056147fe1b0814b0d0e0c0435791fd9002238c46241438dc2136a09ec143002e04f28fdc58d050618de18385eb80ba09aa2f3c5eb0a82179a318c6310e5218da8fcc5cf0bd147d6086810b04211f6e2d487d3a3ea1f4a157c36b055d105e29184168f0b1e143ed51f78fb220e6440883891631c8c31588e111c622c2418c8d110791dce3b98830a3eb234444d4845870e21128f9c8d10fc1218e419883e8efb1df4431489d8b060e9a3bbc777113920ce3bb8832a3e31e043f351ef907a234445151ed8bd217948f5c7490c551f5646987d4908b15e41cd42ab86d60aaa3c0c781108947a63ea88d30fc5479e3a786aaa3cb23443e947e591861f928f1c5850b51478608881408f4b22240b3c8b90f49058e0b18167004d05860b28161004d477e37081af09b5477605882b901d119f602f826a86eb202c47188d480ff0d741ba407980f201fc01346778cfa154c33b51d78c46187c8b94993934a11144d148f592a2264c47a82bd128525468eb8951057224028ead1d51309476e08780270ac20ba28ecc2bb145b0b1451651d785760b1447951d5928a0aec4d651d38e5a1cac8e8c05900ba08428e7c2bb058a28ea8e6c22706e5) (ReplayFast.packedGroup 6 0x48c9c353f987c621043bc53f78b524fd63bb8826a7e7018c126859b051d4fc611793aca7df00dc9778026a7db061c01b93eba5de02329f4d33126414f9e10080f2a7cb1ecc9f1c81b00fd4f3e10d8127279e4b829a7c227269d4f862a8855d0cf14f7e0c98334a7bb07349edc7c5103d4f6605980e68a0b1d7c28253d78eba48b29eac06307ad4f4e115808901d506a60d481ab004d4f4629893cfa62a05e29e6c5790cf14f2e05593c98bd24f1e3ce88aca78b1d749e1c5c30c5d4f0634b8742a77f17f41ff53bd8ca21d0a9ddc5fd05454ee63c087cca76f1d3403f53b58b864c1a9d9c4f30e9614ba9d8c889116e059c44187eb058602c42fa93afa486235c13a80e8a75b1da429e53ab8ed618d29d4c8bf10314e9e09b8135004d4e9612d8313040e48029d1c851112d4e863b69388a73f14c498a8176a73b1ddc452539b833a073492a88850a554e663d28530a72f1fac3cf4085810a08c49c09395840e06529c9c43b24594e461b9934302ed4e3e05c8400a71b1bac26f538b8b8618d29c4c233064649229c3c19903954e1628884dca7071a340ab8490a70302149bfc23101d54df621282c5269d4dee0ae8310a69b17cc9a65379857202c403f935901cd0b8637281b105c20d1246fc08924a11f2e92a87ca8f8f1f1c46f5377811203ba9bac41d26e7170c3185371817e4aaa9b7c15d06254db602a8268a6d716341345369829a05da282c22f0a0a14f29b3c1af09b94d962f983fe8983067c27686d109814d169a28628a6c706e437584dca6c3049c0e5535f84324d6a9aad35526bb207c4458530a6b71d5c03f53598f4e207a9abc0bf055d4d563ac807ea6a700e4125535191161fb29a7c75900fe4904297534d81660ffa9a5c8b70c55208e3ac8822a69310f429e534780724c9a9a2d33d0a614d0e3db881ea683067c3688445097d4cfe2f9862aa67b222c45d533b8c0a0aba99cc60f055d4cde2fe82a48f5303a43d4862aa66b1df4415533390da123a998c8bf11094cbe93c932d8f4a03a2995c36506f91fa641687cc8f9f1fa43e75329807a4c9e2bb824aa64b440c86290f50fc23f7297fc89311054bbe028805304214b9e3bf87cca5a308cc92448bd83e6225a3d4c7a911794abe3018418a54f006c04652a18c0618b294fc0b301d149ee3a5926789e64c82931c4732051497e06182aaa4b310fc318524b8c0a0ab291dc80b067948e608d865705d148a6009801d028148761b592fea407090496851dda53e09a28e6c36924bd28be1bf921c91d71a1497748e986d64a9a473c21b24b123961bf92668a5b1d4429648e38ada48a2470c51725cd236601792a08dbf1b7c91d48d786c64aba469c2c3145d23461ae927a87330dfc1cc48cb86fe498a3fac5d70fe9230e3b58632917307ec901489d8ed248e2446c381113922061c5924a85470d8c151429584820a52149c241052521e611191dc8a5f145429743a387020e8a1d4c38107510c061b0830084af08fc12b4255847e095212cc23f04b10a961b182a485430d8c15043e187060f8217ec36105f90bee1b082fa86770d7c19d42a786c60a9a16cc24305b1208e1ae91cc86e70d741b9437186ba0dc21b7c35d06dd0e561bf839487230dfc1c84455870a11521d2c38107490e9e1c083a688a30e142284459870a1162229c38508a5130628b84c087ff146c1ff47c990461f22410c8231041204e41188129013208c40447ff90461ffa3dcc8230f711ea641187a883e722340f947c5911a1f12428c88d10a1205644688788f4f22343d347b7911a1eda008c81500211e7640a879c8f2320543c8477f91021dfa42dc88110b51e6e440879a916f22e445b484f9172213a433c8cb10cd1fee46587fa90db232c43648bf91b2235a43ac8d910e9219646c8864901b236440647f991b21fe2449c8e311251e0e471878290e7238c439486991c621a2424c8e31091202e471880a9003238c40048af915e22fa43fc8af10fd069e46181a690fb230c43e485991862162420c8c310811fc646187f08f2f230c3cb485791a6215a3f7c8d30fdd1f4646887d08ee323443b8485f91a2217a391c8eb0e4522664728722912f23a4391489591ce1c8a449c8e10e45153644a854c9123224c2a647d1912215323e7c8990a991f3644b854c83e71f3c0f947c98fa207ca3ddc7cd03e51e0e3e481f2834f1eec0d340118f0600423bfc77f00211de63bc80108eeb1dd400847718ee200423dfc21b0a2a14bc44288d90f7e06740e588d70da61bec44188e310160bb419e5323807e0e6a19cc35f06710cf61af833c867f0d7c19f44bf8a2e12fa246c5190919123e28c848e8923146424844038a36100a200c51b08010f7e1c183de87c70e0c1f143dd87060f7222bc38508ad4c8628a852c8a531454294452b8a2a14aa80bc227202d050e28f8142a5a709f4969437d84760df2966c38725994b2e1c692caa4c3165c9305279844a49e21bbc75906ed4a362eb928ca5fb08dc93e52698cae49a2909c37f242548f61af923ca45f0e04917520186d648028efc50323bd0ab61b582ac8837148c20d44d78a3e135a1cdc38707350fce1c583f287db0e2c1f643eb87160faa20ac5230829104e29184128833148c20c430f86d20c3a189c36906250c561b4831488c70e34231434586ce0d12235c38d08d511961c684648937)) (q (ReplayFast.packedGroup 6 0x52b46d780db1ce153e6a7c8ebb0ade3ca2a7cc5670ad63b02a56c27d295953de0848770a9eb0534a3b94f3a40e05caa78c2c5057a307aa77c0db00e153b62ae8674a98705b4a6154eb8026007409f54c986ce0da41b5826504ce0074a6454e986ce0da41b582e505c61564a73c01d04d9539604980a8a9c71dcca70c82507290b562e8837f04860d9c1b4809b072a20943e8877105ae0b5462d54df8c3a169aa6ec86f112d4b362be92cca9b7501c2d454d98ba21f42a6bc2c5057a306aa6ac27b24d9534e61682b91979534600b839aa99f298451882bb14f553262ac82ea9c731df441b4e3586d20dac719c59700be09b2711d3db039538862c183a29c3f026c2eb83e29c3b02544534e1b812a02aa6f6c61d0bc537064038d918f6e05ca456c18b06650f161e28dc1005600cc6c883cb1c450f161e288ad06b2370470e8e351bda387c39f820d0e5a07ec7108287051236440758e330c5e036c30e8a1302622a4a456ce351c3e0d9c1b2835b037a386c70e8dc10ba253343ce88ad1c420a2471985671c5f18742f24e2b8c9a0b921e2ce35078a38e42b68e2b06ce387c1b2835b0dde386c70e8dc10ba2024c2f488ab0f3602a406d8d91050e3882715ce35078a386c0de8e390ba2077c6e08e2f0126238c9e380aa878b0f14a648e2aa99b024c0554e2b9c3e04f4a668329031238aaa66ce351c36174433b86ef263a388ca65c56f145d38ae360828e878b1e74456836706ca38d470e8e1b0ba2532c1ad86ef0bd2179c2b3856f0c3e38cc71183c51c55532e1ac86771c3638d42e8879d115a387ca6585e50ace171471954cb9c3a18743608e32a99306f46e080ab0126386aa63c6c5065d53162b98678a9871a8419754c18b0601241d454bf89264aeaa5ec64502121152a5dc111027d52e62bc803aa96f1bbc0de835a807700ec1cd54b58c964b2a70fd4af1c3e0da41b294b51c720bb46f68e2103160caaa5ac36906ca3884362832ca96700e4a58c57b049552be1b3836905ca0b8c2a98017049552b61b4836b2897015413252af8bea512a21cc439255d52ae1af86d3112552a64008816a94f1dac9c453bd8ec6170431746558caa4ef2a52c687059e0bf237ec6d30df9528e97d82aea94302e49df549f8e4e1cdc317549d8d0a0534248549b89ca1b443a5821b26624ecaa22c225016651142985499808e00bc03992650725525e342814d0ea208840b987af0f661edc4348887119a124429886af073a10742cd83d6a92b06e437584daa8771d2ca1d5493817602f40135359a6b201faa48c19d0da60cf2a13c23b284d523e3a584e50a5d039610b888311121e0c0b381bf01c9474e39491d305614f66112842127b1523634681570601522e11b9485864a52120e6c4f3039952260a68685091d521e4068898a90b1d9c92454838a6251fc404888e8f8722dc3e154818d0e1aa2a3fc14b0d0e0c02a3ec68528ee2334445886f0a620794247533f8b464cfaa3dc16909352b0e2728ac2a8f308840bb54778d0a1aaa08cc14b28e5045608c8115042151d658884f3156931b60a5814d18d951ce3a8939f84424e7aa38c6d109d24a52a37c21f11a122761b48317113951b61b381ad042151ae280853ca8d329b42108cd09a8f51a46bb8aa90842351aa34d469084a108c6a15469954a107c54554678c1e032c20c48c1918219b2a17c157285d07660ec91f4a7ef4fdc1ca5465883a4dcc20e850526ee518e53e8d27084a34aaa30c64d0cf1517e111927f0eae1fac40b807ea8bb067c2759280a75f17d405887bd0f861fac0b388b7275d1e963d280e6a8b7055c34681f3100e0bfa9ccc225273203a206ac19d06be085c06a81c701a6036ca2cc7bb0f6605ba06ac7c10f7a1ecc3c180d502dd511ea2381b305c5515e0238256a863183ca18437d86fa0d4c6635455840e0c52a23d237288e0b921beccc706fa29f2a29c1cb03d605baa28c125042a072a1bec34706f9512e15e8628a5b70af45a5437d9a560df496d944aa89f1edc40347b182e60cf440687b0a897512c2548b83042e2c3c63a8ca528570494a0ec2cf28231b4c0ce833d283a072a1becd2b06fa4b6e5c184f51a1d0df61b2944b06fa0c5c18c876d0dde2f7c161942b0a7a0f447c0867728224b6aa15cb8305864a1c09e942b1a1d513669384f31705512e6938425194a1d243df8b82a8931d2c3df54478caa136a908c72f24220c42a22c3ff109f213c4445443859e48f2a20c2cf067950fe2778221287550e60ab9438a87b043c171543ba6424cc699886faa87314641af868d059e0bfc4048722a86f02cc0588c3aa86b4cc42975433871a0e2c26c543181960ac2a17c68d05fd50b600e8138a85719ac0989038a85319ac098907a90a71f2442954278eda14f2a12c7250e5213741008416a8470c5c92494218e4e1ca4a01541f8f8e0732a0ec7c51021506e2fa824d11ad50663d987baa82f062c09e541584d20c4aa09c7c70df5504633591428f7f13cc3df540f86be202c3c1833d028a0b34188540d833e12faa05c24d055950264058849067a0ffc0cb83d909b9501e3bb8890a803096c15682ab0e6e5002a02c40107fe160c9dcd3b907c5500e12d82b12803081c18953ff83420cf28f6c7930f361f4445585f123da1604449533981964ce29fec0a927f71e744175387852a011c3bf87e68247) (q (ReplayFast.packedGroup 6 0x14242838f2d01ae3afc2b78c4b1de6173c04a80332795035e6258ef31e5a173c28e851f01ae3cc42b685451bc2038404a83c70a0e14246d9802b2795038639e872b0c5a3c140708f132aee35542228c4b1de6083c28e81fd0a4634d46998d5707ee108c76e8d8b152134d639e872b0c5a3c140708f132aee35542228c4b1de6562c10781fd1a6a0fdc20f84211dba2a4c6c5c3b701d934d610781fd0a4634d42129569150135566258ef30a3e148c1d983c31dba3c141fb8cfc8a8b038478980d71e623cb46258ef30e661cac28f8f1f0e1e11bc25986f51aa9038628f852108ca4b0c2a994d081af035caae8f1281af15e432d8c4b1de60e0cac595771b161cf4395851d0a26148c01d8db3263a384c96780ff005a1b141e183b31e0a18b476e848b09120fdc02495a1108e20fc3c8883300de0e9c06780e101ae15146a380110d5a026446487baab430f0c7828c4b1de60ecc76e83f71e5a548c6f055759e3e312c77984b32b3a11c423695751c25567628f8d08ab3303741fb8a84aaaf1bbcaab52858e6654ca625cc4b1e2639d6290851f0a460fb41f580210aba11aa625cde12b1655dc3a0873d041e082c39587390a3e148c9428e131e5a566478f959d2b420d4c73a82af0c5e312c37a8f310af64c7c33b867b065215642ae864d03120fcc147801b23b9312ead1844519d635d415d8c4aab4733746af82bb18855686ac592851c26567401e87330e56081428f85230282008408783f3068a15441ad93890495567e19b835aab3b562c9428e132b321ccc395870f06b2566e107873d055e4c7c2bd803d0e82082c39c851f0a460504010801d021e0fcc2ab855d23ba19e41948189051d566694295791c254f2e3778f2d037a4f2aacbc51d0a3e141a74ec6c51d39564e32682e8a50b3cb4ac992852b123afa942c03101fe0e1423a9285251d5656386850cab27071478f81bd0a3a147c28455918dde1432ac7d5611e2556361768e12a61b03fc9868132ab1755dc290851f16122c142228f132586119cab0864b1d16384c1768f30ab13147c29183ed07d600542a8839aab0f107c58640b7816a02dc3b8558591921abaab6c2c52ad9560e45f86f8a7534ea437c55598a42147caac5581862a0cbaabfc03f027d55f62728b1095772aecabe8b2509e62c9aabec4e709da2cb2a9bc10f2a6d4eee05c93baaaef147429095772af6345478f85210a3e138c689557b8a3a147c28383590a1155e628f851d03be1422abbc5211a0d4a169428132a5cf03fc31d92e6aaeb4c7475f5573a5c614a2ab8c7970f1555be1e18ebeaadb1d5c2f9822308464d2e9a5807eaad74cf431554878db6521ca215569810e03b2ab3c04711c94d2e9a5881caacb089c3ac86d109ca23449d486faaac70a6412a55618a42147caad555f821e4a6aaaec64b2585556e0888464aab30e34934555783be142aaaac74b0dfd554e2e795018ade5402aa8c233064e4922aa7c4310831553628a84ef0cc614b4561d2e30d552aee55d8ac31579552e18e8312aa930e44aa3d3f50b4d551613b94deaa87013c12a55418b1a5472a64c095299154fe406833c8f331eac3cc553d8e6e18b2a9dc45500160ea2a9cd2252a4954de1a682e8aa67110c2709532aa6b1b8426b553389ae54c62598d08aa5f0f0c31840ad81ba02b2a96c095015102460488770832306440c08210aa57141c0d78510aa53141c2889527835e137aa92c61b0bc9548e04a85cf07c154862c18049074d223622b8e391119547e2e892a2aa3b0c0c135551b8b0a515aa8cc7d50ee9545e18182e6a8f71a7ca3d551584aa0b2c3f8c7f10fad544e26192caaa231d4ca87c3732a1b378c355550b9126231435755098d8a4a1aa83c1090c8a115aa81c6c50cf153ee3628676a9f31d4c6f4c6ab00fe378e41088ce9b871d4c03f47858f0a20ba455cdc3115617a26e1c82d242536eea7d8de929f236ec1b3836905ca18e4a578de32a06373c23f837f05aa08fc6e48dc3050e0a242e88d8d1bba23642c287e8aa0b479412a5503aa0615c46e75503a9f637a2a80c39724321792a7dc36706d238aaa7cc36706d250f2a74c5d111c5532625983e28ef7173c3bd54ad8b06186c2d34ed9815613b48fc4e9b80e24acc2d34e998f9221c4a444e979d2e00bc0158dce9d2f36740198d8c9d27160c2d34e7f91561e6ca724a898c6a03c431180df1511218e43183e09b371f9c3cd94cc878b0af41628ad085ab0f146cd82d49c6b00bc1cb926500e136be0ef81409b370da41b5827f25610b5696683c51c6a0da41b594ad29f20b5476c826f04f63a4c6cd8e9729d20dfc2c180491cfe090c6d787730752121c74c85c90aae15743e8826d0c8a007474d4e999c6a3a5c6cd80490ee60ea424382431d2600bc1bf836906d653ec74b8773074e0fd48f9824329920fbc71f87d11d32026c94682d70ee153ee047801b004209b42ac877102123a6e95c8e9a9b5f00bc3c38daea9933a5c71f83a70bae0fd41f78e988f9f175c3e7928c9ddf0d9c1b48a5b059e292a76cc36906d640726d7ce971cba372402494ee85ab3ca4a7c8ebb1ca238d476c94ad1b5e0124017836906d65404a7d826f04ca099ca64801b0aae15fc74482d51dde0fbc1fa94e3074d5406a7c8ebb295a36bca7fc02f0f2253f64178394a9f738d476c94ad1b5e012401780711bba) (ReplayFast.packedGroup 6 0xf0c6c78e031c1200ac1fb80490eea20cca90400f8896083c28e81fd0a3e148c25e800f2ac2012c1e183b3079603b405a8efd1da636a41fb80dd15022a1c2718a84816b112c25e800f00960f0c05a846f1e16083c0fe83b307963b940768db907ee03741e340b5889612f4942804baac23bac77c846f0e661cac3878ef70dea3442007c4bd0896000cab0800f06fe15ac019804b016a3bac77c846d0c760e5c41280b70fa2090472440b78a42148c2c285831c5242a476640b58066000c2b5837f2ac214842898523012a040c6c28f1b01c211e446c80b5104a20bc413877323ca20c43c8879d0eee0f8c1f081c30972100c05b8ed3215238b42c280472a360954a4c85a90b4e1a1c2fa814b0d4a12ea05bc58300920fec05b83a8880709dc7344103806611b4a64883d072d0386001856b2ac23c6c6d48479077e0e5c7698825106203841f0404baac2012c77585cf1e2d03861fb83d11df902de2d480730d461a94a6e9488816b00cc2b58397105e1e74201404b8a8e150c25e844b001e00cc001856b0a42144c291846d072e2094417885f0f3a13ec6c18ef90096369405a950708a2115c006800b0206041c43085f7016e38a485480e10386079c201c0d10151079e42983fe838700cc0e180d9014d038620e83d6816f20948f2803304ea546c12a80e10172516a05acd83006615ac2368397104e1ddc41291e50ee6150c29085130a461b5c25b80b52a423b348548e29008e09d4a8d8255293216a471a85a70d0e17d40a586a501a2036445e40b59b0611b42898e130bee12dc36b80330ad611b41cb882b115e20bc3ce882510be1dcc2a384e50cda1a8c3528893112e220c42880b5080602dc2458d90816b079c05a8d530a6102de42881f30a4e0ffa025c44b09f63be46c184bd001e00cc001856b08da0e5c41588af104a217c3b9854b0a8e150c1bf851319fa1b5c25b83bf1d9a012c2fb8d91089a122424580b71c26139433686a5112e0f440f985271dd1384e28e8d0a9b23151c2a1953a9aa700cc2738d5280970efc766818900c6360c28e85130a460e8c1d3848b00960f447748cff1606149ca2c4cfd806615ac2368397105e1e74412885f0a3e148c22b800d01ee33f40c480370a3a147c1e88ee9027234740de8d538842029a27dc44b0b9e13ec79a4b1d8e9e53d2421c42101664e6227dc44b097a003c23685470066000c2b58397104a217c259845108ae054474e882b10fe147428f84fb10862c746a882ef044236443fe4843895a354a27dc5cf09f6062c75144fb8a8e12cc22b80f7253606f433284fa801f55840018eab1d923ad42b4863b08de389470984b30706532442187810efa1f3400784569c4b148429185850b0638948548ea881c3070c06c80e1014d384e2e78ec4897712ec25c88bc9b5b14842918e3b21523b9225ec44b0979362e0678613088112f625e803300563ae46d6857d007512f677695611e1e02541c18f2700061cf439585210a3e3c8c25e8f010c5a186c68f8d17088a343225ed5611e1e15a4290851f07860f4475c8dad08e6232c6838d09133612f44124d878a42148c2c28583171f38c48548ed68897000c5c7931d1db2362c2258eb8897b11343b884bd1dae01244d0c3d11b5912f62908523215238c41dd80471b59112e01980030ad6557478780950706148428f8523097a341c6848cf913360e5c225844d07b620943b887d100860e8470944bd8066000c2b5955d1e1e025439e872b0a3a14847918f13097a11142248d151342361c3178d169b0f173c6c383830a3a144c29186130c361d5430e8f010a5211044418889019e22dc8f6952c9e27173c2b583e31e0b20c4a704d8b9db202543998f050ad600cc7898d8b072a20bc3ce80ab1d7f147428f84eb1d7d362eaae8d8b1e2d3c4e23695329e0b5574399851d0a3e3ad425995331a3a13bc2788d2306b22df2779c03301561e74a7e4edda67a18a276cd55d1dd63bb4755846d0a3a147c6848d0b09ca139c688835916f12e3eaae820f03fa081428f8e0f1c0a078470584b31db22e3c2368dff2972363c1e18e0901da03745074ed99c0a383caae8e0b09661ccca99851d0a3e3afe2788d1c9d3b12cca834e8b8eee16926c5c033072e2094417882910621e7490a8d8a9c2715fc9378ed69bc319346d9c10f05d1362e04a85cf07c6025476c4d55850e4d4a69ad4cd27f60e62430c51f0a4633f2070d57100e1000e070800302da14742908e9d095d15160278587074d03860708ebf0796038475f854501c23afc1e1886101c23afc78283f707663b72625c5210a3e1194961801d0ab249ba430c86101c255ba430cdb31bc2083c0fe85231e0a210607680dd14e11516ac48ef2878f148428f85231506111454240e19e620f1c07080331bc103867988571072e20ac45785450c76038433688611e62210478f48618dde565a070c00302da0382420c6f51e59151679885210a3e3c4c1c692691d165584ac640e18d424b1206bd3172641000e6258ef31e5a173c06b8ebf01c23c7c2a28f13096611b400188411e6218ec22b800d000a0f8c41e83989083151478980e12ae9000e2e788610efa210441583e300060e622a2c0e11e3e3cb406b8ebf0a42147c1c692691d165584709803508f603f41cc882f0f5a04cc0e28de0878f11fc239958f1c2503866f0851f0a3a)))) (q (q (ReplayFast.packedGroup 6 0x8bca354df184324eda6f7c21b2765379e1bf928e91b30dfc46c47f584821fd221cc0c10871373628f91de9b8f07d410080f09b7f160c2c290b09b7315ac4654c9b94a632842108c9a9b5f2f542108bda9b5b024c2e882929b53130c1f84da5807a36ba6d0d1f50281364601b8189027d363e2c4858b0e85362e34382fe9b0f15dc1474d858a024fc2427c52f109e10026c1c1af09b535fe13083129aa70ae41b7925b11ad33f61459346989719541744b958a4603041084af7843e05ca544c3890b2e1b72542c4e72641245648a856295030864111821f13cd28be560812d1729238e4718131024a2bda471cab3025a2daa430c2cf05e5214e30385628f4b0af405884250f4a49e2420c0b3084617cc2004741813e132c1f847398e521cc438747338ece5542379c21b03951bc61128421291d1b5e3a894768d4b223c41083768d470b0c07445f78c9a19d22f0c4ad0cf1174e137928a8a9b21a4462454b8af609ec12545278aa6092a27dc57b2a0512f60878140897709f4a5944b984f64a2a25bc829242a1782201d1e50f0d00ee2369530801f00ec0078dbf1b9a082e0ef9416816b09042b394d88077003c01d80b506b2505c6e640b78ad600bc95b40b5801e000c39e872b0c5e376c6e380b50c3a379a05ac51d0a3e4a62055c173014f4d0c1b9403b9b7e003e0078003016e029c0558df10ace56246ff8033007502ae053800f1be202dc70780ab1c3212cc05a40ab800602dc053800f1be2383c05580b5ab1237fa055c57b0ba202d42b38033096e28bc31c86ef0cf5029e00180b7001e562405595610416100c05384b91c99029e31d80a70972395a201d5611d6a18ec0538ec8841755842b3851d0a3e148c1058e471c4a3ad412080930ba20e1420195390f26228c75883d10a0e14246d086ef037a00ac2f18d8b0149082e25c820b0d424b140c58e40897300cc2b3803b872a174404980330075082e2b3820b014e395a1edd3f52551082eab08e4d06fe147428f8473251e20ac45795570cd902aeac480030ace02ac1ed8e4f1c8e0dfcab08e4d08da4a3c4158827115e1ddc105863b0919082e0018e5704164c7c13792a8891b1bd4336448b866e1f82225d3f507290f6e12095890006159cab0848b0416112c75a83850806228c1ed8e648897000cac495610916082c2e8856706fe00cc24684b70c72112c78d846d0c8a1f8474883371b65112e2bd844b0cf5082e00187410e7a083c10587390a3e148c2bf85850b0636b42bd844b0cf6157432683f3003649bc71382af23b912de019837f0ba209042a687d124461e5c41294cd09ea4a3a246c241007a000c28f85231b0e3c9c2bd844b0cf618e42ae854d07e61e5c01094cd037a0502245c5d10482159c245837f0966361c78784730c761fa4947448b8ba209042b38eb51c4a122c75c40abab12000c2b386a12ac212340558e471d6a389475c8ec904821744245c3850dea18ec91140ab8ace0f640198395105e20a43ce92150916393c72b8e410316147c29188e30b920fcc0478021015606f494d448d889619da245c033096e12342e880930066159c28e85130a3e148c517848b072a1bcc3788681104a20bc41491f30f3a4854a8f8293299a5394a9285e506be13b427980b10c2a35049d193be891b123479344b7806655842598f0f0c76122a259c37f08f253a490c928e891b17443508567145e122c37786392511122e2e882410ace0dfc1ca882510521f4490a859d0bc912263348d5e816f003c00180b70ad65624762444b86b2566c09e40b78006003c70b8e751e2e395405b851f0a460fac2e495891d8a00cca7082410895113e14c9514816f148429185850b0602da226c0210271112e1c291f30fa24a8c322863b066e3a3c6f08f34889320bc3ce94e4880717448f987d12a3e191431d83371d06378476443e185e61fec40743db9d8a391c2e88e2e878f0fdc2a243a9992e0af46074103872e4fec055403b8a3a147c41788290f3a040a007c03b2af2003a0e1ce8b104d040e90a80ab0bd206f4ac840ed806e4b1c09f40e18b0a011c13a8254816f3b848548e36814f077c28e851f2b2900ee0078e050076029c70483f71c12000c39e820f0e5607f42918a891be9029e05b8dff0066000c2b5839510524854417879d012a147428f85230a12141c0de86ef1c2e029c2e78d8b0bc102de1e18e0907ee382405b83cb1b1d02de10781fd0a46018c420403b9c0600ec1d98dfe80971dc422787d08077003c702803b0a46148470190a91bde08fc1c18003016a15ac0198395105a385c2e787cd0c724b0c70584491c0a000c01995530c3a37d201dce030a4614848548def047e02541c18003016a147428f8c4b1c16141c3868e171c32159c2e7863b2771003e001844b001e383c702803b1c32383c6ff81fd040a07840258e191c1e37fc23c959c809702d423c856900660e5c41588af105e1e744128773012a0e0c6bf85210a26147c25984b91c160e349348df7048618f402586a30d4a1f442e983db112e21bc05b848d091e01341d340b78a3a14842918d3b09ce2e1a05ac5210a4616142c18def2152380a025c63d0cda13b4055403b800600ec70584b30786382410781fd0a3e148c1d983cb1c06363c076959880770e1c04a83830a42147c9348df72586119412185590aa603dc00e803b24de) (ReplayFast.packedGroup 6 0x52ac36995dd91aa1beaaedc5890b8d576627a9410abaf1d5433184ef2ba61ab438b861d0ded575618b8ed8a5d30884092931709e24b840f592e890a7182c42955d38e8e198c355417189e2049c295931502e1572e0b495cb28f55746825861d2091573e11d9484a40f481c57b48df887a237aae3c21f2b8d573609686692b15572e32b8314ab9309740304f1f8296088478f55c7824a02aaa41c38d0cae158aa11c68d295522e618b942304b622e29f9c2211e2d0466a41811927e63b2298bc221024e4c5c97044bf834a12fa0bcc12d0b461d3c33481788d63192c33c46ad8d621c4c35655c58d0a1abaaccc06b2b31570e0d781e0ab8305749bd8195021e3692adfc21b140d56f63358131090556ee4008d8aab7310fc04380eeab6f19a43328beeab6b1d4433285292b67221c44288c9117e1aac38b92acab6314545878adf15d22c243a89588ab5f19a46974bada89e0bfa5adcbad256e2d6aad6cd2f256e31daad5c4df03fe126aad4c12d17ad569e37d87c703955696332866b188156861ec94a0ab3b501c65e53e98da60cea37ed3e90df9550e3329542ab37201417f55998e964e7aacbc12d02e956562be857b2345563e21d8630a80f088472086630e2e38c2749d4071d2556362819366ab1753cc35555898d0e521aac2cc312af310846155577980e0b3c60955758ea214c2ab7c8012add55c6010801d019955be40582fb05320ceaab4d3170a5555863a8954aaabb04949e5555781b61bca473c4f1043a1d4447380db279d239e092875111ce3c6aaa8c16906291bce0928def09e6221c44287b324aa05c40f586f29b5f14946d75305810e4c12aa7c157091d2e4e092812d17255536334907eaa970884298888524aa049478d8e4d03d6551e06d81c6a90f0d84a4352eba5d614baaa2cb91256e2d52aa1c6f90e2e1aaaa9dc12502e5015e02b8414aa731ca439b83250d9554ce41c930eaa6305b40928a2eaa4b1d2c2779320aa371114247551584562e52751c2211d45073e92a81ce91cf07ac47355038296362a3c4c0710eeb1e243ba54fd89ba135c0d992b8a9c3127485454dd8eb21bfaa6cc751290553469a18af6a9070884a4154c98eaa14c2a56c14b02e552a61108af2a9331d54294430186021ebaa47c4ff09b951fe33486aaa8d70124770cee11d253a8e3aa8ea30a614c16060843326095066a0c8172a8bf1d649cf40a7843e04940538174a8b7045c1085453a3e64a8aa22c751287f05dc90386aaa85305a41895257824a495a9fac3570ced4ee6343814b01314c3e2c39542860320041804ee9822e4c3a3e0c21911a11bfe774852e83c704940b741cf839e078c0e841e58cca1d243e087c51192237495686ff0e2e4ee20bcc6b1119a1edc0bac17903ca05d29f8c19d27a304c497653cb842e13cc6f79257110e221406d87b324aa514a9dfc1eb0395495e2798def24ae07429dcc61d0d51016e854805b055501e60d88078a76f1d4c9c84a1f944a287c8ebc41f144545a68eb91690c3a459a9d9d3b31f2e09cc7ae53b384ee09c48525391843e4e429d7c4f31dd54e8e0dc8344a6fb017c13453798d8a0cd2932d26500ed4d760238eb4a68f161407087d38fa6169a8e6c753043e4732667cccf084233b29a0c21f1e694cf666c8ef91aad31fe66c8eeb1aad2b0e0a6814b18fd0df6332837c891319a41becac30a61069e332848882531a1c72040fb86fa35f204cc6650e8e02cc28d821d0d56233446287b710a207cca55889302e605dc1ff80fb01321b44092812900ca069c3bc47ff8ffe1c8a987c34105d14b3e5ac92b784421a1c0a58751256d4b1616792c38cd204c481f52b78a62221c94cc7b3100a23246c5817305da1aaa8c6c61d231941f683e9298a5670b3c6c5507d8c46187c83e5299a0da18748355297825a19a417b528f8e8e199435552858d0e052c45e405380aa014c18a52798ea249be1108530a4d3214446651ff82964e7a8fcd219073147b68f4825490731f6441c922e858f09543f882c6a3bf049417b51d38a661c3a8e6d47f29520dca85fc0e31c6942c621e92509f7f2314467880110420c040f283729e6b0dcc798d58510353cb610f8ee49e4f077c09e4f1f824a3c6e98b85309e2f14c409693169e271a1c3554f0b82e607ac0e34efd844e10747724ef9844e3b9277bd1f502713b367668eed840e03aa775d0171dd349044114ee58eb24d744114ee1a56601c276cc23724913b5e21980f29da709dc94b4ecd8aa2153c39f8e9101d62e5405f86108faf1e5c3eb4ec98d0e1aba75ac02f1d693b160dc84de9d6b53fc0384eb1a5c614c2755d0bf04e23efa754c0bf05553a8e44488b70c493a763328d2a9d2307d410080ea9d1f00bc02380e10807100c0384e8baa8e0e52741c5cf299539d611580ea9cd3224c732c8c50d551f3e1c187ce9caf4a941574e558a32516a726c22127a1392615a93ae9c8f15848e64d538446354a246c56d091939063a3954c815b00ac0564e3b8ace551271bc4212889073610d81cc9c631d2ca1f4e2f84464de2716c4f528512a1610d8a848f4b08943d24e298ad64c3a713c033072d38962b394ac9c3315bc8fc4e17858a517a709c0c723a5383e112937c9c1713ac9a0452d8a2a14b2704c75123fd38163b592489aff05946bf4e0384ea546a6ffc15d2a9537de301954e9beb)) (q (ReplayFast.packedGroup 6 0x2c8478f8b31157656d278fc7511e3e4b3a766d637087a10745ce8cc51df234925cecb9d01dd163e2c783ae996b0aec61a4b9dacba58dc163873f0e521cdc219843d07722e7476c8589051e32d473a8eed017a4b148ee8d73a472596a65acb9d0e523b64163964b2cba2e7414782c72c6e10f4776841d0e523b6476682450e6e32d418882cd2abe56e447195d0996b09346b2965f003a04e4ae88cb5023204945b74cb5824a2d3a5ced6370866584421e965d058e1cc439b8b9d04560d4c73a8e911dda02ec962920f2be60d64a9b923903c2137c2834c8b9df2331a5cec433087a107416387310e5217b497682372baa0d541a38e9101d602ec907938519162e74ad88b0a973b1d3ca4b8cb516ae2e245b09487173932d610a8c712532589c4078d73288632d2a4bc74f256e2d4478fc2212bc656b2645cd272b621d545c18f1f2bd2322a976d637086658441dc83c3087a107416387310e6e3a4477695f3059a56e466392ed05d248e4010849b241e137cb258cc32b0255d444388831192202ca4b52ed858e58dc21e8cc7069e4bb4b1a963ca5db330c3a78b6725da57d4ad155b98eae59441b98ee5103658f4adc87fb2c9b04941775497997e525c36b812505da5932b2fc2bb1df22b5c62791cd180d59761e780eeacb7126c257565981821052b2bc7510ea633b2590cd77165e2ea4af48d7c945f2c845174f358ea63cd2b28c2bb043e08645575537aa6e557a9a0c75326815606113821b04422aca77bc73f0e7a3bda962c0bd258a3bb4ac0828f2ca20914b2b8d64ab034b147768737065e09ecac082452caf0b6ca495655824a594aaa9c61d2aa5594e3aa95e49ddb07dc77646118a9e1842ac0d581051d594639f87370b124774147564bac962bca590d53102622c82b27c6690cca2c8ab26cb5d247a2db2b25c2bb15a558f6594963d15f559263fc8818ac7b0aec56b4e479afe391ab00c1f72c0158be0929410ac332bec10a8b6eabef0534ae355f3865e09ec18a41d1ac3e4f6c0e855c1998a330c20f8cbaab7356e45d146118aa21842adcc2bb168d55de2b78eb4a7bb0864b0f93db038d4cce10c93dd2c3d4c5e0ad81812bed4b162ad95f29acb1cfc398873d0e5258f2163c2312b724e0406080bb017a081c74880ef0e524e243988245058e35942c481950c22157c01393a7021e4b0e1a2835a9acb4e04060841d017608c43949389063a062c25484a5241e3594766cecd198e3be4b244ecd9aee3be46794d658e6217b46b28ecd1df20aec6184ecd98ba330c3438cbf02ae3b340f084e12666141a907c5d907dd3b361ad8345059a50bc403880111162314a6486d7043658ba6b2c1a7198a1d4c77c8c831aca35e46ab86870a3251dcb0c88c5174652ac1a68cb2858f4e0406095b92c2208c47668679017a03bc39887290e6e1c3c1e782c70b120a3cae0826c858f1ca49c080c12b7258441188ecd0cf21cc438780ef0a660d641a78509094a138420e80af1d224e24137831d03160b94163964b241e4b1415d8c3d168e55dc96152c586ba320c6b28ba319660864167819d1ca9483e66b8b6f18c64b1464a42c79dd60b1c6718c9918ce2dcc67981570eaa483a163ceeb019e1cc43a88c5d0a521a1c4438883262e32fc43688c91092055ca4686d71d92124424785852c5e013c221920f058e137cad08c8eac9735dc67796498576313aafbc5892bed591e3269288ac8b064c9244daf9b5e2872b21c013002a0332b20c2cf285d58fe1eb84a5075d58f6960826ca667526426f888708864cca98bc751262d58ee2528c208b1316242c8828eac731a14aef5637887e4dcab1acb012bea2acab19c13115794f9e0fa93e6ac63044409c562f8cd22daab16c22b1b8e0782762c2212bc1263e10a81252c1525b61c6838b131e3b144b6562b824e13d4b14c74b2bc957fe0fb95feac4f049410a87470cca5812b12c19f03e53b5e06080891dad582e36884ed033e582aaf0c6650ea25782a22c14b0d0e088433292b701c65112b11c7512bc54efe09384eb277d58860a686852b99550e3a39542a9e753cc35755fd8e8e085409386632c0956ee0a595bb2bfa28145068d8b0cd204b440187f910c1521e343851b290d57f6add82cf140956ee10a814b0d0e0494ae6817314aa1ebc16795baa62f201c400888b118a14a435584e12bf94bb698b81eb024e4bb294cc14b0d0e4a628e9c7310e52474ab0fc21906e5587611284210a61586e2778eeaac3308644688de32ba5585e0a58861059e55bc3fb561587aa03bab09c5c32b1d58462ac855d0c21583e09293bf842a4efc1b9560d824e087c27a88d1277f206c40f87b30f8a4efab05c1cb0f8f1f1c95656098a36052c06a56078876509ab02c14b0d0e562a974c75925d1580e22d8dcc82cb0c44187816504d157be3a595eeabd31d2c09295e8ac03081c07955ff840e03c2af6c7310e6e0b74af68314abfb196c39c55fba8de1994a864119844255d497187510231569e27a95a6abf30ee424d55f58e8e57d2afbc26d051d5556990943b110e221438b88c9117e1a9c30e9554abeb086caf155f38abe1842af8c19d250157be110812d09de035aaf6c1ff0689513e09282cf02e6513c6c555eb84423902af4c4f32bc9579e97186acabcb08549908887110a1ecc92a93bfa77e05caaf1c4f30cca5786ad99320abbf) (q (ReplayFast.packedGroup 6 0x56ec46d88c928ee59b20e6c3532cfd03ee16387310e521cdc07d8a3f062e4924995834706aa084c0fa81f706220b3491c8a0f07c227a4adc8751039a59cc06f8abf15da1efc59843e187c2285c55082bd17562d8c5d186650da650ec27084e509b62e7a550cb47169a578427084e509b62d1250bd2db17510f8650b83e1024a5a146598d792822582c27084db18910f8615e812515423144609866507c25242550c74f084a552a50bcc4f024a285c65b93b71af9285e15e8755084a305c3df8c56941f283c4f489e713da27f4adc86650da613cca1d4a0f941e2d0c5508aab2bea2a8a507ca15142e2844af084e109ca136c5074aa196861d3c0928bff09c2136c5508aa72c162a7a550d5e909ce2a8252fca5f2bea29625ffd5e5154e504452c4b4394ba2ab46b7962e947f2d0c6628b43058e0f145978a3f0ea60ae45a480a701b631925a1d4d7147d2b8e27a9360959b1d1c9334a3f947e0b1c53d4a3f858e391a44ad66f140d07968ec8a5081f70b1c2f68f35068e0d5451f80fb03ca2b8c1b08687112a2afc5768b31059e1b4c3a3944e912b0af456641e5912a31cc10e82bd167a2ffc606819d180a13d40f29280912b17b41b086871686302c5d58b630e8e0b3c369950310062014406889503da0cf2605cb4b197257f46564b4b824a052c5a54b4382961a1c10e874f057a302cae68b4298170af4b13814b183204945a5c2cf033a0354a81871b2a7e200a07dc9e901f6302c64340fb843a0db45a582bd175203ec65b8d7d024a08ec16793b7a92e50425a5c14b182e2d2c62b82cf024a524406a880f0e3e566a51fc5ed276e28fc4fc89eb13ce27b44fe874f06c21a1c16786d3289f5244407880d100a22640f88d8aa57b2a9c52c8a11257a28da51fca3f276f27a45268a1514ba2ab410a8125059e576454a4f35858e2cbc1e28c09289e4edc1a7821d02963cd4b33812502e61ebc4009503059e0ea29dbd44f058e0f145978c09043a4edc79a9664a89f0b1c1e28c09165e56ac1a78acf02963cd4503944f14a156ae60495bb25da1a1cafd9636a76f1d1c34395fb2c4e599a79ac6871e6a166c0a593b7239a018c12696a498133024ad547ff8ffe0bc2580cadd05722c024c8c50126cd253eb4f8c4491ff23fc4a782b913215a96197828ea89b1d4ca264c63816602c461c4c0798c60ae46034aff95fe2a920e8c12503a15a8e311861f23954c5e0ae817f262d5a86b0886110cf15a7e332874704462344b38cde328ed3086b388c2119b15a6e3a7969aad3b199435688cf104251bc5304c658ea63192b4dd4f1184358846105695a9e248eeb4a8cd8959f087c10a8a06959b2abc56e8acf24762b32b4cc8c5251d5a5eb3282b918a95a5615c8c3ead270854a154a9394ca2a4c15d8a32ad230894aba568f884230acb46c2b919755a2e343928ead130ee4a3d5687844a3b92976d2ed14dd5a163a895e31a595a0e1aa8d2cacff59fc5305681917e1bdab3fd2ed19e7586c5394c65858a0ae46798b48981331941628c0895df1d44b3395e32cc9265667b8a7c920726544814ac186a62b043a587bf068e2bbab3ec35319ed59ee096866b090559e62108d02839f073c4424cf799ee331ab3bcb7305722d2ab3ac2c714f933de15c8c348f8f315c15c8cf6839b1d44b398abf15da2cc40ce84f30da61f1c0e65673857a10945578acf0f7e2b72605c2bd1815308624e8c20ace30b1415c8c3294cf1294533566f85762802b36c49d14cd59ae08d8468acd313fc387565b9982111465f4c65acb63192b33cb71057a2cfab32ccf5057a30a2b31c6871e6959862128cc4acbf0ae4ac28f2cab572904ad58a4aacb70af460056518e96213ab25c6650cd22a5ab1ec2231d9926564ca82b912a558de53295fd140d58d60fa853cac2f23fc9724e479c8e28c2addc7530e9e29aa604c2b9181156ae15d8a2aa4771a1c947819d0da60b3c91d88c4947f56ac3a795bb140629145278a3f042a13d40f295f09e1708540928f0aaba30b3ca484c4f989e0af46bb55b1884a4f7661982b919894bb651e82bb15554af633292eca39f086479a4cf3824a571c0f593dc99db3084533ca67146933866768cf29843308415e82b919c1391e15d8a6099db33b41629616984330841628c4699e756c45514a6794ce0aec54e4cef95f60ae456b4aff989e0ae46774adb95fe0ae456d4ced99da0ae46264b2f965e391c67982b918a5391e8e792bc965f391c5544ae395c60af456649e9965e2b6c15e89fa878b57441e289ef057627a2b0bc2bd184557ce11395be948f1a1452355d195fa27e415c8ad8ab732b5c59482bd13ed56c651b82bb14d1391e8e78a6c96431cdc723831116424b92ad6d24903ee0c4a704c6231c1156ae5548a131556589c52554979aee35f42798ba89adf2a9455684f31429312654f8d6f057a3122163c089058d521e39887372b55516e05c82a6990b16f4318498f96ae32144c78c80a89b1d1c67842db85b60d6a37ec4f30df94bb609286d32c2d06d639f873d0226516a03cc1b500f14b3e3ab8372a58b0a1c13e83129e3f0c4414083149d9b1d4c1b94c83a89a34ba17dc14b05f52e7615d8c3c858f0b1c0774b21804a0ba2163d637086610f420e8b9d058e1cc43948ecd06a608dcaea835516423a4407580bb241e4e1478f8c8316522e8cb138d789e3f) (ReplayFast.packedGroup 6 0x3ac436b4ab98a362a2e369872294cf022c14741e581f612a40f243a98bb2101c1f541e5858e1ca407d9389165e07945338a8b06b20b1c07d872927122cbc0f28a6719c22aecb3383a9033a4f4455c4abb85720b1460a8b49033a4f4461f4a8b8e524e246708225112a2a2c1d486d3147e2ae6a788cd88e470d7c34382cf0e4620244098ab79b162ac60f5833c9517089415c82c5182a1b4c51f8c3e94cf0d341a780fb0e524e241638b2f19c2079444a8a67044a2bba533c2b9058a57d45a44895ad2e0b14b3241e5858e1ca407d938919c22a2c53392ed06b20b1c39480fb2712079459788950e524e240ce93d11525299e163872901f64e240f28ce1165e1b4c5588a6711aa4ab42778a6494cf1ca49c481e50ea214542f694ab0d0a299a558c729271207943698227147e2a4a545c2c70e5203ec9c4834f25da0d34597866519c21d44af9889509e64ebcaaa8a6a912b22545094a5f844a5a3c29746ff8e9a1bfa51fc663142f13bca1d41e583ca296a0e8c49d197d03ee07d961303a1263e22d84ae92631c5cac141d183a20d640e88353058e24bc0e8893106a6263c6618a0f857230c24c7c93103a20d4c07d8603131e5614210968c931f0744498898f2d0e0d4cace8cc8931f59f40e8493183a20d4c07d82c726ea298477c8a7883a307441aa82c7126224be49789f0926303ec2e18631083a584c301893119ee263c5b382b92cbe2d1a4c7c98f2ac2330a4c7c2b91e5a30c2498c0fb0b8618c420e9613058e29847968a78925f2b4c15c8af29243378c356491f9bc64a3a3fec2cf03e62044a4847c794122d9c15c8b4083a31f1c0e847f79fe6036c7c847c7ac2603ea37cca8b18760ae466844018f8e2ab20e8c0fb0c060b1c0e886f908022cac4fb8abd162a2b5c63182170a360d8c1a38b2d157a1cc439485ed0e6e2bac0ce86d30fee2b8418b9249281e07d40fb88d506224ab491c84e109b62aea3fbc6d30e8e1a1c1678899101a52423dfc5ed0e6e126c1ce86ab24d24e3a200c6f916fe03ec200841d190a248406f81d10df234a43018d270e8e087416381250cca53d41a38d150f7e0c5c7fb85f7242d1efe64d8b4b18e1100607d81d10df224843018d291a4e1ca42f6873708022e245a38931125e0d8c33287bf16ae0c5c924834703ee0c4491c80991736126c1dc867722d50266342814d01311efe3018b89125e24c42f693b8880303ec0e886f9124234a43018c631a4e1d1c10e87290bda1cdc48f81250cca53d43df831724920d1c0fb8311059a48e417987fd0fee2144405840129220e74a3d8cae8f7f03ec0e886f9124234a43018c631a4e1d1c10e891f024a1994a7a86010bfe589c4c78c7d141e1efc426884b0f66495478580db02e9283e4b0845b048e158a48fc747043a1ca439881250cca53d4b058d3b1a82589c63c83172492485c1a381f5059a48e448f8ca892431be40e882c7154a2a9c5088747024a199410a960b29ea2a7c54d892114920d1c95e4921842a04943948731062e492490b834703ea0b3491c8a5f123f504427084da8df3074407d86030df2283c48f8921142e10845814a178c0657d455b866501661d2c2f6961d110e220c46488490dae4a3c2008ab90d0e0e74558831728f6285c90b492181f6180cb3c8ac0923f283c07d86030c262ccc56e8b1915420d8c0588751123e2484394826f0e6217b439b961d1c6e220c1ec880b0baa2b9418b9249068e07d40fb8af106220b3491c923d09be2c9a2eac7512c3a220c4248401110e232471b85150d0e3b2444986ab0b06175432f86671d25283e16389f08df3074407d860304421be45078751147e2b5421095e316ed2b563a882210e5203ec30187310bda1cdcaba888711061fec46488492bea1994a22947715aa02cc71b840107b20e7456d831724920d1c0fa81f72bc20c4427084e524721374a3d8b9895b7501c5aa4ad58cca51dc5a98b87062e485c566c2cd05e128fe50787510df2088439481d101f6180c39885ed0e6e2a84aba8a3f11062e344058e3707b22d6c18b9249068e07d40fb8b6506220b3491c923d09be2e82550c4211a0928fe50787512a961be250bc3472471283e37c80fb0c0634bcb3c955d17051be616386f914fe57d450448e7a47251ea37cc2c7142a2ab46b781252c51074616386f903a233bc16386f903a20f8466182b9168e583461e47bf8bda10041ff839d07b2521a0e8c731058e03ec30186f90bda07443a888e71602283c57a8ab30166108433287bf1bde526c573888315f221240dc83ff07b24e1212bc04f04ad283e15c963d155e2b5440f8421111637ba473c2c701f6180c37c89e916ce0b1c07d86030df20744ac089e92c46334c5ba842111ce33724f4d68f2d0d0746ac08adb2cee1f1c0e894692aae495a0e8c4f30e9604940e880df27951be637c8a6913ee2a9c508960d15211be6ac086f9140e29bcafa8a6c8df31d641b9881f111629f453f8acd14110f8667882b918a1073663482b9181903ee07d8359039a0b1c07d8353078a2cbc1f086f92d2e1d1c10e8c208df30d4c10e969b165d0f8616380fb06a60f140e68b2f19c20f84b4b940724750f8610e8353058a1094b329575110e221446488bf2bae53c20e6c0fb06b20b1c07d8353078a0734670834d14f62cbc97686652b76079436983e10df21874b4e43e18cca))))) (q (q (q (ReplayFast.packedGroup 6 0x24c9e480a8854f0a9c2ff46f98eaa55aa378c21b27351b662738d088bff5604b0c45d58ea6248403f4489a0e211cc82943e18d0e0bf21d0d26320610e7e3aa934485eb3b7429542dd844e1d649aa42c78ea61a1c6f442a7ab02087c10c8abc83cb1d5c9c841cd817e4f4a0d6c1110cb105560d9938481f719943348cdd0572310a026c1e52c260794301872901f64e243988737035a0b7418e815d26f607341228359094a0b1c2ea82471642023c01095930e1e13840268cc318c617b439b835d0572088c3a98c131296253461c8b47188a587c28d819d103e205ca0787832666214436c86db02a2055406f80a327f20ffa026c7290e620c7439b937b02ba09141238b210042564c38784e105d2180c6ff9239094a0d64166824d27121d441f08a5f110e220c44287fb24aa5a3c42487eb0ea2089431c808f0bda0a9c17a8225016617b4427880b247a023c39887371c6e0f64026848916d901361c0880b247a0d7c112851502464e6c0ce80a3281e1e0c19c86d9009a09049fc42f596d257c466542a796ba324c4b48c0f12d6323c09180b1054e52849c7928d07420e7c3f387cf0efe199c09782f48bab0b1c07d8729271233da163c0fb035a0b740e6835903ca0c7439b937b1bfe1ca49c482c70e7e1cc439e96750baa23fc5348a591422091c96c8753043219341b9870f103e13843e295f115211756b3a80fb039a06b41ac872927120b1c2ea8a51140e06749e88a648bab03ec0f281ad06b21ca49c482c726ea57cc77243418ff6218216ec72901f64e2416e85d5180e0d0466186870572088c3a9837310362324a3f8c3c8bab0b740f286030e5203ec9c4968f01f607940e682dd068206b41f08729271209bc30186130bda0d642ff83630162175462c8c5f27e22d3a2eac751044a14c444388c90d0e1aac33489891316175466545ff927e250460e8c0f180202cc1af85d487c3089430182b92af23b921a0c2dd039a06b40f286030e5203ec9c482c715fe59e4a1b82251df23264633835f059e0f841a08e5519c50d0639480fb2712319c6138c99058e079430186f91206057c12392e519b617fc441852b09e20d022ffc5ed0e6e202c424938f073a126c22d944319d10f860ce834186b22dca16ec1cd0e5203ec9c482c72cea0b745348a37149229643a98687059e2a4433486ab0d0e1d4c4628fbf1002202c14c8d8b03d60ce216ec2c701f62b6c394938914c107361a781ad83ca1ca407d9389058e1cdc56a8341035a073418e8dff26f64b1413f96470c62107416e86f10bfe0f82378cef9199217fe3328400891306dc26f44019f36036c7fb42dd95fe100411282dd057232643698cdb09de19aca1d42dd844a305c3698c412b4a285a0e6c0fb0e524e240d6834103ca180c16385ed039a2bfca2683e1180e1a1c4828c95157233320e6c0fb0e524e240d6834103ca17b411282dd0bfe0734332848918b2317c3698a1689131d4428a8129151632420e6c751044a180c3949389039a2a84343848919b917fe30187290dfd0b7611280fb0e524e240f28603058e59e4200874b1df2326466d86d309de19aca1a86fa835b0d040f286030e5203ec9c482c70e6e0cdc0d6831d26f60b7448184a511fe1cc42f685150ea217fc4c6898712da265c4a186850da21bc41b192fe8bff0ae44aa969f12910b7616e8ad6835b0d0456a81e50e5203ec9c481ad0bfe0f8460383610d0e1ffc4828c2326ea180c3949389199a1994a2687bf246e180c666851b289a1cc42f6928f118a224c36893a319cd241611188ef923e23423ffc72901f64e242ff8cc30e5203ec9c483410bfe06b41f082b9129d17fe07d84a5035a0d040f286030e5203ec9c485ff0ffe5a3c1128729271223bc63088fd8d0e0df63a8837c91df19941128aba8fff0d040f286030e5203ec37fd38913d117fe39493891992180c5508ef8835b0d0456a81e50c061ca407d9389058e2bfcb3c84010df250dc11281ad1df217fc221834d2cee13cc6f7888710ce56f466d45ff8bda1cdc24d839d19b613bcb2841ad8682079430182c70e5203ec9c4840115fe59e477c8ce30e5203ec9c482c703ca180cb3c9437184e0d8c6338157035a1be439885ff068906b61128515032e06b43e49677111e37ba2ffcc670e9608941669237285e201c44586f10a5e33a4270949486830794301872901f64e2416385ed0e6e0d042ff831d26f60b3425296750dfe2a1ca268aa714d2296454d851b06ba199436986850ffd1bfe0f280fb0e6e17fc6ff872927120d0413f8631083a59d418e937b094a0b3416388ef0c06298439885ed044e1994ab28abb10462a6451a8a8314ae205c05c86d30dfe1384a0448ef95ba29ba2ffc3410e5203ec9c482c70bda17fc4778a6f14d2294452087470a2a2a2a477c2c70e5203ec9c483410bfe079430185ed0ea62b6c5438aa714922ae452c45ff95fe100451d8a6d14ba293441186d3059e205c4058ab12add0d060f286010bfe03ec16387310e6e59d4570831d1bfe4dec16e834d0682091c13f96170ac6520c318838b120a23bc26f841d0cca526c47e4ae1acea1ca407d9389058e2b845348729271229bc1a695f5140d2b86163967515b62a9c52486870cca1d4c1a68a112a1a587a56ed3751df12b6e77c937503c92b5e12392e495ab03ec0f285c3262d2b063328abb8ea2) (ReplayFast.packedGroup 6 0x229444f85e50bce150c33285a48aeb10a42ba8f2b083a18c473985150c3e146468b849d1a4921660718e628853313c6e88577189e145428d88590852215442e879d0ee63af463e8ea7077e367c9398e4490b32164627c1a10aca313c6338c9b006a325423c8391104a326442f8450992b154c2b28f211c1a325442a88570ee6209c63e83911daa11cca5f8f0c99371594630839519332094413877310ae31f464a8f211e2a3b7c23c8493191d325628d85150c36109a647c5191a0d319e62781a10aa6159428d851518ce00cc6308395104a209c3b9883110ae31f41ef84270c363c5476f8ef50986124c2314c8590560e42633c1a1189e154c2b2851b0a2a379430d842710aa215c3b9882718fa484c1c8847319090f7e28d851707bd313e0d08c670aee313a642cdd71b7a52fc6e94c7988f213da627c5651b6231e478e8479189e038c7394c798aca00bc6308f110aa60edc9658e1108fe31e21dbc4c31de2232c4128831076e3caa633c1a10aca319c2bb8039190a11fc2398e111e220624a5d4c858a3614541c8882710ae109c30f8e7298f3145c28c85151a9612746a844f78a2e145427b4c6188e63182633c5771e5531861cb933508a3145c28c863b08a1313e28d851508522fb41c8485981be398a41ac61f1cc50f7628b851908e618ec1ee839889ef1bd427b43dda66a11421e6c77307490ed606e8c4e83430ed40d043b78a36145c2e783dc834306846338f2e876b068479788550ee631f47718c6107663b1a0d0c3b71b6e146c28a83b5106a21640d08428876b0edc6db8c611d8e146c28c83b4876f318476383b7079a3cba1dbcc7910aa1dcc6308ec718fa0edc7714c7d8a3614647104c7998ce0f547974c678a2a146c63c43df812a0f7a229c03508ea0e4c99a85170a3203fc22943b5876a319a63cc4270c4639f2634c7732981319e7718c6580920e92630cdeb1cfa037c019851b0a2a10a442b882724ee3cca0d0c0e31cf9025e8f98097052a06843b84c598b9e0f8a627c02b00e131262798e0e988b4d4c2a7936c9887089ca6e4c4189fe509a61fc2371dad30ee337867110a530e61b486950e85308610e806b24152bd63028af4983b47441364c198caa0b9260bd64b1529272e302876b2c0e14cc31949c99392272c33489e4939319ac33289c8982730041f74c0b8ca6193c3a14c079a2219946874c0181860aba5ffc43b0c692ff610a821713e110b62168bed90b220a2323c6490c8e1d0a5f5c223179f1d4cb38807e911b15ec33d46918e9613bc33586d3266214a2320c0b9266d185e2fe824f11ad12d63ac822700fe206c46486850d5e207c4458531171a053434886850eb2089c28a835d083e188c30b92d700fe206c40b87b310da224c57b949d2912190425a80ff00922232348c759044e51cca3c862327c91a3e348868f0ac52ede3ac822502e63c6c3d980e327c52ebe30293bc9743170c9d546298be6108c3144b9f84464d6407442d185a20bfa5cdc2c526b52e6621a86030ed218d25c6c14d0d0a1d4c03f881b0f6621b44648af7291211dc3554b758ece3b625b9d34326b511863aa846096db1d6c3874b698756519a5b2c74f084a11844438889119222dc3538b5d8e3a18aa230c225084a14c203bc46109bd01d603b800100e9286650c8bb7144a0ae45e74a93ad2a2a4a5aad5b716a92d6e87f91030dea441250ccb5b058a0aec50c4b5b975e0af450d41ab826e04d41b592fb042206ac9d34055804e4bec02a82b096ab2fb43358bfc80f701ecae44b53844601fa5a7c24d1aa52d1e274844523852d160ae81949687088c2ea4b358c96118a490c92123412cce536910f228611fc8194b3188f64432596c4e90cc642da595cf3100fd2c9e887913708ea40ca558c81b102e20144058ab105fd2c8639887250c5d2c662d885bb0db92c0639887250c6516e62dc85af0db92bfe0ae833495f34eeca5088510fd916ce2d985bd0db92bd62e087630c692bc6024861d0ace09dc7704aef966a2cec15d8b3695db1d543a58cf491d7138c4754aeb8ea25132567c21d159d2b963a7965695c31b84a474add8d3e572a56dc5fd271d2b5e370958c95ab1a7ca144ac78b2e4df2025c3850095079e28d81e68df31be4a644ac585820aec5d84abda4320e4255cc2390a791126224839495430f5431849d993a2276422289c6953717641f54a99856630ca545d34306dd2a1e3988737093607fc26d487d89ee21f44144a8388ee3fe2490d1c508ea41fa1d0c92107424b724f4c9e917b929b6536903908f240a2536c47d08f6445252fc2b3058230fa528c43f01dd293605f80ea9483164413342f58eaa0bd251acacb158e0aec5624a17a8f612ba503cf75220209d484549e997b6107c5ea4997844255a24c6c47908da3ed24c5cd0d1a16107c67c498997662f2c15d8bea930f1b241eb496da0824134239904492d716441344969a29211fc81b495584ea3a3a4a7c94f08fe11d48b6494fa2be11dc8ac494d8c7618f47c4494b809223924a1c9431e9a3d3c2398f569287250c23f84751f69250e7d284771f39250630d8f849243248496e493fa05a40cc814803b2061248623b847f2219247e2d185d4920b0adc5684903a2ce428c13a8f9090c3232c0179264909f01240238fd08fff012402390b28f7f0124023908e8dff195cb3545ff8ba2)) (q (ReplayFast.packedGroup 6 0x10743258a8717ce1d943b686970e3e145c0f487150a32337ca878d6297cf14545438517083a0eb439387290002192c28c86971ac12a1e58d83ad083a1c9439480010c962a1c26d82010832146428a83ab1a292c6e1d68001151f1d943af8676950f0eb400087070d7a19da34bc3ab076e1062208c12517210eb620883ad0d2d15e61da856307ca1372208c49d191e0eb620e83ad0af210442828a8708220004386841d075a15e429e8235083a509c0f887150a3232fcae38b06950f14645bd460b8c92192c6c14411882216d63508677000115e61d688348a271444a4a44999e2a11d476144118a32104428a83ad1a2910461d68519094e34621d6c3ad0822127428b8515094635c2208c3ad093a129438f851703d207c438a85152b9a2c92207c65b0af215cc1eb84a500c650fc59243ad893a104420e83ad0b6a103c20983e507161a6c349820d0a26000432380c1094a158c000865b0e3e07a40f887150a2a10742bc85730c5a0f5ca318063287e2c2a207c72f0932103a2dac20d040e144c20e87430756126c26784128823128c39b83ad040e104424d80010c960e34060849d0c06181c30580010e3e07a40f887150a2a1074a318459894a196c2da8b0a875b000432d871f0e3607a40f887150a2a10741d68459093a129425183ab082a10641c583e51616349c543864b0b6b16d42b14a87a8f62a1c63884e12c0a1aac09388c716fe22fc6e686fb1a51216e251867690b313d4a098ae28dcf049cac545b58af215cc1eb8063287d0eb630583ad0831116638f851703d207c438a8515093a12942518b252b9a35c220bc1b3004d103e100840f09bd06869ed83728003068428b85190a2a116420b80011ac2128c65444298826105439b83b7840e126a000c00110b6068420e86e7076e338c20984150e62080426f43b78dce000420e83b708261b9c1c68459085216d441a43b7882e216c0d083bd07660efc75e8db10ae211e41db8f1c906b146428a8d148efb06e49c646e788b2068420b85190a2a146c69d84a30cd2350a20bc459000210a420e8c8f0a36145c28a8d331aa227141d58417290e16d622d885288b3129c24e81a10a2e146422c8d630cd2325222cc49d0002068428c841d08b210e63af843888b3346468d86631a0d10e627f963515c1105e209841709260eb410084df076b1b8c373856280030ed424e800087cf32d469540018002216c0d0851507ce3c7421c8ebd08f2342a21cc00110b60f9c78e842903421454685839b08fa00fc70843e78792145400081a108b216d428d851519fe145c68e83e7076a00041c584290342144c20e849308ba134422d8d0b10a610e423c84191c1a36246ec81f9018249d49f78daa8b6b342c23984791e1911660d080010a2a145c68e8eb71d861bd469486e10e1e1d7441a8d24876b146428a8d150002216c0d08519094e12a46478d19160e0ed423e843907923c72228c5190a2a146c2538d3a887311fc23e8eb6876b1c7c0f481f10e2a53ca1d1c0c1083100061da885b0852068420e8cb30986338c66583a3000210e42df85c308b2146428a8d4d151e353c5f384a908a22c6a22cc4c3199616fc28c851508b219a46b3445989fe32b2228c06b19310e8e28d85190a2a34ec25384ff1a6234f43318d3e800310740d0842910b632cc2618ccb07aa0f24671851b0a3200047598da71da215c4017804929c60e92000c41d0342216c65984c319c610a466583d5079213241da85170a26146431d83a3000220ec41b87910efa114422c8473000a002c6c08d9f10b201bc038816d18c216d46c78535095d318613785c70d923a521d1cea719a6368a000c51b0a320e8c1d2853f000201246308d9e9997338c28d85191db63c4466583cb1d7a15c42398c6108a200046744ccb9e22338c76d851b0a320f5c6d88ccb00921144674ce390749338e1d983bf077a36c475e8f1119a700bc668c57118c132ce1da81a10a2e146428a8d61192a129c3348d62995b1464683866b1a350ed60d083b50a2e145424e84a31aa232a63348d7099331c7c0f481f10e2a48221dac49d19520684214885b19320ed4261869708e632b47884caf81824aaa656cdd7071632bc20e8cad07560f546594cad8a2a49d41ea8da69937129409e46978a2a342a226c01508990ed60d08c9b0d2e0684214885b098632b46658c9907160ed2665d32307923c4423b8e10876b0eac251885b0852146c28c841d1d7a3a9c1ea8d9f00920e9441d8791195e126c10384192bb6374413783b49967580424d4697993210a40d08c9b09860e2c1d58df7040e126c34b869b0ac532b6261849d195932be2c586970ac532b6251851b0a2a34cc42d81a103d207c438a8d59094a0eac58f947b18f63b2446688c50f6e20040b982ed1b15326664c83e51953068464dc51b0a2a33fc27f849f19f234143318d029933127428b85151a39319e71d8e6290b70684633856910b5325628b85191a95319e96681a10ad2145c28c8ec31bca00cc6278c61072a3bd478a882518ce1dcc7908c7d09863b7c2498d1298cf15a4270847919320e42419c83318f9313e0198f0507bd229624e83ae90ab0034052457590ae20fa214c429034221542ba485d821e04fa42ac8550c36188c73c48558aca146c28a842710aa1dcc63e885b07663b7a42dc51b0a2a186c213885710b6) (q (ReplayFast.packedGroup 6 0x248c09c814b024a0354812492d925a13b427989d6925b24cc272892ca31b463427a84f31389463649584ef1265462e8068fbb01b6450a8b6d22d079e4c1a280c1310cd6569a223c5011f7d05460a88447091d247e1c3838907ae12b448f5159844a03a4859c1671112118249cc60f07120e2c065841a91e323c415f82b311e523c647882b912713fe621f85bf07ad3f4630184129f7f06bca194f8987120e340a5814d12ba51ec4e04f4fab2648e408b81429e9b0c6c34a831103ee493279ac75b0c62474c3174f338a9e15642d785229c171b4470587470cc621ccaee4f318ca6118a6c2c43b1b093cbe83c915105da4722764cec917b53c8e33e94309e3b335c15f8a909e1f29cc15f8cbc9e1b08cc3b5831924913c2e11495c29e0b29e415f8cc29e0313d45bf4ef18d7a1dba75dcebb17b93b961628bcc9dc71d0c2678edc9dc308dc9264bed97da10aa722ce4518360ad45304d398ed634e276ecc0b08d13b067608a1c9d932ce49d78be09d8f052ca3c4ec197920ae45d84ebb8c26391c1628a1c9d73192c33d4eb38e4e492255fcb9302622afa32cc7250cb13ac6a18920f05593ab616082bf14f5391e5308e4717912fce2a894ec97cb2f942108bf29d4b19bc33885629d2f3a5c311918c9d2f462c30f919e9d271094a244e8f847203c21f2c0df07c92ee6ad48ac8944f2ee415e8a269d0f0b3c81d4e79a7ba29ea736c0330729398614394b299b300dc66c4e4f830e3c9a66cc187027d307e14c8de294bf297c60f82b719b128ce51982b505662992519cc1f057e28ca286c1550a19390e01980df29c938ee2ae88e891a7234c7218e3a9c8f0b0c6624e45857e0acc5184e43856a0acc5354e3b94720afc6124e39806a0e5271bc0c101760fba710c0331c1f15ac2c28e8a8c6b1d7431a4e0d84e6428a6ffc605009937ae14b8ac69bd31c9ca9e4de38066024c05487930f3a47cc41782930a820e526edcac70cfa4ce490b90a8962f108458b4dd7817e0ac26e7c13d206536de3ae93068c4f1bdc45986268bd705742f54dab8d3e55421edc3db1b71368e26186fe9b37366ca8f4d9d8756362621983a29b0708cc5a24d818dd20d120ddc4cb03752bc60158af08993176c26483f09ae34ce41f64d6f899607542844d6784d64ac402c82ae9ac7130c2344d6184b60ac2314c0b304320d7428d8b9b2ada207cb12881d116e207c42887a7058a1d5c11186290be602cc2b383ff01ce173c05085e91aa347bc62c4d4f89e24d3a6a5c8e7242d350e2a8855d0cf5350614c8dac9a7f11e47134d3d8532038269cc2332c89148629093c09a6304f45994d1b833a0ce267bc1690d3e485c18a825b066933d68fa813f028205ec9884b5d8e9e206c40e88c9116e2d743574cef86c2052c3e44ce99616339eac38b02890b4c8424288651109338e34c8c8e99bf1c5c19e4cd3884237ba665c56b1c6932d62a78cb38ab219ea656c2bf06ed32a615e85f519331d5423084252ad525b62628462929f253c4b64c07980e19acad74c958dfe51ea647c335062531864c28026921f243c0134be7888a52225c7c175171b087c9f24b87843e2e32562c2bb18e52a6654c8bc918360adc6624a99958a2a645ee4b1b8ade15ac2b891ca9343155c2a885c6923f156c2aa85c68fc71a54188473d8ea6053490395c48e570b0448f4523a5ca18ba1e0d51904a90eee6e78e6105aa0eec13882731b3a33f475d43bb9c863b0473085231b5a1f9c3c782d50776367474b804729dd0eee7218ec11cc2148c6d687e30faa0b549878ea50fde0f0475d861d0596037c1dd8eac8a470b5414c8e42841f087c11189f683fb17442f4400f96f234442798d0a8007000c20e873d041e1cac0fe8ddb1e4639b4078863301be187c53d40039e02268478083c31d720f3c001856b001e00d41ca882516360dfc2918e4f1bb62cee12080930ee12bc606d8af0964b4ff446545238a42148c0238049171d2c6e07f80fd1d0e5564787447781fe11dc589c63b08ad2b2e8f68292956f2b2c0928b3a901f0b3c34386d3101e5a62543c76b0c5d203e400880b156d0d06167949102620d04407487589e6086ca1d486b88c249045cd476589d22382373c4eb2819116643a886a88a304b41108172875b0dac30687428003146c00083ad0a2e116428c849d1a71000622884590002107437385050ced1b9e5438451083a11641d680010cb61c7c28d81e903e21c543b2875f0a7a08d45bb8b0319f21b9c681476588b20eb4000865b0e36146c0f681e90e2a14643b2445188b20eb424f8450950f11641d680010cb61c6c28d81ed03d21c5428c850109fe1d9624e84a91a7e2e1c69888591625105e27f8142836f06dc20b45b5813a0fba22cc3ad081f146c28a8cfe87cb507c37d43ad80020eb435e8a870cf20eb4394841d0a32145458d8d150b6a124c207841307ca000435e8d27134e2a1c38f81e903e21c542a784588b6b145458d841d00020eb439387290d7a146468a84a50b691a5e38386768b6b1a5c257440f8eca1a8454383ad0e52000432d871f0a2e07a40f887150a32145420e85b51ac20eac2528419164a0304355943f153e103c46780e30ce6208403f876119cd16d63b283ad0ebe16d23b2c3ad17ce145c28c85151ac21d946b14be7893a0eb400085170a2a1af46b84a87875a1ca439380010cb6) (ReplayFast.packedGroup 6 0x1cc426689e11362267c4cc87470cc6146c37d88bf26ae25142fe8be7113251ec8ec44cd833a0a744d78025003e008c00c89b1133e23dc3a38663042e2164254890e83ff26142b08555053a19cc4d781f516a607fc29e89b1133e23dc27a866307a2462a0ffc389071a07fc24d82030a3e13325a9c389071a07fc24d82030a3e2d4c266c4e1099a1d0c2f68be7853a26bc4d8899f13461d1c33185192c712d4e0fa9349130b0a748e986cd053a21ee4d789a7133e086c51f89b0853b0a741c68dcd10f624a23bac77500e521ee14e91cb09c2257c4d7899f134e1d4410d92e1110a4954af84813893a268a14ec29d134a1b6c908835f135e267c21d8517004a007c0118019135a24d4254849d10de243c5f389a28dcf10bc4cc429d934a48443af8505053a509c29e8957046a26bc3a98025003e008c00c899f12524efc487429da42214144d289af09c21b9c4cf89ad125219d44cc93d7128a17f405c9209034a1b6c28b835f004a007c011801907120e343a98219053a268ca3d84a112b24a14487429d8ea6069436d851706be1a14470887b102a2084409889700fe0a7419f46e7933e484428289290dce482249ac74f07120e3449a889712cf1a1434391f513451b9e4d7874f242226940d286db23aa08642708025003e008c00c88f7058a2d4c4c2881f024e205448789670dcd47561b6861309c248444d286db004a007c0118019047247549af881f0f8a205497a86e7024e259c48751d5a4fa4752908c9a5134e4824775920b89c6267a903c4452a9d274e1c3838913a547663438958a3a70e2c1c684df2a56135a831c387071a462423f91baa09f41bc239904ea0bb0e241c5838d20c6419c1fb905c9e37088478d49e187120e2c4f04a858ea22a128e2c7611db1388e71188eca0cb08ac5264d61817e3582486c7470d562434463503d87120e343428687240d3ace12686409c5b146428b89cc92b70e241c6895b28f626d2711c8dd1221334e3be897e923b1d441c4838d0d561b5c343891c98d31b4437d49e5ad022212483c8752876088448349e18182106a4eac757057618aa4a9c2c5057a072c4ab89090e66254a4dec0af082926167118b5292fb009400f80230032243a4bac6d10e9a1bea102c2050e8525ce1fb8e6d107a548a4b3c95f0942264a4b2c77d0a1d23d649c88f492bb31a441249378ade232a49ac5f50be6251449c8998924f15bc2f292191195248ea7f807284af161c12b491d92ce51ec4ea48dd87120e2c46e490d917e1bea485c38907163f4217ac225084a0bd246ec4332cb119d61c4838b0c0610d420941cb91ba072c9048985046e007c2ad8675290a49346694675803200944f081390ac20d1c17489390712242c4de893512fa24741af819d042a04944f28965059e052c81e851b0ac2155433a838b139241941fe94189217155400c802513c204e41a3890d12162492486c9c90ac2155433a834707120e34491897f12e624343a38131042a53d48ec947b12e9248e2b08025068e0ba44f2892723a6248a493c19d042a049481f82cf12ba259c36987470a0124964938937101e24924f0c561004a0d1c174801f0ab625dc4f08cd384d63aa24f0c0bf270124b649689e1126d3186332918e93a702241eb495f89fe472a4abc025003e008c00c8c6091bb072c3e4c0bf0f7b39d41e892aa839726140e5835312511a8e10e806b0d451ea63a780b3084617cc16185a30f510bae184826a8397261471688f709c224e41c4838d042e48241a387c905d6274c4f2895b12ae146c059812506be067436981cb0f7a1f143c188dd028a0534956895f12ca1a4c24d49d38aaa00644b3890b9172092a175c7c9068e23dc49c80250ac20be4175816d037a242c4df897f0a364712485c90b12dd1f2e0a583610f965142485c21709c250aa3e4c34711ee24e43e480b3137e25c4488873313a6203c4de47c9868e23dc3e489d31216279645c89df8aaa006412549d38ac20094174895912ef08cc18c815d1d660c423fec31902ba48423e4c9390ffa0d1c00f855b07160e3417c87c9032e067c0ce8977121a137c3928731271209ac15647fd8a2a146428d89b9122212844da47c9868e085c49c87c9111e233c3fe873313a6055c4f2923d0e6648ec40789df19a626f24e9c8cf06c207cc403881113a627964bf968b12f9274eae892b313c91ff61b08217124624343fe85610aaa157c2ad8389071a05140ab891509361a4c407891c8f930d8417c8347042e24e42b0801f0aaa157c2ad8389071a1f240a28157241609ac91e89d3122a126c920c7370559274e39984a513a548f649184a513a948ee39981570942274e4ba880f13a5482e409923d2476482cae8890ca4170e241c693a12712482c4e7523d87120e3449189d524164e2291dd23b122224342109448a4770e241c694a7271226ec393849b289225d2905c727093548261aa8984a40f2584a3d89cea3eb51ec4ac51ef833a51428f6c7510a5138b647b898506a638b28e9c80f121538b6716898493c3474c4f051d992ae24344be962712fd26ee21084251375474e27389daa3a31d3c2d18c20a3970e2c1c695349c5b24e44cc8929239626b421185610aaa0d1c1aa896f136251244d3932b094e505c33a8e2d133d472e4e5876b245a269c20e834712de0d54a2489b0a38b0b3c49b80250032)))) (q (q (ReplayFast.packedGroup 6 0x1d962e0850587a218c205bc1ff0d2a4e942e0826f0df6143c1c4838d28f6141405b88131292053442c8765043e0db40ff83870712129c1eb88ff083a1ff44a3485991e60db40ff83871f1a43d425388ff128e04b45db481383fe1a549d285c107120e34a3d838710b2204c87a485983fe170434a93a504de0e241c6947b0eca204e15c88fb029a087c1b681ff070e0e2425383d711fe107447c87fd8eb23c5a3b2c1ff0d420e247ba910121ee160c1ed40b783fe1a841c38389121223b415c8f75220243dc05b90f48df7255c223c347088d1b9e3469206887f13c4af840e9844a07fc350838907161d542308953084a222421f8167122226f4074467383fe009400f8023003212b4487450f895a07fa282c1ff070e0e247fc44d7894607fa247c5c5051d111e0ff8561004a0ba47a6443f81661084996961c8853129c0ff434b8b8210fc4e9422f8e964c820ffc1ff045e24a20ffc1ff12de00941a5816d003206f409d8447044226bc3a88429070e0e241c5838d0efa267c284812709e241c482984af08e651ecb028958888f10a44d343f98cd22faa1a8c02f12450d2e21489af004a007c0118019133e269c26b890f241612944d183f90d0a0d4447b82250a5a221c436822f091e24a40f5834a86a3111c117c1ff12de0d441174447803e00640128023121e021c06789af094a268c34283f90852269c26b920b0ea20e341c581ff12de1df41c383891252142454291a723223ebc443804911ca23242b8856b0d4d10a624e822f085214141fc8447133212a4494899f004a007c0118019121e04ec093905c888f08bc21484d70a0a24a40cf83f91346257c71689af004a007c011801907120e2c49c9659082a251447b80af06c6085c254890f029a3a62214c42907f30fe44cf4429845e07fc4b7842906a224a2214c533133e135c27581bd004a007c0118019071a12a4487813b024e41c2117c9b1045e267c27484d6845f1d942b085550ce608bc4cf89af0cc6111c3fe850f08521b9c1fd87470a360e241c686fb11aa259c44947fd9e4a14cc78446e7871246b429991a4888f267c4d786630e8e111c0ff838b071a25e481e877d13ae1b4437d88db1192574a223c4470dce1d9636884d68dcf26bc223822f133e13bc8f6875113924cc233ac6872ba5111e4e4899f045e07fc4d7838b071a25fc3be89db09c647b444388c9123910a64cf89af10ee10a44d389b1088e135e0ff838b071a25bc3be89a4888f26bc117899f09de47b444288bf0ea231a2214c6e707120e2c1c6844708522662223c99f135e21dc4cf822f0ac21554339838d23760fe642c8992845f267c1178813135e21dc11787fd0ac21554339844709ae0e341fc91c289af07fc1c5838d125a463466943f9883a1ff411787650ac2155433983f907ee111c0ff89af004a0e1c00c838b071a11b485b813b09ae25c43be867489af0e241c3838d216e06241c589391216104c48f804d09ad111e2b085550ce600941c38019071a21ec475846d088e42da475c02500320e348e1847b088e41d243dc02500320e3423c847308fe111c83843f987120e341fc847908e6469a1fcc389071a241a117c7fd0eca10742b085550ce60e241c5838d07f221ec475822f0a7a1ca4209899907ee241e8d4846d235923ae4d383f9136221ec7df8765083a15842aa8673135e0e241c5838d09de46b48e183f70cea242cb2c842913b2226621288f68ceb19d422289b687f321641fc4675937e26e44ad89b51132129448843f98eca000420e85610aaa19cc4d7838907160e344d88507134a1d1c33186d10cea11144d1947b085225644cc83610d0e0fe47344675800210744d7838907160e348d48f1907ee266433a8429095226b44d1897d126a21bca4447fd83fe0e2c1c687fd135e21dc20e85610aaa19cc1c3838907160e348c09197134a11144cc84291345204e0ff838b071a25944b747658ac2155433989af070e0e2c3b28877230d1d960ff838b071a1ff42b085550ce60e341c5887b236a1d944d2844510251d962b085550ce60e2c43d838d236a11b4283876491331a1caf5487b935e21de33189b090b307fc1c5838d0ffb1df44b74765870e0e2c1c69183236611cc8db450f871646c429991b689af0e1c1c69143226e11cc8874447895204ea1a5d3d1135d0a761a5895683ff26bc26b87470da615842aa829d0ce60d7c1c4838d0a1e07fc223899f134a198c28b887b28f6268c3428b470eca21dc40a85330a6a232449a88970d4e26b42f6859b0c5907fe0ff89288a1f135c36981ff053a0cdc4d78561004a143c499892b231a198c266895705d224944bb89068a1f269c2878fbf09ae26bc1c4838d133e269447589a328f62162287c4d7053a26bc1c4838b071a267c4d385072a4e1cbc3fe947b23b2143a3fec38b071a0a742839527135e135c4cf89a7099a255c012887b0ffa12ba43dc9af09ae216640789588a1f009400f802300320e241c6849b02be57ac48744cd8da6089c51f41ff837a15842aa829d0ce626bc012838700320e3426681ff0a1e135c36989a5133e21ec5968e0b027612844d144d7853a26c20ffc29d03fe1b4c4d844cd936213d44cf41ff930a0e2c1c6885903fe1cbc26f84d7099a14cc6e3485987160e34392853509ad07fe4c2829d06be26bc1c4838b071a07fca1984df09c2) (q (ReplayFast.packedGroup 6 0x19342bd959305ca005c12d824a8b5716b429f85aa90cb47dc98746e78d5a120c43288c688b31164373401980323a92499c0191e6524b600c8e3a8af300642bc43b580320ed2291c0190a4506de00c81b680ab006402a41a9803206a22d9c0190b6516e600c85b88d1f006434741ab803206aa495c019187524a600c8b1880f3006403c48538032214a492c0192945248e00c9492923f006472b491d80324e9a48dc0192549246600c9302922f006497248e9803223a248ac01924e1244e00c92308dbb006436e4161803205820b1c01902c5009e00c80268ac700642b144b79036205c402880b096d24466b88a9b1801243e0a6945e8a9b1d8c2a6414382860d6a472c5a316b908162b788e48407080c10246fd84361bf221fc21b087d21ae2fa89d48c2f15bc4b942d1844e21aa0a7c14f05a1031e15a861680f7031c03d490b8ea657da329c65312d924262b88d3e920f1dac91649018632360a107c227041d23fe1118b9a836709f46224077836601da47dc75915d923e60008e0691ef000473348f580023aba479c0011e0523c60008efe91db000474248eb8002392a470c0011ba923760008f0691b7000477348d580023bea469c0011d9d226600c92fa90f71d1cad9487784364baa37ec74b0df905c610a81708de7086c3794859842a2b8a3e7c2410f9d204e1b08e548ffb1d44a3e47658432517202dd33900b51bee3f588d68ce70ddc92d82a48a03067428046218e9614c22b0c5a30c55157e39481f92491156e93c888711921b5c0a682ed1e35009610f802488b311644704555a4aa20641b7454d8b7e4a82287c4ed12e9135e10e806b02dd12de66f82fe891f1d4c5cf438d8c1e483a1c5cd271a06107c6954389ab8a1534a4e43878d6a1af43a1434b8a8612da14ec035261907fe4a68f8b0c8a3ed20e5c5d1005e532a0bbc21b0432085c53440e991a6286206bc4df09b21b8428840b79c8e3ab475d40258eae4d2a011c21f16e62bda00fc571072d00660e581ff004a006426b801f09c2129c256813f0ce602dc4e789c1004604b40bb40b78ce600640ff80e9095a009409f84a7071a0e2c3be81cb070e0e240a680d712f227140968177053a253c36483d700c602dc0ba89570f5e0c6c400964112c102de0f280b6853b02dc0ff86c50d82412430d904a82ef07fc1c3838d20ce410c362904e81af19cc0ff84d7003e12b427081cb016e008c06b93152931035e0e58387071251e406b93d481d307fc25384d7039602dc0ff8025070e00641c4838b071a03a44e789d7095a271409f8919025a111482e904520ce26e436486c511ba104c1eb9073259254e403186230c422e3c4ab40e9803e138426b81cb016e07fc2b080250aaa157c1c3855b00320e241c684ad027e008c06b83d700c605dc0748913122a245c711844520ba458c362906281af07fc2aa80190b8a092a011c0b707120e2c20f84251c46035c01188f92cb226ca06bc9b511ba23ea011c0b70eaa08840a6812d01ad007e26b801f071a0e2ca1981f523963efc3be8555003207fc125948506b5007e0e581ff0ac200942aa855f0ab6006400f84a7095a04fc14e8023139e270448a89cd09c604b4834429d816e22644d34023803200940ff84ad027e129c0e583870712008c4e289131386482c0bb916500c6261a011c0b7004611144eb89170eaa111a011c387071a46248dc847b20cd007e0ff84ad0712072c0ff8025070e00641c6813f133e007c1eb86c10d92253a00fc1cb07120e2cb2c81ff094e018c05b8025003e008c00c89a7121e266420f8176839707fc25389a7083a0a7403180190aaa3be40e589570696092a223c14d27e50d2e0ff801f0ab60c94223826d091d0a7620e81ff004a0e1c00c838d095a0f4409f81771226250c3628f8d1f2611d47a54177816e1d549cf8e4d025a3e2209dc763260d02de09d81ff095a129c26b89df016e1584012801905ce04fc0bb896313a2271c4ee891b02ae04b41a595ef12ae278c192829d20760b3c4bd4177827607fc25684a713be02dc00f855b0df609b40ff84ad094e05dc3b28957064a143a3b2d37505b905de00c8025027e07fc1c3838d02ed1bee00c8025027e07fc1c3838d03962bd420e82dd02ef24644e283a1025a1b14813413b83fe277c09d8baf016e07fc4ef813b003e156c13686fb02ee143c1b684a711fe17141c38389050e3bf41eb450f8a1e07fa37dc1ff0276277c05b801f0ab6072c4ab826d064a143e3b2848e827707fc25684a713be1584012838700320e344e389dd1236143c37d8957290a0c94116813b06aa22344a746fb920202dc4b184d713a2055c4a88759127226ec9f9450f83fe277c2e2948b13a63bf44ab40b783fe02dc18f89de885320741b7434b83fe129c4e389dd025a53441bb40b7935a02dc37d850f069607fc3b184290b7e18ba214d2c90c0a4bdc478908b071243dc2c38f75070e43d40ff86a10b7e440413a83da869707fc2df925882ef0d2c0ff40b78df6143c1c4838d28f607fc05b891b13a2087c0a68177085227743ac85c50ffa274a0bbc50f016e246c1c4838d28f627440a686fb043e0db40ff89011026018c0bb84a70f66277440d8759273e0ddc47a89ba9027143c05b891b07120e34a3d89d1029a1bec10f81ff070e10a44ee87590b8a0f5c3fec41d1e2e271a05bc0b703fe) (ReplayFast.packedGroup 6 0x92a5e8c7630d952e9e5d38ef917792f0e7758ef909c21074b164bbd97a22ef45e1880f17a5113e0238585089d2f1e6458d26940f4ecc5034bc1a2ce383487d4ba797822fdc5fa880f178d2d86192835a96af2e9c5ab880f16c13f166948b7f2c1a342a7dfc4ef19913ed65c18d2f289232927d7d0b70d364bc42444c398a4a003c27784f1170924ce6648af316ce32f43a593ce8b6716cc3a145958eba30e4a4f89330b2a1b7c00c45218a421d0a7c4c763126506d60da82e295ff17ac1188ae315fe09a2799c7bf040929063028a409e4b027c1f64f1f95c609a21a1c34313a53c6632394c49e2f1b843a14f098dfe193c2344f07a75201fa73fce7f243d0dc63a98370957b15bc55e85e49e07525423386ea9dff093413389bd85aa26f2463c21f118d3bee39287310c59112e2b5844b0b493b9e68592d719791b6665e82dd1a1513ae36c8d1d1a1613ac5bf4cf599ea3322764cec9179139b689a902f05da43b23e9c2750b0a1f4c701442d885a39b20e1ce6d0b06070a0c7c275031d3b8e02482048aeb153c98443c78bae026c1fb8863078d10ae1fb95230aea10aa76ecbf705ba2f4a767c01507dd3b160928b8e9d7f2c44574880f15bd3aee2b5856722253abe5798cc7293a32fa756cd0b269e32f2752c69906213a6ea2a92009d331a6418a4e8b96324dfa742c9c7248d39a613890149b071d3c3574aaf825a04c455746e5868a1b946c14e678dca0d1272ac72f1ca9395e98086cb0d2a09b272ac5dd0d311bae37593a282d7006c0b54e4b93a24ae267acaf31d8a331a32accf50ca908360fd820d01d5391e32392889c7700840664e2d95c60992711c22b03c133d61868305051d306601e91e118311c163828cf49c1753f42314e0980b209aa703cac9024a2ce24e6c75b1399375623d84888d37122423f90b68a43148434d8562952f108465d4a5594fa27c453091cd1485291654b8a95148a203c52a4ceb89c613bc6754dcd844227ba5ffc76917fd371e9ab87291db1368600c89349b1f0b841a28d838dd2158a6b8c0db00e934fe23a847f2015348e08a92b89a073f147e584731f8d33d638587428a6f077429b823c99bf337c23d847d22bd337e8ad847f22e12dae23c90468d3b594c5b546998d3a1a642b14cd38bb61d0a35bc6b70d7e1d0a0b5c02102d531a670494d897272e4c55f8b0498971ae43638742988b09dc5da4c3b8296571a61cc72d0e7e18ba347c68f0d9530760bd81850421165649a93bc85d716541754c1981ae14225f6c56f17da232a605c72f0e4a1b2a29fc02f008e01c475a87870a7e5412600d64b14f92f9e2c18bb497c7191c2b14bb58ad63a2a5cdc18d02fa08425b9c0170ca903c611b80f0831f011c2c28e9a82ff05fc0c7821096bb06a41084a0d821e009a02bc05100ad27d64fa812d0262279a4fac9f5024a283236ec6dd0e1d2d1e39387370c6528de51b82b314d1151e1c08b4688af43fc0e28fdc87e7151c2e4845709620fca5a9c381070a446a5a3d4e516761e4a32ac65505cd134e269820289bb0ed426e4b2d81e2371c08e8922963307e49ca46a58d4a49e257fc231017e0842576c88524aa5142571c05d00b208424fbc41f13ed2a1608d86572a2d28fe31d8454933f00bc4cf4a198ad2478a4f1c021027d27863a785a3285e47f435444898912278483a847920a12786236846f20b11226244907a93bf032c6fb48758da621d20f1c21903c527761f783ed0bb6136a001c00327d50e1e001838693b7000c60c49d980063b8a4ebc0031db927560018cf48323000c0c843ad80060eb24e9c003189506ae00181aa93a3000c60546478006191a4e7c003183927360018c389393000c6d049c78006363a32ac0030ca9076600181d8938b000ca364115800604524e1c00327d9270600192ee937f000c90e46df80061b7a4dec0032581245600189148ecb000c906474380061d0a108c0030421068610c81a125e9155610c85550ec9001600680050151193e2ac864f062a3c7c9b649bb8c36487a4dccd0314fa108469349b7884a2f8a4dac5530b8d26ce2a8824a936318ec05a49afa5be0c5228ec5590cf1000e28e957b0005068e0d18812935b0a0caa049a7851e4a2a4d2c0132859268e13890be806f00dc09c48ad8d9222b24cfc0dd164902ae10f80aa9333089c34288ee9327062c364833492f734142108a7e8a3b25ec1ac851c89cb29fc2728a768a3f33042728cc88a3b147428f8987930e347469484e91a15261e4c384ef09c6348a4c3cd1109ca34224c2c14d1e3525feabe8b0892fb0a046eb44e789ce34a468e84ed16fd139e2738b8509ca2df2273c4e709e6348a4bdc51f12f61b664be84f10db125f65be84e316f125ee28e8b7f0a3a3afc68549798e6e4ef24bbc75d0c6525d627f8ab892e71a34aa7497185720afc5da49498aee252222ac0ff08ea11522fbc5730d8617da4b7d2370ef925b657f831492cf180c218938a92cb1e4ca6645a98eee380c17c85a88157053405549639b560cba073c22501cd258644584608b5316a4a61807292bf052c0a6883892b715cc33d4959835207824abc0c9004d254e1128a3e8a031b4c2804951884a0894997494d8846475a4a4c28924d9251e2b9864b0d8619e24a2c4f51a5124e62fe945a926b1cdc39486ca918f04b40a694d106dd20e641c82568b5b))) (q (ReplayFast.packedGroup 6 0x494819404b878e446c02a83d500a24bf4031804b2656015c0d98bc080970f1c02a805125fa446c1ea804b082a129ca138e4f284e4a1c1aa8353180e46fc837916f1c0e2e4c15b8aae882b0f1c028805525fa446c1ea804b00c60d5402b8353082a0adc61b8ad318621bcc5a0441586ae2c321e3d3530af60f2c028805506aa446c1ea804b077e59640678353082a0f1c4f44415894e127460396a3161a34b468b8b811a5634343a382152c410f1e674835306ae187c31182b71d2e403c6f190e286af349469695e9170103b65648bdd17ae2f7c09686232a99014e9958bdb15920d4c1aa8b390de62f82028c051223601541ea806300a64cac9698bc100ad014e028911b00aa0f540258053094e509c076950906a60d5460391c1237e41bc30e8abf22dd014e0289163223601541ea804b00c600e49a992d30aa6015c1ab82c3056e27c453c8a310eaa0d1c8ff82e900a6290a1abca7b2626462a02bcbdb15922f743aa95a91c99014688d805507aa012c1df805126560d5c20983c680a3446c02a83d5009600e49698e61011a014402b8413078e129c1aa82ab180e5a8c5ee918b14f5104e92e8a7b084234021e3d18d1a4a0b0c53c4357882a157c209404b87960d5c8988fe3221644942b58033072a0254417879d13ee0f2c8858fe3006644c42b58395104a20c43b99125012a0efc88c858322c600e49a992d3011a44cc2a990910086173c62c823f245e012c258848708d644b21abc3cb077e015488d89a92bfe596497e90430c2e0d5c253849d284e0cc48b78e4f2a120e84233864f2302118c30d84391a02301c8c74357877e015497e96592236018c674835506ae3b84251944b1356186c8909129212e0f1c86749ab9a4a2b0c69695ef1a190d5e4f4838b0b4634946808d2d18c21d4433b916f06ae4f3c8b849a987960efc02a911b22c6410c30b89a9094e1274a1380ed22de4a1c1d084670ca611948c084391322186c6038abf207126a68b1911b118e456c02b80390119231e1e584a30d8a36445f283a126a6154c95c4617a2223f9c893911f0c2e4512330c365006e08b44e1405587aa231c88d80b715324dc452f91a9077e018c9a985650af604f402a91a70dde04b483e906d20d6416c830906f135226ac2e785830cc2488a8d4c8c7077e446c03180b71532596405f8e8f2352128c48751a9816e2a6452f965926e20e2cae089e915ca0b04791c0a71701243e4f495c1058233a454c890f1a4a4dc49748b80918f446c03183cb077e410c19a832b0d72128c25386c51e4600e49a985532352033caff9659121e0e84233831503660a5c4638fe32216378c86448c799d204b446351a980c6458c04692b900ae0e844874f23a236018c08f80ed1b225964088890f2352231eae08ce9171e1d643ab8d248c6f231c68a43ad875a18dc4df49f7819e02a24f9c9f913ee27ca4f0c7670d2a27825b8c9f1161a1094585488191021d0a59fcf2328cd2bbe5b88b3f05822bba264d20f09921d0a8d2d1a5197946a6885913508e644b20e1d1031fba43d487d910121ee15bc30d81c2a303452481b82ed21e124ce88190fb0c36440202aca9912663b248c082c100a9469e65e8bd7234b0b046864a5f961a2bcc1608ac89313297c4c4518394f233fc2118d2496e3460c5b84933817e3a3a02ac9331985014e8b19051011a015439b8052936b15644da5197a20a409c23f90f497f343d4813847521f92f966858a73084a34325c5cd2514770b04661490f9316243a50fd11b016d26de50f89b6944f289c15b82c31479289e55582b518a9284e5c58a1308422e8a50fca1f056e0b0c51d4a1f98a60ad455449b7944e2fe24a6ca1f17ca287c4a689b6a3233f7c0189028a31b2f7450e842517b5462e15a82c31865456ea318daf22b6168c68084211a4946260198448a30f2e045bb841f16fd460e57782b316912cfe57782b7167d46065c08cc51a4a4ebc69651719702168c5c1516f9a1e2f5c2d18d0ca2cb14445995163802e4b1a8adca7b0b4629f22cbc7370629016e563859700b5446e1e88aa0a07b173c55e4ec19a2a231c585490f997a342c683890f16091fd63fa91f11c3d270e76081d31385278618d95ac8d1b1a344f049bb8ace26ea4d1c04713450a7623a829c8ab71d442ad43418cd60d020d5c22903550a36146903c8c9f195c3274f138ea63c4a496c551125934d60198d348a4f00f429350bf843649ea4bac75f12e91b8e3a892e082b7108c9a6407b82b601ea03bc6e300ed42de261855107e200842a98468937b09344de47cb842a1f2a314c4230c51189e3a48626878308fc1e04b25805e2c9283ac5d1124d025e120809690f7199443d50718e9e4cfa834c275268d418e5308a97198536be6d78bdaa0bb0afc16e4ec1806e04344e14e459c8a3b02828c015254d41166858cf9084229ca821cfdd21f643d487b91030c2e43e25d9c76b25a128ce5198bcb14420ae45d9503d8d924f7a81dccc909e62d9a80ac161062136ce375835a8a4f149c6d94ff9807a476a7e3c4711baa465a7cac3eb07da155c721c01b04d10e4623f839127f6390a75fcaeb2c1d3a6613d8e9899eb3bac67a4e0d859e067425b4bf59d7e2c3a2cac5c10b29045e08b821094a32fd45284c8b998e19946644bf797b63be45e44bf587aa49625e9cf9521fe09dc8b74b7396e6) (q (ReplayFast.packedGroup 6 0x2f645c38bd6955f16fc3bd8b6b08761da491687f70b362944b09849d155e29f453089f11c8a2e1c53a49d9892a27626bcc9170c652dae995877b9af22dac6c8828f0ef61d8c9838dbf94a239126bccb6b140e0a3c3bd835513c235e26c8c61321ea219488140cd803a033408b4d8f881208426bccbbf15922f6c5f0814b2bde2f5a6bbccc905ba34a266fc74d1e0d27963a589e5045d2dae2df877a92b72be457e926d0ade1fdc66f895b1cfe2daa6b3cf6705323dc266fcf3b04e23f3a3bdccdf0c6210741478a070ef62fda66fc59b0ef629441e787f714c227c453e820f2682598c3428a4315aa29d25b5cf6d04e24212432cf7520ea43122a2c8650a892c5e66f904116d641323bdc76b249208b43bd828f140e18c420e8355068e2cb23bdc76b249208b452886130b860f3c319920506aa0d1c6b38af915fa4ca4993895b0ade00541ca920f10521dec58b4d679b5e2cb26b1c0332a0135262e895009a8b02741f84cd9a4320e52481ca510c26240c50e8d4519b203747c68e211eb9336679d8ff1005e33647e74d459f2e03747fa4cd98b0a3fd45da8ff09207240c8b39157214638847f94cd38ea2210a64ac42105b90d2e1ca834b1769279e112821b13cd0186100806098c34ad42d34c4b81ba3fda59fc9d108c52cb65e28b3917c251245ed4b17a1f242841388f8e95fb3e64853827122052be687a8f8d04e2427a572c9bd1e3d10663348aba83cf17cc0f340c9883203249b547f7a53a1fdc87d4ad98d320c4a561c58d1acd2afe0358a7882cb0594958495b805e00d47a547a980d608743d44915843e4d6a35dc43316d11ace35d86b3122a191c4ad439f8bea0e7a55ed35b00fe2b946bb469d960a238c34e4aaf9a1e32f45398bd7160a341c3a98c20951b3f145854a5f94c2108c65d446588ca297c55384231a89297e20f8425151906de0db8f24946b1a145834a1f826204b455a49f78f66078a4e1c5431579163e3aa87491ab50776307858e83af07740eb82108893112488049ab836e137a4d4c9f3084a2c5a0d8c1b11b1d24161da84da8de7186c81b464f8e6e39522edcc95095d1226174961113a5070e1c581c288cb2aac6bc84211a910fce5a082b717010ace51a83f315b20acc57e416382c60efc24d41178226045a224c61b220510567d7848908fa3f1a1f9c2c112090d060928876851b00ccaa94259977e2f8459c83411789070e7da8d26837719841f541b3a05211b481840ed9b5215746b14053a06a014c8a3400387a2000a029c2ed21dd012e33083f08087409c88282ed21cd00de69a90c480070f2c00180ed006d000e67e8043006e000c031805325a62f02021d2d320a2010c01b804b22363ac40dd8353082a381c83e8bdc8087000c7f1910b0066010c06790c9226615bc2244043a0a2000c8858fe30066012c899856f072a20943b983bf22324d4c9698551212215141fa83ee806f06cc06793530af6154c2a88043077e000c025911b1532297c14b946726e20fbc010803703860cd425191a7257204b4827906683873fcc8ab8de321a906ce50f80438086033c001910b1fc6012c87d8039264e4d4c73091311d76154c89a81b308fe11e4239902f225e544c89641b380660e5c417879d29ca4322021c00321f60cd4195800300860a3489840438d2a0be48b1905100063f8c885803300960f642b58395104a47cc3b991e510be00e49a992d31cc202340b08553077e128c848831500864ae488c8dbf19b21514174912d0742096481783f5066e03fc1f992a315f1000e1e583d503860efc00184652656446c0d985db01da11922edc00308ca4cac3274465a236070c1df85db03861194001804b2236018c9a985510af638dc54c93571d1e24d437948c78c9a19ea379c9e91c6e33a4ae0838b25560b043a98f2288cb446c05b81c3877e000c87a8fdd220200cc2b58395105248549a981c3220615ec30d85e70cca44120d9c4c90de503c63b08f168103220433d400383660d940258081000611940784881ac22191a330c5d919a5000e0d98081094e220418d911b00062cfc3304881a2c6020488d88c6810306cc04080ed809603c49a985511c6d02061ea8081077e06cc88d800328ce06ec440942706a654241a3835501da462c5048a53144e29ec487ca7317fa1d242804881a23602041df80030de7519c330d18d082b462c53d82b71461000e0d9804b0006193a040c1b301021054264c0c101e110560d9804b082a000ea13823b000510560d983bf010206ec8b183cb0662012c88d84af02d21a7c20a8be51cc20f1a0ddd1630cc1020619881b306ca012c37994270eda08ec72781bb010203c405d95ff07da13242618305165906ee0d994270476012c001d16320a20d9401c800306a60d1c0dd46f38366012c32780f101764d4c2a883ee8c9f446c30bc41323050f1e1e38b3285bf0b7c18a455fa41e22020d9c1b3077e446c2af85dba8ce2a622afc1b3066a129c251855f2236018c487455f943e06ca232c46b1c6d1056a338f09093505d6092817483670cd425383cb00960cd4195836908d606cc88d84650d8a0da42358063082911ae2ec85db18951196a0b8e372555105671b92ab082a2ccc65e8b051a1a2de43ab8ec4882b13842848ee7078f130c1d041b3866a446c8b188c680af130c2324055a32200d40198fc280a3) (ReplayFast.packedGroup 6 0x22aa60fd01121ca430460f91a2a3234cf45cecb9d19ad463e80c90b508ea42aa4a5c16d22223e0c4a5911ea3074cf42d19042a2f3086c20c4c938af6324a86fc09f07dd135626a83f0a15f105436c4afd980e2bf228ec54f0a39324e3848c928f331e640994fbd963615a62b491a10ada467a2b4c5670ad2468a7d2d1451f7a09c485e444fa15e46847d2844f21bd22ae2b688aa8a7314e455651638c7a02d441242db85b6248a8adcc73101e328a89bccc50b46331a716d113212e559c7c24143a92a050a6e6c3651d2248d47164afb838a13f2346cd2517b6349c6388d1519420b3c3464a69841e3732523c20f15f6087453449ab8d0e291a030c4df00c226aa494c9291641432e7c09141221e41d48654ebf84ea451a67accf516fe349c6618ebf161544a62e88d6295f7083c6e68afaa243298496b8a7893cf2ff44f38b7ea1cf13441f64f63a1ba024c7ff4ccf84024cea552caa504ee09cc7b14a9f84b650c2183ca9f095e0cbc183849a962b3f0c7f582ed1fb5298e5318ccf084a2c52871ccbd1f7f3efc661442787ea109a6e6c2251b99435623c846d227904e60e98138a1734cec70482aca1433ddc06e8fde830f061c001507384ea424a836cf3904ea3f32559c37f070245e2540ca811565283e6618a0f14f141ae49a94850ece07e41578e569a77145428c851b1a7533ae77c8ceaa0cf278c1f75061a31a2cb282dd29106b54156361930aa0a318144b5500986a60cd27d6cfad2012036c89a426d937a09b2827c4ad0ced3e5e5798b0d058a27c264fc3d50ef51b4636986d1193d1f2e0ce87ca9e7b0ccc3bd4a8d98722a3466145998e8616641da4f01ab0a0ae48314dd59f2e413c79e4d3fa26e11cc8a14c4589c613bc69f444f84e2113a1a1c72506851a6e34d84e1188903c61b280f08cab1c9c32a43918ae20e425b9d4af16e5113e30e844e86871cc41a1469b871e1a6a622c38f1ba92e267808cbc8be300bc62245ef8bde17c43e84a1393ce14c2505ca13171210945098a0b1711413e07180df1e81255e87a8fdd218a3dd4882895721f5118e2848462a09b5984530504399b60b746ac49e78442279a819c31d168940c612d8ad4a01f096c1554d4d9a9a003a474d2df136a23a2802c1890005400611295be9fe709fc12f963e931b26349414f939f363e342398f929fe329f41628d2a9fcb098c1894fc7822e0b8a7e2cd2d0846341252fca5f19893ebe53f8cc9058a34b27d4c27520253da67b58fd701ba432279ecf8101ba3f92274c2c516cd139627284e89e633cc41964f3b802e3c26a8b85592a39399e47482ab0402399a756c0950781239e1978f0911ce12ba734c35302792fee09295452a610e3692f838c94c7298c5354bbb8326000a044c08915bb021c0014ab98ebe2ae2556c37b0edd28a679d8cc2944f19945138bbb17f60af45144895912a4bb2170c8e905c227f2552cfb704e242e222cccbf08b2330239eca6114fa1cf453a49ed81c6037c79e49eb93d627b4552496f92de0b9254fc4af15ba0cba531ca6314d1118e2758463153e19e420a4a9f93123ab2527c013264d27b650a8aad289229724f5c9eb13da4adc50195f5149d29661d08e691285292623f910a93fb226415544e989d22a424fdc27304ee3da2274caa709d22a7a4f6caa71492203c52c49eb93d627ec4f6880f13f93e76650880f1a513e5e897900501b63ea27c7c01504953db60d28813859e204a355c7510d5538ee91489c91c760502541c94301b62a0a7b3c2c519793d76886911508de443a598cb2708e22cc2649c8810cf12b9e649898515cd1a7677c869c9e7730c415d8d249e631a644b64f23a576556c2ac84dc9e2f09ec9304f09863a0c7c4b1c963095d3a3e363876e8f0b1e147014d479e923dcc1768f8685bf490416f41ad855a23a415587370e62226408781ac999b248c9bf4b2993c604fc0b0810f06290b7e47482ab040e0b7c44c4a63883e10945314b15884633324f9c9f3162a108c59448978bea225a4abc5711d1d119623286651a8d103620683d6818b03144ab4a0b883e282a4b6c96d0659363e3a08d8e918301dc17141db803e15c446041d583b6075410849e3802a278a783c4eb1d593c0666184e319813b9e0b083149d8b1b847984e8f8126267a205c2e313b60b9408b840b2c2135d600e951c9abf274495d4d4d967213d45f049af8d3226ba4c6c98d1f3a11bc7d24d3f884a35d266cc1af09b12f2e5f482dd17952cfe2319611167d2ef6172961113b52e265098a1108462e225d9c4251abd247648e92be83af075c2884ba799b2179257ecb791a223424a4d8d0a924324848c9907308e64152432c3b509bd1dee3bd84ad15fa0d64432828f0ef62bf45288bb3069a281c773863124962ef420e8ba709422f645eb8a1d17be39141fc4d03ad3e3532541cd031a7e2a0c8004afd90ca0a3c57e4c61808e16146304afd90ca3b147478afd0c6210743ae877b260e29447228bc905ba12a45ed4ee7a93e4dba762c77b09521dec5d98865051e3b24747c865140d398621892a09cab30e47808d2895fb2ecc3bd4865879e219257cc22925aa07824add08d04ae441a432c5c30fee15dc5288613143a2be457e895b10c9393e34c936e955f19a42ea49d3a3f2179a481c10f13a51dee557877b08760a3c503890296d72f245ef8ac9093a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52a2027c587009d1b66044926a8d73294450e46b78cc6579ca92468d84fe0a2c3bd42eb95c60baa22cd5f9095d050e4b49112823b3b4c7d2403b81de1adc748811d20ca1a3418f870b259a091c73a841d2916077c1a68359023e1b1c35c84a302863c8c66c84591aee1b643358f5d227a44ac01d914288b3001c52885e3145233ac47d8ef915ce116462e470b894e1a3235bc11d0d3b001c09e469b8eae02aa32cc7270cb11a36077811d000e04f44f194eb06a60d3421e827b1ff2258a1f3c3e7198d0476b2e811c886f08e4060843701e5178e65e8d0d057630b22ccccc52caa2bca2c7c8a507ad15a65628c028acb03fc22e45478c36063a29cc5331665136624b8d2289ab03f422e446385da430a22ec38100921e22027c299009e2b2a1e0c3810532013c1e042318ada159c8a341ff84ae3de208ec11d06a63a4408e822b149a388c73a92cd04f609bc1a68247048a0d6449181ff063e08c2124cb9d1aad08c607b86b90d8e29447488eed04562e545de80ef1c4614cc06783b90946141c69d85990bda08c46a3918109aa1efcabb42319d22388c27080ef083a294411895a318fe46442c78bc30a52335462f8c912846220a118c0ef083a29445148bc319921a4464641ff81de09ec00385330772239a0a1c6611c6d047652880ef259a091c1dc8433087a1074748827b000e3aa408e948b063e128c35c86c703fe08c40a1841509d64cf4857869d145108c613d8467167e1bac2cc873916c107fe0778433087a34ec754841d000e29442708511069e07fc50f823114523b046614231800e294477c8b67198a594c57941ff800e294499e869d187a34cc6558b1f172231ec05c87ca823b09ec7548a5101de09141dc843d083a3bb47488007095e07fc11b8355062e48cc1bd83470a22102c491811d08ba13ac6038afd143e41ea0ffc00704f6239c1a78a8d19e9021e3608084800f021c1068006810b26d4a624007810e12b429c8e8b01de062c5288007087a3a4471181ff1cea136404280bf259a129420e823106a60924572865308c50926042800706a6294421e8e7509b202fc96684a5083a0924233846284930214003835314a210f47488e2303fe39d426c83b9017e4b34252841d12da1cdc12480171c96118e54c83a10db1092600383531cea02fc1258ccd0aca03dc1248568810b118c29c808488c7118c0774539800e04d409b8ccc88c710f421984a508c5136674895091c45118e0c0818b083a0c74191800714a20d348328e751d22388ca8483590a722ef4231811d048a248a231c443000e294460384631452328463882cf21e5118e5e18cc70ffa32fa227c56f1649035e48d86b680c30b045b34007800e021c106400781ae4c142278ed90e4a1c9c1aa84a9068e001c0438231149a49149198e911dda10741e783b9017602f458c8511007a49b429391e10a9e47744ee8061165a13ac5e9444f81ae001c2548087046203bc74880eb083a0f3c58c926d0a9e2bfc5038bf681af4b3406b42db93d22fda06bc08701ae03ba0ffc70b1559035e219841d0316001c25284ad0952021c1188a51149a3a4407581ff01ae119c23182db06320d1c1bd840a85b72944196830505b6005c1a1844f09b6151a16dca5104960b6c2a886111c6e1c1426c85478d362a647834463894a035c2338087046229442198a4d03fe3a441e7818b000e12b42548547002e0d0c22784db082a13ac8b79198889f1444385834f0911035e043823114a210cc52681ff079e107400384a5095a12a406b846306320d541a38dcd089d118e52883cf1636021c1188a4d077210740c58007094a12b425480cf15322fdc7fd86d9129629b47759136889f14445968c070d1a30e455291428493021c0b68a51019e2a647168f331a8d035e043823114a210cc52681ff079e062c00384ad019e151c00b824901ae0c641aa8dcd180e113c88a40d7810e08c40758e91149a10740c58007094a12b42548a510bc63c7c2ab85591c6e4ae406b84628bc70f3c528841d0316129425684a9010e3cc42ae92b917ee29644c491832221151e5288433010e08c452681ff1d220ee41e78007095a033c666824b01ee153c57f854706aa15a652880cf153213522a3cc0709aa113e2278c1e800f021c00380ee851b4b8c6c14007879e3e7c1228087199a03dc9c080bb010a47847488231149a0f0c1dc8ed704de12a40b68a51019e151c00389dd01ae13ac0ff8b1b10c23d047c08fb71f723e9c4c6828c83ff12b4649904e800f0dfc0438245010a12f48f08e91270209bc25684a902da033c2888c190dde38dc2e49287163621840ff8f99299617a4003803311461f4479f85831e85151e9c080bb010e091404291e11d2208c476b84a90ad2277406b84eb0a8e443a2b4c087010a3a449c0826f095a12a40b680cf0a2230643778e370b924a1c2b48f8d00ea178c3c58fdf218e1e5c6f6c02b29c9178e03a87870f1648546f68381009245ec2f1861d1ffa45e486d517b80920e047ff90dd22f300ac59d4deda2fa37b48bf4f9f8462021c5268a510646107425284ad09523e7c7fdcd0b1a4e34545bf8cc314521a14334821929f13e7e77c8cbd198e32fc8bc8b668a8f3e7c8bd8ffb23322bc48cd44d59eee01547ef9107218e1efc2a34203880e027c26a82029f5340d47d48f4898b3025462c48ab8ba2) (ReplayFast.packedGroup 6 0x3f0480891a3235e43948a480db009226dc860827108063b024dbd36b052e378a4d6c131144106d636481bd199a004c1448577036a26b41c8d36b25be18141e7897711862c0466792c2836b0e44144928b036a444c7f490cf0ae2024c4cf88e9879e44ca0dac28907221b240de8ccd002e15dc1e787cb136e23a492580e313ea06d40988a3281c7036c071900691d3171c47480e906ca0dec4e349b78e5e1cc41a18b01055a25b44db8355144d0e46144928b19fa3e8c7a28f851ee20f3c1c88faa8bef564c1a785f680db42b45c88047053201b43c391f323ca0a4c2a195629ddf11748bf4ed3877a45fa512c6b91449286613a8a189d8301242c382712ac53ad67d680dd01c63faa73cc2751c1d375615f8a52811b02240464d7f841a317a1d4c4c3075230aa453c0dd00561e443ce806f0012229a592d07704ee3d4220fc41f24f10d063aa819d06810a962fa82a48ac31d3c2b0495d80d60afc5c7439b859e0bba0e0cf7521ea43dc880895d1b7103e6049856f133e0dfc2e881c1037e00aca658cab11962c943a4882501a247cc6d685f50c5622ec0f980f9008a2cea076d0b70736005400b80ec9a771afc3b748e78e1a14421c2c3851cf11cee10f88e685d71cec1754d398ebe34e2117c4ef045d10d63b484348a9b10c42a64a698c0a2182523ca470a4a29a239ac09f21cd0d0e39a834295670e0c559426584d615642a7891f04c90a9e1138525054e001c8004bfb825a2fea1a5c56706952af61bb8abc8d6715cc35946558e6e19524ecc9d91c952db600c8b6c9a731b84b344b579afe009a552c5c10b2a1b1479a4a4189c2310a117c221045d10ae69c835306aa529c0da8f0d150e29045ab928b0e66184cac7904f0a2210ac4fd8aa5190619a4007442b980e10aa5abc4a9294e06d4318841d06aa0d1c1a98b2c93df09d4836908322524232215c42b1f0d06d61aa81b48857434488a9075229106d61e78d390ed618cc902922d294e1ccc786823314a2184c25485bb049649b400a9643068e0d4c0da904f0a22301c90783bd085634ec61c800f128a2d5a215d1bd1e5e375480691ad085646da195c215042e08644f7403b800e00ec1954e2d887a38b255cc43d15713aae044820c97c702fc48f4a8b843e2a2c0f14ba79f0603748984959845225623e5c0070f951eb63d687570e9a34b23d6ccc50e923322006c031072a20bc3d68ef3001a04ca4b7caad26a50ec64b783b1077a41fa1d8d081076241644b783bf1d563d5a4b7ceb5174e3b04840906f12de3d5c81c861f17c53b06b0a83b101120f5a75ac3d11eae0ec482c9081079e41fc755cc93207139fe0048eb487630f241d883cb1ead0ec681c8fcb20fe4204578905f0c3a036c031896f076203bc53d496f974e3d5c84090391f9639fc83f863115e2417c649896e9cff0f24309908120723f2c5d38f570056036c82c90230ade39fa746d3c7243d30f67448a7e974f2e9c1e59058974f30f481c83d520fe420430e856b174e1744811496f87624162460d23712de1df446043b7a90e549c20d872f076d3a2e06e935c9d1330dc15c8cc889b3192c26c4e09840e0c447044e79848653da187d0a9061d393e8e38c931f7516a6412882f104e47943c885a89c7b1b0433b4c978c920e1a649c02f19253066966877a96530cbc19a827b16513056a6794d71cf1303e393872f0e6e3062456c5c305aa09341b4836507aa0f24456877a945b0b541b3836906d60d946048a2d0532394c71e8e510c3a0b3c64b82b91ddd28b61b4836506d6302416a87db059e36647468e890ace187483447db86ce0dac1b28c15145a303a36ac2750fb6380a16bc6d505ae4ffa131c56304c6393a081c03302053a0e75a8047211538b605f80f29c47425c8418fcd1a6a42326bbd0e920520bb488a4139821a04e26bac00700760cd269fc5d1244a487a21fd2f9087d34ee2709427190534ce14b82689a472d1c24d4b2b8ea60afc5954ceb893a2dfa527c425094e2dfa2a3c4a915690a061408002831f063c8a544b984fe293c9b5444f81ba151a0c7cc911f1645540c7894922a6159c227914f097243cc84e861d20d20a64869444fa2aa063c4a4915319223e2c0178c9321e5063e6488f8b22aa3fbc0c7915305124a2c86990f3229e024c06d844e831f43cc8aa85671fde32447c5903f005a036c649861d229e063c25c909c999b0a249934cab8ade2e9a649c61d0ace17c42a18ba699230a1c5dd4c7f8ace169c9ce921e98bf0a1c01d49fb93f63aaa61ec03500663f2a615c04b0042275a60fc27b066930663a1838727c2244a5f1c0e314f52e7630b8b9c97a70a0c4b14bcfabce49e25e1d04d19852ef6107807e973b442c899902f224a00d47414b919f4609c4856468d85121a325b0c51d0af62f8a3d4cb051a1a33e46878a730f522f5a59fc5190a2e344a58dc4d904212bfe7ae90d51a7d00de8818fdd006e43d257ec0951de52b9e3629460959753349e381fc958b1dac9834aad8aa6153c6ba9516949b48dca4a944693630e144d84435886a48124c6c1ef27312626035947892d3221c3d9894b82961142491c3250b29239e160807e914b087c5e748618b862ffa3fec00726ee1f2e00180ee81e7001c00180f28d3b0d4c34e47bfa7ea04f23c4cc331862107c61542958ba20a52385c70b1986087c585470b844e)) (q (ReplayFast.packedGroup 6 0x53940fe89bb042e0714369929501621e8205ac65b06563ea479c826f1eb63e0c7c2928b1eee11fc1bf85851bce20941b280b51ed50d961378f8525163ddc6f3882506ce3dfc31e8f7324720cdc3f08f6a865709bc7c18a0725163ddc16a803d06ca3e148368de7104a0cac1b3cf831eb616144d88f6a86cb3ddc239832b9efe0c0e0c594ba85ab3e1c75f9098859709ec556824a836b04cc0da40c98c06519c0644299957e2f6a149c0bf201d0836547853c84130d8c44b41fb8b0a1b520dac57b00b506560998c5f051d06369e683d682470634091818d17c22ce40ca8bdb2bea16fc5ef4195831a06542158ac917c22ec41b1893b127a294450e843517aa17f42df849d17be02645ec41958856381c3b58a51083a48146d7932b284e1b24a0b928716aa0ec2091cbe11762294450e8b39042e2f24722819506b61d3440d881f102e0cdc464888b0f8a1e9c42887eb024606d49338bda836b10742cd8769086a18cc5ea8641049a16ec2df891717be2d54af69481177d048e3a68a51143a085c49d893d1c5e37bc43c80a301422f6c21a8bd515b652849dd80490bae4a8c3f387810efe387c2768122831b2f8459c8a510c6210740da8347032a207c4458def031906d6318841d2b1e2cb20cacbc91c8a37c20c6d58f17b5061e5c68af682fb0cac5678a8082674b340be8e5d192205f416a81330b0a0eec2b5836906ca365c023827507b6530c1a8417d82fa04cc16a82730b0a3a7c71f861d18fd05f609983bb192205f46c98c931ca505f6648873f0e5a04cc2cd862f05aa0a642c283bb0ad60dfc1b3836906d60d9410687db18120b3c0be8d8d1b6a3664901863905c905f639f872d0266166c31783bb05aa255406d8dbb145904ce1dd82d5049a05f40c3818d0aee04cc75581950d1a4d4c3bd4195826608240fd836b06ca03a41458195078a37246fc8e3f1d3e04b40928d34831b05f472e8133851204ca0c3c17d030e252472e4187915a3aac1b2836b182905f61dd8ddd006639c416a836706ca3ca4728856f1a821f9c8f9879b11465334a5b81fc82cb15ac9fb413386d20d94364832c8207174465540e38c9652fa052c58d02c901be6ff8a8680db52c400b959280b700f40c586c50f7e303c594404f809e32447d1404f9ffe00ac86e82411ec6013c0de800b233e016c856827b222609dc06d806d203a2b1c181917f229a117407e810920ae465401e91e080db002c8cf805b215a444c13b827b1ffe036c35c802b1ec6437402781bd00de029482b80e31ae201b40b68e97156d01b688980db005601b403840e38f161e5ca7240a5855209ec02781bd24da4c7c556803d0e62062c7938ef702721ce41bc92c280df467c889827721ba09049ab82af144a3a5c4d69057007a226407b83b91ddd016e7ff800b2226467c13a80470056437406d84031a79013e7ff804f22260a1c7d1827b215a002c8cf802b01b643747b18d3d0fae0292027c00b233e3ffc0279057007a49b40c391132b2a43747b18fa301b600ac052879323ca217c69e90ad155a45340c58f272976466c8ca846f070a52f4024848700b645fa027cbbb1f46013c8a680fd04863ffc018800b233e43747b1911304ee036c05287930f2a47943f78d3d215a01bc14b8ac71ddd01be8cf911321ba47cc06d827700620a4c16585491d2e2cec036c049077245fa027cfff00620eec005919f222643747b1806d007235544b78003077e154c856817d031a45fc774858504e608441e0804f138203dc8c2809d004d01b61208031233e3e8c13b80db014a1e4c8f28d3d215a2a1493091950aca45fa005ccfd051233349458013002e00a40da800b1f463ffc88990dd1ec6036c052879323ca01b48a68f09215a3b04769406d85124a2c005806d23460bb41c8406d85124a2c0058fff19fa3e8c88980db199a00a40da8f6321ba004c361806d20aa29448279009141101b636183bb1f460d543848703066a3a140b6806d26d6181478c400b99fa0a240058f45072206d46668029002615dc7c28f710126038c361806f299a040c3c9854123e60a4c14b936b1acd038e67e800b1e8a3dc40498391036a3f042b8847f020501be23a86790c963eca005c5770d9201bca308ccd0026005c144806f1e120ef41c88029251633f44db857108fe038c1c88cfd05124a2c666801300520ef44db847f0ae206d400590cf0126040a005c289199a00a43648391036a036c1e7800b0f9605b480489f481c73f547f489a3079e401a037c6c9199a004c144857700de038c9b592df0c0a0f3c4bb88c3209e0cd2071c06f036a038c5108fe901ba23a2071c6c905120f3c3e580e326160d6450440e38f962d1c4b68353141101be1de8391051233340148013251625242bb8cfd026626dc23f80e30ffe460406d806e81c71b249b592df0c0a29441e7918112ee038c60b41339fda0bb4808406f8ae211fc1768e3504e2426a005c13300de00240058799014904ce3c6878b0f561e5c42a8132836b06d41c8c28912923334009903720420e4467e8f551f92036c9458de320ad0e4614b829926d6406a0dac1bd05123334014801700264a2c2bb8cfd077a1b240da89b7250e17dc1c88cfd09aa3d147f48fd91faa400c42782711d821f643c7807114430f3c07144d5838a3ee48d590e1217645048a88241012609c406d84d4936f) (q (ReplayFast.packedGroup 6 0x21cc2ce85a10fda17d44c1898104de0be441c947b1272110c04d87cf0bae178ca0284e3097d0dae12880ab07ce19a42f14365998a0d946c14367800e2bcc445886f083e49e465d841d1b3a0e8c1ce8eae86cb001c3858cc50bea2bcc4c189810d061a043428cbf1b3a570465d94c91d462f3c44186671092488c2e794a08577094460a800701561bbc15d8a2906ca0d9c81d8cf486cf1bbc055836504a20b5460a8c8b000e08ac15d8af3198a1c2c51483e70e8e3b5cae094c9179e0df4442861d12610d96128833f857628a460a8ef905ef10743fe42bb84a2305421e82510ffa305214dc41d0c6109465288251125e0b542e182d50156013414d82b9a93e09ca14dc2b9023e02ac6038a51187a0a6c15d82d52c2618c4507841d09de47b444387fb05ed0aee05589948573294415c8a610156331c14d8c070cee0ec409887c7045230f416a84a9141e0894a928887119219d462e808b20650ae6528829b187a586c2548a0e8537534c539425184a2087414d8e8905aa170c5288631083a02acb098a0f0c42223c410888711921ecc026862f0e8a184c603946f198e32f487186ab0d6e565c09684850d0617c214dc2d5015601349e2425185aa02ac02682510e4e4f0a128c0ab14a229f453982d5009a094453c8273280e29fa139c1330eba16cc317425181560b540268860845f10ec9c540ab85aa094414d8a5101561f1c11782b904e629e42558aa513e229fca37881b0ff629cc33591de84e70a6c528822f04a20ae4539822f0536294405587c704a20ae49748272845f0a6c52880ab0f8e0b5453082170a9a584c8318cbd095a283c2788af32aba14ac66488870b2a1ecc18f894b18b902ae055822f095a2bca117c29b14a2129c50780ab14c20b541ac8e8904a20d642e08a51197a438c096866b045e221c44188671092120c22184a3197e11142a68cc11642418c65d95a12a4d02ae14d8a5105aa094415c82bb14f212ac55289f114fe29cc3a6812d0156127c53a42bb86b229446798a7e85370d9c1ac8c15000e09441b282bb161a128c68b814d0a320d9c10f836317020494ae38af7069e1c443d78ca3101606743c1829b067d0da60a687592b8d0d9e60a800704a20d9415d8b0d1a5a51bc40f888b06ce345c24f8a29045e34321b3c36504a20aec60a8007161a34b4a37881b0f66087c0a68173025a34321b2cc15000e09446628af3094e28a43aa83652b8232ec65e926f110e220c3d988671092252ca508adb18ba0f641ce83671992438c348967b191a110ca3d877d2cb50d9e2538a29197a33143aa835916ce10fc1a78c8c86cb3054044843301dd0206099808084e712b44f8425198360db416a8251182a129c13984a718661d5c0038ad3083a1e2465784a3168257dc617427386da0b541288c15000e2b4c618875904e50b566df8a9884e7128c6168447185d09461b68a511462584c2a68a0f1e0212b43ac8c2d15a604b44c284a3185d047609989c7137a0a3a01cc28f0d8a0652014c6310c2d001600283cb000a0f4409982d504a200a40028039016a09bc001800717820d9408e827300aa092c2a98ee902fe12a406284ad02360e841b3910121ea440c86285a31a910d9e54a8d5d084a35621b2c02917820944002826f0006001c254861685ab09bca59800484e702d40214271894a119a128c505000902d613780050006064c00283cb016a45cc137800529663ef405a915d214a3fd40198395104a47cc6a090d6816b09bc0028003032602d41398fce823b09bc802800481ef203c5d440b584e600a4853861d210a17442e9909f006632aa014c00504de2eea002c005016a00a401980f704a209c4139811d0c3a35247ac429f865a10ac1984271800a09447b280f7005202d408e8de7104a47cc6a08f6e84a3001413b8271016a00a407b80db006642f46f3882f0f3a539484340f7816a001413780f704ee09c45038251203200f498f89fb08e60c0c85a4251871e047c23f918f065627ea07bc0b5000a03dc50382511ea611fc23a89fb06563ec2128c26f007a4c7c4fd847306063ec207bc0b5000a09bc1398a0701ee3d1c01e931f13f611cc1818f6081ef11fc23a89fb06563d8205ac00504de02d413b8271251642aa05ac00504de02d4139928b1ebd02d6137928b1f4100a601480051e8609cc79b40299fa600160028fe7000a4254014826f25164a4c1b291451bce20a490a882f0f3a20948f9856f008e08fc7378e73005e0dfc86692730fc217446d68d4903fa2cec19b86d3053e09443a480f711621f4431f863905d243ba002c02904de4a2c949836504ea2364412882f23e61e7405a8fa9263e425c16a906d06d2420c71189ef000a12cc93987e11b5a186406c8e4925e502d601482751f9a0d9c16a802904de4a2c949836511b220bc3ce882504ea425c176908906d203fc05a92390916420a1b3c02904de4a2c949836511b220bc3ce882504ea41b41b3909301fe0da6017837f21062cec03394e486cf0cac503400d838a00321b2c029140e0d947d4847f08ea0b5419580b486cb00a4503826f007a4c7c16a8473060602d68399138805309bc503928b1eee02d47c3931f1f5200a423a8f7f0657192c27d40299f0a3e0c13780b51f0e52c48368029263e3ea49458f770ad6379c412882f105247cc3ce92151ed634d43f08d491b5a) (ReplayFast.packedGroup 6 0x1d7415f8a7f275e28241a6809b099a3c3a113c0df00322f6c3ae8be117923b241a68bc5099a2f5a094c75d14a2037c00c83db0eba294478283f3044e0afc53f812914850fce5308cc918ba0894094c1291e1d0f6e50e8bdb17c22efc112812917ad0d9e8b6804c845f0f3c91640df809a1da49c9409b9baa323200cc09b01be08bc00c85bf016d006606f809b07e616fc06f8733045e00641ed834706a60e541618b8119462ff41b343f3845e006406f809b14fe2f8416185bf1a5908be06f809b045e1b245ba422f803229440d08089009a02fc73a82130f5a001c3fe90b11d22107438581c3045e14bc443888f0ff620841b98af307e64d5c3988345059a59321f9d449191906860d08cc8845f070c109812309e60682109c0611671070e5c58bda834334b41608be0824740ec6614019809a048c528808906aa0d6400c8bc9198a2d9c1a78c8d21622e2c65e8755087d0066091804d26ae048c52881a1009a037c306860f0c1200642538bdb13d2290439c41a1824629441aa835901be01840e18a51000e0b045868125009a18243068019094e2e2c39c8759069e13840d08ca28387084c091c35501be026c02680b70c0a16bc2dc89cd2171037e5ef81c30246294453e82bf01bd070e5ef804d045e294405f80891a5639d41608cc724a60d1c21e8433038508be0268a7d05860afc6958cc713961dac1a383531a4e3ed420e922c813701341178bdf013629f416182bf1a562b14663409b845e026c0268007017e000c73a83e785aa2e0a117c09b045e001c00183e707e6129c201813d088d01860308b80888f14442238b7f16f230e40968b24888f14440928b25001e30e44a24403800e29440268b0d058248d457943f3800e000c832804c87cf129c11780071592000c02680bf1cea2ce410a8be114a22f6c27982130c1e27a45eb8def024e221492a92f3178a0d1c764422f809a08bc5f0813b07b7287405b8bdd0e660d4c1a3874915922ce45e2821d0a022f5a117c22f016e1ccc1a98347072a0b0c6968b0d1702328c10e836786ce13d468643678e662c34092941d28220d9c63943958e6629ec53f8a09121e294a1b3c2cd1e9908be09d804c8137026c11782598eba18ba117c09b04260d5405b4213a6ae013204dc04d0c0a026c091cd2b17be0b0406fc355198d026e026860d0c12368430786050e620d545b680b7177613841ac800701360b6c5c58eeb00de2d9a04dc53324a101be7758598809b026c1aa804d01be09645288a7f186e0ad45f0404d809a037c12c809b14a20d4c03794852b9e248c1a3821314fe2e146948ca7033a4ef43018d05084230e4576852a80df026c12c85c300dd013606f8259013610ac5888923009a170c54340df84b2026c215876b045e048c06f8353156a073c026938b083a0adea24834715d1073e1a98ab5064a17044bc834717a20adc57440df824608bc29286ef04b2026c11080df06a6073c19285c112f20d1c5e88b5f0cb61b4ca1d8e31001d073e12c809b01be0d4c11781230ed601345c1938b0cca10745e7859b00dd037e04d8259045e048c1b3812509e6557485f80df039d0d9e5288353141257d453e83250b8225e41a38bd1056e294a091c22f04b2294404d835306ce048caf48a088247096404d83530dde048c1ca822f06ce0ad4b158c2c86cf026c12c842b06ce2b221cac09b06a62d0415a8b38845f0f6c11784a707290f6e12c809b06a61bbc2158a5107b60f9616a8a0887b708bc04d825908560d4c37783db056a0b545a043db8dde0f0616a8b38872b09645288394845f096404d842b14a20d4c1178b0b16fe279c09283c1290a0c942e08979068e07dc5e88ca1027a0f6c3f182cd2bb2342a1edcca118e238ac74343c181360964117835316fe10ac37782d4845f096404d876b2b9e013411743bb901e589c5af439594f22f6c15a8c3086cf026c12c842b14a22b4c15a89f0856f196c43a42598136096415b8a7b23162f741b38d2d077634941ca835317010eeeae7932b1a560c5c1a3915a872b085c27983951a561ccca428325161a07dc1a3812519465044b4982cd0fc631ca1cac4f30e96085c332834719461b4c0ce83e528910d9e1aa809a856f026c15b836707230d5461b4367856e096451882c31762026c1b3835316810d9e1b3836b868e30421b3ce931862573c9958c35062e203c60142b784b2026c15e82b7143a0d9c504834706aa294c53f836b064a0c5c53e880f14850dae9958a792892187c37e436786a6026a19fc3d90ef9096619f809b06aa096219fc09b06ce0d4c19f436786a6522c0038ab516f22e0c1aa8b850cc604f433b8365825a0ec219fc3f316710b560de813d04a20aea12cc1bd000e026c1a3813d04a209646168d0d056e2f5ca4582bb980e19dc1d84259800e04f404d823705760ec460394851dc219ac12c8d2d056e30da15dc09b046e19dc65a948516ea3b8482a8267016a0962128c1bd024a287c582409b84a20cfc04d40ef814e3be4031841d01dd02e604d82510ad1026e1288c15013602ae044843d01dd026e1288c15000e2bcc6628c1b057602ac1f382d5009a28a41b388cd06ca188c04d92b718b9026e60d8251198a305400380ab14521c2c16a804d07ce0aec1b388cd06ca188ca64888310920dac36b8cbf1b3a32ec56d839d294202e48f386810e2e)))) (q (q (ReplayFast.packedGroup 6 0x1bc0658bf5033e06b66388a7916fe349c5a58ca0833f0064026802711720d1c1aa819f0353290c6398c5b18ee3a4c5a8419f819601bc00c804d004e22e41a3835517ea058c99c841282c7006408c8fb48197009c1aa8347265601bc1ca80cb161a2c445748ab51d262c2a065c02706aa013499580191172032c5a88b8516fe052caf78b788197009c1aa804d068e0e5499580191172032c6398c5b18e23a4c63b40cb804e0d540268347072a4cac00c88b90296032c6508125059e0354740943d1bf5032e0998027249207e40fb8355265601bc09e812503ae30e482340c398ba0b146394077893e330a013c06f1f2e01340d887310c1e084c013834d02fa055409280770186298462e8cbb01960d840a5851b0166018c0b794590f5e065c0cf8849068a33040ad9237067d030e03b8027069e1eb41a6815500de3e5c16281ad2b8d01de013834f0f5a0d340aa806f04263e5c53d8cc518e6032cb0f814b00c627dc40d402780de084c02681b10c1218347cb8019004e018c03b824d050a030c6628c73239a052c6958da10f5a4e42061c06f1f2e030c10e804d0362009c03b824d0426183c14b82c518ba323465d8361029606a4167851b0166055417d8359100e200c7d7885103e620340ad81a50fea4fa2061c02700c601bc7cb8a7b14c206b40f240278426009c06581d880ef013415580c3015e06c41c687370032018c1458247048a246c44c8077045e117c0b1422f80de084c02681b10c1e17b47cb8c6d167e08bc8b48441094e079462e8c8d198e33043a79588845f29ec6398ca31a3e345c10e8f6c84270134a00801883630064026940100de3e5c02681b1042629ec5308a4314a6087c11792ce842701bc10983591f5e06c47cb804d052e087411c82c518ba3234167825f049a0bec403880310a220349f4944305531fd499c827d82b632ea12fc2ad009908e60268cc518e6328c468822f859e206c4028227a8160bea109c1b100de3e5c0aa835b024a076410982c518e6328c0a5819d059e035425b87152c3d084e099812518ba32340a582cf169603546638dfb1d021d6c48141d982aa01bc0be8f9714f629840d68a4314a6383496741b180de3e5c026834d055e4ce4156817d02aa02bc12681b1019629ec53081ad148629c41ae92cf0a36206c40f81f3100a067c17d8a7703870b3437541b184fa00620d6c019009a052c0a68a43206229d2065c02702aa06b40378f97058a049400c804d267250046808c730a36052c06a8ca3069e04f406541ad804e05540378019009a06b40d48c8d2abe4a6c12381b104be399a0d6c0cb004e05541a78c8d035301bc7cb81250032013499c94011976582462e40cb80de3e5c0138155024a032a0acc24505c105565c084e91411032e0658fae804f0134832835906a605547d7802702b2032e0ba866b01950566037804d20ca0d4c0aa8f97025a05d2065c0191e960ec433b904b0b8a41249668c932081009e1ac8019004e0a3c6c38245009a38f40d640278266013400c806f20ca009c1228925297609740d489e3141a0d4c13f824704be096c126835903b2077c06589dd02b217746a18c0b03850566037856302b2196434781c394aa06de603840082b304cc64b8676804f04cc12e82a9048a278c0ec802682ab013400c8359175e170c9668677180e45d48af8f9b192645da05bc13304522d72037c0190116013400c806f095a02dc2188a690b860a3c12d825d294e181415c8245124a2c840108159123a4b3433b8c0702aa144448881b7149a4b0a0aac50d02aa139c8ce8e4f239102de00c937300df001c00c826f009a0a5c03780b703124b3425486170882070c7c890a322ae1fdc29f41c384ba3fca0bac09b1a1904ae1628c8a816f4ce4026409b9ece29ca037c04d2672001c026806f16320064123891f0ab24b342548441013609fc155409bac7e0974147406f81160062018c4a11985006600c809b025608e40378007016e0d4c1a38355046649243939061045e089c0e1880f0cca05d49bd936f247212ec67e928b0a4e45dc8ba83b121b23fdc4a7915f0b4600c46a441c38256026c0378007016e08cc924872706aa0d1c00c822f044e203c0ba937b0a4e2402037c3c1000608e4095809b009a4ce422080bf1cea371c10981c305b601bc27891a48783000c11c812b01360064350804d07820d4c1a3835524a64ce430b8b2d1f22089c332827722d64c2c8b343c181361f2c05b42398256026c026932b016e08e4716412b813604ac05b800700321a8419a412b8782000c0959235009904ae00c86a1078204ac1aa835307c904ae04d812b07820b0cb41809b00321a84377835305aa2e021e0c12b013600640038319068e0d540ba8227101e08be65182c314a5089e53f82c31a5905d663982c3148504ae04d80190256001c05b835506320d1c5f08bbf101e2f12095c0190d420cd400c86a106aa0d4c1e04129aa8e05d204dc09b0ed60134302862f01361dac117804c81370d9c11380df003204a45288f0507b62984112875d199204ac04d834d02465782095c75d19921b4c5288f0514c208943ae8cc90e4e1d1430986a11e1e322c7df86b71c8254944f2859b04ee1c743428887110632fc43388490c6205a4252841d0862116457995991c9a32ec22181ef02560ffc24083f38b9e32aa1edca511e0a) (ReplayFast.packedGroup 6 0xd3c0038c5b16a2029c56f402782c6009c06981550dde00c2013c16301a6009a072c12914a5034e00c804d01a6037e12d924a81a7034c0f1841d02c606dc0f281d9009a181400c85c305722fd406f81231e5a06b2069c019009a29a40f1841d02c607640698cc71886349a069c1630c2607940db81e3083a034c3a980e516fe583c58540e59dfa078a069c17d003209bc026829715e62d9c4c08983191a298466182c906be067437885150ea24c843f988770142036c06980a302421dfc0a480e4836f00649b981e502c60064026924b04b609340ec8605069e295419782af0402170c590834507a2591c0db41e5809a0064037815903c9078e0f1863083cb0d9c0b1875d06b5078e2e1801883b301345d78018804f0d6c0138019009a056613d824702b1067e25482d481af1bbc64586651d3a0b1453e40d589521dba018c0d7069e067c06b816301aa00c400c804d191a329452982190ea63b34162881b1946232430282b904e6166c33f86a90cd232720cfc0d702c603540188019009a001c1a78c8d194a2ba40cf88df1941067e3a980ee81af058c06a8031003201346648ca71a5e0864766881b100a035c7d78ea9033e096c63b40d7809a058c664801924964cec126825b040231dc8e683e116220b34037834505061c9498340d58062058c00c804d01aa035c653819f175e3eba0cfc04d02c6332410c8a51000e4d5c7548d2d16221cc412692cf0296206c3d9880503c60bec03182cd1d220d1206bc163003201345d780d7069e001c6468ca315d21d5c61d41458ce219bc5f140d7809a00645d7816301ae0d3c6468129858a328a06bc34f14a503560e78c5b069e31da018c163003201340ec803101aa073c5d780c31486029c0038ade814f03540e78163009a00645d780c3148631746398757014d03560b18019009a035c0b680d518ea0cbc094819f004d04a60b18c5d0ea6029e0b18c5d009a029c0778063216231c206ac125042a00640268a9f04b6079406a81291b560b340a28ecd103608be3fd82ee828b013469582c50eae29f405380ef00c642c46934129824a04a4695869b1a3104a610a8019009a242c7668d1719f6207c162888b14ea107c46f8d1481ab0064026825b02c6331406a8ea914c1035600c804d153e32ec28d825b024a08540ce833701aa05140a68cbf0d3e36ac91c849b073a2104426884b0f66495409440d782c6035c57981b118b9035e0b18019009a035c56f825b03ca3aa47cb41e584b624b430282b904e616f434c40d782c6006402680070362290c63a80c30c0a0ae4139859b0cfe473a018c16301ae08bc018809b842e086404d403182c608bc0a982cf033a013414b825f0062026c53e86871b163b34a528ab103de207c40b824d0e321b6c428880b286229dc19c8a710fea0ffc92582ad083a185c1c6843882a7294400381e481372bcc0038a60806306740b1822f04be0b3c0268297019e00c440f8817096e214440581ef0672510c19e87f50e2e1c6499c82fd049a492c15682ab071a080404d82c504f9026e68f8d0115c2185c1ff4031819e0b3c0ce8163045e097ca17823903e2054c04d881110a20a0401888231d9a349c58784a11a3100c60b1801904de013414b8af3198e32fca52824d286232ec14287230ea200c2142c5f30bf20b243f88254850304cc167942f02c6006402687110e2e1b341b982fd197e093449682810c0a1d7415c85bd0a410a06026824d286232ec00c826f052e3314a99884081370b3c0ce804d28860cf4388871706e60bf46638cc1049a492c15682ab071a33141008ae101364f44661425f859e058c0268297100e200c4008851101a205c19c9443067a1fd4388871926720dcc5798cbb000e29840ad80b3198a0ffc302841d12ed08be167819d024a052c25b822f0473362c17f8cc70e26587a06bc2cf033a058c00c80d700de165401381e5042a04940a5822f05fe1c5c3d8422f859e200c3fc82ee83cb0b3c0ce804d15e62c3410c92cf1036205c402880b067a1c5c754824d05f9035e09982f902c60064026832901ae079411786051f2e00ec1408ea8845f04cc00c832903ca058c02693bd1f2e00ec1408dd683cb058c00c804d0ce219bc48d8be3277a3e5a06bc133059e0be40ce8163009a04940a584b703ca08bc38186710cde035a117c04d00322ebc10a85c5042608bc06a87151c2a38441b9861d198908be53092cf14f5084e09980890075079600c83290279076619b816306b5073e00c804d063e50020d8c019063a01ba0b1c019009a22e41a381b102c60d4ca45835505aa06a65a88b8316be203c5c241638032013445c834706a60d540d881a902c60c940e78a7f194e34bc63b8b4b1709073e0d88019009a22e40e781d785aa2d420e7c1b107760f9a0b1c1b103520d541a9804d068e006445c80272656184c5d78163035906c600c832300dd06a61aa804d00320d1c45c8bf51622573c1928b0b039e009a0cfc6052789058e00c804d1172058c63a8c772bea2d420b1c163194a34bc5c18c832d25058e00c804d256e0d5c20e86051741032e0268027039a0062013c02706a6009c9958019009a22e4037834706aa032c3b38bf5035a06a400c804d004e22e4995834701961d9c037835517ea06b40b1841328c650c41268c6906ad032e0138355009a0d1c99580191172)) (q (ReplayFast.packedGroup 6 0xf3c1dc83d11d863a9c75e8d9f15e2398a140c3bb07720a041ab803307823b7c1c3847f08f23a8470a820b1e410f062b88c4f006649dc412882b0ee621fc63e8ecb078231e476a43c18a2e145426185331a390eee1dc8033079e0f4476d8f2b1b6249dc913836085030d5c0198cd11e2a49dc412877305020ee4768428198fa0d8478883d31b4d0266263809882a7054c14092cb092a131406643a9803223da1c6c8e111b623d42b8847f07190e5628b8515121211e443e438d87be20f47134387803e0dce9138c7c856b25c45e682b518450d9e0199276816b159c05a94de86c3146c28c8c6486af006473e41d18a2a330c28c81d0868b15cc36085c6809b4154384804c810b021433b433f9df648aa19ec22316550cee2df843127550bbe1de83c90192327a160c71d1b05089e2cd8004807330b499c8039000e000c52890b1131600e40038003216229446858d0d05de089c16082dc8673104458f42ef80722f5a0a2d46112c502fe17d893e807330b43e4808905de17141778c2d007209ec05f893526ad02fe1778c2d044e0db40a280bf048e247c326864905fb3a44961403985de02242e2803885f709445bc42ef800e089c61688df05f6093412d82ef000e294425786bb13163be2177c2ef163d0bee7548c2c85df31ec8e68d5885c3033437081ba844f30b465e80bf046e02240754085810a1d7411342db9aa2179a099c133075100ee099803a80b704cc02d42c982662e6a15cc13309b10ab60998c0e855704cca8a42a9826635d214dc13316c10a4e0998c2a851704cc7e3428582663c7a140c1331abd075609981d484fb04cc71d42738266102a12fc13313b108e60998d8e844f04cc78c421982662b92108c1330d6507960998e4a809704cc02541178266045a0f1c13308d50766099848883af04cc2af41cf826619820ddc133037507360998880838704cc38241b78266391a0d8c1330ca906b60998c1c82ff04cc0bf41a582662b8a0c8c133070d05d609989da82df04cc4eb4163826627520aac1330321054e09989d0825704cc32341298266273a091c1331729046609989c8822b04cc4e340e58266045206fc1330dbd034e0998764819b04cc3a140cb82660842053ca0917062ddc6698b7e813304cc58d40798266122401080cc80ef2bcc0358bc880df0854a56404d82663a143819054806303040794027844208545bf40198062009c0b18019009a01dc04c8cc7014e01bc53080bf12fa39d2037c03102c6026466381cf18ba0134013834d191a0b3c0378af300ee089c01881630032026466381cf18ba0134013834d191a0b3c03c8cc90da62ebc6628297100e200c428880d28860aa419d40c38232317204cc163006201e46648027013231741a6880f1919026603b8019009a096c15640778062009c0b18019009a181430780cb00ee331c0728a5f013101de0b1803100f233240268027069a323436986050f5a17b40e7806f18ba2bcc0a59439197e32f4af780768133058c018807901a6330c0b18031009a0064013860501961a840728a6119921cc41a68c8d0da60d7c3078cbb198a17b44c189810256203c061825b0362497c7588f97132202646608cbf034a33dc65e82cd28e20dd419e40d382c600c40268019004e181406580e514c201e4664834d191a1b4c4a98cbc8063009c1ac804d01a6006406f80d30032170c06981290ed2009c1a680310242048c0694129809a034c98380190b86034a091c29b1df104866938f9d18e1034e026801902c6009c06580e502ea00c4026801902c6009c06580e51fe2034c7cb821f252e592476640d785f20cba069c04d0032058c0138031019603940d8812110361fec03c8faf01ae048c06980c28247058c018804d0032009c06580e500f23ebc06b812110361fec0d88a4301a7034c1784121804e0d6400c8027019606c40268163006203943d68373044629f47d78a43101e0d3452940e5817e0a1c73a4031804e006402681cd03b200c4037802702c63e5ca3783591f5d029e0138019009a2ebc0654031803201340188baf00de009c0b18019009a07347cb40318062206c3fd80270032013405381d9039a058c0ba812d0cd60bcc069c027059e0d3407240a7806201e410f814b10361ecc0698d290eb2344440f888b10361ecc00c804d24de029c20e8af481a7052c00c804d1a2229a4053c02702c601347d780bf1cea018c096816e80f30d64013406f80320ca40374031839e058c00c804d0062290c5d780c28063009c00c804d14a202fc73a82870195009e0b1803100f2009c0e78b5118ba31dc3e080a700f2009c0e78b51042a00c463b881b103e1fec3e280d318b60494635866b28ba0bcc0e18c6e81a71f140188079004e073c63b8b51014e067442c8c6a804f01e40188027000e00640268ea904b6075a053c079004e001c00c804d05262b7a03cc02714a2058c01887ad000e01e455a8af31622026cb0f81531036207c57487fb0f8a0944582866b28ba0bcc0e18b0880f3058c0538b67042a00c40a5802700320134092835b1b8201e2053c02714a2058c01887ad043e0dcc40d8805009a00641ad8079a6ae3aa4398824d05f60b341a280791d2100c60538163004e0d3c3778031000e29440268ab517022d9c5af821f259e0b3c40d880505f6093475440a7809a00640138293004e) (q (ReplayFast.packedGroup 6 0x294450482b51706006421083a900c60eec59c85c3076e0a3c441824d0fd619045d78b4087772944504806b08562ad21d4c3a5064e294450482b50842089400c929f02ce22241db83a916710ede1d282b514a228241128b83124618845c243a9803209bc702823300063dd2193c3a5056a29445048b83064e0c6c1928ab516a22ce403583a914a2282411280190c0a180c5a08b77018e10849cb929e8753294450483a517060c9459c8327156a01ac18d8b5102960ad4a3c87b502ce089400c83a9253e15345bb43a9970616fc1d2841d27550e961d28b770a9a2e0a1d2ca5114120ad42108ef916cd0ad65bf84a71705000615a8b83294e0c8c2528b7b0d0a2e043a783a5000e2824112842506aa2e149c488fd068e1c9c3948b5116be500c369800116810e96a5383231702001c504888b08c24cac5bf421f843e00649ad881f11162dfc61c932085832e0c3099171058105e60bc8b3926560c5c1a381a882f32e0c035817916f10c4e527830596ea2822161c32706360c9455a8b51167201ac8ff42b5a7422dfa131c2b5146e288a12fc46715aa48da0f6d31b0ae61d746bc41e58d96302c34a8efe809703341da804a82df2bac357411784be07940b784dd092a134a089c3b509b6116c2bc40bf858610943a8806b131a51ca03cc079017e52e498c40bf803201e40038359027a033c38686ef017e03b417d8055206e407c7e190290ade17fa05fc34f247101e61d4870d0e1219341ac83a5069e378491c82e91e9e008408b8079060a012c00c80ed017d01e6326834f05d2005c08983a90af6092ca0083130c9a1c241d2857b069e0ba400b824b076e045c00e835506b20ea438184bb137a0c3413f856303e2181c03c83bb0b1e08f208bc64d069e0ba400b811300421c347a78de1074a0ea438486ef079a0f4c08b82350af6092c1db826306260c340f8804b0c0e00640f64313855a0c4a1e9c34f1bc20ea41e68b1929660ea41a783cd1bc2022c58c43cd863a01b21ddc53b04790ede346852287530d3c71543a58c9a0d3c1748017108908260e2902e8003000410443958002542a07cc00101f10e3600088bc870f000467743738002577a1abc0010f7507ce00081f2850300043c1422d8002224a0f8c7090e060332014c41d005107b62208b9c83d3283480a41d1808e16142d441b3826e02da0afc9bf043103b659881b3164d02d628f8cc280e3160c84740099c120abc0524001875207c4004800111ce03b2004c0010502145400c8b7f0012071473540098032057c6f9400182be03b432d871f0a2e07a428c85150002347468a81af03c208b40e884a32a22349a000c5170a2a347420783a9086213840de8071050203b432d87210e36146428a85030002345400c8d251a520eac0048ef50c4e15ac6274009850201c4019851b0a3215bc93b8c4f104a3bcc05a8eca8003140c20783a9086213840de815f050201c4019851b0a32101426180010ade49dc41287731de600241d28e0108a63b42000c15f00e20e3c076865b00021c8438d87150a2a385476f849906ae355c6ad862511661bda0afc0ed03da0e1c0af837315ae192c64d92ba86e703b40f6864b10b64aea0f6c38706e6057c08f83a901da146c28a883519fe342c0f6838d0e02137c10083b9290e106a1c6c11f02be0dcc1c385151a1607b428d8cff106a0ea428883b9076d07b628a80ed0cb61c6c0f681e90e2a54d466c8d292b4e2dfa1c3c5170a2a34741b9c3a903e3146c28c842f093a33ea0afc3a902be10bc0af851b0a3207c409e84a119f507c6076815f06b212a46a1906682bf146c28a8cff106a0ea407685170a2a101c204840502be07c4a5a947b190107c641a811f01da196c38f81e903e21c5428a8c7128f6133c2688191035a349cac58b0a82bf0ea4204840701da057ca5a84cf09a2047c076865b03d21c5428a8191035a349cb028b0a82bf0ea42028835023e03b432d81e90e2a14540af849b0d26349cb0284a51615057e28a811f106a03b432d81e90e2a057c58596050946349a1b0cde10c9a0d3c44640b580120f32038c0ed016a0e5405a8361071a0eac75383db050201c41c381bd1d6e128c07685170a2a0f441e78373106e21fc33b86ef09f10e361c6840e872b542474a438d893a0d821c3cdfd093a03b428a8b7f038a239c75b436187b620d428d8519085e33ea05ac3c307b501c607680b505020ee40768071263a3a9a038c0ed00e202d698e88f480e302d41c3807107a6367a038c38701da00ac024836110761e4473180db00e209bc98f40b5870e0e347618ebd18fa1dcc44d85831d7a03b425d80b51cc50e361c38ebd18fa1dcc44d85831b3e319c7614387a63a03b21b9cc7d06c236c21abc3731c510a0600c8dc481db0a041e180ed1ba20d5c2b8838701da37946ec847909ee21fc642424994a200e414b8248870f03b46e8838d1b7a03b401a835708fe0a041dc8dd3070e0f3c6ef438d81da082c6e5428191c203b6140835711ba03b447886f5072a23d41c688f90afa4c8a1c6c6f50a2a11f457d887f115253a447540ed85020d5c46e83bb11aa146c1ee838d11ea03b41d988db0792234ca9188f3106620fa1c6c3bb11aa0e3c1c68da305da23b21eec28106ae23741dd88d511f204446d243bb87760f6e96688f48783127468343bb80660f72140c2810786) (ReplayFast.packedGroup 6 0x15ec1b083a9055a44b402d8021003a0434085901508da0a3c719912f03ba0d645448707027a06144df41dd8cf619dc32484a303ba06421d7d10b08fe11d489a912d065643ea1d4c141027e0d6482743a58f0a23621bec32b225a54248978471259a0d5e7f1910b226634d48644209823e082419fd509225d0cee896913501fe0f547be910b006a0dfc1de91191fc6484c024882516764322193c6f522650c4e59992cb15fd0c3e153817716dd0c2e33b818c860b00ac2b3844e845b1a04367865d0e8e08b47324301935227ca042c27f0109021e1aa8676810b4ca42c6805d04d60c2c9b591fb0422021430280868423006402140858b1a0844042420984123f8a161c6a1180241143318d05084234a2160c3c90c610ad600c8b6a806300c458742938e66000a133c8632a41093e92f8eb083530064813418d8cd60ec20bcc267000905a690b83af0b260c3a063c14d2a3500c63b4843b245a2b4c0638769087629449168ad3003227c4111836d2c26370c40b87eb103623243ee875300622b4c00c824d158e03243208b028063166cb098ac9003200c456f824f04f100c62cd86a12c2605a4647867f006105a60b495c5160d031e52889f10032088c350836d2c26370c40b87eb159210ec3b4862d1bd239842f68b0311ae031c1268adf191e05a4053cb0707f22c12018c59b0d5d009e10a953a8003006401886a1031a2dec0008b39004e29445048179156a01ac10e93690f66206c6e18b670352029c10fc6030862230a0d4c0190062009c5288a0902f22ad410e818d16f6000459c806b26d21ecc40d8dc316ce1ebc434948908861edc466814d0d0a272c5a0836301622de41ab95d3088a065c5c2841716f905e6013803100022ce40c68b7b0d0a2944504817916ce12a45bf801905ba10741128b2b0b3618c20bcc42b004f00c43508001167245c45c0818d16f61a146c188cd1116009c50491d108c2087c55a4027970200c40c68b7b0d0a1a840008b3922e2360c4678821004e2d9c466886f111623140038ab5291202240bc8b7f24f21074161918682f300c43a7818d16f61a14044843d16f2494c2228b4116fa0d8c2fa8975045a2e14369834716bd009e00c88ff122a06a2000c18d16f600c400c800116ce009c5bf817917020b4425a81a9856a28220bcc00116ce00c40c68b7b0d0a009c5bf82a7003253e43a9837710362324357859b05ba107432d92d709c223bc19f8b84804f00045b38547006206345bd8019170e2de2000c0310d4205e41aa80010eda0d1caea81a8800305e41aa8b8514a206345bd80310d42000455a868516fe009c1be8c3f230d05e60c68b7b00621a840008ab50d0a282410e817917021dac2e1829316a222741aa8b7f170a0df44b38028852728240bc8b810b861dac01886a100022ad44b3961316fe00a495b417980621a840008ab5043a06345bd868502f22dfc212837d06aa2e1210fc4a916fd06360188019031a282424e8b7f043e2d9c2528ab50d4a0b4496b841d08422e045bb83ab1fa20b041498b5085830eac301869f28f613ac54684cf0eba0332149c18d141212745bf821f16ce00c400c84a5156a0ddc40d88c90f664b5c763814b1e262edc23e8b78843f00c424e8b7f0ea2063450486a1043e1dac1498001156a259c5bb84212c3a220c3f5831300320c5c45c8ad51d662d02149c21f0ed612745bf818d141200c4350801916720b0455a806b014e180c21883ab16d23f445a0830116a21a7ca3d80cd099e0a4a180c6871d8e052c1278300858310ac10fc21f094a2ad210fcb81093a2dfc0c68a090062087c05f8b38843f00c424e8b7f031a2824212927911061fac1898019062e22e456a941b168105e601886a106aa05e20c6ca51058206343948d9d093a461a0c6c2c1083a00c45288b810e9e001c55a80890d42006424e8b7f004e461c1d5821f167230fc5b392d706ee206c94c8b5128f62de4275813d0cd204b422d83b1298a063210fc2c114a212748c38d9d0e6210740188007156a2dfc0138b810e9e0224182852d09c213245b3821f0e56196c38743058032223c410837716ce0b0e11b926a858300c45288b81000e2ad43508019058612745bf9279110e2324182832716720b042b04327800e2ad401880190d4a2d9caea8313a56e2d42182c007156a00c400c849d16fe1a945b382c314a22e0435087290ec236745c28b7720e22ce495b866516a20c5c90b964722090b0e0038ab5006222ec445927919d500c61618a0900620ad60038ab480630c9c5c0803116ce0e945c14031858628241828327056a14945c18325046e0c4c20e8031230d0c4e1938b81056a0c145c1831b16a2052c3aa8f1b025a2de2161c305056a0c9c5c087551706109416882c316cd0c161898b6706762ad41938b81056a00641828b51122a206c436814b17064b5c01184a316f22dec238897286272e0c5ba8a0916f20ad41938b81084a0c145a8833b156a1d544b4926e860b0ea45c1832717020c4c1d48b83060a0ad41938b810a4a0cec55a8027299222240b388870f660ea41db8b3900d61a8c0f79478876f0ad41938b8117060064a4588b914122d0423085f511061fac46b824d13c10ea619d8b6717062ad41938b81074b128c5bc8b7b029a00640968022867712b45c1432797060e941938b770c060cea193c327074a))))) (q (q (q (ReplayFast.packedGroup 6 0x98633b8cf11ab60984553436d86b206ac0d786770cca45da0d7c135026e12a4114800702c603144dc8bc6835706bc0d9818906b219dc0d583a506da12a40038d5919ae2a442528d02874b06bc0d9818906b219dc0d5826f02da0e941d683af0dea3baa1d7d1611f3645d47fb804900562bc403982dd0f22228471243ad800e299466d82250cca12947cd8ff719aa037455d43a583560db633591611f3645d47fb8af1220906be0c483590cee12a4003836d035e33745378cf1094a0bae334822519ca3e6c6258aba835f0db40c483590cee12a400381af1ab62a9c25282618cd235a420083f8835f0d6405b800712f63be205bc1b302f601ec1758359026a04dc2548229000e03140d680b7138a06bc1308df7112a0e9416e8bb314890e9644a92d705ba3114272436d86b234ba0d9c4a505d605ec09a813700be06cc85442eb831206ac14741b3818a06ca0d5c5c50b86166c09a81370952001c0bd818b079e12941de807b06b20ea41a981ab05d622545498ce1165e33b433584ef11f6266434286a714c655ca175c05b08ca44120d5c135026e08a4062816280f701ec0d541c985d60722124c2491e3903262e180c8842b00bc73c409b842a026a1abc7570e75077652881dc86931b245e942f3864a41aa15cc2411a7d0ade2b59548840708dc6e641eb86da2af20e4c3ad043105ce0e78202822727b485040db840e0ae2022c75925c2223c410812709e2086c29293cf177a036c44388850f6649540b981eb039100c600c804502262c2c01883af15e500c6179823700620d4c00081131616011415b8b108063044c5858031083a1b6467342f3868e2ba40228b1102262c2c0188b7128920d4c0004113894e02ae0538001008a0b52053c0a706a62bca053c0a7015627c2053c4a7161e00640534045808a044c1aa833502df0d6403ac001027a0d5a022c07506aa0d640008031161a2bcc3ab801926be207c445804516162dc4509404582260bcc1ac800100ea09bc02240a7893a029a022cb0f13e20d5404d8af300622c3400c9103008a186c5578b04808b0d5457986ef00622c3400c805b074a10bc87a8b030ade05bc314804506a101d606782f304de00640448f7500ea1e2c3cb8fdd1bda4312179c34905e610f41db42f382260d5419789f102262c3c1aa8af300622c3400c835900024d7c40b87eb10361fec58282510cd20fe41798b07059a33dc6d5941b15a50ede1aa8af300320d64000897516121554582434986aa2bcc00c8b0b06ee207c44583590226000458786e31609044e089834f15d1044e25383591616000410d819d00622c343aa8019160a13c412895f110ee495420e8b7119d2206404480c106ee48fc579403180620d540188113161608ec58884a70876127458793ad160e301c16a84e10d0a000448683491b0a1b42089c03106a629444f88225162200c40009475217e220c442880b24aa0d1c574887529220bb4979403195e600c45858759022629444f8801906ee207c44582dd2c3a107458186030c6a00c45858af300320ebe96b8b1109de2c12018caf3094e00c20b7c22300324a7c0b384288227044c2df83ae822716fc5798b0b0eb2170c5648a5113e232b440f888b02265874581411395e6170c5648a5113e22c2c5878cad103623242cd80190b6216ec0b78b4325ae044c32d84e10db905be587875d02272c2c579801902de4b5c34284e128ea25fc58381af02250ebe2e18ac90b3629444f88af304462c3c24e8a3516550e9600c83c300b50df64298d88801f39540074361825a06a21abc25103510cfe00c83d100b50cee364813a864f077c288404b880e012a181c0890c2d0ab630286010c06390c907429d94a2166c2df85d5137108b600c8f7482d705ac06541158aee04542e3420d894a128c19a42099666194c1d04023829a008a0eec6050c0655c20d1c22d0fa10436369944080df04940a58687059e2eb4037410b8032016e87d805b021a0a240d140e3807a0c0a02dc0e3041240bc02d913525162922071c10b007a038a02dd0fb00b640bc0ee820d007e0c0c08541dda1f6016c817810b128e1b2489a818b027a076e1ac8c0680b7042c02d864b0af64a2c33c86c10419016e0868f7d005a44d494581db104a1dcc02d913102160ef4176911921da046c32b90fb2a2e4244917848708cd076e00f910a821704340ed902f259a016c08541db83ba076c1e4833a83bb43ec0ee912d036a40bc238833e841343ec0da902f04120df20eec1dd205e06d487d420d821a016c89841dd83b60f2487d820906ad076e08681a3a2624b3402d410d992243ea085d131129243ea07fc58106e5016e8858f7d0b360f5c02d88d921f6209442f810b205e043432d8e6d11b220bc3c8882510be4794017859b06fe0b3478b81db21220014896823f074a011c07080ff08ee28fc665877100e602c410e81a283b748dc78b82f91c064242086d10b226a0cac896856b09f618e422a84872a120cac896810d02da082414e410d8d8a4f842bd8ae7095e509c1069379065e07dc74c410ba1f6042c0da91348217016c87d818b22163df446c882b10fe209442f803d060644b431d910b1efa00bc09e885d037a0d6487694bd041644bc1938b2303b6156c27e405b8b360f5c88583af205e00f402d913508e644b4071c30321f5016e01e931f01c6) (ReplayFast.packedGroup 6 0x344460386770a1e3e1c75a8d09085e144a0d7c02501e600e4058816303360c7463580d5197a0064111836f10361fec15d834f073632720cdc0d5197a006401c822300020dbc40f87c506ba266c4ce803105f604f416a834f193a06740f981c70292051c05080a30ee220941c992cd2051058e07980d5197a006401c822300020dbc40f80b106ba0094137899b133a1a842e28329063e00c417d813d18d640dc81a814b03e62a2c0ce819b033201a403287710ef2226c3f285ab052a385a01cc02514e600e41ac800101e602246bf801901aa32f4003803114a2343448a881b0ff6196c8ef403981e600940448d7f0cee0094079808900720a5c0b180070032129c007851105f6373a0b1cd7f14a239d433b80c10d7e073444640d586a603cc0128323064a0352079c0f306aa0d4c995800f0a22006487f40f3804a03cc61681630062001c5398cbd035e34340e0956d267233e20e0c019197a058c018800714e6088c01281af1a1a4d6c40f8851103620140798c2d2206022c7ba826f0b36159c14792cd049a096c87a8c6b06a252340248d07038221041d58cf8835f09bc00c86130b864b34880910321ea270c15b40f3804a058c018808b197a0064079881f102e222c3f581af26e63064218824d0c8233e20d7c4a91a16001c53984611a1903ce00c837701e5058e00c8cbd02c6342c01282dd083a4dcc3fe8be482c705b400c84a71a1e127468388a503b601d2079c4a91a1503be211929e804b03bc01240bf894a341a012c025094e000c079802517ae006468580bf197a1d641bb881d116e058c0d781d314a200e468685f51cea0bdc05792430ce6093411341d39a1629cc82e8be50a9a41120d7c511001e3e0205fc00301e602fc688816386b2006417140bf804a00c40b18a730ece342c07980190e9606bc05f805b0862210c67c41af97ca0a4a079c02517ae03bc018806b14e6129c0798cbd02c73b84635835506a60d1c688800f00025a4c64e40f3804a2f5c077803100d629cc2538d0b14a2343401c806306ae207445b8163044e21ac20e80f31315058e5eb80ef006201ac5398a511a1a0d5c40b87eb007200942538d0b00c60064126864119f210cc079d60127ce128c1558d0706d20002077c4ad004901fe16a8000804b2f5c03f8a5114e60064012805b0876342c077806b006210ac82e8cbc81df343c00c805b0876342c3a8843119f229444218a72804b01fc20e863100fe009420e8a5114e603bc05f84a900062f5c68780310c66166c0358cf9083a006424e83bd1a0e3de461083f70ea61d1c7bd8cbd1a22310454d40ef804a01fc21a80bf883a2944902904480ff343c686874f00fe107405f8d0b17ca262c00380c115ba58049f3803101e60aac11b800101de32f205fc4a900fe10746868d0f17ae000c01880bf0f961ea206ac00106aa0b5205fc43714e647441e0407f817e01fc00c805b087a10bc3d440bf895201fe686916f17ae342c05f800714e601fc1688cbc80ff2f5c686916f017e001c14983551a2100965eb80d51a1a45bc0d78025017e001c03f82930ec2344205fcd0b1a1e006401880bf04421be40b18a72804b06bc06a916f1a1a00643b68cbd00fe00c401285f3059633e20d7c0d522de343439487451a1e2f5c0d7876d197a0a7440d88c92b8a0f020d7c41d17ca262c00383a300620e741d583891a0d03563a28bd714a21da43ae876b14e6342c65e8223195a207c4458ef9083a411406a932109c2261ca1281af0c6103563b48d0b0ed632f477c841d094a074c318407f997a343c3a98019000e29cc111807f103e222c06a8d110ebe342c5f2969081ab1bbc06a42cb885e016a149c2cb14e62f5c00c8733052600c4035835305c70bec09e8f488597343c00c805b059610bc99587a9063231ac407834719390b2e8b78a731a1a342c68786ef0032301c5b242c38c2e042a159c57b118d0a761ab8261895200c20efcd1714ea109468a41ab83560d4c70341ab894e0d4c00186c91a9a1a8428890771ea216ac44f882d2516414c49b907882eb06ac0ba41bb92823e0a053c4a9014d06ce25284a9095a0f2400c805b03a606ec0d98b330c9603b20d9c3bd07920f540d941bb8032129425683c903764aeca628afe83a7001c2cd8a731a1e341c5f286850b8610ac5eb833d197906ee00c84ad0792531459941b382da00640c590f721ea3dd488187f71dc506be2df85bb0b860f241ea817b035e1da4a1393ad0c6607dc48b82ad19c63cf20bdcb470b7e170c1de82ef13be37dc0bd9205040e1dac6478332835f2d1c58085bf0b7606bc31981cf0376245c86f898f09b506be2df8a51137200643b5875d148e418c161829c83570b8c0ee828a82f7170c56380c882e3001c52882b3024a2bba0b1c5f50071043e087957f00f6050209bc2cb00263cea013c8710f72009a09ac8d7270e0a8a07dc42502e207bc4a840e99f863fac23f8fde818b26844d740b7a8ee4b8c296407b83be04d403d928b26524c7c09b818b06a602dc4fe800506b212a411480070312058c3bd80c501d225345ad8edc816f04dc03d824b0a9e04d411485eb1232074c065407b83160d4c25684a906b206bc0c48677000e12941b6826100f633741758a6e80f7001c2548359031206bc0d581b302f601ec252836d04c219dc05b91770cd2592c69b80fb1929)) (q (ReplayFast.packedGroup 6 0x1c1f88015089a092c10084e7024602246bf8e91007201fc2db822118164b0a091c07f007210f40914201807232cc0e6c11b01123a4401c807f0ac6416c08d8007027a0224748803900fe10f41ad86e52906144c110411b807201fc21e8a510236073474781ce839b15742a8855701123a4401c83c309ba350c0e641cb807201fc044820106b501462738050823700e421e8203069a046c9b1801909ce43fa08dc1cb040609140448e911b0208dc1f49495149a046c5ab42378aba080c37480891d2236040039537007210f4528807f039e1dbc2ec819104430f0c37f8415017d080e2ae85510aae0224748803900fe0f0c003835b045607844468127120a073600c8313017d072e2a8926d0aa200e403f80890402092c1ad8017002615742a8855701123a447768d8117c650541734123800e33d201cc1230442073401c41238246088401c8a510395048e0918221000e01fc19a832f007201e40448202844300e436281228407358412d8eed0b2d07360f893e10e4e0a6a03ac00700e9072e21996a081e30fac1f685511f1d00e6078807f083a001c52880cf069e00c41ac8001039613c401c41cb80324d3c66283411919069600c90f51eea440c0b9c1cb218903c60788123800e05ba078c07f000e10f40448d7f055200642518031198618dc01240eb82e6437a055c0ab067101fe0758353238a0884003807e81d70dec11b80891dda3a44091923501d6088421e841d14a20d541a98347165a35fc0e6928881d70f3c002826f044208dc21e8089000e03c476c91c50e4e1c947768e9101d648d41018311050a2b1c2ab83531c6e4e142ed40f1879e0014003826f04420cc41848237078610f404480cf1d2248d40d2896b050a14741a980f1003234c401c40f18a1203c42884221879e08dc044924d29160884101800484432dd436284a3291608dc92683c3087a107400380cf0d3a00640188bdb00722ee46368a6d132d04b60968030840308ac73a820103c1026604c846882b3056442e41eda3d61f0c97941db86e2206c4648f12838f47a46d641b3a2d224ca0c6c0b1057a25420bec12b1119049e01e94ba81830e0c75640b5825a0632055c12d2c6502961448334809b282c1808125035100265a38008804702940038031009a170c00c83cf0d82196c2cd80ab093a02fc043867715720d644ba84e10002026c09380230baa596c37340ab8d82021c0528007009a170c0e383bd0d8215cc32d859b0e1602ac6638cc32b821ab46c4837d119a1cdc325888b0a5a02d418384af1712580c03a40b589c2330c81d860b016902ae05280070e1601342e181c700320ef436085730cb6166c0f585d5103e0e2c693888b06fa030480b864d01561ef464140aba8ca0d2403a40a5809a170c0e380190d82196c2cd80a51c7a02aca3186ad119e20845e18b4306ee29e2055c019093a12a41ac80ab017e00040be8127004617546628b1d197d008e00c8d2b1a32008c66340a58d82021a026ce3d0d8215cc0268a5103b5013671e804d07aa0f241e786c10ae606cc0f6877b120e51845a380a483db1b042b981db868a576c2c581f0836701341ea822d03b607b41e786c10cb6166c0d9801900621c2c110806b00ee17545ef4221803229f42ea8a6083b707b471e804d07aa0f3c360859b093a12a455c942706b2076c05f41ed8e1a38f20edc031056a0004116812700d61cf2026c1b500320f241e786c1009a07b4325950903a703b405f41c780320f3c02d41c1874202fa0d7c4410585034e2dc80d2833748e44b64183925607c20b1c07b257d056603d84bc825f16140b240f38dde0c2a06ac68b0b0e124205fc12f185a035465e8039044603cc012801906de207c42881631a1e02fc6888c070cee060c635880f02b232720c1c019229230b401c80d5197a03cc012826f063a096c54f8031049e426467c88a5225654cc420903d1a1a44540a7c3c326e502fe0b1812f185a00e4079802506b202fc635831d153e066c0598cf8817f0d3c64e83590002058c68780f301aa32f400c803904460dbc40b880b103620140978c2d05f20b3ca2194a5065e346c12680bf0fea053a0b1c12f185a03cc012815901aa32f400c803904460dbc40d880502c5053e12790ea825f04bc1a680d5197a00e4111812f06b23444468881b100a1fec64e814f059a058c60382f082c732740798025063e31acb2084a31a0d053e06a8cbd0072088c079812f06b2344446888171016206c402802504de266c4ce8019029e1a842e28329063e00c4635814b059e0bfc87893e921de160434485d10ace536a0a7c12f06b2344436980d5197a00e411180f311a2205c3f580b1004a267400c8d0f180e19dc4078cdf031e31ac169831d006222946838dab049a0a0c1528d53054208c42fd82b8825f00e405880d5197a088c079802504de266c4ce801900020dbc40d8817100a202c0b18d0f033605b4045831d18d61a1c0a78183025e02fc0d78c9d294a0b3c1298f731a360a443ba41af81aa32f400c8039044600041b7881b100a066c0d780bf804a03cc18e8c6b059a50bc05f41af869e035465e80190072088c1b78819117e3444603850f0dd634220c1c02501e600e4058816303360c74635808b01aa32f400c822300020dbc40c88bf10361fec14b80cf035e060c01e814104fa04441cd8c9d069e) (q (ReplayFast.packedGroup 6 0x12b401240578406016a012c019004633f4144928b264e002c2bb832d002e00940ae807b094a2ccc1d0827100ae351c062817b1aee184c2e7892682f744ac81682ed21d505e6318841d17be1ae45418bef2b6a2fa201cc3330071039e21290b301cd05de0bb82a7046e0c3a0acc42522b1054e203840c827f00f409f41418c1e359209dd07d067240d202cc0592b1d0176218805c8233246c0c840c981922f7208bcee50505032616182c5166d02167c4813b02f1017604284a500ba18c41de80c880bb18c455082c1043e4dcc04284a900ba15343bd802328622d1c4b684670232138408b81c082331054012411784c60bf47758a5915060aea088cc8b25ae349c3318d28810b05ec318405d801218c202cc0230d9200242e1833506aa02fc0188c0706c900262e1815913260f24004805d0b860f543bd85b10046042c0a080850e4e1d740c2929d00b2046400c8b5b03b102162e180090b6216ec1ea83c90ef605040ac805d03aa0ef4042811102a6045a042c0851a4507562df85c307aa0f2408f80230b3612bc3b48df50062009415a955b061601ac7c9405d8b860f541e4877b0b62002402e876903a9017600485c307aa0f243bd85b100ba07564d2922d04d101761e480090b860bbc1ea877b02b20ef42d885bf023e166c08587450e4e1ca40c2801300ba58c424d803105fe0c0c4ae830a830b09a4135803d124a00840f44159801239a20a0c60529d609a208cc08503a900261ea83c903161dec0c2807b007a16342e18141023205640ee8008867b130ca89955b0aba125c3a08da91a8a07540d6844c86731bcc02d4237844608da199ccc303b6349a09bcb33017d03de5ac8bab01ee2d8a003c007026d0136003804c83bf001c0ef4315800e2f0a022c00700890c3e003830e8533001c14c4263800e098a014c00700510c4e00391208623001c4d5430d800e4132185c0070e790c1e00389ea8607001c6d74301800e463217fc00720c50bf60038a3285f7001c29b42f7800e27d20bbc00702ed083e003820e85e3001cb2142eb800e0f12171c00728c508f6003823c859f001c4fc42cb800e2872161c00713fd0aee0038a1a8573001c52d42b7800e2972155c00714ad0aa60038a00854b001c51542a1800e28f214ec00714610a6e0038a9c8527001c5514291800e29aa142c00714f10a0e0038a2284fb001c53a4277800e281212bc0071405094e0038a14846f001c508422b800e2aa2110c007149508660038aaa8427001c51c420d800e29ea101c007088108060038a5283c3001c53041d9800e29fa0e6c00714ed06be0d78007800e1ff2092c125172d04b64d092df15b1039609680be81332c5c4a780e5013101fe1af807e83971d8c29141b7a32e00da0d8d0f5218a352488141499bce2094019856b06fe09046a488ab0b3a05220d5c03d02b1068e04a8e1b037a173c4128829106248541f18e19096256420cac37f0fd20d9a0b8c61306aa0d4c09e81aa820f0d8c3f588690c8220e412b895f29121f6414081070efd057e8a291470dea44fa0a4c6150bbe068a0a3c0930ade03e477941378032349c53c8c63091d04a625496130005047601983f2811b1a5c9f0829a8037005400d808c821f09ec09b403f807e043a08dc07b15f1033e03d8f0a817b3f7487a80330179033689f910f1f0200bc88e8be7221d02f687b910117ce43d205dc0190606016a044c14702921dfa03fc19d03e501d693c8885117e221c46486652a8618745e740518cca21d201dc63107a209ec4908943074209dc52886131506289201cc01918ba0b746384007879e01fc0448051000e02ec397803905f9001e05e80510e6e1c9c01c8007036e15ec34a8b72800f001c05d955f017a014439b872700fe0f0c04480cf1f7a01d434a803b03524d5c0b881e521ea3dd40028e8280eb02ec05e807f000e0cd403a40bb817602f6028872f0e4e10f40448007019a35fc0ca811d023608ac73a90651d2202f40948e570d3e12ba08dc11b011201443978727019a35fc08e8195048e194418681b117c6539a08dc0510e5e00e403f808905f9033602887370e5e1c9c01c8191036d02ee028872f0e4e01fc21e8089083a08ac8328e91043200145fb4051807203342bd8eb9011201440668e91023639d405d857b007210f42838cb51a860ed410184de819b00e421e8051000e0334793850707860064091c3c7017d033608d80cd037a0f0c00c910521f243d48818fdd0ada2bf2066c12303960334044807f02be35fc02883c3000e08347938019041200920e5c08900fe057c36382a882bf048c01c807f087a29442bd8d3b02560732091c0891d223bb408d82ab20ca00e452896110c2219ec39887290112046c7488eed05564194115807f14a2084c6bf815f062a0d3430887290496005c0ec411b80a210f401c851080a3001c08d8019024604f40008039000e00c400c843d03964d8c028412381123a44776803900fe0f0c21e800714a208ac83282ab03c2049c05f8aff0af63bc4040411b823602240918e750176080a091c1230402091c110807f00720d6c21980f109463c0a110c07f0786022415481a5834a00645ad42018af6048a0e6c0390cf5048e0e6855900fe00e41ad81230dd6293408d80891dda19ec044820104960054101c43307dd08066bf8fe48247073408d8039087a) (ReplayFast.packedGroup 6 0x274a4f93730eba03ac1ac835502aa08f406583b9164200e49158133016612bca3d832e80731b14a6380db142d001e9b983b90032025c75d80c12c264dcc20e85c304de184c01c86ef06b20d5412c800100c617b416e8c31050a001c28480bf096254241058d5300aa03a40a18e0f01420b6c8844007a6e61074309835500c60b741428c310b86096430085ed293e037c02e8b21012e2db491580071a4e196c0ed87d31aa500e630985c30032446cb09826f0186184c2e180192236584c590826f007203349b3898680730304b0985c3164254a407186132c26141c2708019017e025c75d80c104de015401c8031018e0c7c36288c1028635dc05a834a818f4dcc20e861300ba0064b09809706a602fc03183130e16044416e80071a4e30c467f8dc3030a17f440b87d30df500e69b9841d01820064b0994a7063a12b40318c0705ba00e2061c511001e0332060d37307720f0c00c80a68177006488d96130c264b34288800f219502ce18f832909460bec0b540a78b8609bc30980bc81373a349394097812e04a402e85c300520cfc04bc019259a170c3099111228a3e0c83a90cc811305a433e404f809e36e48a240778e8208e42da80ca80d32bfc05f406380ae098402cc06306b20164000406380d232fc0a681e1004e2f24035821d199201dc66386850e8e322ca1f405983c2018c65d80b300d232fc0a68027179201ac0b680190006365402c80891e7101660f08027179201ac0b6800300323dd40318cbb043a015c077929f198a107402c4089843a1e8c3cf87b3050206fc26b406383c2009c5e48069197e015c02e8cc523a2018a013c08906b200040348cbf012e05340138077198e01a465f809700ae022434294890886026c20b8cc1018e02fa04dc0bf03ea065c0348cbf012e01dc66394890886029c662814d00ae02241ac800101361d7c34281e1018e330427f81b92a6a14f464683d9083a10bc1af8cbb0166079a053c097011201a465f8077198e1a1402b85c3173210ec6f480bf01be029ca4480c70886330421c90df082d029e0348cbf012e02240a68359004e000204bc26100ad02260f0805701120004053821d00ee01a46638cc90e8e32fcb1080be811301dc0cf805680ef129c02b4069893a015a031c4a7198d015e0348cc700ae017465d80bf00c6060a034c063095a01da031c26f03c2015c02e8cbb0166330c08c810b044a26044c180190112220c4448167253e4f64015806900c600c403283c3012e331c05d8c1b0182074406140c180ae00644c1898119860784112811900ba32ec059826f0112220c443888902ce4f6494f802b00d2018c018806502160f0c04b8cc70176306c30285c304b2527c3fd832f1916096c5668e9a817721243f593bb0c822b6c049824d020e035c3bd4097998601a40188089110e1ecc2518cbf017e0534228408983c2330c08c969101a501a60b6826f00ae017465d81e1198604644c08983003212b425280bf198e32fc3a896910d0a210c4438883111221b43f5816727b200ac0348c1b27761904049804702a21dd2034c4ad198e129465f868503c2330c05f80570b86089430282591c82332202bc057017e129405d405783c2330c08c8cc50eaa08942988077111e015c04b8cc680af00c40738cbf029a330c0f08119198a1d5411285311112059c4418849110e201443687b300ee09bc0448019293a015c62e94d91d8e362c4c2804701aa151403480fd27b203040ad405780ee022460d81e11986046400c8a9f00ad039e03b80310112306c0f08cc30232006402d820328622a7c1268c5d29b2128c663407780ee00c40f08cc3044a006408c80e719764a7c0b3888924f2034e66381e11986046411294c90c4214ac6628cc909c2034c91586e11711039e66181e1179200c402e8cc5023201dc11280192992056444381ef0f66262204bc097062a080c08540978112306c1fa8a9f04de128c65f81e11986089466283152992221c4368809011231749c185452919022618a8cc503c2330c4c089830032064401885f501620d8c11294c902b20e7c65480e71106223c03280690fd649fc46b85d10126022404b813512c902261c382811c0602243ec4135816204d20c8ccc50bea07840588cc30eaa0c541128981130600640b694c902b20e7c65480e711064ec42b387eb101649fc46b8585008e064209ac19d033204d20c8c5d1012600ac03987750f0e47cc3e882d70529060e661875103c20064421807703c212a43348cc3044a129465f8abb02332a5c02e830c8177330c65f81e1044a12b46638669017632ec02e8315157502ee0f08421197e089420c40799932532438e828c8083008c96686710082092c33783590eb601e438180bb027a48a41948a670642046413640bb8ce20104381824b01a602ec38680bf0cde1ad40f8818312361b142c4924f003206bc076849f1c15010635a818303e21c0c00a870d0cde483c02084a31c1501063868041003200f40e940bb81760644a5c870d017e0d6425184ad1d8a04f400c80ec81770f44338866f10a6245c25380ba81a719bc338891701a6072a05bc751016d01160b68044822f28ec08b40eb839e03aa0e8d4212769036e0fb80da838309d40e84185841e0b1a025c04b03ad003623d800c82eb05d4139407780ee07820bdc0631d69031603d8958804b)))) (q (q (ReplayFast.packedGroup 6 0x86204cc0070425025e003820c8127001c6b54091800e3132042c0071691019e0038c8680cb001c6194061800e35b202ec0071911013e0038cb8807f001c62a4039800e35f201ac0930071005e30d800c8017166c67e800b006a005c13f803f001a4c941af804e807f097c1d04017801600d49938017007e02fc1d084a30cae4ae2027c22d035243d47ee90c501f206da01fc007264e005c2bb89b505ce0ba4096833703ee081c04c9324806b001c0058ccd0512005c1a186c9136a0454174837b069e1dbc25480a4801733f42cd802d1aee010c1bf85710016015458a8367104a20bc41491f30f3a485401a8f49204a407c83a82430c7a12cc8c4951f299a07f493985ef01b207b201ac2ed1ee639640a390c2805b003402e82cd005a445401f91470ad60ec486885d1222a00d47f5804f0126532c6558ef30da60714a488375252901768688241005a445401f91470ad60ec401a818f001a17447f5804f0126532c65582d31de61d2430a8195038a03fa027d115006a3fac3f081311b3500fe006802d19fa3fac7c3859b222a39ec1d8814721a100b61e4914707620f2c9458f8704de00b41e1805b02f60034118861b28d60ecc891403b87ae00a60038202804b15bc90d83988037006c00380608037001c064400f8792008c01e8ccd01650036006801b1f0900360068025263a0034012857b001e53548814025807643c401486a1001a00f401291490c7a440c0c580e3227604249669113009e003c239882529aa09ec60f80f510be0cc458982f909620b6419b813906aa0dec1bc86ed039100ee0069103021e00fc007c025000a425c7f4914522263aec007935c8053440c9669113001a3fa4015803d004a45140149149263e152c137812f212d00a69668025228a444c6dc88270eee20ac457882f0f3a209442f8ebb001a3fa40158a19212e043c878863d01c644ec23995070cda082c867914109da5332012c00b22050036881800d00164512006c025259a006c2cd91031f0a0034878810f212e001401d400da06e00341769148801b4b3475d801b222640dc71c8825004a0dfc8818f85005a00341138067021e3fa487880fd00510036966801b004a3e1400690970077003c7f4400da2064b3475d9113206e38e408790f11fd203f401d800d2a12450201dc825004a4b34889837f206e006c7c2802d00ca00a659d90ce804b3fa49668ebb222640dc71c882f0f3a009404990ce804b40dc00d8f85005a02a200dc01b00060a1c881401b8326440a00ac1ad1e4d003e2c280d101b203740158047047e39dc75d911306fe05944658e0f06a21d3c41291e51c0609540a592af116a22ec40281f32a0604140484009a8ae07fa003d11b0076006c0318009001e017425480bf004a25242df8009000e0a7c494805d2516018c00c8015004a008c2dd932724560d3c1d080130c9e070c04b819a804b0d640008019000e00a412c8db71a9e17b41428bdb18622d3c002400f807612a401284ad0032301c33b8511001e450a012c03b09520174004801b004a00a425684a500c6006403bc2dd017e349c14283f91a2900ee004800700360cd4018806300ee00640048015000e1b24318841d05ba129c14c803b1e7101de004800700360cd4364952e803700241aa842b06a6000400d82d48077184c7c28f7b023a3dda00dc42b000e16fc18d808502e1002696680191b220f4496680190c62008c0049197017d005602e8007014e03c400a810f0dd60ab404e842b00360094561835b06121d74170401b814e02742158007002a043c156801b01e24a2c3188bff04b218bc20e8db30e8a1d8c114807b019e19dc27084c3030201dc01d85c9013e05e41248c430a52336c43d8cdc813f184c8c08b151ac635da04ec007002a0ab4053809d150e18bc3b18334813b001c00a82ad014e12e4561833b18260c2419a876b039d00560578015241e027405088c2813b001c05380af002a0fbc127809d013e078c19a40af800e092c2a883ef004252c4127809d013e0064078928b027e048a04ec09d05e226cc1f7409f814e001c078928b0032027c1f781550e6a132c2ae85510bc201a204fc0a7013e055200dcd550aa20fbc86f809d0592006a053c007015e0fb4792809d014e001c05783ed013a4cec7ca877b078618c405783c9000e1dec4888f94815f446c05780070ef60ab405d82590c5e1d8c060857b04962fcc76740c1800e02bc3bd82ad01762ffc12c81a5064e02bc0d284c3045a184c0d4894f005a00640d840bb815e008c1e780b38032255a057c3c92a5d029e0bf801a81430f3c5434097a0a2001e00c85c3000e2b14534814f00ae025c75d93b50e8a2ebc6db9373083a09bc30983b90142480403880af0b4e0b7444d889f050a34a46938773105a2e7cb4f94c11b72441a050d3730772053c13d80a680e3161403840398ba24b9a003d3730786017405080c1000e00e413d93732c260ee400c80971d76446c1378613048a02cc90783ed07de4ef42ae8bf3017606f41a680c3065e0b940b6818b00aa0f1c6a38c611c45030e13d85c3293e0c7477381611ae502ce0038039018209ec9b996130772027c04e815501660c7c257947b1b5602ec1a692388167001c04f80c1013a05540508019298e0cbc05989e3026d028601c8353017500e600380c12c26170c12c8603241e) (q (ReplayFast.packedGroup 6 0x1ec045903311fa02e203bc35300d30004032806900ae2ec4624802680d301a4749836a80d357d4053405f894e0d54628405784de01a46188065053a2ec403b803100d6017c000805700320d5461b84f301f630b203bc0570e6600645d8829d00be00040348c31186a01942d18425042e01e2034cbb1094e30d413080650b46020c61b8749053a308424e8c2e80bf0d4c02bc06500ae018c14e8223176212a4018835700d6206c3d9849d26d230ba02bc06500c6012e14e82d1186100f62568030806700440d4400b8792002a017c8a7105d00960088b18804300c402b80eb030e2e3c0a6829904fa2f6407e905c803b2f7c03182dd179619a407b401780ee015a00ac2bf058a03e2008c019002200940178b5b002a00bc3778025007a000c08e857b263e03346a18677111a0ea4489828f00521af4010801d03d205040954015a59a000c00a805b001a3aec00b80970226042c4149215243e3da2017d2cd000600340178f771e7200cca6585d11ed500be006802502e643d2012c0e3036a0044001811d00a60f0c03440158006005420e811d1f06004489f8e6f023e0f0c7f39111005600bc0da80e3001a057c8a3913915fe0e6401289d30c76209441585cd0b96217c457848d0e9e0e543158685116a52f4117402f823a4402008c011023a14cc001805322020044299805b002e02fc08e8053265612a424e84a70fee01f2008c11d001a000c0d5801100a6016c056802f002e159c05f804b071e042c1eb88271052017c3bb92150bce17942a185a50b4e198c137931f01123e1c0bd81188097012c9668fde8097000c084801701b900be0088003002b0474029910080234b340d58003001a04740088f8322223f9c877802f0ade042c0748825224e1dcc1dc8029067a02fc88f83f5080e44e42398049074e451c1c2857f0af6023435a86bd011e012a008d2cd077200440148d6f08120052008cebb000600345598011012a042c41281030ee63deca909116812b44247bb8fdf220e173c04a826680232acc75d81ab000600340888e5f22123ddc7ef910721d2173c01580950b0601241fd83fd0486045c3c988a32a5a386c91085e901b206f430c86ef0a1612c462c88470f0200443e681050202190c31f838c822f090c02485830ee61f441c294c10c72443424392ba8223000c006810b0206082c87c410b86ce232c79c4103801a173c0d58003104a20a43b992151c321bbc0748f391fb63f84121858329821f4424386390c7a191444692bb201503a6417879d0066068a007d2cd2672003a05ac01900a5003e001800f02060f5ca7080190159003e130810b0206000c0418023077a003ca3380e9017e02d40ec40e9817e020c05a80e8807300e405f410b8206042a07ac0f50206000c9668019022103d608184a7093a000c01183c9001e006405f8209166614d407a4103819a0f0c2548533017e006429c812715fd02be08b80ae81db03b4821866b1af503b633286691ab5033604184a70ced03161a38bc4817b0af42fa87ed1176235c315824d0b3602ce001828e8153144407640a5800608b2041c0830a6602a41ac875f095204f4253849d014a006405f857b0245029605280be81530f0c04140a58e1e3b1420a4083894e020c11a8359027a000412880bf0476018c0fa81a90152029420b832b1a71029611d8063093a0292054c0190aa9029600c81cd1a260fe469040838ebe14f438680830032000c08140838952129c0b78355014901f605080cd01662e1c05440178c46005a001c003050e000c137833f077e0f2c1ea8019089202f2001c00300322eec1e58189095a020c03e80bf035204c400080c5250e465a091c6b101d904761ea83cf001d04661fa8bec822b09ec0e0901281bb037404b40d381da2cd4599403981e20ec407980d3007102b600280ac8223014c87a822d005e4404292805b001a112493b8215104e0f5c8458857084e5382081c52500a64b347de805b08924a747ee842d21e902b6029828f01f2016c081801701f202b48884103934e014e029810302134b347bb4103801a016c081861b0ace014c084826f25163f7c04d90c68213003402d861b01f209ec966908d060a3f7a081c053259a4442029c053001a15bc02d80ad01f209ec08181071eb6388479c4107805e249c2a18bb482073e0c7f38e8b212902b6006856f00b6186c0dd8fe7174e39fc4cf4053801a016c0839277105e1e74029861b03763f9c93990cc80a7041c029800d00b649dc4149215105e1e742b78cab0bce040c2a186ef1fae53ec8a38f87089605ec05695f50859041e019802f1e71014e32d8005021e093402d800d24ee2094417882910be1e7490a81071f0609e402990ef0fbe038c40a91391fce11cca838e1d015a13042f34107801a49dc41492151956179c2a18665089503fe1aa904e81ef2f345f88beb0505001e00380f6809b001c02640fd800e077a07cc00717b903d6003811481e3001c5c94081800e0202077c007034103ae00387ac81d3001c7e240e7800e07aa06fc007234d036e003830081af001cad840d5800e0baa069c007034d033e00382e2819b001c16740cb800e0ae2064c007196d031e0038c248187001c5d140c1800e311a05dc007196102ce003829a815f001c14940a9800e0a42053c00718a50286003822a813f001c110409d800e) (ReplayFast.packedGroup 6 0x241aa932b068e03fc000803d251652c42ba80131a66019402e8ddb007500360078009068e006c00c8deb001a00b402192cd002e08c491c80a503523f7487b90c521fa01545a980490b06090401a401b80120d1c00783552656006c000803d00ba013400e8039095e06cc6a584932d110076000834706aa4cac18380a500d600c200dc23325aa2c645a2924900be0992007c00906a60064004801b064a0c5c191800d001e0d1c1aa837906f619dc118802d000609ec0158fc3206a404c80f8029047e16142e88067204a18f40ca92cd1aed006e006800f00120d549458017003600040028059021e0c6c33b802d00722c546bb802b0b3e0d9c1bf902522c6407a00dc00902da0c6400380590009003e00c800906aa003c0048323064a09ec001800d0cee00b40158fc31e9240d480980e1038e407a007c0092516003c2538355017e1b148b2400f80120d54945800d0cee08c40168b55000a043c00d8b33001e144200dc00d00aa35dc58a802d072e20948f98dad08c6407a004c01100324b3400f8009003601042bd867b0c962fe400e401b803e4b3400d401f803200243628009003e4b3425384a31f7a0154006802f021e00846bb86ef06b2532c02585d1203d00be006800500020394017402184f60394010402980b6003480f813b1e92026c7e1401f895a002200ac0b3007d002600c8009002a047c01940158012005407281a8803743d40d4800d220a465c00f90c50dde22aa004c011002a0cd41238c1f0012020c0a2800906b2020c00a833500520034118804b005d002600a8335048a091c60f800304de0cbc17c8029001a19dc118802d005e014c1dc8017003611fc004401b8006006a00bc0031cde005a017c05500063d2481a8fc3205204541b3402b945e1994b278669024900a60018044803f4b3400ec037264a06f4acf400980aa0be40348363002e01c400d801f104a209c8f287770012420c9548fcd0292404a00dc0711eee441c846895b218e0e0411f81fb0faa174432f8890802f44447f390351f06051c86640158032004400b80a51fba00ac88191010ace005413781a90952006c82786ef250e431422b8aca803706a472d8fdd22024b34882919721ea4314023804e802f006400180530952129420e8016802b000c00a801b02c608a403d811b069a081c0ae828b250e084200dc015000605b425284a9002206a4945801d003604c406f401d814a440c8808fdd003a43d42b3805b005e232a00ac063000600a4254807b06b2413c039801501be03bcb0d80ae80e7014c016841d1df203b2014c003016a4a2c001816d094a12a400c801d82ee00441dc841d00c6003400e805501ce02fc7a4903520563f0c814881f01e601241b388512996209441482050b9e1dcc90a80d12a424d942f3402780ba00a2003c297000d003e007802680df247c013406d852e0202034c2df004d019e14b817480cb16b401340619172009a02fce13004d017699c802680b30a5c80e40578562009a028c25d004d0076031817701ce107416e801d017e04c406188e51749013e0a49042809702ac17b80f105a2238a023c61b020d01161e18052807f0014000c04506a6000401f8be1008e011406d8bdb28920312023c019094e00fc0088b550cee00b2022c0f500c603e45ed82d1059500fe018808306aa018c1ac82cb00022f6c02280be807b09bc1aa8767068e492400281f703f200f415785910c1224d42bd94b100260acc752826a807b1d9c80e81e500da3d32012c26f02da4e240038729004a0aba003c261004e00c401e80070e660d1c1aa808b007e0482003c08b007e0d5425283470e660d4c003821b008e012c0588051009e018402e819d1025014610d80510192024c033819d021a055c03f881080a313cc10d866500a202dc05d404b8142027c04e880f0195011e1a98733068e0d5400393890e8a129419185f50096076402380cf06aa022c01f81d909e64e243a284a5068e199418883730401011e10d9449056e2b041554007811600fc9c487450646001c023804b884a258405e404783b2094c12b880f04ed00fe1198011206500f61a9800104c20d545ed802700320b2c01e80f90bea02c42128be109e637bca2482f50f4a063444185df0146011c03987eb0f0e514c151403d81f217d416588d726a21182013c02700c60d1c01f40278032009c61a8c2d007a019448a881b0ff64a5a01ec0310952012c0324027894e30c403282d1185a009c1a682a925d200f2013c29d00ca0b4401f8057004e2ec201fc03f00621ccc1aa805900ae2ec401f8031274230c201fcc1100d200fc02f835518ae314402b8bb106a62d34995831700de303201fc06900ea0d5401f407586aa01a46088075110a49546168353169a13c48f7407588c20a82034c3530002304403a806918625124212829c80d302640488353010a01a4a244075982201dc25380a70e8e01d203bc4a7186a1d24608807580ae2ec41a9932b062e203c1528b3d043a14046024069884a019202cc069053a016461482d1007d01a61c88059853a01a41a98059184e0b44053405980ca01e403b807500b22b4203ac42500f201d4352803080f301dc03c8425044a199455d82d12c7501e60638999094a030203ac06906a601d406380d71df101d6034822500ae2ec4212807700f201d406a40798452))) (q (ReplayFast.packedGroup 2 0x6406940178012021c0064013801e0004004800d048a091c1aa932b002652140fc806f017e192c00c88450151004e000800f00124cac0308355004a0d1c02e804d060e009c3fb400d800209bc0078009001a001c1b080be801b003c0008009004a4cac030805100ba0bcc02681a917f600c2000c00d001e) (q (ReplayFast.packedGroup 1 0x5b41198b19000e4924394805680030034000800f048a091c00483552656004c00b8767290a128c0fa867b196a01b405f817d0c9621140a988e710ca) (ReplayFast.packedGroup 0 0x880190002008c0054001802200241a98003001e00240008005002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36049 : (runProg 6 (evenMask 217) (s36049,get4 s36049 0) p36049).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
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
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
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
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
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
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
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
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h38 h82 h86 h88 h90 h94 h100 h102 h106 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u86 (R u82 Z1107 82) 86) 94)
  have u70 := (R u94 (R u86 (R u82 Z1119 82) 86) 94)
  have u118 := (R u94 (R u86 (R u82 Z1120 82) 86) 94)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s36049 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R Z7000 u70 70),(R u1 Z3 1)⟩,⟨(R u79 Z748 79),Z4753,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2002,Z5432,Z2002,Z2002⟩,⟨(R u127 Z2837 127),Z6135,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u100 Z180 100),Z3756,(R Z7172 u118 118),(R u100 Z180 100)⟩,⟨Z1004,(R Z4876 u106 106),Z1004,Z1004⟩,⟨(R Z2157 u44 44),Z5643,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3019 63),(R Z6403 u28 28),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4040,(R (R Z7509 u28 28) u88 88),(R u1 Z420 1)⟩,⟨(R Z1366 u28 28),Z5011,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2378,(R (R Z5793 u38 38) u102 102),Z2378,Z2378⟩,⟨Z3209,Z6640,Z3209,Z3209⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4517 u38 38) u102 102),Z7740,(R u108 Z601 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5162 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2596 49),Z5915,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3326,(R Z6802 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3619,(R (R Z7080 u85 85) u118 118),(R u65 Z28 65)⟩,⟨(R u15 Z765 15),(R Z4777 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2039,Z5458,Z2039,Z2039⟩,⟨Z2876,(R Z6246 u28 28),Z2876,Z2876⟩⟩,⟨⟨Z249,Z3800,(R Z7335 u28 28),Z249⟩,⟨Z1150,Z4897,Z1150,Z1150⟩,⟨(R u108 Z2275 108),(R (R Z5676 u38 38) u102 102),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3071,(R (R Z6487 u28 28) u118 118),Z3071,Z3071⟩⟩,⟨⟨Z460,Z4119,(R (R Z7537 u88 88) u118 118),Z460⟩,⟨Z1430,(R Z5040 u106 106),Z1430,Z1430⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5809 u38 38) u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3244 63),(R Z6695 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4597 u38 38) u102 102),Z7767,(R u15 Z630 15)⟩,⟨Z1783,Z5186,Z1783,Z1783⟩,⟨Z2658,Z5992,Z2658,Z2658⟩,⟨Z3393,Z6845,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3665,(R Z7108 u28 28),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4827,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2080 u102 102),(R Z5492 u106 106),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u49 Z2929 49),(R (R Z6304 u28 28) u85 85),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3848,(R Z7397 u118 118),(R u79 Z335 79)⟩,⟨Z1200,Z4919,Z1200,Z1200⟩,⟨Z2319,(R (R Z5720 u38 38) u102 102),Z2319,Z2319⟩,⟨(R u108 Z3111 108),(R Z6562 u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4327,(R (R Z7562 u88 88) u118 118),(R (R Z510 u90 90) u106 106)⟩,⟨(R u94 Z1479 94),(R (R Z5093 u38 38) u102 102),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2510 49),Z5828,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3262 127),(R Z6727 u70 70),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z682,(R Z4652 u106 106),(R Z7832 u118 118),Z682⟩,⟨(R u100 Z1854 100),Z5243,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2691,(R Z6038 u70 70),Z2691,Z2691⟩,⟨Z3454,(R Z6883 u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z139,Z3701,Z7145,Z139⟩,⟨Z951,(R (R Z4850 u38 38) u102 102),Z951,Z951⟩,⟨Z2128,Z5602,Z2128,Z2128⟩,⟨(R u26 Z2975 26),(R Z6362 u88 88),(R u26 Z2975 26),(R u26 Z2975 26)⟩⟩,⟨⟨Z371,Z3880,(R (R Z7484 u85 85) u118 118),Z371⟩,⟨Z1280,Z4987,Z1280,Z1280⟩,⟨Z2348,Z5740,Z2348,Z2348⟩,⟨(R u127 Z3153 127),(R Z6596 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4456,(R Z7659 u28 28),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5134,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2537 113),Z5853,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3294 127),Z6773,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z719 u70 70),Z4720,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z1894 u38 38),(R (R Z5284 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2774 u38 38),(R Z6092 u70 70),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3517,(R (R Z6950 u70 70) u88 88),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3579,(R Z7021 u70 70),(R u1 Z8 1)⟩,⟨(R u79 Z752 79),(R (R Z4759 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2007,Z5440,Z2007,Z2007⟩,⟨(R u127 Z2847 127),Z6144,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u100 Z186 100),Z3761,(R Z7307 u88 88),(R u100 Z186 100)⟩,⟨(R u82 Z1011 82),Z4880,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2203,Z5651,Z2203,Z2203⟩,⟨(R u63 Z3031 63),Z6438,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4064,(R Z7523 u88 88),(R u1 Z426 1)⟩,⟨Z1376,(R (R Z5024 u38 38) u102 102),Z1376,Z1376⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R (R Z5797 u38 38) u102 102) u106 106),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u94 Z3216 94),Z6649,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4525 u106 106),Z7748,(R u108 Z606 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5168,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),Z5939,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3352,Z6812,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3635,(R Z7085 u88 88),Z35⟩,⟨(R u79 Z785 79),Z4783,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5463,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2883,Z6264,Z2883,Z2883⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3814,Z7356,(R (R Z270 u22 22) u38 38)⟩,⟨Z1174,Z4901,Z1174,Z1174⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5683,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R Z3093 u28 28),Z6536,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4156 u38 38) u102 102),(R (R Z7544 u88 88) u118 118),(R u26 Z473 26)⟩,⟨Z1440,Z5051,Z1440,Z1440⟩,⟨(R Z2475 u44 44),(R (R Z5813 u38 38) u102 102),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3250 127),(R Z6702 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4609 u38 38) u102 102),Z7786,(R u79 Z645 79)⟩,⟨(R Z1789 u36 36),Z5190,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2671 u36 36),Z6008,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3399,Z6865,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,(R Z7115 u28 28),(R u1 Z92 1)⟩,⟨(R u86 (R u82 Z909 82) 86),Z4834,(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨Z2089,Z5499,Z2089,Z2089⟩,⟨(R u113 Z2943 113),(R Z6320 u85 85),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3860,(R (R Z7404 u85 85) u88 88),(R u79 Z344 79)⟩,⟨(R Z1204 u22 22),(R (R Z4928 u38 38) u102 102),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2329,(R (R Z5724 u38 38) u102 102),Z2329,Z2329⟩,⟨(R u108 Z3117 108),Z6568,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z517 15),Z4348,(R (R Z7566 u88 88) u118 118),(R u15 Z517 15)⟩,⟨(R u94 Z1529 94),Z5099,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2519 49),Z5836,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3266 63),(R Z6734 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z693,(R Z4668 u106 106),(R Z7851 u118 118),Z693⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5259 u38 38) u102 102),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2700,(R (R Z6054 u28 28) u70 70),Z2700,Z2700⟩,⟨Z3460,(R (R Z6899 u70 70) u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z152,Z3716,Z7154,Z152⟩,⟨(R Z966 u81 81),Z4855,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z2134 u106 106),Z5607,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u26 Z2981 26),(R Z6380 u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z378,Z3885,(R Z7491 u88 88),Z378⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z4993 u38 38) u102 102),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2354,Z5745,Z2354,Z2354⟩,⟨(R u127 Z3165 127),Z6604,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4469,(R (R Z7671 u28 28) u118 118),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5140,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),Z5859,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3298 127),Z6778,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4736,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1917,(R Z5294 u106 106),Z1917,Z1917⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6098 u70 70),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3525,(R (R (R Z6957 u70 70) u88 88) u118 118),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R (R Z7036 u70 70) u118 118),(R u1 Z18 1)⟩,⟨(R u79 Z757 79),Z4764,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2022,(R (R Z5445 u38 38) u102 102),Z2022,Z2022⟩,⟨Z2855,Z6159,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z199 1),Z3765,(R Z7313 u88 88),(R u1 Z199 1)⟩,⟨Z1037,(R Z4885 u106 106),Z1037,Z1037⟩,⟨(R Z2214 u44 44),(R Z5656 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3049 127),Z6448,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4092,(R Z7528 u88 88),(R u65 Z441 65)⟩,⟨Z1390,(R (R Z5028 u38 38) u102 102),Z1390,Z1390⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R (R Z5801 u38 38) u102 102) u106 106),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3232 63),Z6663,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u108 Z610 108),Z4540,Z7755,(R u108 Z610 108)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5174 u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2633 113),Z5966,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3359,(R Z6822 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R Z7089 u88 88),(R u1 Z40 1)⟩,⟨(R u79 Z789 79),(R (R Z4804 u38 38) u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u100 Z2062 100),(R (R Z5477 u38 38) u102 102),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R (R Z2908 u88 88) u118 118),Z6280,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3826,Z7363,(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),Z4908,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2295,Z5695,Z2295,Z2295⟩,⟨(R (R Z3097 u28 28) u44 44),Z6544,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u26 Z478 26),Z4175,(R Z7549 u88 88),(R u26 Z478 26)⟩,⟨(R Z1444 u90 90),Z5055,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R Z2479 u44 44),(R Z5817 u106 106),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3254 127),Z6708,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4620 u38 38) u102 102),Z7802,(R u79 Z656 79)⟩,⟨(R u100 Z1845 100),(R (R Z5213 u38 38) u102 102),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u100 Z2679 100),Z6019,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3433,Z6871,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3686,Z7131,(R u65 Z115 65)⟩,⟨Z924,Z4838,Z924,Z924⟩,⟨Z2104,Z5505,Z2104,Z2104⟩,⟨(R u113 Z2953 113),(R Z6338 u85 85),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z354,Z3866,(R (R Z7410 u85 85) u88 88),Z354⟩,⟨(R u26 Z1238 26),Z4955,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2339,Z5730,Z2339,Z2339⟩,⟨(R u63 Z3127 63),Z6579,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4360,(R Z7628 u118 118),(R u15 Z525 15)⟩,⟨(R u94 Z1536 94),(R (R Z5118 u38 38) u102 102),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2526 113),(R Z5843 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),Z6744,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4684,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5266,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u49 Z2707 49),(R Z6063 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3467,(R Z6923 u70 70),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3724,Z7159,(R Z164 u36 36)⟩,⟨Z976,(R (R Z4868 u38 38) u102 102),Z976,Z976⟩,⟨Z2143,(R (R Z5621 u38 38) u102 102),Z2143,Z2143⟩,⟨Z3002,(R Z6390 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z3984,(R (R Z7499 u88 88) u118 118),(R (R Z403 u70 70) u88 88)⟩,⟨(R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30),Z5001,(R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30),(R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30)⟩,⟨Z2361,Z5749,Z2361,Z2361⟩,⟨Z3185,Z6619,Z3185,Z3185⟩⟩,⟨⟨(R Z587 u44 44),Z4484,(R Z7684 u28 28),(R Z587 u44 44)⟩,⟨(R (R Z1628 u28 28) u30 30),Z5145,(R (R Z1628 u28 28) u30 30),(R (R Z1628 u28 28) u30 30)⟩,⟨(R u49 Z2549 49),Z5864,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3317,(R (R Z6791 u85 85) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4742 u38 38) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1922 u102 102),Z5299,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2811 63),(R Z6112 u85 85),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3547,(R (R Z6972 u28 28) u70 70),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,Z7065,(R u65 Z23 65)⟩,⟨(R u15 Z761 15),Z4769,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2028,Z5453,Z2028,Z2028⟩,⟨Z2870,Z6168,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z212 1),Z3774,(R Z7319 u88 88),(R u1 Z212 1)⟩,⟨Z1130,Z4889,Z1130,Z1130⟩,⟨Z2229,Z5661,Z2229,Z2229⟩,⟨(R u127 Z3057 127),(R Z6462 u28 28),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4108,(R Z7532 u88 88),(R u65 Z450 65)⟩,⟨Z1426,Z5035,Z1426,Z1426⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5805 u38 38) u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),Z6669,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4592 u38 38) u102 102),Z7763,(R u15 Z619 15)⟩,⟨(R Z1737 u38 38),Z5178,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2645,Z5978,Z2645,Z2645⟩,⟨Z3376,(R (R Z6827 u28 28) u118 118),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3649,(R Z7094 u88 88),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 Z793 79),Z4810,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2066,Z5484,Z2066,Z2066⟩,⟨Z2912,Z6290,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z320 15),Z3830,Z7392,(R u15 Z320 15)⟩,⟨Z1190,Z4915,Z1190,Z1190⟩,⟨Z2303,Z5706,Z2303,Z2303⟩,⟨(R u108 Z3107 108),Z6556,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z506 u90 90),Z4196,(R Z7554 u88 88),(R Z506 u90 90)⟩,⟨(R Z1468 u30 30),(R (R Z5064 u38 38) u102 102),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2494,Z5823,Z2494,Z2494⟩,⟨(R u127 Z3258 127),(R (R Z6717 u70 70) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4636,Z7819,(R u79 Z660 79)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5220,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2684,Z6028,Z2684,Z2684⟩,⟨Z3439,(R Z6879 u118 118),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3691,Z7136,(R u65 Z126 65)⟩,⟨Z943,Z4845,Z943,Z943⟩,⟨Z2109,Z5587,Z2109,Z2109⟩,⟨Z2961,(R Z6349 u88 88),Z2961,Z2961⟩⟩,⟨⟨Z364,Z3875,(R (R Z7433 u28 28) u85 85),Z364⟩,⟨Z1261,Z4963,Z1261,Z1261⟩,⟨Z2343,(R Z5735 u106 106),Z2343,Z2343⟩,⟨(R u63 Z3139 63),Z6590,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4436 u38 38) u102 102),(R Z7646 u28 28),(R u79 Z539 79)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5124,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2531 113),(R Z5848 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3274 63),(R Z6764 u85 85),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u94 Z709 94),Z4700,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1871,(R (R Z5279 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u113 Z2738 113),(R Z6087 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3505,(R (R (R Z6944 u70 70) u85 85) u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z173,Z3739,(R Z7168 u118 118),Z173⟩,⟨(R (R Z992 u18 18) u28 28),(R (R Z4872 u38 38) u102 102),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨Z2153,Z5628,Z2153,Z2153⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z6395 u88 88) u118 118),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4024 u106 106),(R (R Z7504 u28 28) u88 88),(R u1 Z408 1)⟩,⟨Z1341,Z5007,Z1341,Z1341⟩,⟨(R Z2372 u38 38),(R (R (R Z5789 u38 38) u102 102) u106 106),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R Z3199 u30 30),Z6628,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4500,Z7733,(R (R Z591 u28 28) u44 44)⟩,⟨(R u94 Z1644 94),(R (R (R Z5158 u38 38) u102 102) u106 106),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2575 113),Z5870,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3321,(R Z6797 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z744 79),Z4748,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1980,Z5310,Z1980,Z1980⟩,⟨(R u63 Z2823 63),(R Z6122 u28 28),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3564,(R Z6995 u70 70),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,(R (R Z7007 u70 70) u118 118),(R u1 Z4 1)⟩,⟨(R u79 Z749 79),Z4755,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2003,(R (R Z5434 u38 38) u102 102),Z2003,Z2003⟩,⟨(R u127 Z2840 127),Z6136,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u100 Z182 100),Z3758,(R (R Z7293 u85 85) u88 88),(R u100 Z182 100)⟩,⟨Z1005,Z4877,Z1005,Z1005⟩,⟨(R Z2159 u44 44),Z5647,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3023 63),Z6412,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4044,(R (R (R Z7510 u28 28) u88 88) u118 118),(R u1 Z421 1)⟩,⟨Z1369,(R (R Z5021 u38 38) u102 102),Z1369,Z1369⟩,⟨Z2384,(R (R Z5794 u38 38) u102 102),Z2384,Z2384⟩,⟨(R u94 Z3210 94),Z6643,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z603,(R (R Z4519 u38 38) u102 102),Z7744,Z603⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5163 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),Z5922,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3327,(R Z6803 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R Z7081 u85 85),(R u65 Z30 65)⟩,⟨(R u15 Z766 15),Z4780,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2040,Z5460,Z2040,Z2040⟩,⟨Z2878,Z6254,Z2878,Z2878⟩⟩,⟨⟨Z258,Z3810,(R Z7336 u28 28),Z258⟩,⟨Z1153,Z4898,Z1153,Z1153⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z5677 u38 38) u102 102),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3073,(R (R Z6488 u28 28) u118 118),Z3073,Z3073⟩⟩,⟨⟨(R u26 Z465 26),Z4120,(R Z7538 u88 88),(R u26 Z465 26)⟩,⟨Z1437,(R Z5041 u106 106),Z1437,Z1437⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5810 u38 38) u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3247 63),(R Z6696 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4600 u38 38) u102 102),(R Z7768 u118 118),(R u15 Z633 15)⟩,⟨(R Z1786 u36 36),Z5187,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2665,Z5995,Z2665,Z2665⟩,⟨Z3394,(R Z6846 u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z88,Z3666,(R Z7111 u28 28),Z88⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4829 u38 38) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2083,(R Z5493 u106 106),Z2083,Z2083⟩,⟨(R u49 Z2930 49),(R Z6310 u85 85),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3854,(R (R Z7398 u85 85) u88 88),(R u79 Z340 79)⟩,⟨Z1201,Z4920,Z1201,Z1201⟩,⟨Z2326,(R (R Z5721 u38 38) u102 102),Z2326,Z2326⟩,⟨Z3112,(R Z6563 u118 118),Z3112,Z3112⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4328,(R Z7563 u88 88),(R (R Z511 u90 90) u106 106)⟩,⟨(R u94 Z1480 94),(R Z5095 u106 106),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2514 49),Z5833,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),(R Z6728 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z686,(R Z4656 u106 106),Z7839,Z686⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5247,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u100 Z2692 100),(R (R Z6042 u70 70) u85 85),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3455,(R (R Z6887 u70 70) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z141,Z3703,Z7146,Z141⟩,⟨Z952,Z4851,Z952,Z952⟩,⟨(R Z2130 u106 106),Z5604,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2977,(R Z6363 u88 88),Z2977,Z2977⟩⟩,⟨⟨Z372,Z3881,(R (R Z7486 u85 85) u118 118),Z372⟩,⟨(R (R Z1282 u81 81) u90 90),Z4988,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2349,Z5741,Z2349,Z2349⟩,⟨(R u127 Z3162 127),Z6599,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4460,(R Z7667 u28 28),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5135,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z5855,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3295 127),Z6775,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4728,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1896 u38 38),Z5288,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2775 u22 22),(R (R Z6094 u70 70) u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3519,(R (R Z6952 u70 70) u88 88),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R Z7026 u70 70),(R u1 Z9 1)⟩,⟨(R u79 Z753 79),Z4760,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2013,Z5441,Z2013,Z2013⟩,⟨(R u127 Z2849 127),Z6148,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u100 Z187 100),Z3762,(R (R Z7308 u28 28) u88 88),(R u100 Z187 100)⟩,⟨(R u82 Z1012 82),Z4881,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2204,Z5652,Z2204,Z2204⟩,⟨(R u63 Z3035 63),Z6440,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4072,(R Z7524 u88 88),(R u65 Z434 65)⟩,⟨Z1381,(R (R Z5025 u38 38) u102 102),Z1381,Z1381⟩,⟨(R Z2397 u106 106),(R (R (R Z5798 u38 38) u102 102) u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u94 Z3219 94),Z6652,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4527 u106 106),Z7751,(R u108 Z607 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5169,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),Z5942,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3353,Z6817,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,(R Z7086 u88 88),(R u1 Z36 1)⟩,⟨(R u79 Z786 79),Z4800,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5473 u38 38) u102 102),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2884,Z6266,Z2884,Z2884⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3816,Z7359,(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1176 u85 85) u88 88),Z4902,(R (R Z1176 u85 85) u88 88),(R (R Z1176 u85 85) u88 88)⟩,⟨(R u108 Z2287 108),(R Z5689 u106 106),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R (R Z3094 u28 28) u44 44),Z6540,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z474,(R Z4164 u106 106),(R Z7545 u88 88),Z474⟩,⟨(R Z1441 u90 90),Z5052,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R Z2476 u44 44),(R (R Z5814 u38 38) u102 102),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3251 127),(R Z6703 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4611 u38 38) u102 102),(R Z7792 u118 118),(R u79 Z646 79)⟩,⟨(R u100 Z1796 100),Z5191,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2672 u36 36),Z6015,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3417,(R Z6867 u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3682,(R (R Z7116 u28 28) u118 118),(R u1 Z101 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z4835,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2095,Z5502,Z2095,Z2095⟩,⟨(R u113 Z2946 113),(R Z6323 u85 85),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3861,(R (R Z7407 u85 85) u88 88),(R u79 Z346 79)⟩,⟨(R Z1205 u22 22),Z4934,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2330,(R Z5725 u106 106),Z2330,Z2330⟩,⟨Z3119,Z6571,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z518 15),Z4353,(R Z7577 u28 28),(R u15 Z518 15)⟩,⟨(R u94 Z1530 94),Z5100,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2520 49),(R Z5838 u106 106),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3267 63),(R Z6736 u28 28),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4672 u106 106),(R Z7852 u118 118),(R Z694 u30 30)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5261 u106 106),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u49 Z2701 49),(R (R Z6055 u28 28) u70 70),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3462,(R Z6900 u70 70),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z158,Z3718,Z7155,Z158⟩,⟨(R Z967 u81 81),Z4856,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2135,(R (R (R Z5618 u38 38) u102 102) u106 106),Z2135,Z2135⟩,⟨(R u26 Z2984 26),(R Z6387 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3886,(R Z7493 u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R Z1287 u81 81),Z4998,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2355,Z5746,Z2355,Z2355⟩,⟨(R u127 Z3166 127),Z6608,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z562,Z4471,(R Z7672 u28 28),Z562⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5141 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2544 49),Z5860,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3299 127),(R (R Z6779 u85 85) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4738,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1918 u102 102),(R Z5295 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6099 u70 70),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3536,(R (R Z6958 u70 70) u88 88),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R Z7054 u88 88),(R u65 Z19 65)⟩,⟨Z758,Z4765,Z758,Z758⟩,⟨Z2024,Z5450,Z2024,Z2024⟩,⟨Z2859,Z6160,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z200 1),Z3767,(R Z7314 u88 88),(R u1 Z200 1)⟩,⟨(R Z1046 u22 22),(R Z4886 u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 Z2217 108),Z5657,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3050 127),(R Z6454 u28 28),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4096 u106 106),(R (R Z7529 u88 88) u118 118),(R u65 Z446 65)⟩,⟨Z1392,Z5030,Z1392,Z1392⟩,⟨Z2401,(R (R Z5802 u38 38) u102 102),Z2401,Z2401⟩,⟨(R u63 Z3233 63),Z6664,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4544,Z7756,(R u108 Z611 108)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5175 u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2634 113),(R Z5970 u85 85),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3372,(R Z6823 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R Z7091 u88 88),(R u1 Z42 1)⟩,⟨(R u79 Z790 79),(R Z4806 u106 106),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u100 Z2063 100),(R (R Z5478 u38 38) u102 102),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6282,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3827,(R Z7368 u118 118),(R u15 Z309 15)⟩,⟨Z1187,Z4910,Z1187,Z1187⟩,⟨Z2300,Z5702,Z2300,Z2300⟩,⟨Z3099,Z6547,Z3099,Z3099⟩⟩,⟨⟨Z481,Z4176,(R (R Z7550 u88 88) u118 118),Z481⟩,⟨Z1445,Z5056,Z1445,Z1445⟩,⟨(R u108 Z2491 108),(R Z5819 u106 106),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 Z3255 127),(R Z6711 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4624 u106 106),Z7804,(R u79 Z657 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5215 u106 106),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2680,Z6020,Z2680,Z2680⟩,⟨Z3434,(R Z6872 u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3688,Z7133,(R u65 Z116 65)⟩,⟨Z934,(R (R Z4840 u38 38) u102 102),Z934,Z934⟩,⟨Z2105,Z5506,Z2105,Z2105⟩,⟨(R u113 Z2955 113),(R (R Z6342 u85 85) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z356,Z3868,(R Z7422 u85 85),Z356⟩,⟨(R u26 Z1242 26),(R (R Z4957 u38 38) u102 102),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2340,Z5731,Z2340,Z2340⟩,⟨(R u63 Z3128 63),Z6580,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z529 15),Z4364,Z7631,(R u15 Z529 15)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5119,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2527 113),(R Z5845 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),Z6745,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u94 Z703 94),Z4688,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u100 Z1863 100),Z5267,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u49 Z2712 49),(R Z6067 u70 70),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3498,(R Z6929 u70 70),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3733,Z7160,(R Z165 u36 36)⟩,⟨Z977,(R (R (R Z4869 u38 38) u102 102) u106 106),Z977,Z977⟩,⟨Z2144,(R (R Z5622 u38 38) u102 102),Z2144,Z2144⟩,⟨(R Z3012 u106 106),(R Z6391 u88 88),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z404 u88 88),Z3992,(R Z7500 u88 88),(R Z404 u88 88)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R Z5003 u38 38) u102 102),(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,⟨Z2364,Z5750,Z2364,Z2364⟩,⟨Z3191,Z6620,Z3191,Z3191⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4488 u106 106),(R (R Z7685 u28 28) u118 118),(R (R Z588 u28 28) u44 44)⟩,⟨(R (R Z1629 u28 28) u30 30),Z5146,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u113 Z2569 113),Z5865,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3318,(R Z6793 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z741 15),Z4743,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1923,Z5307,Z1923,Z1923⟩,⟨(R u63 Z2814 63),(R Z6115 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3550,(R (R Z6975 u28 28) u70 70),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,(R Z7066 u118 118),(R u65 Z24 65)⟩,⟨(R u15 Z762 15),Z4773,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2029,(R (R Z5455 u38 38) u102 102),Z2029,Z2029⟩,⟨Z2871,(R Z6234 u85 85),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z213 1),Z3793,(R Z7330 u118 118),(R u1 Z213 1)⟩,⟨Z1132,Z4890,Z1132,Z1132⟩,⟨Z2241,(R (R Z5672 u38 38) u102 102),Z2241,Z2241⟩,⟨(R u127 Z3061 127),(R Z6470 u28 28),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4112,(R Z7533 u88 88),(R u65 Z452 65)⟩,⟨Z1427,(R Z5036 u106 106),Z1427,Z1427⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5806 u38 38) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3239 63),Z6672,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4593 u38 38) u102 102) u106 106),(R Z7764 u118 118),(R u15 Z620 15)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5179,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2647,(R Z5982 u28 28),Z2647,Z2647⟩,⟨Z3378,(R Z6828 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R Z7095 u28 28),(R u65 Z65 65)⟩,⟨(R u79 Z794 79),Z4811,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u100 Z2073 100),Z5486,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u49 Z2920 49),Z6292,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3831,(R Z7393 u118 118),(R u79 Z328 79)⟩,⟨Z1191,Z4916,Z1191,Z1191⟩,⟨Z2304,(R (R Z5717 u38 38) u102 102),Z2304,Z2304⟩,⟨Z3108,Z6558,Z3108,Z3108⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4217 u38 38) u102 102),(R (R Z7555 u88 88) u118 118),(R Z507 u106 106)⟩,⟨(R Z1469 u30 30),Z5070,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u108 Z2498 108),Z5824,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3259 127),(R (R Z6719 u28 28) u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z669,Z4640,Z7822,Z669⟩,⟨(R u100 Z1851 100),Z5221,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u100 Z2685 100),(R Z6030 u70 70),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3445,Z6880,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3694,Z7138,(R u65 Z127 65)⟩,⟨Z948,Z4846,Z948,Z948⟩,⟨Z2121,(R (R Z5589 u38 38) u102 102),Z2121,Z2121⟩,⟨Z2965,(R (R Z6353 u28 28) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z365,Z3876,(R Z7450 u85 85),Z365⟩,⟨Z1273,Z4964,Z1273,Z1273⟩,⟨Z2344,(R Z5736 u106 106),Z2344,Z2344⟩,⟨(R u63 Z3140 63),Z6591,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4440,(R Z7648 u28 28),(R u79 Z543 79)⟩,⟨(R u94 (R Z1549 u90 90) 94),Z5126,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2532 113),(R Z5849 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3291 127),(R Z6765 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z710,Z4708,Z710,Z710⟩,⟨Z1885,(R (R Z5281 u38 38) u102 102),Z1885,Z1885⟩,⟨(R u113 Z2743 113),(R Z6088 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3506,(R (R Z6946 u70 70) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z175,Z3741,Z7169,Z175⟩,⟨(R u82 Z998 82),(R (R Z4873 u38 38) u102 102),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2154,(R Z5634 u106 106),Z2154,Z2154⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6397 u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z411 1),Z4028,(R (R Z7505 u28 28) u88 88),(R u1 Z411 1)⟩,⟨(R Z1362 u28 28),Z5008,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2373 u38 38),(R (R Z5790 u38 38) u102 102),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R Z3200 u30 30),Z6631,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u108 Z595 108),Z4504,Z7737,(R u108 Z595 108)⟩,⟨(R u94 Z1645 94),(R (R Z5159 u38 38) u102 102),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z5871,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3322,(R Z6798 u88 88),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z745 79),Z4749,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1989,Z5311,Z1989,Z1989⟩,⟨(R u63 Z2824 63),(R Z6123 u28 28),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3566,(R Z6997 u70 70),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R Z7018 u70 70),(R u1 Z5 1)⟩,⟨(R u79 Z750 79),Z4756,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2004,(R Z5436 u106 106),Z2004,Z2004⟩,⟨(R u127 Z2841 127),Z6140,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z184,Z3759,(R (R Z7295 u28 28) u85 85),Z184⟩,⟨Z1006,Z4878,Z1006,Z1006⟩,⟨(R Z2162 u44 44),Z5649,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3024 63),Z6423,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4048,(R (R Z7511 u28 28) u88 88),(R u1 Z423 1)⟩,⟨Z1371,(R (R (R Z5022 u38 38) u102 102) u106 106),Z1371,Z1371⟩,⟨Z2390,(R (R Z5795 u38 38) u102 102),Z2390,Z2390⟩,⟨(R u94 Z3213 94),Z6644,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4520 u38 38) u102 102),(R Z7746 u118 118),(R u108 Z604 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5164 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),Z5930,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3328,(R (R Z6804 u88 88) u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R Z7082 u88 88),(R u65 Z32 65)⟩,⟨(R u15 Z767 15),Z4781,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2050,Z5461,Z2050,Z2050⟩,⟨Z2880,Z6256,Z2880,Z2880⟩⟩,⟨⟨(R Z268 u22 22),Z3811,(R Z7340 u28 28),(R Z268 u22 22)⟩,⟨Z1154,Z4899,Z1154,Z1154⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z5678 u38 38) u102 102),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3082,Z6534,Z3082,Z3082⟩⟩,⟨⟨(R u26 Z471 26),Z4140,(R Z7539 u88 88),(R u26 Z471 26)⟩,⟨Z1438,Z5047,Z1438,Z1438⟩,⟨Z2454,(R (R Z5811 u38 38) u102 102),Z2454,Z2454⟩,⟨(R u127 Z3248 127),Z6697,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4604 u38 38) u102 102),Z7781,(R u15 Z634 15)⟩,⟨(R Z1787 u36 36),Z5188,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2668 u36 36),Z6000,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3395,Z6847,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3668,(R Z7112 u28 28),(R u1 Z90 1)⟩,⟨(R u86 (R u82 Z902 82) 86),(R Z4831 u106 106),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z2084,Z5495,Z2084,Z2084⟩,⟨(R u49 Z2932 49),(R Z6311 u85 85),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3858,(R (R (R Z7399 u28 28) u85 85) u88 88),(R u79 Z341 79)⟩,⟨Z1202,Z4922,Z1202,Z1202⟩,⟨Z2327,(R (R Z5722 u38 38) u102 102),Z2327,Z2327⟩,⟨(R u108 Z3113 108),(R Z6564 u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z512,(R (R Z4336 u38 38) u102 102),(R (R Z7564 u88 88) u118 118),Z512⟩,⟨(R Z1499 u85 85),Z5097,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u49 Z2517 49),Z5834,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3264,(R (R Z6729 u70 70) u118 118),Z3264,Z3264⟩⟩,⟨⟨Z689,(R Z4660 u106 106),Z7841,Z689⟩,⟨(R u100 Z1856 100),(R (R Z5249 u38 38) u102 102),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u100 Z2693 100),(R (R Z6047 u70 70) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3456,(R Z6891 u70 70),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z146,Z3708,Z7151,Z146⟩,⟨(R Z964 u81 81),(R Z4852 u106 106),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z2131 u106 106),Z5605,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u26 Z2978 26),(R Z6364 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z375,Z3882,(R (R Z7488 u85 85) u118 118),Z375⟩,⟨(R (R Z1283 u81 81) u90 90),Z4990,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2351,Z5742,Z2351,Z2351⟩,⟨(R u127 Z3163 127),Z6600,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4464,(R Z7669 u28 28),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5137,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2541,Z5857,Z2541,Z2541⟩,⟨(R u127 Z3296 127),Z6776,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4732,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1911,Z5289,Z1911,Z1911⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6095 u70 70) u118 118),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3521,(R (R Z6955 u70 70) u88 88),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,(R Z7033 u70 70),(R u1 Z12 1)⟩,⟨(R u79 Z754 79),(R Z4761 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2015,Z5442,Z2015,Z2015⟩,⟨(R u127 Z2850 127),Z6155,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z188,Z3763,(R Z7310 u88 88),Z188⟩,⟨Z1016,Z4882,Z1016,Z1016⟩,⟨(R Z2210 u44 44),(R (R Z5654 u38 38) u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3037 63),(R Z6442 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4076,(R Z7525 u88 88),(R u65 Z437 65)⟩,⟨Z1382,(R (R Z5026 u38 38) u102 102),Z1382,Z1382⟩,⟨(R Z2398 u102 102),(R (R (R Z5799 u38 38) u102 102) u106 106),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u94 Z3222 94),Z6659,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z608,Z4532,(R Z7752 u118 118),Z608⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5171,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),(R Z5954 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3355,(R Z6819 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,(R Z7087 u88 88),(R u1 Z37 1)⟩,⟨(R u79 Z787 79),Z4801,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R (R Z5474 u38 38) u102 102) u106 106),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R Z2906 u118 118),Z6272,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3817,(R Z7360 u118 118),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1177 u85 85) u88 88),Z4903,(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z5690 u106 106),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R (R Z3095 u28 28) u44 44),Z6542,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u26 Z475 26),Z4172,(R Z7546 u88 88),(R u26 Z475 26)⟩,⟨(R Z1442 u90 90),Z5053,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R Z2477 u44 44),(R (R Z5815 u38 38) u102 102),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3252 127),(R Z6704 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4612 u38 38) u102 102),Z7793,(R u79 Z647 79)⟩,⟨Z1808,Z5192,Z1808,Z1808⟩,⟨(R Z2673 u36 36),Z6016,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3420,Z6868,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3683,(R Z7117 u28 28),(R u1 Z103 1)⟩,⟨Z917,Z4836,Z917,Z917⟩,⟨Z2096,Z5503,Z2096,Z2096⟩,⟨(R u113 Z2947 113),(R Z6328 u85 85),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z349,Z3863,(R (R Z7408 u85 85) u88 88),Z349⟩,⟨Z1235,Z4953,Z1235,Z1235⟩,⟨Z2331,Z5728,Z2331,Z2331⟩,⟨Z3124,Z6572,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z519 15),Z4355,(R Z7595 u118 118),(R u15 Z519 15)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5101,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u49 Z2524 49),(R Z5839 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3268 63),Z6738,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z695 u30 30),Z4676,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u100 Z1860 100),Z5264,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2705 49),(R (R Z6056 u28 28) u70 70),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3463,(R (R Z6918 u70 70) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z162,Z3719,(R Z7156 u118 118),Z162⟩,⟨(R Z969 u81 81),Z4857,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2141,(R (R Z5619 u38 38) u102 102),Z2141,Z2141⟩,⟨Z2986,(R Z6388 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R Z401 u70 70),Z3976,(R Z7494 u88 88),(R Z401 u70 70)⟩,⟨(R u26 Z1298 26),Z4999,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2358,Z5747,Z2358,Z2358⟩,⟨Z3175,Z6616,Z3175,Z3175⟩⟩,⟨⟨Z565,Z4472,(R Z7677 u28 28),Z565⟩,⟨Z1606,Z5143,Z1606,Z1606⟩,⟨(R u49 Z2546 49),Z5861,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3300 127),(R (R Z6781 u28 28) u85 85),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4739,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1919 u102 102),(R Z5296 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2806,Z6106,Z2806,Z2806⟩,⟨Z3542,(R (R Z6969 u70 70) u118 118),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,Z7058,(R u65 Z20 65)⟩,⟨(R u15 Z759 15),Z4766,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2025,Z5451,Z2025,Z2025⟩,⟨Z2860,(R Z6163 u118 118),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z201 1),Z3769,(R Z7317 u88 88),(R u1 Z201 1)⟩,⟨(R Z1048 u22 22),(R Z4887 u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 Z2218 108),Z5659,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3051 127),(R Z6455 u28 28),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4100,(R Z7530 u88 88),(R u65 Z447 65)⟩,⟨Z1393,Z5032,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5803 u38 38) u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3235 63),(R Z6667 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z612,Z4548,(R Z7757 u118 118),Z612⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5176 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2635 113),(R Z5973 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3373,(R Z6825 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,(R Z7092 u88 88),(R u1 Z44 1)⟩,⟨(R u79 Z791 79),Z4807,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2064,(R (R Z5479 u38 38) u102 102),Z2064,Z2064⟩,⟨(R Z2910 u88 88),(R Z6286 u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z315 15),Z3828,Z7385,(R u15 Z315 15)⟩,⟨Z1188,(R (R Z4912 u38 38) u102 102),Z1188,Z1188⟩,⟨Z2301,Z5704,Z2301,Z2301⟩,⟨(R u108 Z3100 108),Z6548,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z486,Z4184,(R Z7551 u88 88),Z486⟩,⟨(R Z1446 u90 90),Z5058,(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u108 Z2492 108),(R Z5820 u106 106),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3256 127),(R Z6712 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4628,Z7807,(R u79 Z658 79)⟩,⟨(R u100 Z1847 100),Z5218,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2681 100),(R Z6022 u118 118),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3436,Z6873,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3689,Z7134,(R u65 Z117 65)⟩,⟨Z940,(R Z4842 u106 106),Z940,Z940⟩,⟨Z2107,Z5507,Z2107,Z2107⟩,⟨(R u113 Z2956 113),(R (R Z6344 u85 85) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z359,Z3873,(R (R Z7427 u28 28) u85 85),Z359⟩,⟨Z1251,Z4958,Z1251,Z1251⟩,⟨Z2341,(R Z5732 u106 106),Z2341,Z2341⟩,⟨(R u63 Z3137 63),Z6587,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z530 15),Z4368,(R Z7632 u118 118),(R u15 Z530 15)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5120 u106 106),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2528 113),(R Z5846 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),(R Z6746 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z704,Z4692,Z704,Z704⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5277 u38 38) u102 102),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u49 Z2717 49),(R Z6075 u70 70),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3500,(R (R Z6930 u70 70) u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3735,Z7162,(R Z166 u36 36)⟩,⟨Z980,(R (R Z4870 u38 38) u102 102),Z980,Z980⟩,⟨Z2145,(R (R Z5623 u38 38) u102 102),Z2145,Z2145⟩,⟨(R Z3013 u90 90),(R Z6392 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4008,(R (R Z7502 u28 28) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R (R u26 (R Z1313 u18 18) 26) u30 30),Z5004,(R (R u26 (R Z1313 u18 18) 26) u30 30),(R (R u26 (R Z1313 u18 18) 26) u30 30)⟩,⟨Z2367,Z5751,Z2367,Z2367⟩,⟨Z3194,(R Z6623 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4492,(R Z7686 u28 28),(R (R Z589 u28 28) u44 44)⟩,⟨(R Z1630 u30 30),Z5147,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2570 113),Z5867,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3319,(R (R Z6794 u28 28) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z742 79),(R Z4744 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1977,Z5308,Z1977,Z1977⟩,⟨(R u63 Z2815 63),(R Z6116 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3553,(R (R Z6979 u28 28) u70 70),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,Z7067,(R u65 Z25 65)⟩,⟨(R u15 Z763 15),(R (R Z4775 u38 38) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2030,Z5456,Z2030,Z2030⟩,⟨Z2872,(R Z6238 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z233 65),Z3794,Z7331,(R u65 Z233 65)⟩,⟨Z1133,Z4891,Z1133,Z1133⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R (R Z5673 u38 38) u102 102) u106 106),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3062 127),(R Z6484 u28 28),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z455,Z4116,(R Z7535 u88 88),Z455⟩,⟨Z1428,(R Z5037 u106 106),Z1428,Z1428⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5807 u38 38) u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3241 63),Z6691,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4595 u38 38) u102 102) u106 106),Z7765,(R u15 Z621 15)⟩,⟨Z1765,Z5183,Z1765,Z1765⟩,⟨Z2652,Z5990,Z2652,Z2652⟩,⟨Z3380,Z6842,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3661,Z7098,(R u82 (R u65 Z69 65) 82)⟩,⟨Z810,Z4812,Z810,Z810⟩,⟨(R u100 Z2074 100),(R Z5490 u106 106),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u49 Z2921 49),(R Z6298 u85 85),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3832,(R Z7395 u118 118),(R u79 Z331 79)⟩,⟨Z1192,Z4917,Z1192,Z1192⟩,⟨Z2312,(R (R (R Z5718 u38 38) u102 102) u106 106),Z2312,Z2312⟩,⟨(R u108 Z3109 108),Z6559,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z4219 u38 38) u102 102),(R Z7556 u88 88),(R (R Z508 u90 90) u106 106)⟩,⟨(R Z1470 u30 30),Z5089,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2504,Z5826,Z2504,Z2504⟩,⟨(R u127 Z3260 127),(R Z6721 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z671,Z4644,Z7829,Z671⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5236,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2686,(R Z6031 u70 70),Z2686,Z2686⟩,⟨Z3451,(R Z6881 u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3696,Z7139,(R u65 Z128 65)⟩,⟨Z949,Z4847,Z949,Z949⟩,⟨Z2122,(R (R Z5599 u38 38) u102 102),Z2122,Z2122⟩,⟨Z2966,(R (R Z6354 u28 28) u88 88),Z2966,Z2966⟩⟩,⟨⟨Z366,Z3878,(R (R Z7451 u85 85) u118 118),Z366⟩,⟨Z1274,Z4965,Z1274,Z1274⟩,⟨Z2345,(R Z5737 u106 106),Z2345,Z2345⟩,⟨(R u127 Z3151 127),Z6592,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4444 u106 106),(R Z7649 u28 28),(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5127,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2534 113),(R Z5850 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3292 127),(R Z6767 u28 28),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u94 Z713 94),Z4712,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1892 u38 38),(R (R Z5282 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6090 u70 70),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3510,(R (R (R Z6947 u28 28) u70 70) u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3745,(R Z7170 u118 118),(R u100 Z176 100)⟩,⟨(R u82 Z999 82),(R (R Z4874 u38 38) u102 102),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2155,Z5639,Z2155,Z2155⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6399 u88 88),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z414 1),Z4032,(R (R Z7506 u28 28) u88 88),(R u1 Z414 1)⟩,⟨(R Z1363 u28 28),Z5009,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2374 u38 38),(R (R Z5791 u38 38) u102 102),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R Z3201 u30 30),Z6632,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z599,Z4508,Z7738,Z599⟩,⟨(R Z1657 u88 88),(R (R Z5160 u38 38) u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z5872,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3324,(R Z6799 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z746 79),Z4750,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1990,Z5312,Z1990,Z1990⟩,⟨(R u63 Z2826 63),Z6131,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3569,(R Z6998 u70 70),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3578,(R (R Z7020 u70 70) u118 118),(R u1 Z6 1)⟩,⟨(R u79 Z751 79),Z4757,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2006,Z5439,Z2006,Z2006⟩,⟨(R u127 Z2846 127),Z6143,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u100 Z185 100),Z3760,(R Z7304 u85 85),(R u100 Z185 100)⟩,⟨(R u82 Z1010 82),Z4879,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2189,Z5650,Z2189,Z2189⟩,⟨(R u63 Z3025 63),Z6436,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4052,(R Z7522 u88 88),(R u1 Z424 1)⟩,⟨Z1375,(R (R Z5023 u38 38) u102 102),Z1375,Z1375⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R (R Z5796 u38 38) u102 102) u106 106),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3215,(R Z6647 u118 118),Z3215,Z3215⟩⟩,⟨⟨Z605,Z4524,Z7747,Z605⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5166,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),Z5938,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3351,(R Z6805 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3633,(R (R Z7083 u28 28) u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z768 15),Z4782,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5462,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2881,Z6260,Z2881,Z2881⟩⟩,⟨⟨(R Z269 u38 38),Z3813,(R (R Z7341 u28 28) u118 118),(R Z269 u38 38)⟩,⟨Z1155,Z4900,Z1155,Z1155⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R Z5679 u38 38) u102 102),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R Z3092 u44 44),Z6535,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z472,Z4144,(R Z7543 u88 88),Z472⟩,⟨Z1439,Z5050,Z1439,Z1439⟩,⟨Z2469,(R (R Z5812 u38 38) u102 102),Z2469,Z2469⟩,⟨(R u127 Z3249 127),Z6700,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z643,(R (R Z4608 u38 38) u102 102),Z7783,Z643⟩,⟨(R Z1788 u36 36),Z5189,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2670 u36 36),Z6007,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3397,Z6859,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3670,(R Z7114 u28 28),(R u1 Z91 1)⟩,⟨(R u86 (R u82 Z903 82) 86),Z4832,(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z2087,Z5496,Z2087,Z2087⟩,⟨(R u113 Z2940 113),(R Z6312 u85 85),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3859,(R (R Z7401 u85 85) u88 88),(R u79 Z343 79)⟩,⟨(R Z1203 u22 22),Z4926,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2328,(R (R Z5723 u38 38) u102 102),Z2328,Z2328⟩,⟨(R u108 Z3116 108),Z6567,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4344 u106 106),(R Z7565 u88 88),(R u15 Z513 15)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5098,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u49 Z2518 49),Z5835,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),Z6732,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4664 u106 106),Z7850,(R Z692 u30 30)⟩,⟨(R u100 Z1857 100),Z5254,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2695,(R (R Z6048 u70 70) u88 88),Z2695,Z2695⟩,⟨Z3458,(R Z6895 u70 70),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z147,Z3710,Z7152,Z147⟩,⟨(R Z965 u81 81),Z4853,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z2133 u106 106),Z5606,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u26 Z2980 26),(R Z6375 u88 88),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨Z377,Z3883,(R (R Z7489 u28 28) u88 88),Z377⟩,⟨(R (R Z1285 u81 81) u90 90),Z4991,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2352,Z5743,Z2352,Z2352⟩,⟨(R u127 Z3164 127),Z6603,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4468,(R Z7670 u28 28),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5139 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2542 49),Z5858,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3297 127),(R Z6777 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4733,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1912,(R Z5292 u106 106),Z1912,Z1912⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6096 u70 70) u118 118),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3524,(R (R Z6956 u70 70) u88 88),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,(R (R Z7034 u70 70) u118 118),(R u1 Z15 1)⟩,⟨(R u79 Z755 79),Z4763,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2016,Z5443,Z2016,Z2016⟩,⟨(R u127 Z2852 127),Z6156,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z194,Z3764,(R Z7311 u88 88),Z194⟩,⟨(R Z1021 u88 88),(R Z4883 u106 106),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2212 u44 44),Z5655,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3045 127),(R Z6444 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4088 u38 38) u102 102),(R Z7527 u88 88),(R u65 Z440 65)⟩,⟨Z1389,(R (R Z5027 u38 38) u102 102),Z1389,Z1389⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R (R Z5800 u38 38) u102 102) u106 106),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R Z3224 u118 118),Z6660,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u108 Z609 108),Z4536,Z7753,(R u108 Z609 108)⟩,⟨Z1712,(R Z5173 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2632 113),Z5960,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3357,(R Z6821 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R Z7088 u88 88),(R u1 Z39 1)⟩,⟨(R u79 Z788 79),Z4802,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z2061 100),(R (R Z5475 u38 38) u102 102),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R Z2907 u88 88) u118 118),Z6278,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z300,Z3823,Z7361,Z300⟩,⟨(R (R Z1179 u85 85) u88 88),Z4906,(R (R Z1179 u85 85) u88 88),(R (R Z1179 u85 85) u88 88)⟩,⟨(R u108 (R Z2291 u106 106) 108),Z5694,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R (R Z3096 u28 28) u44 44),Z6543,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u26 Z476 26),Z4173,(R Z7548 u88 88),(R u26 Z476 26)⟩,⟨(R Z1443 u90 90),Z5054,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2478,(R (R Z5816 u38 38) u102 102),Z2478,Z2478⟩,⟨(R u127 Z3253 127),Z6707,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4616 u38 38) u102 102),(R Z7796 u118 118),(R u79 Z648 79)⟩,⟨Z1817,Z5211,Z1817,Z1817⟩,⟨Z2678,Z6018,Z2678,Z2678⟩,⟨Z3432,Z6870,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3684,Z7130,(R u1 Z104 1)⟩,⟨Z922,Z4837,Z922,Z922⟩,⟨Z2102,Z5504,Z2102,Z2102⟩,⟨(R u113 Z2952 113),(R Z6336 u85 85),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z353,Z3864,(R (R (R Z7409 u85 85) u88 88) u118 118),Z353⟩,⟨(R u26 Z1236 26),Z4954,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2338,Z5729,Z2338,Z2338⟩,⟨(R u63 Z3125 63),Z6575,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4356,Z7596,(R u15 Z524 15)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5116,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2525 113),(R Z5841 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),Z6742,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z696 u30 30),Z4680,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5265,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u49 Z2706 49),(R Z6062 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3465,(R (R Z6920 u28 28) u70 70),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3722,Z7157,(R Z163 u36 36)⟩,⟨Z970,Z4858,Z970,Z970⟩,⟨Z2142,(R (R Z5620 u38 38) u102 102),Z2142,Z2142⟩,⟨Z2992,(R Z6389 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3980,(R Z7498 u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R (R (R u26 (R Z1309 u18 18) 26) u28 28) u30 30),Z5000,(R (R (R u26 (R Z1309 u18 18) 26) u28 28) u30 30),(R (R (R u26 (R Z1309 u18 18) 26) u28 28) u30 30)⟩,⟨Z2360,Z5748,Z2360,Z2360⟩,⟨Z3177,Z6618,Z3177,Z3177⟩⟩,⟨⟨(R Z586 u28 28),(R (R Z4480 u38 38) u102 102),(R Z7682 u28 28),(R Z586 u28 28)⟩,⟨(R (R Z1627 u28 28) u30 30),Z5144,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u49 Z2547 49),Z5863,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3316,(R Z6790 u85 85),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z735 15),Z4740,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1920 u102 102),(R Z5297 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2808 63),Z6108,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3546,(R Z6970 u70 70),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,Z7062,(R u65 Z21 65)⟩,⟨(R u15 Z760 15),Z4767,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2027,Z5452,Z2027,Z2027⟩,⟨Z2865,(R Z6164 u118 118),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z211 1),Z3773,(R (R Z7318 u88 88) u118 118),(R u1 Z211 1)⟩,⟨Z1129,(R Z4888 u106 106),Z1129,Z1129⟩,⟨(R u108 Z2219 108),Z5660,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3056 127),(R Z6458 u28 28),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4104,(R Z7531 u88 88),(R u65 Z449 65)⟩,⟨Z1425,Z5033,Z1425,Z1425⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5804 u38 38) u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),(R Z6668 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z618,Z4552,Z7758,Z618⟩,⟨(R Z1736 u36 36),(R Z5177 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2636 113),(R Z5974 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3375,(R Z6826 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,(R (R Z7093 u88 88) u118 118),(R u65 Z63 65)⟩,⟨(R u79 Z792 79),Z4809,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2065,(R (R Z5480 u38 38) u102 102),Z2065,Z2065⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z6288 u118 118),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z318 15),Z3829,Z7387,(R u15 Z318 15)⟩,⟨Z1189,Z4913,Z1189,Z1189⟩,⟨Z2302,Z5705,Z2302,Z2302⟩,⟨Z3101,Z6555,Z3101,Z3101⟩⟩,⟨⟨Z496,Z4188,(R Z7553 u88 88),Z496⟩,⟨Z1447,Z5062,Z1447,Z1447⟩,⟨(R u108 Z2493 108),(R Z5822 u106 106),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3257 127),(R Z6715 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4632,Z7814,(R u79 Z659 79)⟩,⟨(R u100 Z1848 100),Z5219,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2682,Z6027,Z2682,Z2682⟩,⟨Z3437,Z6878,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3690,(R Z7135 u118 118),(R u65 Z118 65)⟩,⟨Z941,Z4843,Z941,Z941⟩,⟨Z2108,Z5508,Z2108,Z2108⟩,⟨(R u113 Z2958 113),(R Z6348 u85 85),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z360,Z3874,(R (R Z7431 u28 28) u85 85),Z360⟩,⟨Z1254,Z4962,Z1254,Z1254⟩,⟨Z2342,(R Z5734 u106 106),Z2342,Z2342⟩,⟨(R u63 Z3138 63),Z6588,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4424,(R Z7645 u28 28),(R u15 Z531 15)⟩,⟨(R u94 Z1542 94),Z5123,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2530 113),(R Z5847 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),Z6747,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u94 Z707 94),Z4696,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u100 Z1867 100),(R (R (R Z5278 u38 38) u102 102) u106 106),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u49 Z2719 49),(R Z6079 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3501,(R (R (R Z6932 u70 70) u85 85) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3737,Z7167,(R Z167 u36 36)⟩,⟨Z989,(R (R Z4871 u38 38) u102 102),Z989,Z989⟩,⟨Z2146,(R (R Z5624 u38 38) u102 102),Z2146,Z2146⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z6393 u88 88) u118 118),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z406,(R (R Z4016 u38 38) u102 102),(R (R Z7503 u28 28) u88 88),Z406⟩,⟨(R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30),(R Z5005 u106 106),(R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30),(R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30)⟩,⟨(R Z2369 u38 38),Z5752,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3198,(R Z6624 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4496,(R (R Z7687 u28 28) u118 118),(R (R Z590 u28 28) u44 44)⟩,⟨(R Z1631 u28 28),(R (R Z5157 u38 38) u102 102),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z5869,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3320,(R Z6796 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z743 79),Z4747,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1978,Z5309,Z1978,Z1978⟩,⟨(R u63 Z2820 63),Z6120,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3563,(R (R Z6981 u28 28) u70 70),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3618,(R (R Z7068 u85 85) u88 88),(R u65 Z27 65)⟩,⟨(R u15 Z764 15),Z4776,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2038,(R Z5457 u106 106),Z2038,Z2038⟩,⟨Z2875,Z6242,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z238 65),Z3799,(R Z7333 u28 28),(R u65 Z238 65)⟩,⟨Z1142,Z4894,Z1142,Z1142⟩,⟨(R u108 Z2274 108),(R (R Z5675 u38 38) u102 102),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3063 127),(R (R Z6486 u28 28) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z459,Z4117,(R Z7536 u88 88),Z459⟩,⟨Z1429,(R Z5038 u106 106),Z1429,Z1429⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5808 u38 38) u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3242 63),Z6692,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4596 u38 38) u102 102) u106 106),(R Z7766 u118 118),(R u15 Z622 15)⟩,⟨Z1782,Z5184,Z1782,Z1782⟩,⟨Z2654,Z5991,Z2654,Z2654⟩,⟨Z3392,Z6844,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,Z7106,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4826,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z2075 100),(R Z5491 u106 106),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u49 Z2927 49),(R (R Z6302 u28 28) u85 85),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3847,Z7396,(R u79 Z334 79)⟩,⟨Z1199,Z4918,Z1199,Z1199⟩,⟨Z2318,(R (R Z5719 u38 38) u102 102),Z2318,Z2318⟩,⟨Z3110,Z6560,Z3110,Z3110⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4325,(R Z7561 u88 88),(R (R Z509 u90 90) u106 106)⟩,⟨(R Z1471 u30 30),Z5091,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2509 49),Z5827,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),(R Z6722 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z676,Z4648,Z7831,Z676⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5238 u38 38) u102 102),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u100 Z2690 100),(R Z6032 u70 70),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3452,Z6882,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3697,Z7144,(R u65 Z130 65)⟩,⟨Z950,Z4848,Z950,Z950⟩,⟨Z2125,(R Z5601 u106 106),Z2125,Z2125⟩,⟨(R u26 Z2969 26),(R Z6361 u88 88),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨Z369,Z3879,(R Z7452 u85 85),Z369⟩,⟨Z1277,(R (R Z4982 u38 38) u102 102),Z1277,Z1277⟩,⟨Z2347,Z5738,Z2347,Z2347⟩,⟨(R u127 Z3152 127),(R Z6595 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4448,(R Z7651 u28 28),(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5129 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2535 113),(R Z5851 u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3293 127),Z6769,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4716,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1893 u38 38),(R (R Z5283 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2755,(R Z6091 u70 70),Z2755,Z2755⟩,⟨Z3514,(R (R Z6949 u70 70) u88 88),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z179,Z3746,Z7171,Z179⟩,⟨(R u82 Z1000 82),(R (R Z4875 u38 38) u102 102),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2156,Z5640,Z2156,Z2156⟩,⟨Z3018,(R Z6402 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z415 1),Z4036,(R (R Z7508 u28 28) u88 88),(R u1 Z415 1)⟩,⟨(R Z1364 u28 28),Z5010,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2377,(R (R Z5792 u38 38) u102 102),Z2377,Z2377⟩,⟨(R Z3203 u30 30),Z6639,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u108 Z600 108),Z4512,(R Z7739 u118 118),(R u108 Z600 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5161 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,Z5882,Z2594,Z2594⟩,⟨Z3325,(R Z6800 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z747 79),Z4751,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2001,Z5431,Z2001,Z2001⟩,⟨(R u127 Z2834 127),Z6132,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3570,(R (R Z6999 u70 70) u118 118),Z3570,Z3570⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36049 ok36049)
