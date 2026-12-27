import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s31274 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162467) (lf 990893079265771576) (lf 90117)) (node (lf 56628540153895) (lf 85767544438812) (lf 56628540153895) (lf 56628540153895)) (node (lf 42336231399437) (lf 1080963973643927606) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657395039200706664) (lf 828737102253850632) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 2885902347) (lf 107212853018652) (lf 111063828348996) (lf 2885902347)) (node (lf 1482805) (lf 963856087936303132) (lf 1482805) (lf 1482805)) (node (lf 12618104419557713788998) (lf 8043699260418551283784) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8255135803) (lf 101159096745996) (lf 8255135803) (lf 8255135803))) (node (node (lf 46732801187861) (lf 918841539252813888) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723570860085) (lf 1135017065582231592) (lf 68723570860085) (lf 68723570860085)) (node (lf 138553297944780) (lf 118760074313740) (lf 138553297944780) (lf 138553297944780)) (node (lf 3187075) (lf 882786895388966932) (lf 3187075) (lf 3187075))) (node (node (lf 14698111115) (lf 7379481334988652527632) (lf 14698111115) (lf 14698111115)) (node (lf 118210990497927) (lf 819754093865517108) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129454227497) (lf 14966882372) (lf 62129454227497) (lf 62129454227497)) (node (lf 3162419) (lf 97863783039018) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1204363) (lf 3441009) (lf 909828287046959160) (lf 1204363)) (node (lf 57727112241161) (lf 7379508363183486566428) (lf 57727112241161) (lf 57727112241161)) (node (lf 14765629636) (lf 8855337977568157040698) (lf 14765629636) (lf 14765629636)) (node (lf 8389599347) (lf 7453367386077380771848) (lf 8389599347) (lf 8389599347))) (node (node (lf 1140973575) (lf 98960543219752) (lf 972885278900027460) (lf 1140973575)) (node (lf 31339772796967) (lf 927837185984806952) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973401673) (lf 927853679062138956) (lf 5973401673) (lf 5973401673)) (node (lf 8658067517) (lf 909834881834975244) (lf 8658067517) (lf 8658067517))) (node (node (lf 3691175955) (lf 963882483530252364) (lf 3691175955) (lf 3691175955)) (node (lf 1564859) (lf 1080981565829988392) (lf 1564859) (lf 1564859)) (node (lf 876647) (lf 105014501408806) (lf 876647) (lf 876647)) (node (lf 3326217) (lf 118757188632596) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230805) (lf 9297969740255699828752) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259970569) (lf 8043645206227906461748) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957033566408) (lf 15570821224) (lf 131957033566408) (lf 131957033566408)) (node (lf 3277117) (lf 1044942872669356074) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1105927) (lf 3539321) (lf 909834881834975292) (lf 1105927)) (node (lf 11745419407) (lf 7084387479601361141788) (lf 11745419407) (lf 11745419407)) (node (lf 50033483997203) (lf 1135009369001230394) (lf 50033483997203) (lf 50033483997203)) (node (lf 13724936103171109584948) (lf 127552476479496) (lf 13724936103171109584948) (lf 13724936103171109584948))) (node (node (lf 18143082815497) (lf 138546786926627) (lf 118761349382226) (lf 18143082815497)) (node (lf 31339772813353) (lf 837769590141796392) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510733439179) (lf 981902372551442516) (lf 121510733439179) (lf 121510733439179)) (node (lf 14093889000144529899582) (lf 14496235532) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 12416376969) (lf 1080981571400237142) (lf 12416376969) (lf 12416376969)) (node (lf 565315) (lf 819750795330633774) (lf 565315) (lf 565315)) (node (lf 860261) (lf 97860763222066) (lf 860261) (lf 860261)) (node (lf 3293461) (lf 6789203551122010554406) (lf 3293461) (lf 3293461))) (node (node (lf 1319055) (lf 864770298930003984) (lf 1319055) (lf 1319055)) (node (lf 128107668906121) (lf 963869282075836468) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727060930637) (lf 9126903816) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162439) (lf 8560118010396182773810) (lf 3162439) (lf 3162439)))) (node (node (node (lf 22541129293831) (lf 878287698908119056) (lf 14764703804) (lf 22541129293831)) (node (lf 63225878437907) (lf 7527172387765978988572) (lf 63225878437907) (lf 63225878437907)) (node (lf 51132995625029) (lf 927847084408291392) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147449) (lf 828753594659684364) (lf 8121147449) (lf 8121147449))) (node (node (lf 5570256915) (lf 981891933230809140) (lf 5570256915) (lf 5570256915)) (node (lf 1531963) (lf 102262634922024) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 105012487602184) (lf 6241869853) (lf 6241869853)) (node (lf 2105473) (lf 8117315071340380995604) (lf 2105473) (lf 2105473))) (node (node (lf 972878685320429704) (lf 702640714760290320) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 112713432342661) (lf 918829989548884014) (lf 112713432342661) (lf 112713432342661)) (node (lf 6912794663) (lf 122607895412792) (lf 6912794663) (lf 6912794663)) (node (lf 3375401) (lf 107763280150566) (lf 3375401) (lf 3375401))) (node (node (lf 270353) (lf 1080943082922999824) (lf 270353) (lf 270353)) (node (lf 129206509478091) (lf 8855274924974350483510) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194343) (lf 828737101985300488) (lf 16175194343) (lf 16175194343)) (node (lf 3539279) (lf 909824988512075826) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 90119) (lf 3309923) (lf 7453367412465659838520) (lf 90119)) (node (lf 88859811084653856798556166) (lf 85769960357916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59929625468997) (lf 963870383869182006) (lf 59929625468997) (lf 59929625468997)) (node (lf 1990771) (lf 7969822176946659196936) (lf 1990771) (lf 1990771))) (node (node (lf 111061010333835) (lf 878304192388087836) (lf 909834884116725828) (lf 111061010333835)) (node (lf 4094074931) (lf 1134992876326518812) (lf 4094074931) (lf 4094074931)) (node (lf 119311441748167) (lf 927851480038883400) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599003) (lf 972878680487821324) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182981059645083369476) (lf 1080971125838446656) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 68723839311901) (lf 981896874993221672) (lf 68723839311901) (lf 68723839311901)) (node (lf 138553297830044) (lf 972882532805312532) (lf 138553297830044) (lf 138553297830044)) (node (lf 3285391) (lf 81371108704276) (lf 3285391) (lf 3285391))) (node (node (lf 33537051025421) (lf 7895990169053459496976) (lf 33537051025421) (lf 33537051025421)) (node (lf 8486430125394151096454) (lf 7084387492795500675124) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129453998121) (lf 1004423676336767044) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326259) (lf 990893079265738794) (lf 3326259) (lf 3326259)))) (node (node (node (lf 872488965) (lf 3539313) (lf 127555697705016) (lf 872488965)) (node (lf 1333122667058085896) (lf 8855247889082935050268) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1504262753983447054) (lf 7896125300132025040954) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 8389599333) (lf 8117450172732132589576) (lf 8389599333) (lf 8389599333))) (node (node (lf 9731956875) (lf 105557411561507) (lf 118760544075846) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 819754091852234792) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901717) (lf 981896874993287244) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672121417788) (lf 990899676335603724) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237139) (lf 1135019269370642508) (lf 1237139) (lf 1237139)) (node (lf 35738222010401) (lf 119854821228584) (lf 35738222010401) (lf 35738222010401)) (node (lf 106994141370981130044981282) (lf 14965768234) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 7969939277134040809492) (lf 3293453) (lf 3293453))) (node (node (lf 990879889489084564) (lf 8043600150440423374864) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12101532526851584983048) (lf 7527172400960118521908) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7315742795) (lf 1004421478253002834) (lf 7315742795) (lf 7315742795)) (node (lf 3408193) (lf 108858899480618) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4765048839) (lf 3391869) (lf 990899676335603772) (lf 4765048839)) (node (lf 1433745) (lf 8855274910680699322396) (lf 1433745) (lf 1433745)) (node (lf 102158438020455122562727954) (lf 8855337980866691924032) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147479) (lf 945830695786921992) (lf 8121147479) (lf 8121147479))) (node (node (lf 1224996691971784712) (lf 918841538044854318) (lf 127557845188696) (lf 1224996691971784712)) (node (lf 66524279136297) (lf 927841584031383592) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733373595) (lf 1080983764853276756) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105567) (lf 990907372917112844) (lf 2105567) (lf 2105567))) (node (node (lf 12416458901) (lf 131954482544752) (lf 12416458901) (lf 12416458901)) (node (lf 1614019) (lf 837765196256067630) (lf 1614019) (lf 1614019)) (node (lf 827461) (lf 972882534818578482) (lf 827461) (lf 827461)) (node (lf 3490077) (lf 828753594928267302) (lf 3490077) (lf 3490077))) (node (node (lf 1269903) (lf 864770301345923088) (lf 1269903) (lf 1269903)) (node (lf 8560262138234951729288) (lf 1135006070466052148) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429788191944845590604) (lf 74774038544392) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3342663) (lf 945853783786094642) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760605864921497911300) (lf 878301992559493136) (lf 115455969345596) (lf 79791760605864921497911300)) (node (lf 92487031319405306755432466) (lf 900805695434719260) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5704933397) (lf 1080969471202066496) (lf 5704933397) (lf 5704933397)) (node (lf 8121032793) (lf 1044926379994693644) (lf 8121032793) (lf 8121032793))) (node (node (lf 12013707411) (lf 107214464286772) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 927847081589604392) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605853) (lf 891817738707189768) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067521) (lf 801722101559345172) (lf 8658067521) (lf 8658067521))) (node (node (lf 3959660571) (lf 837748699420753936) (lf 3959660571) (lf 3959660571)) (node (lf 1026930679425286276) (lf 963865983540953134) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257831) (lf 122609103093820) (lf 15638257831) (lf 15638257831)) (node (lf 3522857) (lf 882796793678037030) (lf 3522857) (lf 3522857))) (node (node (lf 12953329821) (lf 8855419019271705673744) (lf 12953329821) (lf 12953329821)) (node (lf 129206375243915) (lf 7527136373262611120182) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040943791) (lf 909801896485928968) (lf 16040943791) (lf 16040943791)) (node (lf 3424599) (lf 127555295051826) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 8117450199120411656248) (lf 77978150488493595035746308)) (node (lf 127005338427527) (lf 7379481341585722294300) (lf 127005338427527) (lf 127005338427527)) (node (lf 12249052438445024641036) (lf 7379562422871689527354) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8255332403) (lf 882780298319200264) (lf 8255332403) (lf 8255332403))) (node (node (lf 9887580933094851559428) (lf 918820090991370268) (lf 127556503011396) (lf 9887580933094851559428)) (node (lf 3825639445) (lf 9298140883638609985564) (lf 3825639445) (lf 3825639445)) (node (lf 9076798002144061571270) (lf 1080973869248577608) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846250203) (lf 111055640952844) (lf 16846250203) (lf 16846250203))) (node (node (lf 12147925139) (lf 1135012667535654947) (lf 12147925139) (lf 12147925139)) (node (lf 11658900734477227950108) (lf 113255335444520) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 6241853473) (lf 860288695038050342) (lf 6241853473) (lf 6241853473)) (node (lf 3350935) (lf 7969876226739257507860) (lf 3350935) (lf 3350935))) (node (node (lf 33537050976269) (lf 9297942718657935556624) (lf 33537050976269) (lf 33537050976269)) (node (lf 48933166964805) (lf 8855274923874838855732) (lf 48933166964805) (lf 48933166964805)) (node (lf 108807751456828358694338600) (lf 1004423676470984774) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522871) (lf 491562) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 3277173) (lf 8560235107285029503032) (lf 4630618117)) (node (lf 10994736874783047434250) (lf 7084369465202851627036) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 999912930287337614) (lf 1080966172667183162) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8120999989) (lf 7969885227341442498568) (lf 8120999989) (lf 8120999989))) (node (node (lf 11745222795) (lf 112155286855720) (lf 8560262136579375169606) (lf 11745222795)) (node (lf 135801968418983) (lf 918833285130780712) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564376776) (lf 963882478497087564) (lf 14564376776) (lf 14564376776)) (node (lf 140754468946140) (lf 1044943972181000204) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 12282159251) (lf 1080977173353726030) (lf 12282159251) (lf 12282159251)) (node (lf 96718788228421268288241696) (lf 7084360467899201519662) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876163) (lf 122609103093802) (lf 1876163) (lf 1876163)) (node (lf 3440913) (lf 8560262109091584475156) (lf 3440913) (lf 3440913))) (node (node (lf 270359) (lf 7379535378184181071888) (lf 270359) (lf 270359)) (node (lf 128106595147973) (lf 9298059832039456702516) (lf 128106595147973) (lf 128106595147973)) (node (lf 7181262891) (lf 118760074477656) (lf 7181262891) (lf 7181262891)) (node (lf 3522881) (lf 884778) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355786375) (lf 3383707) (lf 13288128572) (lf 13355786375)) (node (lf 1974465) (lf 7527136358968959959068) (lf 1974465) (lf 1974465)) (node (lf 1089990970954113218) (lf 918839882737614912) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986667575) (lf 990866692060708872) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 107214061338670) (lf 15570141288) (lf 1204243)) (node (lf 66524816023593) (lf 100063611633704) (lf 66524816023593) (lf 66524816023593)) (node (lf 8191345281055680184474) (lf 1135039055815114836) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056415) (lf 1044956066809085964) (lf 2056415) (lf 2056415))) (node (node (lf 14564139157) (lf 6715317483540607893520) (lf 14564139157) (lf 14564139157)) (node (lf 1613893) (lf 864786794020339758) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 105015708975160) (lf 1892455) (lf 1892455)) (node (lf 3440927) (lf 828753598149492774) (lf 3440927) (lf 3440927))) (node (node (lf 1564823) (lf 900799095949033488) (lf 1564823) (lf 1564823)) (node (lf 50033081294923) (lf 981883682867068980) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211047) (lf 7748299118475156291592) (lf 7584211047) (lf 7584211047)) (node (lf 3244363) (lf 97863783120946) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9731907717) (lf 900827137522073616) (lf 1044956066809086012) (lf 9731907717)) (node (lf 102816485367955) (lf 7896125283639350624284) (lf 102816485367955) (lf 102816485367955)) (node (lf 48933972254741) (lf 963875881427320896) (lf 48933972254741) (lf 48933972254741)) (node (lf 113643749955258445145505848) (lf 127550328487948) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12013756563) (lf 927848737836482614) (lf 12013756563) (lf 12013756563)) (node (lf 104466155454618) (lf 1080969471201902632) (lf 104466155454618) (lf 104466155454618)) (node (lf 8389369933) (lf 1004423672310235144) (lf 8389369933) (lf 8389369933)) (node (lf 1056881) (lf 7969795161945964691476) (lf 1056881) (lf 1056881))) (node (node (lf 6107389979) (lf 79170474672144) (lf 6107389979) (lf 6107389979)) (node (lf 47834057990151) (lf 1135002771931168814) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781927) (lf 122609640030268) (lf 16577781927) (lf 16577781927)) (node (lf 3260715) (lf 120957419880486) (lf 3260715) (lf 3260715))) (node (node (lf 352291) (lf 1134986279257047056) (lf 352291) (lf 352291)) (node (lf 8634058124478226456770) (lf 9298023804341949300790) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8855513644349823500462) (lf 74774038790152) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3318163) (lf 8117540267814424346674) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 8560181064089500958776) (lf 1597573)) (node (lf 126455515504774) (lf 783712105122873372) (lf 126455515504774) (lf 126455515504774)) (node (lf 120960038027460) (lf 8855301948771138011194) (lf 120960038027460) (lf 120960038027460)) (node (lf 16846315731) (lf 990866690986704904) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887797112474035109892) (lf 963877533110681628) (lf 8560235113882099269700) (lf 9887797112474035109892)) (node (lf 12148170901) (lf 810743593928343592) (lf 12148170901) (lf 12148170901)) (node (lf 9076798001593970114710) (lf 9298122893429356281928) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 120952453562380) (lf 2072701) (lf 2072701))) (node (node (lf 12147925125) (lf 927851487487967304) (lf 12147925125) (lf 12147925125)) (node (lf 516155) (lf 119852807913512) (lf 516155) (lf 516155)) (node (lf 193522637176864) (lf 1004413778718703654) (lf 193522637176864) (lf 193522637176864)) (node (lf 3211529) (lf 108861583835156) (lf 3211529) (lf 3211529))) (node (node (lf 85835946946058649289785356) (lf 810727103401459728) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 48933166964745) (lf 7527136372163099492404) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957033582820) (lf 14966997074) (lf 131957033582820) (lf 131957033582820)) (node (lf 3391803) (lf 13153894442) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3375481) (lf 8560280143281303289912) (lf 13221568645)) (node (lf 61026049810471) (lf 819740899725983772) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 981886981401952314) (lf 1728595) (lf 1728595)) (node (lf 13724936103172049240116) (lf 909801898767892488) (lf 13724936103172049240116) (lf 13724936103172049240116))) (node (node (lf 13892968591) (lf 119852807774248) (lf 13556875338) (lf 13892968591)) (node (lf 9076653869361651826838) (lf 981883680853491752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696388745191374922) (lf 1080977167783460942) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1056879) (lf 990902974870536204) (lf 1056879) (lf 1056879))) (node (node (lf 14429905047) (lf 131948912214083) (lf 14429905047) (lf 14429905047)) (node (lf 17248559289) (lf 8855247898978539700270) (lf 17248559289) (lf 17248559289)) (node (lf 1990891) (lf 122610042732586) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 91263491981350) (lf 3178773) (lf 3178773))) (node (node (lf 188431) (lf 9297996761853464100880) (lf 188431) (lf 188431)) (node (lf 128106595147913) (lf 918833288083767348) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930667) (lf 828737101985054728) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227973) (lf 127550597431338) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355901063) (lf 3539327) (lf 972888576092618812) (lf 13355901063)) (node (lf 32439284441139) (lf 8043645193033766928412) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056095482002) (lf 9298077853035035983936) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 9932275724) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 900818886352863267) (lf 8560280160873489334360) (lf 5570207763)) (node (lf 12416639157) (lf 918836583665713192) (lf 12416639157) (lf 12416639157)) (node (lf 1810525) (lf 1135026961187274842) (lf 1810525) (lf 1810525)) (node (lf 2023615) (lf 747678906030800916) (lf 2023615) (lf 2023615))) (node (node (lf 828750302433935496) (lf 7526974222785304559632) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 97926681079912863791333380) (lf 900815591039369262) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 972882535221231672) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 972868784883204134) (lf 3211559) (lf 3211559))) (node (node (lf 2214830097) (lf 7600977371862391160848) (lf 2214830097) (lf 2214830097)) (node (lf 99740291179273090748661770) (lf 1135006070466347060) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927759) (lf 6567788562548890320904) (lf 7449927759) (lf 7449927759)) (node (lf 3359055) (lf 882803390747803698) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1138699) (lf 963877532305375248) (lf 108864805060676) (lf 1138699)) (node (lf 1089973376620331187) (lf 9298077833243826683932) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 6241820693) (lf 9298239982621621616704) (lf 6241820693) (lf 6241820693)) (node (lf 8255332443) (lf 891810587452260364) (lf 8255332443) (lf 8255332443))) (node (node (lf 1220629) (lf 918841538850160698) (lf 1220629) (lf 1220629)) (node (lf 35738222026805) (lf 109956800512040) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053766861) (lf 105015708942348) (lf 139103053766861) (lf 139103053766861)) (node (lf 17249050817) (lf 101165002326036) (lf 17249050817) (lf 17249050817))) (node (node (lf 14698127515) (lf 79172890591248) (lf 14698127515) (lf 14698127515)) (node (lf 118211393167559) (lf 1135002771931463726) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642343) (lf 891820491177246788) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440943) (lf 1044926380263669798) (lf 3440943) (lf 3440943))) (node (node (lf 15302295684) (lf 864776894657396764) (lf 15302295684) (lf 15302295684)) (node (lf 8634058124478159274122) (lf 900819989085880374) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242088) (lf 97865662087176) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3473761) (lf 882806686598266936) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 155653) (lf 3195235) (lf 1044936275599523896) (lf 155653)) (node (lf 30239724199943) (lf 963856087935942684) (lf 30239724199943) (lf 30239724199943)) (node (lf 59929625469003) (lf 100063611879478) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194345) (lf 7231952413996934955016) (lf 16175194345) (lf 16175194345))) (node (node (lf 5033517067) (lf 878297595318222876) (lf 7748542345840383574084) (lf 5033517067)) (node (lf 33538930286643) (lf 981870486714220572) (lf 33538930286643) (lf 33538930286643)) (node (lf 12617969311018801217558) (lf 8855355999663247949896) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 114248065300118170422165562) (lf 882806686598234124) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 10182836931262867980292) (lf 927848738507571264) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 68723570860061) (lf 927853678659469352) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510666272924) (lf 860278798225293332) (lf 121510666272924) (lf 121510666272924)) (node (lf 3195139) (lf 9932603412) (lf 3195139) (lf 3195139))) (node (node (lf 14698373275) (lf 7527055287578597376016) (lf 14698373275) (lf 14698373275)) (node (lf 127008023109831) (lf 8855256909476329340980) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500738601) (lf 945863686705791044) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227955) (lf 101159096746026) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1597587) (lf 3457393) (lf 115461069619256) (lf 1597587)) (node (lf 57728185999369) (lf 7527082315773431414812) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695823) (lf 900822188109135930) (lf 1695823) (lf 1695823)) (node (lf 8121114709) (lf 107761266884616) (lf 8121114709) (lf 8121114709))) (node (node (lf 3154255887) (lf 100059182333987) (lf 8560280149878373056580) (lf 3154255887)) (node (lf 65424633258023) (lf 95663149137960) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901719) (lf 8043708269816829296716) (lf 8120901719) (lf 8120901719)) (node (lf 8389501021) (lf 13153894412) (lf 8389501021) (lf 8389501021))) (node (node (lf 5838659603) (lf 981896882039767116) (lf 5838659603) (lf 5838659603)) (node (lf 1564855) (lf 117655797940264) (lf 1564855) (lf 1564855)) (node (lf 942183) (lf 105015708942378) (lf 942183) (lf 942183)) (node (lf 3178765) (lf 120956211920916) (lf 3178765) (lf 3178765))) (node (node (lf 121506840682645) (lf 6863008529720864587792) (lf 121506840682645) (lf 121506840682645)) (node (lf 57730333745161) (lf 8855301945472603127860) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925227) (lf 15571083368) (lf 1925227) (lf 1925227)) (node (lf 3326269) (lf 107759387836458) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1543577607) (lf 3187075) (lf 13153894460) (lf 1543577607)) (node (lf 16040452263) (lf 7379535384781250838556) (lf 16040452263) (lf 16040452263)) (node (lf 50033618214931) (lf 7527172407557188288576) (lf 50033618214931) (lf 50033618214931)) (node (lf 2023543) (lf 9127690248) (lf 2023543) (lf 2023543))) (node (node (lf 10035172900632860393480) (lf 138546787147816) (lf 120960372670546) (lf 10035172900632860393480)) (node (lf 66524279136309) (lf 864791188308672552) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003542139091) (lf 1080981565829988436) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105595) (lf 14764703756) (lf 2105595) (lf 2105595))) (node (node (lf 14563860617) (lf 117660831383638) (lf 14563860617) (lf 14563860617)) (node (lf 581699) (lf 8855256906177794457646) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 882810542271004722) (lf 7047258181) (lf 7047258181)) (node (lf 3326229) (lf 801731997163995174) (lf 3326229) (lf 3326229))) (node (node (lf 1564833) (lf 7896071233846752313360) (lf 1564833) (lf 1564833)) (node (lf 1044953874296258756) (lf 981883680853753908) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13429788193594314408036) (lf 972852292208394248) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211591) (lf 882803388063383602) (lf 3211591) (lf 3211591)))) (node (node (node (lf 22541129293829) (lf 107212047712272) (lf 15570108476) (lf 22541129293829)) (node (lf 92484965266054652776169490) (lf 900805693018800156) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6241820755) (lf 9298086860234290741312) (lf 6241820755) (lf 6241820755)) (node (lf 66528440295513) (lf 91263491948556) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5570453523) (lf 1080962874132037667) (lf 5570453523) (lf 5570453523)) (node (lf 33539064487979) (lf 1135009369000722472) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398294605) (lf 860288693024784392) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658067577) (lf 9932455956) (lf 8658067577) (lf 8658067577))) (node (node (lf 972878685320413320) (lf 9297861653864642740240) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1026932878649893058) (lf 9298077843139431333934) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040927463) (lf 107764957872188) (lf 16040927463) (lf 16040927463)) (node (lf 3424553) (lf 7748515307749944885286) (lf 3424553) (lf 3424553))) (node (node (lf 532513) (lf 79172890951696) (lf 532513) (lf 532513)) (node (lf 113813212455051) (lf 837769594302578742) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194319) (lf 74770817564680) (lf 16175194319) (lf 16175194319)) (node (lf 3162451) (lf 115460666966066) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 155655) (lf 3342691) (lf 107764488110136) (lf 155655)) (node (lf 88859811120682653817520134) (lf 1134992876326158364) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132458639373) (lf 1080963974181027894) (lf 51132458639373) (lf 51132458639373)) (node (lf 942163) (lf 8117396129536604045320) (lf 942163) (lf 942163))) (node (node (lf 15944059559947) (lf 864776894657355804) (lf 115461874925636) (lf 15944059559947)) (node (lf 3557187605) (lf 963856090218020892) (lf 3557187605) (lf 3557187605)) (node (lf 135804250415315) (lf 927851482454802504) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980598971) (lf 1044936275599491084) (lf 16980598971) (lf 16980598971))) (node (node (lf 83418980840616371454885892) (lf 105561169854499) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 68723570810909) (lf 1080976068271767592) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827035) (lf 1044940126843371540) (lf 1827035) (lf 1827035)) (node (lf 3293443) (lf 7305793440084505690132) (lf 3293443) (lf 3293443))) (node (node (lf 33537319477269) (lf 8043564121643404345360) (lf 33537319477269) (lf 33537319477269)) (node (lf 8486466154191170060422) (lf 7379535397975390371892) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500509225) (lf 107764958199876) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359031) (lf 1044936275599491114) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3178869) (lf 12348915768) (lf 1409359877)) (node (lf 10920940896786378440712) (lf 810733702887145500) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 131405532717255) (lf 8855355991966666555450) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389599317) (lf 8560172030501967134728) (lf 8389599317) (lf 8389599317))) (node (node (lf 9731956871) (lf 105557613084712) (lf 127556637229126) (lf 9731956871)) (node (lf 101717107957927) (lf 837768490630152232) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865737) (lf 1080976068271833164) (lf 66526426865737) (lf 66526426865737)) (node (lf 140754468946140) (lf 1044942872669356044) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1237127) (lf 113262784577614) (lf 1237127) (lf 1237127)) (node (lf 70922862567481) (lf 131949449314344) (lf 70922862567481) (lf 70922862567481)) (node (lf 1892581) (lf 107764957872170) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 8117513229723985657876) (lf 3326221) (lf 3326221))) (node (node (lf 120957017759898) (lf 819734305072136208) (lf 120957017759898) (lf 120957017759898)) (node (lf 12101532535098123534344) (lf 900818887158333492) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7315742763) (lf 1004423677276291154) (lf 7315742763) (lf 7315742763)) (node (lf 3440961) (lf 14093533226) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597689991) (lf 3416479) (lf 1044942872669356092) (lf 9597689991)) (node (lf 1974447) (lf 837755300651417628) (lf 1974447) (lf 1974447)) (node (lf 133605361377491) (lf 900825486644019264) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147447) (lf 8117540244724680163336) (lf 8121147447) (lf 8121147447))) (node (node (lf 1224996691971768328) (lf 927848737299611694) (lf 14496399448) (lf 1224996691971768328)) (node (lf 35737953542185) (lf 100061195714600) (lf 35737953542185) (lf 35737953542185)) (node (lf 138003407855819) (lf 119854821228628) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105535) (lf 990910671452045324) (lf 2105535) (lf 2105535))) (node (node (lf 14563942549) (lf 702640709391581200) (lf 14563942549) (lf 14563942549)) (node (lf 1630403) (lf 7379562416274619760686) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 1044940128856637490) (lf 15638241477) (lf 15638241477)) (node (lf 3522845) (lf 7231952430489609371686) (lf 3522845) (lf 3522845))) (node (node (lf 1564827) (lf 9298023783451228373008) (lf 1564827) (lf 1564827)) (node (lf 1044953874296258696) (lf 963869284357554228) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 13429788193594314358860) (lf 6567707497755597504520) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3424585) (lf 972875381952970802) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9740205152082650513412) (lf 864770297587589136) (lf 990910671452045372) (lf 9740205152082650513412)) (node (lf 102816619602099) (lf 9298059818845317169180) (lf 102816619602099) (lf 102816619602099)) (node (lf 6241853525) (lf 105561170018368) (lf 6241853525) (lf 6241853525)) (node (lf 8121032761) (lf 97859890659340) (lf 8121032761) (lf 8121032761))) (node (node (lf 14161191059) (lf 1135006070465789987) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550600218) (lf 105558753935400) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241820749) (lf 1004413776705437704) (lf 6241820749) (lf 6241820749)) (node (lf 8658034801) (lf 7231925398996240449556) (lf 8658034801) (lf 8658034801))) (node (node (lf 6107144219) (lf 864770297587630096) (lf 6107144219) (lf 6107144219)) (node (lf 1026932878448541828) (lf 981880382318870574) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911047) (lf 516156) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 108862791794726) (lf 3162411) (lf 3162411))) (node (node (lf 1319057) (lf 981863891657768976) (lf 1319057) (lf 1319057)) (node (lf 129207314800843) (lf 864791189650931766) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 9127149576) (lf 16040911055) (lf 16040911055)) (node (lf 3359067) (lf 11946262578) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 8560172056890246201400) (lf 1106053)) (node (lf 127005875298439) (lf 7527055294175667142684) (lf 127005875298439) (lf 127005875298439)) (node (lf 12249124504285601153036) (lf 7527136375461634375738) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7718199347) (lf 891787497708158984) (lf 7718199347) (lf 7718199347))) (node (node (lf 81000833945388945089052676) (lf 918841536836894748) (lf 13154222148) (lf 81000833945388945089052676)) (node (lf 4094074901) (lf 1080949680529866780) (lf 4094074901) (lf 4094074901)) (node (lf 8191327264458147414166) (lf 109959216529480) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846250171) (lf 491532) (lf 16846250171) (lf 16846250171))) (node (node (lf 99516339626131) (lf 1135012667535679552) (lf 99516339626131) (lf 99516339626131)) (node (lf 11658900736126696718364) (lf 113257751363624) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 193522637176920) (lf 105014501015590) (lf 193522637176920) (lf 193522637176920)) (node (lf 3482023) (lf 8117450179329202356244) (lf 3482023) (lf 3482023))) (node (node (lf 51129237020685) (lf 7084360451406527102992) (lf 51129237020685) (lf 51129237020685)) (node (lf 57729259987013) (lf 837768494790950964) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789404873) (lf 14966931530) (lf 132506789404873) (lf 132506789404873)) (node (lf 3277113) (lf 7248248874) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630683653) (lf 3309941) (lf 8117540271112959230008) (lf 4630683653)) (node (lf 10994736881380117200906) (lf 7379517370382741323804) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1071978770998050958) (lf 102262635135034) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8120868917) (lf 8560181037701221892104) (lf 8120868917) (lf 8120868917))) (node (node (lf 13892706443) (lf 112163272884264) (lf 1044943972449714246) (lf 13892706443)) (node (lf 7010591510958326464662) (lf 927840484519739432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 9298140910026889052236) (lf 1794139) (lf 1794139)) (node (lf 16980590812) (lf 108858899480588) (lf 16980590812) (lf 16980590812))) (node (node (lf 14429642899) (lf 117660831105108) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705601568) (lf 7379508373079091216430) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925351) (lf 1826858) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 972858890620960788) (lf 3457297) (lf 3457297))) (node (node (lf 270351) (lf 7527109330774125920272) (lf 270351) (lf 270351)) (node (lf 110514274869385) (lf 918833285667848244) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 127556167499880) (lf 16040943819) (lf 16040943819)) (node (lf 3547567) (lf 990910671452045354) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3441023) (lf 972886377069330492) (lf 11208351879)) (node (lf 1974417) (lf 7600923335263932383260) (lf 1974417) (lf 1974417)) (node (lf 981902380672499858) (lf 8043699256020504772672) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880279) (lf 1044909887589253128) (lf 16577880279) (lf 16577880279))) (node (node (lf 1543675923) (lf 963877534318641198) (lf 8117540285406610391122) (lf 1543675923)) (node (lf 11511308765289750364200) (lf 1135007169977434152) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 9224371956933029675162) (lf 138546787582036) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056383) (lf 120953527566348) (lf 2056383) (lf 2056383))) (node (node (lf 12416458889) (lf 6862891436130552741904) (lf 12416458889) (lf 12416458889)) (node (lf 46734412161093) (lf 9298023799943902789678) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 882810542673657912) (lf 7449944167) (lf 7449944167)) (node (lf 3490079) (lf 882796790993616934) (lf 3490079) (lf 3490079))) (node (node (lf 1564815) (lf 8855337954478412857360) (lf 1564815) (lf 1564815)) (node (lf 50032947060747) (lf 9298140896832749518900) (lf 50032947060747) (lf 50032947060747)) (node (lf 7584211023) (lf 8559955857719852957704) (lf 7584211023) (lf 7584211023)) (node (lf 3293515) (lf 107764085456946) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13490004101) (lf 918841536031588368) (lf 120953527566396) (lf 13490004101)) (node (lf 133603213615283) (lf 8043699236229295472668) (lf 133603213615283) (lf 133603213615283)) (node (lf 5973385237) (lf 8855419045659984740416) (lf 5973385237) (lf 5973385237)) (node (lf 2056315) (lf 7248101388) (lf 2056315) (lf 2056315))) (node (node (lf 14161240211) (lf 107214598209590) (lf 14161240211) (lf 14161240211)) (node (lf 137451705688242) (lf 105561169854504) (lf 137451705688242) (lf 137451705688242)) (node (lf 6241755165) (lf 1044940126038065160) (lf 6241755165) (lf 6241755165)) (node (lf 8657969217) (lf 8560090972305744085012) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361555) (lf 963849490866176016) (lf 10537361555) (lf 10537361555)) (node (lf 98530627489893313900199942) (lf 963865985822670894) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15503777959) (lf 118760074313788) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 127554489745446) (lf 3309867) (lf 3309867))) (node (node (lf 417827) (lf 810733698323644444) (lf 417827) (lf 417827)) (node (lf 8043708269824413548682) (lf 7527172402059630149686) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974385) (lf 801715504489578504) (lf 1974385) (lf 1974385)) (node (lf 3375457) (lf 8560262125584258891826) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3342701) (lf 111063023042616) (lf 1138823)) (node (lf 126456052375686) (lf 9297942725255005323292) (lf 126456052375686) (lf 126456052375686)) (node (lf 13758972100) (lf 864793391090106426) (lf 13758972100) (lf 13758972100)) (node (lf 16846315699) (lf 1044909887320457224) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887797112474236461060) (lf 981891931620196380) (lf 945863681135755332) (lf 9887797112474236461060)) (node (lf 12416622741) (lf 837765192095219752) (lf 12416622741) (lf 12416622741)) (node (lf 1777753) (lf 1080973869785677896) (lf 1777753) (lf 1777753)) (node (lf 8389615725) (lf 127550328635404) (lf 8389615725) (lf 8389615725))) (node (node (lf 99516339626117) (lf 1080973874818842696) (lf 99516339626117) (lf 99516339626117)) (node (lf 516151) (lf 131948912214056) (lf 516151) (lf 516151)) (node (lf 193522637144096) (lf 14966636582) (lf 193522637144096) (lf 193522637144096)) (node (lf 3227913) (lf 111060607123476) (lf 3227913) (lf 3227913))) (node (node (lf 85837127537679366701088780) (lf 8043591143241168617488) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57729259986953) (lf 7600923348458071916596) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110461640) (lf 14967046232) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522875) (lf 945863679390810154) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1220741) (lf 3424633) (lf 990893080339775544) (lf 1220741)) (node (lf 11142112669538808283150) (lf 8855256896282189807644) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 50033618231379) (lf 9298140900131284402234) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936103172049109044) (lf 115457848393736) (lf 13724936103172049109044) (lf 13724936103172049109044))) (node (node (lf 7600842263877932630150) (lf 119859854393384) (lf 7969939306820854759498) (lf 7600842263877932630150)) (node (lf 9076653868811560468630) (lf 1080962874132037672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765561280206010400794) (lf 113257751412814) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1007735) (lf 1044946171204288524) (lf 1007735) (lf 1007735))) (node (node (lf 10134659209) (lf 131954482479188) (lf 10134659209) (lf 10134659209)) (node (lf 17248559265) (lf 810743598491795502) (lf 17248559265) (lf 17248559265)) (node (lf 1990851) (lf 122610311200810) (lf 1990851) (lf 1990851)) (node (lf 3195157) (lf 11140415526) (lf 3195157) (lf 3195157))) (node (node (lf 10551816850932691550222) (lf 7379562399781945344016) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 128107668906181) (lf 9298077846437966217268) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129722712141) (lf 74770817318920) (lf 62129722712141) (lf 62129722712141)) (node (lf 3260741) (lf 828760191998033970) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13356032135) (lf 112163272884259) (lf 111057922768956) (lf 13356032135)) (node (lf 30240126951443) (lf 8855301932278463594524) (lf 30240126951443) (lf 30240126951443)) (node (lf 48933972369477) (lf 927847081992372288) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577650871) (lf 945837291111350284) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422740499) (lf 900818886352986164) (lf 990910672525819992) (lf 3422740499)) (node (lf 12953526455) (lf 927843783054671912) (lf 12953526455) (lf 12953526455)) (node (lf 6241869909) (lf 1135039055815180400) (lf 6241869909) (lf 6241869909)) (node (lf 1958111) (lf 7231871355800711905300) (lf 1958111) (lf 1958111))) (node (node (lf 972865490509791368) (lf 702640712344371216) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 97926681115941660810297348) (lf 9298059828740921819182) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927751) (lf 1004421476508172344) (lf 7449927751) (lf 7449927751)) (node (lf 3227943) (lf 990883183661121574) (lf 3227943) (lf 3227943))) (node (node (lf 4362346525) (lf 918813494458548240) (lf 4362346525) (lf 4362346525)) (node (lf 99740291233316286277107722) (lf 7084387493895012302902) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449927727) (lf 747672308961034248) (lf 7449927727) (lf 7449927727)) (node (lf 3408207) (lf 108863597101106) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1006739467) (lf 981891930814890000) (lf 7969885260326791331908) (lf 1006739467)) (node (lf 1089971177462849682) (lf 927827290783072284) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 5704818709) (lf 1135012667536113728) (lf 5704818709) (lf 5704818709)) (node (lf 8255332411) (lf 11945787404) (lf 8255332411) (lf 8255332411))) (node (node (lf 29139004465171) (lf 900827140743299136) (lf 29139004465171) (lf 29139004465171)) (node (lf 35738222026781) (lf 981894675969933352) (lf 35738222026781) (lf 35738222026781)) (node (lf 121510733389981) (lf 107764957872140) (lf 121510733389981) (lf 121510733389981)) (node (lf 17248952513) (lf 7748461254658811691028) (lf 17248952513) (lf 17248952513))) (node (node (lf 12550627475) (lf 1134986279256391696) (lf 12550627475) (lf 12550627475)) (node (lf 127007486189767) (lf 7084369478396991160372) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454243881) (lf 1004411581708681284) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457327) (lf 97860561813546) (lf 3457327) (lf 3457327))) (node (node (lf 1368103) (lf 900805692213231644) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 918834385179476022) (lf 1679437) (lf 1679437)) (node (lf 1657386792662171752) (lf 7969795155348894924808) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3490145) (lf 12348522552) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286725) (lf 3228003) (lf 101162318004280) (lf 286725)) (node (lf 56628540203047) (lf 981870486713860124) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132458688525) (lf 1135007169977679926) (lf 51132458688525) (lf 51132458688525)) (node (lf 17248952553) (lf 7305739390291907379208) (lf 17248952553) (lf 17248952553))) (node (node (lf 13624270987) (lf 878300893853155356) (lf 7969903274725300846660) (lf 13624270987)) (node (lf 3825639475) (lf 1080949679992766492) (lf 3825639475) (lf 3825639475)) (node (lf 12618104419557713788950) (lf 918844283200045128) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16980599027) (lf 909828284765110284) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182981046450943836164) (lf 107215269298240) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738221977629) (lf 112155823800360) (lf 35738221977629) (lf 35738221977629)) (node (lf 138553297944732) (lf 882810540257738772) (lf 138553297944732) (lf 138553297944732)) (node (lf 3219847) (lf 972858889278554132) (lf 3219847) (lf 3219847))) (node (node (lf 8043618171440365453450) (lf 7600842263873569800208) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489772093634) (lf 819754096281436212) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66528037642313) (lf 1004418178778546244) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277107) (lf 12348489770) (lf 3277107) (lf 3277107)))) (node (node (node (lf 873778601320824964) (lf 3482023) (lf 118759604551736) (lf 873778601320824964)) (node (lf 1333096278779019272) (lf 810733700471226396) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1504245711217672206) (lf 9298059835337991585850) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 8121114677) (lf 7748515291257270468616) (lf 8121114677) (lf 8121114677))) (node (node (lf 5301739535) (lf 100060054863912) (lf 990899677409542212) (lf 5301739535)) (node (lf 93696104730989123407855654) (lf 95665565057064) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882121) (lf 927853681478058060) (lf 66526426882121) (lf 66526426882121)) (node (lf 8389500989) (lf 945863679390810124) (lf 8389500989) (lf 8389500989))) (node (node (lf 5838659591) (lf 1080976073842098252) (lf 5838659591) (lf 5838659591)) (node (lf 1564847) (lf 1135024762163740712) (lf 1564847) (lf 1564847)) (node (lf 942187) (lf 122607894986794) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 127553281785876) (lf 3244301) (lf 3244301))) (node (node (lf 87971467575444) (lf 7084369458605781860368) (lf 87971467575444) (lf 87971467575444)) (node (lf 12101532535098123534404) (lf 864790092555223092) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7449976939) (lf 1826924) (lf 7449976939) (lf 7449976939)) (node (lf 3350935) (lf 13288128554) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 945863679390810172) (lf 2617319431)) (node (lf 1071961176664227982) (lf 7527109337371195686940) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 63228026183699) (lf 7600959383852160712768) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147507) (lf 7969939270536971042824) (lf 8121147507) (lf 8121147507))) (node (node (lf 1224988445433233416) (lf 878300895061114926) (lf 127557442535506) (lf 1224988445433233416)) (node (lf 35737953558569) (lf 900819985864507432) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733439131) (lf 117655797940308) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105591) (lf 15570108428) (lf 2105591) (lf 2105591))) (node (node (lf 14564139159) (lf 1080983770423492698) (lf 14564139159) (lf 14564139159)) (node (lf 614467) (lf 9297978763947629002798) (lf 614467) (lf 614467)) (node (lf 893029) (lf 891817741525762098) (lf 893029) (lf 893029)) (node (lf 3391773) (lf 97867675353126) (lf 3391773) (lf 3391773))) (node (node (lf 1826977) (lf 8043645186436697161744) (lf 1826977) (lf 1826977)) (node (lf 972888033719779464) (lf 1080962874132299828) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13429734148749317144652) (lf 990866690986311688) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3227975) (lf 891810587452342322) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40134926016521) (lf 878297594512916496) (lf 884796) (lf 40134926016521)) (node (lf 92487031319406406334308386) (lf 8043681221830785957916) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 5704933445) (lf 963875879145603136) (lf 5704933445) (lf 5704933445)) (node (lf 8658034793) (lf 11140382732) (lf 8658034793) (lf 8658034793))) (node (node (lf 10134659219) (lf 1080962874132160564) (lf 10134659219) (lf 10134659219)) (node (lf 67624059232307) (lf 900825483422728232) (lf 67624059232307) (lf 67624059232307)) (node (lf 51133398294557) (lf 105012487749640) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067569) (lf 81371108556820) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269787) (lf 810727101253877776) (lf 1269787) (lf 1269787)) (node (lf 918844288368394372) (lf 927837186387722286) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577798375) (lf 122608700391484) (lf 16577798375) (lf 16577798375)) (node (lf 3457321) (lf 7969876236634862157862) (lf 3457321) (lf 3457321))) (node (node (lf 1319069) (lf 1134986279256752144) (lf 1319069) (lf 1319069)) (node (lf 129207314784459) (lf 9297996782744185028662) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194287) (lf 882780298319052808) (lf 16175194287) (lf 16175194287)) (node (lf 3342675) (lf 118759201898546) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 155659) (lf 3178857) (lf 7748515317645549535288) (lf 155659)) (node (lf 100617059360903) (lf 6641611578635998052380) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551661581) (lf 9298239977124063477814) (lf 59928551661581) (lf 59928551661581)) (node (lf 942131) (lf 8560117987306438590472) (lf 942131) (lf 942131))) (node (node (lf 15944059559941) (lf 878307490923020316) (lf 118760409858116) (lf 15944059559941)) (node (lf 33538930286613) (lf 9298122869240100470812) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748119) (lf 963880277192114248) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846315739) (lf 101162317971468) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981059645553156100) (lf 105561169879104) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 11658630518499585720348) (lf 112158239719464) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1827031) (lf 105014500868134) (lf 1827031) (lf 1827031)) (node (lf 3318163) (lf 107762072190996) (lf 3318163) (lf 3318163))) (node (node (lf 51129505521677) (lf 8855220860888101011472) (lf 51129505521677) (lf 51129505521677)) (node (lf 8486466157489704943750) (lf 7527109350565335220276) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205487820872) (lf 1004413780866187334) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3424567) (lf 107756703416362) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3195253) (lf 7969939296925250109496) (lf 4630585349)) (node (lf 1333122668064743432) (lf 9297969746852769595420) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 113813078204559) (lf 918836586618650682) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389599285) (lf 882780301003620360) (lf 8389599285) (lf 8389599285))) (node (node (lf 11745239183) (lf 107215269134376) (lf 13288439878) (lf 11745239183)) (node (lf 101717107957911) (lf 864790088797028392) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901705) (lf 112158239785036) (lf 8120901705) (lf 8120901705)) (node (lf 17181942010) (lf 107759387836428) (lf 17181942010) (lf 17181942010))) (node (node (lf 1499287) (lf 963883583041880142) (lf 1499287) (lf 1499287)) (node (lf 11806208975238779568160) (lf 1135039055815114792) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925349) (lf 122608700391466) (lf 1925349) (lf 1925349)) (node (lf 3375377) (lf 8560235087493820203028) (lf 3375377) (lf 3375377))) (node (node (lf 120956816408724) (lf 9297978747454954586128) (lf 120956816408724) (lf 120956816408724)) (node (lf 12101532535098123517960) (lf 8855337974269622157364) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7449960491) (lf 122609640243282) (lf 7449960491) (lf 7449960491)) (node (lf 3473729) (lf 14496235562) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10134560903) (lf 3539325) (lf 107759387836476) (lf 10134560903)) (node (lf 16174817455) (lf 9297996768450533867548) (lf 16174817455) (lf 16174817455)) (node (lf 120410953375891) (lf 9298059838636526469184) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986896951) (lf 8560262102494514708488) (lf 7986896951) (lf 7986896951))) (node (node (lf 9731956873) (lf 95663149137955) (lf 127558113624156) (lf 9731956873)) (node (lf 66524816023605) (lf 981884780365135912) (lf 66524816023605) (lf 66524816023605)) (node (lf 120410684874907) (lf 1135026961187029076) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056439) (lf 1044953867785797644) (lf 2056439) (lf 2056439))) (node (node (lf 12416360585) (lf 6420169578360718196752) (lf 12416360585) (lf 12416360585)) (node (lf 1663171) (lf 7527136368864564609070) (lf 1663171) (lf 1663171)) (node (lf 1908965) (lf 97863783145522) (lf 1908965) (lf 1908965)) (node (lf 3359007) (lf 101166210285606) (lf 3359007) (lf 3359007))) (node (node (lf 1826971) (lf 7527172381168909221904) (lf 1826971) (lf 1826971)) (node (lf 1044953874296242312) (lf 9298122882434240004148) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1957999) (lf 7231790284410349322248) (lf 1957999) (lf 1957999)) (node (lf 3457353) (lf 990889780730888242) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9731907719) (lf 864770297789153296) (lf 1044953867785797692) (lf 9731907719)) (node (lf 100617462112403) (lf 7600977378459460927516) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133264076821) (lf 1135012667535818816) (lf 51133264076821) (lf 51133264076821)) (node (lf 8120901689) (lf 107756703268876) (lf 8120901689) (lf 8120901689))) (node (node (lf 12013723795) (lf 1135006070465912884) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124557991190806554) (lf 963875879145439272) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389369941) (lf 14966390792) (lf 8389369941) (lf 8389369941)) (node (lf 1056889) (lf 97866467393556) (lf 1056889) (lf 1056889))) (node (node (lf 3959644179) (lf 900799095143464976) (lf 3959644179) (lf 3959644179)) (node (lf 1630279) (lf 1080959575597416494) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 1564732) (lf 16040911015) (lf 16040911015)) (node (lf 3195179) (lf 891803992932794406) (lf 3195179) (lf 3195179))) (node (node (lf 1581217) (lf 1080943083460100112) (lf 1581217) (lf 1581217)) (node (lf 120410416439435) (lf 8855301946572114755638) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911023) (lf 972852292208640008) (lf 16040911023) (lf 16040911023)) (node (lf 3391835) (lf 7969939293626715226162) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 882806689282687032) (lf 1138821)) (node (lf 100067236438150) (lf 783712102706954268) (lf 100067236438150) (lf 100067236438150)) (node (lf 121509793849541) (lf 7600923351756606799930) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577880275) (lf 9127297032) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887797105876965343236) (lf 927848736091652124) (lf 7969939303522319876164) (lf 9887797105876965343236)) (node (lf 12416622771) (lf 9298239962830412316700) (lf 12416622771) (lf 12416622771)) (node (lf 9076798002144061571222) (lf 1135017065582329928) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846119099) (lf 115454224334860) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537312389) (lf 1135014321366990912) (lf 10537312389) (lf 10537312389)) (node (lf 1564735) (lf 1135020364117164072) (lf 1564735) (lf 1564735)) (node (lf 193520221224992) (lf 882810541465698342) (lf 193520221224992) (lf 193520221224992)) (node (lf 3383707) (lf 8560172037099036901396) (lf 3383707) (lf 3383707))) (node (node (lf 51131384569877) (lf 7379508356586416799760) (lf 51131384569877) (lf 51131384569877)) (node (lf 40136939708425) (lf 9297996781644673400884) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789388489) (lf 1004418179181199434) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326265) (lf 891820483057057834) (lf 3326265) (lf 3326265)))) (node (node (node (lf 10000343173) (lf 3342709) (lf 8560262128882793775160) (lf 10000343173)) (node (lf 1433647) (lf 7527091322972686172188) (lf 1433647) (lf 1433647)) (node (lf 1071978770998018190) (lf 1135009369000935482) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389304373) (lf 891787500258377736) (lf 8389304373) (lf 8389304373))) (node (node (lf 11745222791) (lf 113254932701224) (lf 118760812511306) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 98961684070440) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398278219) (lf 1080976068808933452) (lf 51133398278219) (lf 51133398278219)) (node (lf 17181941980) (lf 13556596748) (lf 17181941980) (lf 17181941980))) (node (node (lf 12282159239) (lf 119859854393428) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705568800) (lf 7527082325669036064814) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990887) (lf 122609640030250) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 8560280123490093989908) (lf 3490065) (lf 3490065))) (node (node (lf 221207) (lf 8043618164838932889616) (lf 221207) (lf 221207)) (node (lf 128107668906183) (lf 8043699249423435006004) (lf 128107668906183) (lf 128107668906183)) (node (lf 16846250187) (lf 747672307484426248) (lf 16846250187) (lf 16846250187)) (node (lf 3178821) (lf 1044953867785797674) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355835527) (lf 3473791) (lf 1044943972181000252) (lf 13355835527)) (node (lf 131954281660560) (lf 864776895999770652) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089988771729391762) (lf 8855355995265201438784) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880247) (lf 81367887151116) (lf 16577880247) (lf 16577880247))) (node (node (lf 1812111379) (lf 981891932828155950) (lf 972892975481421906) (lf 1812111379)) (node (lf 11511308769138242388008) (lf 864793387331960872) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 9224371956933029609626) (lf 1080981566367072342) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023663) (lf 127550597431308) (lf 2023663) (lf 2023663))) (node (node (lf 14563942537) (lf 7084252365015470014480) (lf 14563942537) (lf 14563942537)) (node (lf 97926681115943860034904130) (lf 7527172397661583638574) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986815079) (lf 1004410481391730744) (lf 7986815079) (lf 7986815079)) (node (lf 3522847) (lf 891803990382575654) (lf 3522847) (lf 3522847))) (node (node (lf 1826959) (lf 900799098364952592) (lf 1826959) (lf 1826959)) (node (lf 58829979639883) (lf 1080962874669400116) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210991) (lf 666607518889443336) (lf 7584210991) (lf 7584210991)) (node (lf 3342667) (lf 7969876243231931924530) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13490069641) (lf 927848735286345744) (lf 127550597431356) (lf 13490069641)) (node (lf 102816619585683) (lf 8855355975473992138780) (lf 102816619585683) (lf 102816619585683)) (node (lf 6241820741) (lf 981890279936835648) (lf 6241820741) (lf 6241820741)) (node (lf 8389615707) (lf 97860561813516) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161436819) (lf 981891933365026870) (lf 14161436819) (lf 14161436819)) (node (lf 1126004372998078618) (lf 1135012667535654952) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389369885) (lf 105012488142856) (lf 8389369885) (lf 8389369885)) (node (lf 1056833) (lf 828743699323617300) (lf 1056833) (lf 1056833))) (node (node (lf 10537361547) (lf 981863889644093456) (lf 10537361547) (lf 10537361547)) (node (lf 98531217785703672605851654) (lf 981880384332185646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 127556167467068) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326251) (lf 11140956198) (lf 3326251) (lf 3326251))) (node (node (lf 1482885) (lf 819740897712603164) (lf 1482885) (lf 1482885)) (node (lf 8634004080183119200394) (lf 900819986669961270) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856946281) (lf 7231925392399170682888) (lf 62129856946281) (lf 62129856946281)) (node (lf 3408225) (lf 972875383295377458) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 7969903268128231079992) (lf 1204359)) (node (lf 31338833174537) (lf 6862999529118679597084) (lf 31338833174537) (lf 31338833174537)) (node (lf 14765629642) (lf 9298023806540972556346) (lf 14765629642) (lf 14765629642)) (node (lf 16309182643) (lf 74774038937608) (lf 16309182643) (lf 16309182643))) (node (node (lf 1171471) (lf 1080971123422527516) (lf 8117540277710028996676) (lf 1171471)) (node (lf 101167217918100) (lf 864786790262095912) (lf 101167217918100) (lf 101167217918100)) (node (lf 5973401685) (lf 9298239987019668127816) (lf 5973401685) (lf 5973401685)) (node (lf 8389615677) (lf 7248248844) (lf 8389615677) (lf 8389615677))) (node (node (lf 810733704834072708) (lf 927853686511222860) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516143) (lf 8053751848) (lf 516143) (lf 516143)) (node (lf 876645) (lf 1004423674323501094) (lf 876645) (lf 876645)) (node (lf 3260681) (lf 7969903248337021779988) (lf 3260681) (lf 3260681))) (node (node (lf 85837127663781805736280084) (lf 8855247882485865283600) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57730333745221) (lf 864790090139303988) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108541542600) (lf 14765514844) (lf 128108541542600) (lf 128108541542600)) (node (lf 3178813) (lf 972885277557686314) (lf 3178813) (lf 3178813)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 1044936275868319800) (lf 13221666949)) (node (lf 11142328850567594852366) (lf 819740902141902876) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 47834460741651) (lf 1080966173204283450) (lf 47834460741651) (lf 47834460741651)) (node (lf 13724918085474065219636) (lf 118756383326216) (lf 13724918085474065219636) (lf 13724918085474065219636))) (node (node (lf 1187857) (lf 8053391395) (lf 972888577434910794) (lf 1187857)) (node (lf 1515577) (lf 98964099989544) (lf 1515577) (lf 1515577)) (node (lf 12765696388745191374874) (lf 963883578008715342) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1007727) (lf 111057922768908) (lf 1007727) (lf 1007727))) (node (node (lf 12416376981) (lf 13087211604) (lf 12416376981) (lf 12416376981)) (node (lf 1153027620231119008) (lf 9297969756748374245422) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1089999768121016514) (lf 127556167467050) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3227925) (lf 1044926379994726438) (lf 3227925) (lf 3227925))) (node (node (lf 1319067) (lf 7527136352371890192400) (lf 1319067) (lf 1319067)) (node (lf 119310502109321) (lf 927840487338524724) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930661) (lf 882780298318807048) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293509) (lf 101167015591986) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7305658333200028598407) (lf 117660831105059) (lf 14093533244) (lf 7305658333200028598407)) (node (lf 63225878454323) (lf 864776898415689756) (lf 63225878454323) (lf 63225878454323)) (node (lf 5973385299) (lf 7896134310629814681664) (lf 5973385299) (lf 5973385299)) (node (lf 1112522164304265398) (lf 972858889278226444) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5570224147) (lf 918841538447507508) (lf 1044953868054364248) (lf 5570224147)) (node (lf 12953526453) (lf 102260219002920) (lf 12953526453) (lf 12953526453)) (node (lf 6241869901) (lf 122609103093823) (lf 6241869901) (lf 6241869901)) (node (lf 1958079) (lf 7748380189865518874644) (lf 1958079) (lf 1958079))) (node (node (lf 972878685320429716) (lf 7895909104260166680592) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 97926681115943859833552900) (lf 918829987132964910) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798663) (lf 1044940129259290680) (lf 7986798663) (lf 7986798663)) (node (lf 3309863) (lf 1044926379994873894) (lf 3309863) (lf 3309863))) (node (node (lf 270365) (lf 8855355968876922372112) (lf 270365) (lf 270365)) (node (lf 99740291233317385788735498) (lf 7527109351664846848054) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 91268592222216) (lf 7449731119) (lf 7449731119)) (node (lf 3457359) (lf 891810590002561074) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2885787659) (lf 85764591607836) (lf 8560181070686570725444) (lf 2885787659)) (node (lf 1089973376486105234) (lf 927827293198991388) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1761367) (lf 7600977402648716738632) (lf 1761367) (lf 1761367)) (node (lf 8255266907) (lf 1044932977064558604) (lf 8255266907) (lf 8255266907))) (node (node (lf 46731190509587) (lf 918839882200645667) (lf 46731190509587) (lf 46731190509587)) (node (lf 68723839311931) (lf 1080973869248479272) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053766813) (lf 1564684) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304157569216) (lf 8117396136133673811988) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 14698111123) (lf 6641611572038928285712) (lf 14698111123) (lf 14698111123)) (node (lf 113812943986823) (lf 7379517383576880857140) (lf 113812943986823) (lf 113812943986823)) (node (lf 66527500754985) (lf 909834881834975295) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506479) (lf 882803388063301674) (lf 3506479) (lf 3506479))) (node (node (lf 30239724216359) (lf 918820090991149084) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132458688581) (lf 918834387595395126) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200723052) (lf 8117369107938839773192) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3514795) (lf 945857082320977976) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3260771) (lf 7305793459875714990136) (lf 548869)) (node (lf 56628003266567) (lf 1080949679992406044) (lf 56628003266567) (lf 56628003266567)) (node (lf 59928551710733) (lf 8855401025763917086774) (lf 59928551710733) (lf 59928551710733)) (node (lf 140753663541480) (lf 101164197019656) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13624369291) (lf 878301993364799516) (lf 8117477227315245695044) (lf 13624369291)) (node (lf 33538661834773) (lf 85769960718364) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104419557713690646) (lf 9298077857433082495048) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16980599019) (lf 12348489740) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182981059645553156114) (lf 981891934036115520) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 68723839311925) (lf 963882476215304232) (lf 68723839311925) (lf 68723839311925)) (node (lf 1135028616763637916) (lf 14966489108) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3227907) (lf 990873288056471572) (lf 3227907) (lf 3227907))) (node (node (lf 1286173) (lf 783705505637187600) (lf 1286173) (lf 1286173)) (node (lf 7896134315035445444742) (lf 9297978767246163886132) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642281) (lf 1004421477313478724) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309875) (lf 972878680487821354) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1089541) (lf 3506545) (lf 120958627840056) (lf 1089541)) (node (lf 1333122668064743462) (lf 8043591149838238384156) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1504262753983479822) (lf 7600977394952135344186) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 8389550133) (lf 7969876220142187741192) (lf 8389550133) (lf 8389550133))) (node (node (lf 5301985295) (lf 107214597963816) (lf 1044942872938086468) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 1135002771930857512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385289) (lf 963882476215369804) (lf 5973385289) (lf 5973385289)) (node (lf 8389369917) (lf 972885277557686284) (lf 8389369917) (lf 8389369917))) (node (node (lf 5838921751) (lf 112163273244748) (lf 5838921751) (lf 5838921751)) (node (lf 1581121) (lf 1080983764853276712) (lf 1581121) (lf 1581121)) (node (lf 942115) (lf 12818284586) (lf 942115) (lf 942115)) (node (lf 3260685) (lf 9932996628) (lf 3260685) (lf 3260685))) (node (node (lf 990879889489084564) (lf 7379517363785671557136) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12101460469257547055112) (lf 9298023803242437673012) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 8255283307) (lf 972892981051457618) (lf 8255283307) (lf 8255283307)) (node (lf 3375425) (lf 1044943972181000234) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764803079) (lf 3309947) (lf 972885277557686332) (lf 4764803079)) (node (lf 1581231) (lf 837755298235498524) (lf 1581231) (lf 1581231)) (node (lf 102158438002440724053245970) (lf 900825484228100160) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147495) (lf 8117513223126915891208) (lf 8121147495) (lf 8121147495))) (node (node (lf 1224996691971784716) (lf 878301994572759086) (lf 120960775323736) (lf 1224996691971784716)) (node (lf 66524816023607) (lf 918834384642424872) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139083) (lf 1135024762163740756) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105583) (lf 884748) (lf 2105583) (lf 2105583))) (node (node (lf 10805747849) (lf 119854821228611) (lf 10805747849) (lf 10805747849)) (node (lf 680003) (lf 7084387489496965791790) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 1004418177570586674) (lf 7315693637) (lf 7315693637)) (node (lf 3473693) (lf 8560090982201348735014) (lf 3473693) (lf 3473693))) (node (node (lf 1269911) (lf 8855301925681393827856) (lf 1269911) (lf 1269911)) (node (lf 1044945627757707400) (lf 98964100251700) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429788193594314408012) (lf 1044909887320064008) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3293511) (lf 11945869362) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740205138888510980100) (lf 878300893047848976) (lf 972892974139195452) (lf 9740205138888510980100)) (node (lf 92487031301390908245950482) (lf 8855337961075482624028) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 46734814781461) (lf 981890277923520576) (lf 46734814781461) (lf 46734814781461)) (node (lf 8658034745) (lf 990883183660941324) (lf 8658034745) (lf 8658034745))) (node (node (lf 10403094675) (lf 1080971125033140276) (lf 10403094675) (lf 10403094675)) (node (lf 67624059232299) (lf 918839882200645672) (lf 67624059232299) (lf 67624059232299)) (node (lf 51133398229021) (lf 882810539452432392) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056893) (lf 6789203541226405904404) (lf 1056893) (lf 1056893))) (node (node (lf 1946378259) (lf 819734300642836496) (lf 1946378259) (lf 1946378259)) (node (lf 8412634141899923931268) (lf 927837188803641390) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 108864469516348) (lf 15638257863) (lf 15638257863)) (node (lf 3506473) (lf 8117450189224807006246) (lf 3506473) (lf 3506473))) (node (node (lf 10805813393) (lf 963849493148254224) (lf 10805813393) (lf 10805813393)) (node (lf 120410282221707) (lf 7379562420672666271798) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943823) (lf 891787497708011528) (lf 16040943823) (lf 16040943823)) (node (lf 3408215) (lf 120958225186866) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548875) (lf 3211625) (lf 7969876246530466807864) (lf 548875)) (node (lf 127005875364007) (lf 6862972507520915324956) (lf 127005875364007) (lf 127005875364007)) (node (lf 59929625468941) (lf 1135007169977974838) (lf 59929625468941) (lf 59929625468941)) (node (lf 7986896947) (lf 828737105475076104) (lf 7986896947) (lf 7986896947))) (node (node (lf 42333143965709) (lf 918820090991108124) (lf 120959433146436) (lf 42333143965709)) (node (lf 4094107701) (lf 981870488727535644) (lf 4094107701) (lf 4094107701)) (node (lf 135804116164807) (lf 981894675970031688) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315707) (lf 107756703416332) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537312403) (lf 107215269593152) (lf 10537312403) (lf 10537312403)) (node (lf 11658900736126696767540) (lf 1135019264605519912) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1827023) (lf 860285396503117862) (lf 1827023) (lf 1827023)) (node (lf 3326211) (lf 7748515297854340235284) (lf 3326211) (lf 3326211))) (node (node (lf 51131384602653) (lf 783705508053106704) (lf 51131384602653) (lf 51131384602653)) (node (lf 1646665) (lf 837768492375031860) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 14966898758) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473719) (lf 111055640952874) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1409392645) (lf 3228021) (lf 8117513249515194957880) (lf 1409392645)) (node (lf 58827831894059) (lf 6863008536317934354460) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071978770998051014) (lf 9298077849736501100602) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121000021) (lf 108860778528776) (lf 8121000021) (lf 8121000021))) (node (node (lf 13892722831) (lf 109964249595944) (lf 8117513257211776352326) (lf 13892722831)) (node (lf 135802102669491) (lf 900818886352863272) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564384969) (lf 1135019264605585484) (lf 14564384969) (lf 14564384969)) (node (lf 140754468946140) (lf 13288128524) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1761431) (lf 981897981551394894) (lf 1761431) (lf 1761431)) (node (lf 11806492703664705601592) (lf 138546787581992) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990885) (lf 108864469516330) (lf 1990885) (lf 1990885)) (node (lf 3408145) (lf 8117540251321749930004) (lf 3408145) (lf 3408145))) (node (node (lf 120957017759892) (lf 7084387473004291375120) (lf 120957017759892) (lf 120957017759892)) (node (lf 119310502125765) (lf 900818889574252596) (lf 119310502125765) (lf 119310502125765)) (node (lf 8255266891) (lf 1004423677678944344) (lf 8255266891) (lf 8255266891)) (node (lf 3506497) (lf 15570108458) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208302727) (lf 3359103) (lf 909835981346619452) (lf 11208302727)) (node (lf 1581201) (lf 7379562406379015110684) (lf 1581201) (lf 1581201)) (node (lf 133605092909203) (lf 7600977398250670227520) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986798647) (lf 972852293551194120) (lf 7986798647) (lf 7986798647))) (node (node (lf 87970662170760) (lf 95663149309998) (lf 14764834908) (lf 87970662170760)) (node (lf 66524279119913) (lf 1080963973643681832) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956933029675210) (lf 131949449314388) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056431) (lf 118754504278028) (lf 2056431) (lf 2056431))) (node (node (lf 14563844233) (lf 6641530507245635469328) (lf 14563844233) (lf 14563844233)) (node (lf 1728707) (lf 864786791604420654) (lf 1728707) (lf 1728707)) (node (lf 1876165) (lf 105015306715186) (lf 1876165) (lf 1876165)) (node (lf 3408159) (lf 7969822193439333613606) (lf 3408159) (lf 3408159))) (node (node (lf 1237135) (lf 7600959357463881646096) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 8855419039062914973748) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 81372987424776) (lf 7584211051) (lf 7584211051)) (node (lf 3162443) (lf 1044932977064640562) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13490004103) (lf 878307490117713936) (lf 118754504278076) (lf 13490004103)) (node (lf 133602945179827) (lf 918820091528314908) (lf 133602945179827) (lf 133602945179827)) (node (lf 5973385285) (lf 8855401031261475225664) (lf 5973385285) (lf 5973385285)) (node (lf 66527500640313) (lf 344076) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161207443) (lf 918841538581725238) (lf 14161207443) (lf 14161207443)) (node (lf 138001260109979) (lf 981890277923356712) (lf 138001260109979) (lf 138001260109979)) (node (lf 6241820701) (lf 945860934235734024) (lf 6241820701) (lf 6241820701)) (node (lf 8658034753) (lf 7748434233061047418900) (lf 8658034753) (lf 8658034753))) (node (node (lf 6107127827) (lf 918813493921382416) (lf 6107127827) (lf 6107127827)) (node (lf 47833655336967) (lf 95665565368366) (lf 47833655336967) (lf 47833655336967)) (node (lf 16577781959) (lf 1826876) (lf 16577781959) (lf 16577781959)) (node (lf 3244331) (lf 118758396592166) (lf 3244331) (lf 3244331))) (node (node (lf 319523) (lf 9298239956233342550032) (lf 319523) (lf 319523)) (node (lf 129206509461643) (lf 864791192066850870) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040714415) (lf 1044909887320309768) (lf 16040714415) (lf 16040714415)) (node (lf 3473755) (lf 945853785531105330) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204357) (lf 3260781) (lf 108863999754296) (lf 1204357)) (node (lf 126456052433063) (lf 8855220867485170778140) (lf 126456052433063) (lf 126456052433063)) (node (lf 120960038027460) (lf 864793388674187322) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577880243) (lf 972852292208787464) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887797112474236461066) (lf 107212853379100) (lf 8117513256112264724548) (lf 9887797112474236461066)) (node (lf 101716973740181) (lf 1134992876326813724) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061472918) (lf 963880279473832008) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9298289549712696230074) (lf 118753161871372) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12147990677) (lf 918844288233209928) (lf 12147990677) (lf 12147990677)) (node (lf 532543) (lf 117653516222504) (lf 532543) (lf 532543)) (node (lf 1585337443753328672) (lf 1004410480183771174) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3178761) (lf 882786898073387028) (lf 3178761) (lf 3178761))) (node (node (lf 51131384569869) (lf 7527082309176361648144) (lf 51131384569869) (lf 51131384569869)) (node (lf 57730333745223) (lf 7379562419573154644020) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080992019110461640) (lf 1004421477716131914) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3359035) (lf 909834881834975274) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122437) (lf 3252619) (lf 972878681830260792) (lf 1122437)) (node (lf 25841409253391) (lf 7600878299267658596380) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092016033906830) (lf 963872582892437562) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172049240148) (lf 111059801817096) (lf 13724936103172049240148) (lf 13724936103172049240148))) (node (node (lf 13892706439) (lf 117660831105064) (lf 127556905664586) (lf 13892706439)) (node (lf 9076653869361651925142) (lf 963869282075574312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 67626206978123) (lf 1135019264605880396) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056891) (lf 972888576092618764) (lf 1056891) (lf 1056891))) (node (node (lf 14429642887) (lf 131948912214051) (lf 14429642887) (lf 14429642887)) (node (lf 12953526433) (lf 810743596075876398) (lf 12953526433) (lf 12953526433)) (node (lf 1892547) (lf 118760074313770) (lf 1892547) (lf 1892547)) (node (lf 3522833) (lf 828753594659717158) (lf 3522833) (lf 3522833))) (node (node (lf 221199) (lf 837748703581650960) (lf 221199) (lf 221199)) (node (lf 119310502125705) (lf 8855355988668131672116) (lf 119310502125705) (lf 119310502125705)) (node (lf 137454927306954) (lf 801715503818178568) (lf 137454927306954) (lf 137454927306954)) (node (lf 3195205) (lf 118754504278058) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208417415) (lf 3506559) (lf 13556596796) (lf 11208417415)) (node (lf 1466419) (lf 7896071240443822080028) (lf 1466419) (lf 1466419)) (node (lf 1089990970752647314) (lf 918839885153534016) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781975) (lf 882786895388639244) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422724115) (lf 1080971124630487086) (lf 8560280157574954451026) (lf 3422724115)) (node (lf 106115288719541) (lf 900822184887795752) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956382669815962) (lf 1080983765390327898) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023647) (lf 6567788569145960087572) (lf 2023647) (lf 2023647))) (node (node (lf 14564139145) (lf 7379400270195359711248) (lf 14564139145) (lf 14564139145)) (node (lf 97926090784102505085681668) (lf 900815588623450158) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274567) (lf 14966784056) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 11140562982) (lf 3162407) (lf 3162407))) (node (node (lf 8191210140627507527822) (lf 9298059812248247402512) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033081278475) (lf 9298239976024551850036) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449960527) (lf 747672307753074696) (lf 7449960527) (lf 7449960527)) (node (lf 3391821) (lf 8560172053591711318066) (lf 3391821) (lf 3391821)))) (node (node (node (lf 900799099506311300) (lf 107212048072720) (lf 7453376426261984362564) (lf 900799099506311300)) (node (lf 837769598330101906) (lf 918820093944234012) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 51132995510293) (lf 1080969471739166784) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615675) (lf 882803388063301644) (lf 8389615675) (lf 8389615675))) (node (node (lf 7748434236364146507923) (lf 1080971125167358006) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 137451705688218) (lf 918844280247222312) (lf 137451705688218) (lf 137451705688218)) (node (lf 51132995575837) (lf 105014500835340) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249050865) (lf 7231952420594004721684) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550643867) (lf 1080943082922639376) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821732469624815622) (lf 1080959576134516782) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 12818677820) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 972868786225610790) (lf 3359023) (lf 3359023))) (node (node (lf 1876149) (lf 837755296490520604) (lf 1876149) (lf 1876149)) (node (lf 8634058123378647646346) (lf 8855337975369133785142) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 70926084186217) (lf 7453286321284087955464) (lf 70926084186217) (lf 70926084186217)) (node (lf 3440993) (lf 990889781804892210) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 8117477220718175928376) (lf 1597575)) (node (lf 57728185999399) (lf 7084360458003596869660) (lf 57728185999399) (lf 57728185999399)) (node (lf 120960038027460) (lf 7527172404258653405242) (lf 120960038027460) (lf 120960038027460)) (node (lf 1126035163082014898) (lf 7305793433487435923464) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1140973579) (lf 98959536488483) (lf 8560262135479863541828) (lf 1140973579)) (node (lf 1499191) (lf 918829986595848232) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 1135017065582624840) (lf 66526426882133) (lf 66526426882133)) (node (lf 8658067565) (lf 891820483057057804) (lf 8658067565) (lf 8658067565))) (node (node (lf 1237015) (lf 112163272949836) (lf 1237015) (lf 1237015)) (node (lf 1581247) (lf 138546787287080) (lf 1581247) (lf 1581247)) (node (lf 942181) (lf 1044940128051331110) (lf 942181) (lf 942181)) (node (lf 3293449) (lf 115458653700116) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663781805736280076) (lf 810727105817378832) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 48933166948361) (lf 7896071253637961613364) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957033582792) (lf 14967079004) (lf 131957033582792) (lf 131957033582792)) (node (lf 3244349) (lf 990899676335603754) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1613957) (lf 3506553) (lf 891820483057057852) (lf 1613957)) (node (lf 11142328850567594819598) (lf 9297978754052024352796) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63228026200147) (lf 9298239979323086733370) (lf 63228026200147) (lf 63228026200147)) (node (lf 13724936099872574701620) (lf 120955406614536) (lf 13724936099872574701620) (lf 13724936099872574701620))) (node (node (lf 9346855575561) (lf 8053612584) (lf 990902975944425546) (lf 9346855575561)) (node (lf 35737953558581) (lf 1135006070465789992) (lf 35737953558581) (lf 35737953558581)) (node (lf 12765696388745191309338) (lf 1135020364117508174) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 974959) (lf 14093533196) (lf 974959) (lf 974959))) (node (node (lf 14563860629) (lf 981902379597906006) (lf 14563860629) (lf 14563860629)) (node (lf 1597507) (lf 6863008546213539004462) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 12818677802) (lf 7315726437) (lf 7315726437)) (node (lf 3277077) (lf 91266713206822) (lf 3277077) (lf 3277077))) (node (node (lf 1319063) (lf 7600923328666862616592) (lf 1319063) (lf 1319063)) (node (lf 128106595131529) (lf 9298086853637220974644) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722662989) (lf 891787497707765768) (lf 62129722662989) (lf 62129722662989)) (node (lf 3342661) (lf 8117396152626348228658) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122313) (lf 119859854393379) (lf 14496235580) (lf 1122313)) (node (lf 63225878470707) (lf 9298023790048298139676) (lf 63225878470707) (lf 63225878470707)) (node (lf 48933972369429) (lf 8855365002464456196160) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147497) (lf 1044916484389896204) (lf 8121147497) (lf 8121147497))) (node (node (lf 3422773267) (lf 107214463991860) (lf 1044956067077619804) (lf 3422773267)) (node (lf 105565532897460) (lf 1080966172666970152) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389369947) (lf 860268901815189512) (lf 8389369947) (lf 8389369947)) (node (lf 9445859000902036996286) (lf 7969741118750436147220) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 972878684649324680) (lf 8855139796094808195088) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 125907840344261) (lf 8855355985369596788782) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798631) (lf 105015709368376) (lf 7986798631) (lf 7986798631)) (node (lf 3326247) (lf 91266713354278) (lf 3326247) (lf 3326247))) (node (node (lf 4362346513) (lf 963849490866536464) (lf 4362346513) (lf 4362346513)) (node (lf 120410416455883) (lf 7600896327959819272246) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194347) (lf 747672312182259720) (lf 16175194347) (lf 16175194347)) (node (lf 3490127) (lf 111062620389426) (lf 3490127) (lf 3490127)))) (node (node (node (lf 5033271307) (lf 85766403588124) (lf 891820485607211076) (lf 5033271307)) (node (lf 1089973376620322962) (lf 9298086840443081441308) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 48934106587207) (lf 918844280784126024) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255266875) (lf 97863783038988) (lf 8255266875) (lf 8255266875))) (node (node (lf 46731190509573) (lf 918839882200670272) (lf 46731190509573) (lf 46731190509573)) (node (lf 33539064504349) (lf 109959216431144) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103053652125) (lf 1826828) (lf 139103053652125) (lf 139103053652125)) (node (lf 3162371) (lf 8560117993903508357140) (lf 3162371) (lf 3162371))) (node (node (lf 12550627467) (lf 7084333429808762830864) (lf 12550627467) (lf 12550627467)) (node (lf 127008023060679) (lf 7527091336166825705524) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642341) (lf 1004413780731969604) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522863) (lf 11945787434) (lf 3522863) (lf 3522863))) (node (node (lf 30239321546759) (lf 927827290380107804) (lf 30239321546759) (lf 30239321546759)) (node (lf 59928551710789) (lf 927841586850152502) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657395039200723048) (lf 801715507710803976) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3539297) (lf 972878680487854136) (lf 3539297) (lf 3539297)))))))
set_option maxRecDepth 524288 in
private def p31274 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6c424252078dda12a427791f1240b07743ff819d0e971ecc3a551e583c64792901c1710d02480621d84bca3ff07ac0ac51fd8d160bca1b4c03906d147ee28684b0a3f315a42ce51f78bc2177c29e51f5864604b415951f38fee20ee41e883aa3e3077427785169ba7386c6e381911ba547be2b48598a3db1b1436686aaa3d70d040198109236a0d6a22ac61d08a947a60ba81a4a3cf1bdc3564e958a1a195c1bf849688ab03d422a4e559d2a39542338e8ea3cb1bd428b916106653b860b5843b0975399e7708e6703223d6a8f1c537003e086a17ac32105e947860de81c702b1477e2d5807d0a5208c440587758f4a1dd21b5c41506d5477601f836aa3b703ac22b51d982fe0bda8ebc04f043547562b8856d0dbd099e0f98266a3a707940ac4c33950e30cc17d8c6aa3a30d3c0758454a39f1a2c17a51cd98ae29dc17d8c2ca39716ac0f8914aa3931be419e51c7869e1152408c557008e164403588110e3f1fc438f5119825a0ae2858c569042d41ee18f81ed06793b4e051831b0baa1bc48b685ff0eef44643bb455f814608fa151c55f0c1e0a8c294820b0e22202a17bc32105ed3af6190868b05ed3aa60bb81aa8bdb17b42f4853c86af0d041ab4ea183e201f411944038806427c1cd907a88070e841ca90b087fb3a841fe8ea907fe3b4a1fecea108060ff47564eb98742150c1ad440388063a8675e8eb908123a828e2c12f0929442e1a285b1221646fa852c405080242928e1c031237947060de81c702b546fe0f88083046546f62a3835c8ed710342a385ab068207c403e803104661dac1ae47bd8fe21ef28ddc1bd038e05828dcc54f007e07e23a0c7f10e8146de30286030dbd46d63df87438f4a1d0a8d9ce4708ca38a2876c4090816372234bc5330a6a1a5a402c57321d91dbe080819c84231b4c367821104891d6e25485168e671be4358464d83c21bc42ea831d01460b843f987f910a220943a68777109e1ccc41191b1047e031c06485fd0bfe1564022807d005216ac29f82330ee61dbc3f888370e1620143ad80110a52082c090864d03761b040b2867305ed46c62ea831d014608f28d7c6f10a3146b62a286a50b9146ae3c08738a35311cc08451a7848a021405c83f4a34b020c118478190861e028d1c29b234300ec0fc519f83d6467605780ce82c715142a4909282bf057c0df8162a33703d422c42a786360a9a8ccc02d06b2019c8cbc7190f6d457618b915ca32b00b41ac51938696015405c838c9eff07c40f98f7ea32342342068ec0a31f21443bb518d8386462e0e980cea31314640cd91878fea46164258744a30707b48c0c12f02c1456e325915aa2ff1bc42e984290bfe44643ec517d8d0e1a1429e517ba2f2424c8b89080a2f345e420083ff1d8d45e685c840d1d6945de0db80c6a2eb1a2427e86b0a2e705ac25f5171880e0ffc751516f8baa17fa8b6c5d503fa08fa219c50f017210ca8b5ce231c8610346e05169a2d2424c2058ec6a2d310242078ea2a2cf3b0c867840d211d45960f1915d22c714648b0c7af0ff71ff43fd515f86360b148aec1e30669456e18d81fd0baa08fc0dc82a8a2b304b40f682db02c1455e19086930bbe1b7a0d7c61d01ea09ea0d6c1ad037a06ba8a5c529229617228aac28b08f6035c08548458ac201241bb4719908a1c628a9c04700d5141e0c384b30d32141a8a8c68b0dbd453e351840f0b914536294914b9026210c40051498b5617128a3c6a50a3945160f2815ca2870d648a0c5c9227f1ee440ac837102944e6352863e8ed744e43b5513d881a3a22384c709106218fa89dc65b02720ada3e7c7cf2273210c3da51378036005403b5135828e04ec0eb51338a9200cc23d835ca26311a406c810aa25f196c09c8494a25b07740dd85170e9a21443f9512b868e182c06c84488e7f207439f51298ce21e2c42888388b971a2426945c780ae086a28ec5cb0a3a171a893c149027a075a892c34907760da2891c69305e5447e0028003223d039607380e503ad44863c08843105510ce2f784328d6b143c2f7843686cb0d241b246b38d661b0c35a511f8c1a099a88ec12d05b205623afc50f08651c46388875e8f8f1fc43e35109a2121daa88dc6c10bfe213c88cc851103d445e42187ce8f830d241b547018e021f0288ac3490a9e0daa889c8430ed54446010811ca21f001400085ab0461203e09781d68f2b1c443ca47058e0a203a3c2c7090f091f0e38287c2a21b0d241b4510b87b21c363868772a213210c4094759908a1d62883c3b11d5d1f4e074811c8e1b1c343e9475790861d5a882c783220720dc3b751018ab2164287fc0eb023943f606590fb8ff243e64128732a1ef04cc09b8024a1eb04d40988024a1e704ac0948024a1e31a240bc84d2a1df028c06450ed80b6086a38ac50b07be10ca199c31706651c4e2ea86f10146078428c87f30ff21c5438987eb0e66208c25f80c7080e17f2875c29715a303a413d42c185820b3415f82cb15a10b068758bef05822bca875c2c3059e2b0a4efc9e30946277a874c1e5025a0582810c17502f20fda804d0e92042103480450e9880e100480a50e7881a4102839d073051e0a247de50739f8e0a147fd4e999d323a7420590729d3310342048e989c630e4c1d0839d1c61439636586c305ed438e21d8920a1c34384767840b21b5438620684091d95) (ReplayFast.packedGroup 6 0xae2950c0a708514a7e0ed84f522c54a7634a84d682cf059c0ce464f8ca2049c24345db8cee05a418c84f50dce07743f987f50f2e461441882eb05d206740cf86a922aa01f42d5860d01ae023c2e2881322261e04400823104ce193c2ed8806a53704b415b526d8ba649b294cc0a508520e6c2ff484d8d521d2c4264747833e1d1c063529782e212fa94ac10f00494a4e0e081cf02b54a462b4928f809e08628bbd177033d4a362b48218a5171ba4199528982f21352943c1c9019d4a160b584e90cea12fa941d26922c549ce0ee9272a33346648b1528187c6022293fc3df086549f61bc84350c031b5424b45fb8c021ae42fd527b8e6a1eba93cc4eb178d49de37a8332a4eb00dc0fc5273a37e461c0cf52718ff61df28b1c6f522c60cca937c15f025a0b7a936c0a5084d49ae41185fea4d313bc5e35267833e461c28c48298f6220a2932c0372489498e92d851aa4c3482c03b525f8ba617fa92ec51924b71fec41352598fb21cb292bc56923ad49560649253a38617fa3a3d0f90e8d49460e78160a49f46fc926d0fb0191492e3de8752a4931dd43aa5247807649162a681f8a487108420d83df0a09490640387f2a44f05e45e8520b809601340eb52098e161d4a8efc0f902b143f687e91be837706ec40551c38e6e20a28dec5e3086946a62a49226a34f207429451a58a9a0f328ccc4ed178d46562f18606a3130de424b5169814a03228b3c6e709ea145a8b2c79b0ffd457e07a861d04f9456e009801d023945562a286a88c9b0c84326514f83e2477a8a1c34122851c4e26e8712a2331924904510b86464462151c1ef054520461cd8810a1df07748c450a58682466275cc34d234d2166164915a90af00ac8d4475b8dda1d6a42ac545229d214e18b916490a345a48b3484f8a16482a425c4072149212620691c2908700b475c483d8106442a1b5c34d06d5157e18e855e85e70c941794837868246f2412c34123291ff62d891a48fe31bd48af47df80664552131c1f304c50cd618b8334847b0c7411e423383e208ca118c1f104610f761a283dc8f67077c877437786860dda154c31b0551082e0f7820a841307bc104423f863a08fa11dc31d04750f661a283d8854b0c6c152426983e609a2132c1f304c90cc618b8330865f0c5c197432d862e0cb21acc34106b10d561a0835486bb0d041ae4447868e111a1b9c34306e50dd61a183748ea31ecc3a847b18f661ec23cdc7b30f351e463d987908eff1ecc3bf47698f661da239bc7b30e6d06ee3fe81ba8e931ff43a447a58ffa1f7a39ac7fd0e6900463d280108f471e943d1472b8f4a1caa390c7a50e411e263d287888e171fc438547298fe21ca2411c82510451f7641287dc8f9b20943e6477b904a1dea3b2c8250ec91fa641e87e88f9720f43e54831909621223f6c84b0fd91f5e42587d68f33212c3cc480790a2201a387c8510e1d1fae42887ea8fb321443ec479790a21e5a3c5c8510f15207640e88308f4320743d04793903a1e4a3e8c8370fa11e7e41b879e8e4b20dc39248019086200237fc8430dfd1f8e42187e28d832154360484790b21b02405c8570d81202642986c0900f213c3604683908e1a0a294c8070a51200e4018528900320042944755901614a23a9c8090a5106ee3a981ba8ea31d540dd474d8ea206ea387c74d0375004638780108e171c2c00847078e0e0042381c70300211bfe37f80108e8b077428c87f510961d140b4819d0cee1fcc428879705160ba291fc42107ed48f601e87c085db0c6417642e986320ba2175c31905d50f6e1a283da88930d1c22450e583c643928fec32123f90da61a483688b97142c2e551c9863e47228eec34923b9471628691c4a39f0c848e751db869e476a91dc2dd20f546fe0f091aea2bb1bd48ae42118b6246fa05ac0b50421466e30e919aa2670d0489948458686211291cc54b2249448e1909122a1e313f48784245864a091221bc50f086d0d9e1a48366899f142c267436386920d8a1fcc34d07f10fce1a683f287e30d341f844318a1e10c2217c50f085d10d62878434856b0c8c15a42b986460ae215dc323057511461a78450a46f0c8417942f186420bc222cc34f08b1114e1a7845287170d2c1c544998a1a126224bc50d092d1256286849485670c8c15942b786460ada1c6c34b07190e261a58388870b0d2c1c2438786960e1a1fac34d07e90fde1a683f688af0d3c22b44918a1a1242249c50d09250cf618f833c89af142c26b44d38a16134a268c50b09a1135628584d4a0430d34810521d8696487290ac4af242944be286912ea2770c8c89d5235813a033a3a7c74f037548ce019835aa46300cc06c922f821648b68da835a8ec720f43b1478d907a1e32915c215042e004c29581f8a45305dc0d252278c7a0d6c912c7bd1065488e06b91eaa4431d04419521f80a6486410c521d80b615cc1c6521b8d161a1413f5219816a02c4012435b86820d6a872c6f50a2d42560bf90e49dbf3b7c22e847308de3c3a7b1c2fb242d3b7e76f846908ca3c4276fcf2908f6425222ac34f08a93b6e76d8f6508f63b7a76dc47308de3b6a76ed2191dba11ec7b1521988d2119476d521789de479290ac12f1d29484e0ed82fb242305a40ce520f88d2425a906c47b08d24262905c1810152075a904c6ed240610ec3f587ed10a2212c3f987e70eb6)) (q (ReplayFast.packedGroup 6 0xc8c1929351809e08529a7c5d50bf94d3618c8677100d4d2e0e081c903494d269a48b9705fa2e2a9a4c301060e30429a3c7b1108d4d165108bb106062e2a9a1c44f0931185e30d8616a683192c12c82c305491aa633b86a8a597029c965533f825e056a99ec08508354bee0f080a525f6146a99dc045005a01ac8cb8356a67302a40558024a66f01c40368024a66b49ec19a533382d219dc17453318cb20aea997c6e709be1462996c6f526514cae0f088e8a653078428d53278ca2049c154532589ea2c7a426c30310994c8e3fb87f91076208c33886bf0bf11e463c887fea64343d4012826d056d4c7e32582a8a63b19a4336903c9cbb06540cb8e5ca637161c92f53198272126285fc1730349421e1fe884b210e103485f40ef81e603bc0eb5317a17a3b3c20090a0a62b16241d5531389e213cc26e8a90a1c3438484e531189e213cc2758a88a61f0b740ac530d864205dc0eb483d816e178c41e530b82ee0bda984c17907ca1352983c5ef017210d2940c0b325014b4609392d08f331e643d4527783c649da94bc681252d4c160bb91cea5cb05ac272876e8b43201c972459f8b3e14ac2d052d58dca078427692d4a56f023c95b530383b21bc427792d4a56f076495b9301a1f6031a97fc04504154bf60ee92b6a5f7109c97cc7dd0ff14bde0748276a5eb04e424b52f3825e125a96fc0a501462d9a96bc34f069a1342968c651054d4b261f3818109a948d61ef9234a5731d443f0528382fa075a93cc05f019149a692c80c8a46b1b0c36384d503921d7a913c6770cea30e2426c1690cee21340cf474589ea1d12754c12f23112f660e484d497ab1c144014bd182da0ba25dec09502cf1cac3df40fb81f6059a5dcc7050f6d2ebe19092c8974b00d49058024970b3c1423d9046967700e41b24abd83060bda515c12d02b909d613a824f0492094c5d28b3b157a2f5451581e325662e12515cbd904ea094c5ea8abd04922cec1278ba51456079c0f1922717092e4e0c182f4945728ac13a81dd049e09241298ba516762af45ea9269170b175437a82750a32214c3f987f9231e208c8b781eb0b12087c5d7823f00ea48d24cfc7e90fed20f61be84348e270de41e14275933e4a0c5d281df04ea20f437a919917721c4c5ea86f704964b448ba8abd167614644298bd101461fcc3fc82bd058a1f6487c8b85259a1ecc0968bbd00be01942f191d3175e181c08a859503f11c4e4cf8275107a46645dc92b924f21c4c5c981e51d511c4e4cf8275107a46645dc92b90e262f4495fc179178d4ae626c84fd17a21c4c9708b928e2746fc3f987eb0d0205c49528713097e2ef49788b3aa33313fc3594bcb8fda1fd241ecbd9107a267c9418ba503be09d48cc82fd172605dc0f281ab257e140241ed2b917aa092c59d8abd25062e944cf81df04ea466417e8b9302ee20f45e3c1e5035520f61fd899f01464a0c5d286e903be09d426c84fb0a32214c5e88bc70fe61fe415e82c50cea463c3f590f9170a1ecc0f2812d00be019410e8161175e157c11d84af0bba20f45e592c1887612e295cc5f325062e94374899f03be09d496b9199064a0bf455e8b9302ee0bdc36686d10d2a2f4426f8853057a0b145c281e5025a075c12082b8a507091c59d8abd04a22f544cf928317b2078437892b5237e4ace26c86b2a507094412392d704e90cce199819f22ef1d243d748e9814a031a13ac2751772267c515808f25e62e940ec86f522ee13cc5ea92c10a3109d697a8bd925e62e944cf8a2b03b223a437a928305f62e4c34592b305e6092c5ea8abd1d7a46e40de81c7030605fc20d842117a20f3c26c91bf10a62f1c3f982bd058a1fac5c28ee125722f2c13a92dea5674bd45ec92f3174a28ac4cf81d925060bec5c9868b0dea0fec59d80a325ee2f5437b92b30d622af428c885309f21fcc3fc8bd1231e1fac87c816b0f6608742af823b0d7a177441e84bea5ef17cc12a52f5a5e62e94515899f03b24a2c3d787fb256d4bce5158251048e2f5455e8b3b25e62f6437c899f03b21bc495a92b3237d4bce4cf824716762af41288bd51456076437292b5256d4bc61e78432a5df04bc24c4275841a09d401252ed809e0092975c54d0b394ac60b492b0a5d305cc0ba8024a5630c0c95852e782f206aa3edc7ed0fb54b9640f85fca5c716240329254a5c305dc75e52df8cb60ae296ec1710d021c4a96dc5c925b31cac40d52d797aa267c59d82550de207840f49227157a4b5695a91bea5a71a2c35852d189e213745ec8bd10dee45d2967c6530dbd4b361e892cb8bba109a964c68f05ea185e30b86dea58f177411e52c58f5e1fec28d52c380620262349c69305ed489e26c84df244e06aa945c30925154b063fc824b258145de279808f03b21bc48df90fd0fea1fe402f918521f245dc06381b721de03e49618ba5253e214c17d8bd9057a2e4c8f08ebca587076404784f3237e1fe487c80c70146091c59d52c1967643e495e45db8606176a95fc69505ed4af605180c6a5771b5412252b9806e00ec0ac52b789ea1b9c28c52b58ff2208c87c87f3231e028c2ea916f0abe0884064529f86124a7a959c4d909c21ac43448bd0a56319dc175480f8a1a203a3e6c7cd0ff14a5608a9294a55f078c8b152ada4c617f2955d0fb0a354aa68c7872ca54f073c0ac52a58d020f4425f52a3a1ea) (ReplayFast.packedGroup 6 0x364c25a94311b3e024c6c9940101c2368c3348da908c6346a070cda302a219ac6ab40939b3e368c35794011aaa0d042a180310816024c0708d9508c2182c1ae87b5031a20040f88d30831b143428785590aae346490e8d8c81c3368c2a180e1081600c423084050f9e0d72070d4011b31024ea0080931b2a16a46d640938a4a367c3578d55081600c46d1854308c20d743da87bf0fc61cac6658cdd088633ac99d8449001a03740708ca30bae024c0c680bf0129063695c84268127102c018818d0182024a651c50b0a1e328a99dc3a1081600c42a1846106ba1ed4380850d0a1e504c9f38d8d243a3464110933aa827337424d85d70cfa102c018854308c20d743dd881d0a4a137c31b865f0cca201c40587f3282606cc28d54138f4a109a221c14f0d5d0dc622183710dfd4aae286850f2825328e20c8ca29af702940f08d61a5560322665cd9f0d5e355423084b50a16332c2d48da30cd605446b04d559b4635fca19866b02a2355268bc50d0a1e15642ab8d17243a35eaa19d4011b0a118c25a94308d5f367c6d186af1afe361c334846b286212d4a008d84a863142c66546af9b3e368c35786691b351abe36886c90a1611d466584df0d5e334a6c8c0e904f933c61d0814f19e13476286850f0ab2155c68e921d1b21346e25a850b0a1a33046d1850f1b3611fc6c7921d284e346c6768221163150be382858ca85b4db40b38836a85720ec40447d18e0e1f449ef5429a3e619c29c6d38d0ea9509e286850f284d1c2638487baa84f01441d98386a84b10041ae53d9a7b21efaa11c50b1512138466654218da21b24358541f882a5062a0ec02f01b20d1c233940d1091506e34c8504a833142c28783f307e2005429687c0a82f0424910d2210c7d4b1e05392c6a82b07140e681aaa8270edc9fe541183ba503ea028518a81b46d4082540b8e4a1c6aa04c6f30ba6077c935d26b0669501e37891bf280b496c2ff54038e4a1c1a935d26b0f595006286850b27ff03ac22953c78c1a035c1ad87b50f7e1eec3c08743278d466e1a7919aa7fb01441c353fb95124fe626f8a82957b1a5455e511f8a9220ac41987810f7a447c1ad53f78b524e9e2a393a6a2a31bdc8a8539d81ae18341458109235746ac134458f9772163a943c1bd250d101603f840527394fd6134910526d14fce2b38388a7e31b5430353ef8526064489853ed8d12133a048c00901214fae28081790a114fa6280850902f2135a9efc07f0b524f7a9f3c5570736011c1ba43d98b520f629f2c29322720644419874122614f8e155821aa7c31a2c35652ff8ab24bfa9efc40707b14f76155827aa7b71f949ecc74302114f5e0978492a7ab10341ac53d38d9a1b1435653d1810e0bda98cc65b26314f3e1c2838d00a20f329e6c17f05e14f2e26091daa7931bd428c53c7903a080613487df060618fa0ffc1ef03fe0804904433383b60cca9e2c0e30c2611229e1c3ff0b5217229e0c0d702054efe0068268a77b1d0408153bb8f62210261dcc3b09c229329dcc81d102d4ede13487890ea94ed63c0879ca7671bbc19a4bdd946a2fa417d8bdca6c3035c01993608e231c443df53b18606305a9d7c6ff0e714eb64158638a7570a549aa52f786420c8c14c92f6a75314d4297859ca74f0d7489f85c4a74b0c0c5ed513988d2182c89c53a3890e0db421a53a1871e16729cfc325063e095242ac5ab10a94e7625a83daa73716ac69e4d79864a0c7c8c6860704a9339e673839b1af14e669b593738ee61ca49b64a2fa6e61b743658607145e4d4c9cbc325063e463412a539585c634aa8cbd19706b501a6016835b232e01a29c9c7c70ea54e462d8924904214e3e111802d0f7e4e36390806a99d30e4c1d08ce8a7171c7c8a95389a69e1ddc2af5387858a300a9c2c4c108a1488e23d9222a70719ac13a538186460c7c16f537f8e3e01aa9bec0470e2e01aa5eacbd50b214dee2d58800a6e74dcc51753798a660fd242bcd132442215a689c5410516344a9bbc2fb255d4dd63e187029a271834689537386460c94858436987660da29b8c54b24794dbe028838a8107020c2d883daa47301fc04c4d2185f60c2461a4d158776167a689c66908e618f2688c81d0c71343e1dd83638a960d8a686c3210646340e07a861d04fd0d9e1df803906cd33de01e923897cb0424910863c945f2f946818cf71a2a1b4c19086cb0386072c6908d13034a34340c8936f145e344414a86ad1a1e1a941718a4ca6df344c69086d30d960c7c35686a514bd28be68986d306421b2c51782c513ee0bf43568a0a945f344c36983210d960c8c51782fd0d5a28fa5f2cd150da60c843658323063e0a6c14c8d111a1e344c69086ad1a1a1a941718be515c60b1460e4b9585f62e529b6c07d01314dae17193698b563a829b3ca1f143a0bf451653658736155c9b1c04706ed4d7624491d0a6b312241da93578ace0e2a68fc3bd06d134569aa8d0f237234549ac8d1f1a064d74019847b26ae18349b0c2670f0e1d040845357a6aa0a2c6874d1f86420c8c18f92f726ae347a9adc3bf26b54d7e306863ca6bb0c8419180d101ae09dc687535b8a960da29acd35906460c7c13a82df1a220b1c1648aac9a3f0c8c18f803b03f2153468f827505be19ac688535986460c7c9aa93579a1e0a1416f8d10a6ab0c84191827904ee14bc00b81f8a6a7))) (q (q (ReplayFast.packedGroup 6 0xe84751543d8dce13b428b543b89ea0c2419754398266115aa1bc26b239d50d638c8702a0131bc428d4ea18de2144a718c4031c613a168898ea09d0740247468e8307fe3a12a19c305065d50c60c1817b08ad50be09c82b8a857444c6cc542789820fc27d5c4651f5542ce72990a7072a42ca061d0fb018544a68949326a84b402c7038395202d507e3c582a8a8371b3c36386aca40f040490354198f1a36023a2c6e70e89504e1648bec959f2bc41638acea80311ec15093618c1a4d829fbd15f05754fce376937aa7df13e435553e580b608629ddd3bb0ce1110e31684429c6339347188e26a787359478a538f83c64e3a3e6c7cd0a354ebe3da870106ed4e461cd83a120fd0cbe8729161065d4e3e37a92c5065d4e26340924088b303bc22c537b895a4d0ea14851a8137192c33840978136000404b533b877201449f95333a85619c2987c83b10413a4674883ff1d1d4c262008e9ca5ff4ebc08552f581da09ea976c05107114b3630680d704d14af6078827a8b1f163c1ac52b98216003404c52ab81ae33fa952c3452721450e2a391429b1b194c6c64d1d89b6347289cc29322714a662a293e4a5170ffc9fb52838baa4e2288cc4a322311d1618087449d730c9475c4d9388de364a6a3c0f11a8d34e60ee8d389a6307846984d1789c2345a925c031284945461909150a47700bc9f74ce98a8e4f0a673cce919cd47ee0f6930ea397029c966516d82e24a928b1c1df257943f60f091629dc3139477050f7863a45b2878c29b27013cd611092fe9b5f194c9a14dad86064cca6d5c4fb261136a60ed928a90930d0442448438682210a3fec1f10ff90cbe37a832e9b4b1be491d4da38a1643c26cdc5570ab23daa049c5430125366603e8d978b5608c26cac39f08e20d6a6c9c549073e0d6a6c7c4c107ed363629d90f7004a0e0424b4d8981ca04726c3c65b25e936162b185650dbd0d9e2a583669b03192c1534d7f8a324be421445978a6e14c42cb4d718d1a35c21c3c059070d35c60bc844b09f6134a6b7c05503ad35a605284249acb11d423d8f349aaf35a46ab8d65073642426abcd571c4535a66b48d571c3d35a683c8d6587420e548554d579c820e4c7174d55894e2ad26a3c1cd039634ee30b827c8a1f143c05781d69a73138428b4d358ba602943d787ad0e6a1e944119299019134ce2f3853c9a63028c98091be90a71bd44294d2d814a174c2144d29810e13241fb484f83d6213c99b850b250534962e994069a2f05ac68b4d1d893a480c5e585149a3707849974d1783ba067a683c54f23b933fe306826699e30b6c0ae4b1789462c5a676c577078533ae0159152994700841fc45558a9e00fc2aa474b871e4432155c2ab04f600749f146db850246e2003c0f9000d18de3ab8716800f001c67f4555875e443225ac1e121f911860f8853f26f50756074829904fa14bc0fc40079a0e369400386db1b0234cc6d18da50a7e00c420680070db611840ea839d06b21ee440a87bf0e561ed48898341096a136428581f100fa16ac6519369012a450c9b685c510020c64170922702d20c0c0ec85f50bee15540ce874b108d12d6a00860b1b310756a0084b50c6e182c0ea8d348c6f50043058d84896b36040ea8d3919e218da0eac40d006214fc25a85ab00fa103401881d48c6f14fca008d350682119442487bb103a18dc3528d2888c31b6c6d1853f19d633b469d8d2d0682500469a846110921eec40e860b0d4618da5dccbb906b133b636d8da3280216ac0f8853f19da0d0466e8d1d1b561194305924b109133b62d581f10a7e361468b8d1b1b1133ae36d8da30a7e33aca008ced1a5a361468b8d8903e216ac68dc347081e1a8c68cc60b229533b66768cf18cd605446924ced881a00c4a008cdd1b5633c43058ca299d7368c3348d391b0e36bc66ec34108ea215489f8848994716ac0f8853f06820d643da87b9100220542bc85c49877153c8d146dba802368c36886c9038a0734285941f28321aac1fd91b905020a6417b81ab1a6607c42d586db1ae236ac6a386a505c630ea36dc53f068e182c6b791ad0d4a205c8a5881d1a3a118c31f44438c6633420b3c35d02ce02620eac50b19b90636a1787b681270e8441240078126341c6d18da50a7e50040ea86db081a001c6ca818d1945001e0498d071b4a16a403f940103aa1b6c20680071b4614fc285844319bb1efc3dc872b102a02642e4818728351b6e6d1853f1afe345c6c28345080e182c36d4ccb85c64fd236dcd650db634b2104c559008a08841044ca3868e35a4698860b0db71a948e541d5800e36946d18d930076153c3e083fb0a7e1b44364850b00fe16a40ea85c910321ca404c81870daf1ab428241d58d4a35ba003c027006200a40038d7f03aa33aa003c0290062369420385a9000e00146d1853f28021b5c68b8d850c16452c3528d648daf009c67681d58a9e0d24a0086db0da2075436481cd0dae142ca1381f905321ab430f80890b6e141429e811325da15d23e7c6ad022e1412357c3a1271d175e3258806896b0d641d08393073a363c67692ab1b35110e25a844308ca3652221c4431b4512d6a128d928887100425a835908860e3c8fd44b588020e741ac444583c61bd419a916121c9110e6c38d971b521194a12440582ce0d62070c6ff088a2002049cd07280236646cf84631b3e) (ReplayFast.packedGroup 6 0x55462c28670aa9b01dc02580510869538e0288076a7ef2c742c28b1aa7774eec19a49e98b6a0fc2404c689101227aa4d4c6cf0d86181a404c9a9101126d62c9859522f926a6344954d04a22712404c6892a9a271440489e893371baca71498b8272361c8978dab27ed202637586891316175434589b5063219cc6d2899b2a9e0b6c4ba89a903fa192c9a0878d1011553e0f691c8a58b1bbc0f1915d095a4b12aa6c6b30d1227ac4ba82d12a9713644295549825a0aea086c7a50ef9041e0868003020d551e2b383b90b3550463789410aa8b0bf44fb55439e1a0e4c78c554195ae27ec17d8ae4982b294c60a830318c554ce4fc8af506062b52a34c2fd1529296627784db14b128162778a04a85f16242fd4d958056365289cc54522714a660179298a233136c88c53e58d0a479a5c9c69517254a862ee92a09b2700b46c953b78caa51a2944c689251136be32d942e9b5715cc9f24c97826636ba646c6911b5503861a380e086e30d0c1b84bfd83e64eda5f4cc8d2a66127464b4ac7958e2ff45f48c5697fb0b141688bfc97d30b245f4553f8836140aa9ed10b2a3953cea799008aa3b5474a9e82c905a22f9aa3dd47b29f954f65fc82c5189554ee29f8094aa7340ac743840d201554de3768516aa6b44fc1aa55338952323664984a3191954c63b187aaaa5f54bc4fe4c2b98aa30ac17d8a74aa5f2b6417d8ae6aa5754ac83c839721214e76171939caa5b0e44828552b87220e74855552986f2361aa93ca5509c2319aa92c04f2a21548e04384cd03093a962348ea4aa430b1c565456d8ada085a924c5b124921ff292ec6f124ba17f2a8fcac105f627d2a8ecae515fe0b1c5624f7990a62b926ebcdef043e375a6dacdc7043e36d2563cb0d15ce0b1c5634ddf9ef2394c10f8dde9ef3088c10e8f78aa3715342b155198b5600a42069142aa2f3d2411090029b7f36fc1c98dc6aa2b162c2c48cce9e5711cc235845d1e5537a603e807f1bd1281626d8a049df73bdc2328efaaa27036423391eaaa2315b410c550f88f611a48064dd189f206126e6d50f1b9a11946e8550f88f611a4712550d903a542e305863eaa13129c61952efa5de12c2a83c2d1188553a617d94e8aa0b2b3c595540f8de2503aa3dc4ad28f5540ea818223043a3dcaa81d02904423d32a80d0291e9a088470354ffa016381c1d09028a9fb2bfc2548af8a9f7162c2c48cb4a89351246f554f99c2a418c1d09042a9ef43cc0b0509ba9ee428422e909aa9ef11bc23290d49edb011c0228f6ca97b00cc23d91a8a5b71874a5e40958b5601f496d80949ed7011c0228f6aa9eb0b1c42954f38de25012a78c7f3231e4b1aa77c4af230153b62708ca8a9d712a453754e982d20ccaa73c15902be04bc25854e581de114aa71d0090b0a5012a70c5850bfd537e79584651e2553763798334a9b7192c15254d99d42496e92d85faa9af4b148ae4eb1872a3ac2956c6f1255953560f186f50a36458493b54d3837e073c06754d186960d241e25165a5fa459495854cf85f23102a66d4cd05fa0c2452554cd952e0bec62052bd85ee4af491b526789e21462844c9531395421e0e381cf011243ca425c1e124cd0ff61fe90871096103c2059088a4cf023c27992668093012410554bf860e52fa4a9c95312aa0c0c4d754cb8b821aa274ace950a79532617f830114bd531e183830118351e3e3bd878e92a70bf41848952a98b19a481454c3a04a19ac86454c183c6146aa5fc3011831030e0618518a6871bb432484a326853aa62578ea8a97b03d422b54bb822e474aa3ac26b28ea0bd2a5cc1e127e552dea5b83070612253aa5bc963060a2682a5ac37d00b952ce1808a42a963044c0d254af85fe306aa56c2ff182152ae13593cc8f9b40f4745840d20250eae3e683aaa94f529c53c94a985fa2912a53d43b05f630baa52c2fd1485528e2b5838ca9432e7c5c48ba124062e72a4fc0af086152762708c74a93712146325499861631eaa4bce3d211a0e5485454959c7a42341d090c8a92731e452d830318313bd677a828b1f753c6e78d94919e4e0ffc786548f85f20c141838a4ca91b0b345fc548ba0e609d2a44c305060e2a5aa43c305060e2a52a42c013002a02eaa41c0130239520602a8388a8ff13cc582547d878e0f34257838ca8f712845915479a4b63a82a3bc4af25e551c68799471004951d60e382b69b870e846e15389869a0d2420c4d39a71234e2a39c4f321dd4b9618292e4a79f4f3c1e1547182220562a34c2d928d1112e225861ea8670b34a1945f18a6a14e42f853b5a76a0c425c9c2731725506615b82b5026a08623a6d4190e991dbe0b482ff0edd4c2613582f48ac7158c2cc4d338bd634ca82dd05b2612413289ed037227a403aa37c34f0c3a14f2a36c351083551ae163809aa8d309bc94d54598d0205c425e4b53a8b22d4aa33c1dd12a9519627c84d4a8c718cc3168b1ea8c3103c7535439892e50e4248545fa38e135aa2ecc9f192a18cc5d8545b996e18cc5dd51cba19242341c990a88fb745b43ed91caa8b32d443158b4ea8af18d413a54558c5a18ac55a5453a052405c1c9900aa8a3162c1d6528989fa4a22a01d4030131513e376851aa89b008400e80baa89709ac89d54499f5e0e847cc544782720aeaa22c127090948169028518a8871bb459554418cd63b12a1fcdc11d8a)) (q (ReplayFast.packedGroup 6 0x163aa2ad4552169515e4b582c712cd51562008ec0a77f0b8c9df8232a89f0fbc3af54478bc6528a5e5c16b1795507e0ee84e10a312dee1648b7aa62b40243fb87cb26294eae0f0944ea72b04b42e3400b8c1a0a14005522da45a041a9bdc65b288d4dce26092daa6cf4dcc9b452cf83da554a884c04522111d4e0238557068e00a429f81f100fa16ac40187530f861c2c21e93648a4f117c293527b8a9a468a884c21d00d536c6206816d1fa5369e2da84c707ed1f96abe84568f9313240d085028a4f03641a3802f008e0e6423f87e50a4e148c1bb87c90e861c8400881050116019a3f2c0d9005e011c23f84470fca1d0c3908105011e019a6b9c4c108ad3566140955e9a9311ec8244d378d9a48da686c4ef10a5342693d80c4894b192425295509a0317248848210833f05a4181819e9797077427091af179612f2520d367291e532452042079a02081c8dc81ba9a0335cc6808db11a6e35246868da725324bdc6844d37945e074436981d30d96070c0e58323063e35cc69b829b1ab20a846d886ad0d4a303c5f882d115a534de6848d730386072c68081a5032235cc51786d30d960c8c1928db10d5a1a945058a3f03fa286a103cdb11a02081c2328da71ae61a946868d490a8e103469b826722124daa103c2071a6d1dae2a6828103f1081e3b582071b4d49a601993d89f7714e422b476b9a0234346a4876b05c635ca103cfbb1a921834071820710923402103c5ab0a8e0d0451781ef0f6a444c4008d0100fa366410380310dfd3eee2d58547068228bc0f792f71a1a33f46848da7006201f442480d90c161ed437f91131002081c6cc425984b23eea286c50d259d1fbe30b827e8fbb0f44340817122da12fc3f781b30fba109a5f2c60b01b22f9277dc2410431032e01a958c818b03140d980ca9b171bac3d587ad1076208cab686709ac7070c0e8815a89d3071c17a43338dd205ac27483329aa713741e884be9a8f02949348d2c897f14645e584be9a87087411086709a571b94a6540698a860e840344d05a4b646fa67dc2d122b92f6e0fe80a30baa157c95480c8968f175459dc6f1280a55c2585d50f1df52a6ea2a8abe8237046ca2b945a943b4b6c98c4839877a2cea308c34922f5183e848840d21a10d96a7d8b0d0b0a2c2a195c5330a5a1662194c5370a62166218acd871b5636ba141c26d0565098e2a585670762167211cd2e9034908de01f836483772d1c6a18839145e0c8418a8323063e28746a982a119f6351c6b18d8b1a562f6c141936b06520cac11c82370ee21e14131826501be036c308860f037528765a38d4321e2341406b8a1d050218345a38d431a8e362c69593f519f528768788d05168e350c19081c30396351c6b181a519f60a1c0c88a1c90732a6c41c93ab1a8520e654d8d6321e2341419081c303960c946a3883919f52a6e54d8b471a86351e9ca8d62968f33f46c58d471ac52a6e6a9832106460c9418f8b3f168e0b1454d4d83805e064404c4d4786420c8c68192f71b064a646824a0f8606304a41cc1a50322283a14bc32106460a5c13b480d86a221422c8c12d06461b7c88582bb05b20bbc6a341b1895a1bb42c582c903fa026c9bd88390362507a133c5ab0b91082e53784f5195d002e2ac82a1043e164440687570f02082c0058266ab470eecab1c03f2ac52ef65de88248893182c2244eef88f61194777417d82fa03da8b0cdab017256123f6d57122c253723f3c7ed0fcd06060c095a2ab5b07940ad55ab8f8245eaad4c1830d2a0bd2ad3c1bf03490e0e2f583830869462636386c5231156961bc8ea90daa10baad1c17d004945de2ce8606866345dc19855a186f617ac21a559f885e10c436a81cf09314a7634484d697b310bc21886cf17b11a460c1929c8d1b1a34348853cab3b00f4886559b8aca194c29e5599891213046c7853908a1565e351851cab2b10b4a4055938982122422855918766558aac7c5510b351d2e2a5803d0e95563607580249d2b0d241af8e9482db0fec6834081a2260204119816d0dfd562e262845708a6194c97955898b520f6a357c0450d5d267e2e984ef2821121e804899f090d043635285450b85029e053810ca49349d4295928e8e9b07c492440d581aa034c06b874c8ed300dc0278076844f07f404d82270ed22102ac2c05b2b09561e7ca8fa107363792ac2c5730711560e32b8496ab0314cc296859caaff185c13c545da8ba515c5d5862d1925515e3159456aafb186430a86deaaf7194c36f86190931046e6578bb30c5a32b2089c113023648626adc2f501ee1a5434784509ab3356c6ac81d6aaf31774abbc1fd0abd55d68c287a9065955ce37994d783c6535aa70c36d260d4cd62e985fc854f077c153530fa61e5382816d02d08ca403a92fc6f124bd46261bc9189039e10d2153d3350191096e12d82a6aae31bc499443ed87da10daab7c379260d1dde2c386eb014645bc3bb90f6aadb1afc2ff556b8a921f7c3069220a85b1034a1655698baa028c97155678a9644329fbd3f715f155962b786deaabf518caaf5557a692555aab1c54f2219558608a810f064a48640eb81752529557e13a8b1d0c6a2cbaaaec58515754aee95d82baaab71174817555986020c1c60b5557989a0be461255558baa08fc3bb94e18dd65382086c5dd2596043411f5553825a0562aa1d5431e49) (q (ReplayFast.packedGroup 6 0x2943a947dd8ba617543a9c8c725ae22da2ebc91d2ae21fcc0f0864b100e174c2ea85d706520b1c3f645d786960d341a7959f11950b9e4818319124e0d2c1a782e70ea6247c49288c9124621cc88c84db0d0246fc2eb89208ea7249c1a5834d069e1f7491d87531276251488c959f12811d4e3ee923b25ae240c3a9868125ae240c18c8927123a0d2c1a684dd0a261fec75088d110153a86324864b116e4b7443447538632249c48e834906960d341a7893511aa23d443d84eb0a26028c5a385d503c234c43f987f924ba463c40390f9080e103411e867b019241dc3a990828fbb240c48e834924220ca475085d30fba24d443d84eb03c24bec8b8925ca423240c48e924b0fba24d44a2887b09d6144c0f192fb0ff2497487c9210a49b3d8c4804ea1928a1f6c46b42e7a80a48ec926824905ce174c2ee88d685cf240c18c8927123a1f7449a894511aa13ac75087f30ff6463c47a880b049e24048f282e7258d23d61a5834f0c92192c47a524d92060c64493891d06960d3c48f89251192248c88c84db0d02248475085d7a6321fcc2eb88ee8fbb13743ee524b8d7a174c4a281e302e2354a91dc9030632249c48e892b126224bc88c84db0d02231c289864b0ff6202c2ea88cb29ea0ca2908c407265544166d28900924f266c3088926912b162c16494b891070294051889525ae220a85ec329110542ee0f0924ca0b316248b7501d85a250ea478c3032421231e1a5834f11e24c64496486986960d3c43448b786960d3c463931911a5229e1a5834f116e4c64453488786960d3c324864b110d24fe1789237037a1b0c19e48f5927e4c6447a4f1d8596214a199c3090665184e237955081c7184c071494383ca069449ec1c702b9247624d893d06e2247249ec49d094624f248ec9330952250a468c5cd085d1f562c3911a8dd31ba4153479983ca045c914443da5ae23421edc08f1a610dc61a5834f27ad0dbe3cc8dac84d3073436f421184220d248464211869a0dbc82c834d06de3b0401895d90a920844a2a835c842315241b795d9069e0d3485d8ec10a621efc3dd8743103a48ec78e91a3203a0a3ca8586a52179038e07182e304d24414108436f86de151c865436f86920d3420d948f21963b04200885b00fe00c419f834b069a0d3c854837127be24743ea91172b3e1ed4490924b06b210f41b7801086e30d2c85485a91d8214c41a4853706e20e3c2ce91ca86e3100442d807f00620d6448b87b5222e0f6c1b8886f1241523e1a790c0a62f543440b5053a0a60e4c83643dd80221f541ee51e380ee389a842c25112012e56a478b949d6f4c5c75b9085080e3a9a7b2d2b50c993ade1ff840d1d6d389e1a4834b292e389a274c26b056a0acc36684e89c4f389ca688349069a106ca2a89169c4f576ca6883491c4e22bc7b2900f0446577484f4f65915e14c41a4853705b2478c2ce8f650442427aaeec5310a6e1672aedc531003207e2464c5d50ba6232496b891cabb30d241a6834f210a119485d48258a8e171489f88248093158402455d7872a3abaaeac5d311191f6e26e87daa93f13e447d540586960d34a4f529d869a0d3c94e53ed81464c060f080c6a4ab07849808518a393078492e490186920d344804d1b86960d34ae6432984920ca24cdc349069a106a480c41b22f624024a4c349069a13fc20f490f8dd6243a48ad0f90ff21462487c0a50ba6161c92a487983da0b6c8e44611869a1842434c869263221e2484c1bd0679241e3768513095a128c438886f10f12416a02851292071bb43788948913307a48e44329848e0ca2443c8872632226247dc34d069e4fb2456d2fd0e8a176a194c24b065222b2446c4ad133521be1a5834f099f04bc257849286534b5c481890910de133c48a8d1b111a0ca443746a986061aa2267c88d121221bc4828907099e0ca6032832911f52416484886f25ae240c482890f09b657462c38d2486530d241a58329078d2236484886f25ae240c052805f2ba22454267890703c2032487c87f9237e136c48244cf869a0d3c9448689111a133c26c84f91202574e04784b4aba3017c48492d71a36240a96bc5ef2ba1346e05281e1019243e43fc91bf1a364bf426c890725ae2232ae8c34b069a02e421b52d782f24b5aae7c349069a4e241fe891eab9b178c21755c986960d3405180a52b911ad605c86b48353079408b81a8ab9723cc98c8932ab9324ac35a88d0ab8f186422855c58b824972ae1c1e52619523e1848a40972b2904a478b94a9fb53f425684a71639570625684a718d5132e36f84cb0fc956feadc82b8ab7b50ec4fd55bb93fa50ec58755b98ade196c9b741b18c9606c2adbc2db1b5d56d63168b00ab67423423d8f20ab6307742709204ab5f12b42c583aa9507137427984eb15050e9e1a983a6a9272bcc57082fd165d51a65428c692876334261fc4c10a092926a49946914920c2461f546985f651a2ac6d37b01ea44ba2e5c4f90b95513e059944eaadb19ac86e4b85970a11cc2378f0081630c94058808703ad30761858c1c964712a424e8b22aabf1be49f0555188ba4032789c46b1e253cce23d846f1e65183e3078ec4aa1f0e3429983f8a9f711cc78a4f3188f63cc2227c4a918a10dfe0198358815f02bc05483f482670d2c1bf8133089d532e3068268889f1254227853ca94700c4a2dc5430ab2) (ReplayFast.packedGroup 6 0x226e8c7855e912f077c39690f9231e1eb42af86b90669224e6d28254911308d412a488789c245ca442c7ad0669096617c8258845f0ba411782ea84b30afc12c41bf837e0cf2151c1e925cd08be11782a29107161c2ff48818de2174c929932a90f712a4a1e48778dee181a43ac169109521ce05282a6869f077c379834e90e3077ca6e486f839e09123f3c7e724050666084819890d317a41224867803207ac08a9339019d218e2c3886290cb1b34362890905e9008e011932c8ebb0e5401682a100924e2c3ae463d8c1a447c31e486383c6174c298486189522c5a42fc03301b250341ad47dd838207240d34753a92e1f743a983911c5d217637a82a690b7088476e47dd9c461d4e1cc839f20f11a4601691428ca30c0c5d346119d2641840c98f0281870774279808f0185177626b84d10d1214222cbc019039e02cc05b81610196057229dc53b060e0c14544453b97920c24512453794022baca1d8b1e8a631bcc935443d887a38441cd904a887b0e541c98e1a86e34a1c0d2434f9a6a53721a6c54906b50d2e1cd9006869313ac429433f8dea535a194ce0507263832108c395074240620f3c6510879049617b827e824713bc3b7411f87423e9a011d0fb0f65007e37385168033266c00c838f0c22047c493891d067e0d241a6834f11f2247c42d87dd0d221774437892110ba192400f887303c21d6c3fb87e90046121444985030246049484b8ec90062022c37f87b50a920d6200fc0190c2221bc49087dd0bba249c48e801f00461fdc28940238c22047c47c81770652249c32487dd123e24743f4843d11de50dc31988dc803f00643088075017a21bc42e87dd0bba0d3c1a6811f11f21a441c783490696140c85790971c8e011c2a490a48033184408f834b069a0d3c00c899b11f21f7434885dd003d0066194894900320ca4308811f11f24c140f3891d0a76008c1a5834f042212c498c9229022e09ea00cc611124e24741a5834f0032084425892ef2632190c1b8891710e623bc44a88b286e32524194401980322184493891d27561fe487c81e111060d2c1a7837125de49e471343718d8a0ca408f93e111110066308811f06960d341a7801911f2247c3ee869109ca007e281801f025e126436283290c22047c96988f8803f24741a784b110ba434a00cc91d003e00641b884b123c50dc61b8938909b214c42cb8927003e0d2400c834b00ee355c3a9887112365744457453186960d3c09784990daa1b14298853722ed2176308891f21c61f76308811f069a0d3c47c869112450ca64cd83288ea70d2c1a6834f0962567c48c45138dda144a197c68b23cd047e4cd811f0653249c30889290c56247a08fc91d023e23ec26c8329065e093c48082fb23c90cbe194811f11f613641a78da3124e2204376891d0a261fdc3fc883b10460cbc129889c865f221c48e85870ce245bc16890bc8653047c47d84d9069e368c493891d0652225c43086ed03c2145c3ff87b1065d19fea1a806a865f0cbc3198884865f36944808cfb11010ca608f949f11f61364493891d0cfe0ca437681dd23e21fd48c2876f11ba36949264329924e0ca4377908512050ca608f88fb09b24a740b283291202076c17d832f01f24812197c2fb0cfe047c47d84d9124e24743a9832f05a2218a3a9c349069e023c72a43298cfe047c47d84d9253a05944938da50652219c17f920686530c9c1948da5011e18cc4628d3104a2239a33fc11f11f6136494e81c9038e0594a4f8927123e21dcae486ed03ba212c04780c305f60bfc877805f1202237c07c91fa8bfb3a8c173c4651d7d047e08f82e704a6249c84286ed123a21ec99487ff0f6233ec45d42e7823e266c84285dd123a43943f987eb0bfa45b468d82e68bfb1774493891d06960d3c48f911912424c643a988ee8bbb136c26e891e85cf249c48e892b22321f7208fc92706960d341a7890305ce047c49d89452232136c4a0931911ee19fc2fe832911ae1774acf89308bfb2474163832f05f617f233fc34b069e44644a0931911ee192c18c891d1a7217f64a4889c823f0b9c1fd89030d320c64493891d067e047c49a885f11ea17f449792d7280a235443d85d503c255c45a387f3255a15e42bf88070cf619fc8a545fd91ea0c6448e85d30bfa201c339867b0cfe217444d81dd09de47c43fa91850ede2384882891d1ec521762e9885f07f61a6442e891d29821fe441181e3067e4ab42ff85790bad217627f8733120117f648e87f323e2252444d443d8876511208fc903124e247408f843d280a17f42e985d51256232c88c84db06521f764638753858e11122fec903124e0d2c1a785fd0ea6192432595ca8ea70c6448e8d39112e13fcae745fd92061a0418c8927123a446426d85130fe6201c32585fd0b0e229a2fec91d120910f63408319124e21dc88c84db10d2192c21e88070fe6241a21ec5d30baa21d496b8864823f05c43408319124e24740f095710fe6047c3248d1d0879047e48e95710fe6249c1a5834f023e24cc98c88f30c9610f640385d30baa10f4495411f923a55c43f987eb03c20fec34c84db097e12f421f811f10ba17f432588070ba6175449692d711a517f648e95710ff2208c3f9833f0fba201c2fe94070c8e16a42ebc57f2295047e48e95710ffe1fcc0f0834b069e175c3ee88070c86126408f87510146))))) (q (q (q (ReplayFast.packedGroup 6 0x4e2633590d0a70f4c74ab6444b8d1a112a72dc0ef238d395e72b84651cb54dfe2848c3f08354ce623c847b20213bf623a8efca66f334c27a8a86a65b13b454b532188f611e484e53178cb2195429e44d583021352989c5b50dbd4c3679990a0a61314e432e52e98c2e43aa5f3cbe70586312a973c1c1039e47dc0ac4fff9ffe19ac336906ca44307940d2503faa5a412c1cb903ea167410c831839320a138d6910810a9bcf42cc9c88e2d072638d208fd58725ce047c6f352e787260e546f74e13827e052c0eb443d887a384c81f52e5a8823a1a6e1cecd1b863a9a7ffd0030cd23ffa005c66b0a82002a827c343068a413a971c6f7122e1ab296bc28f04e94b4e2ee8502a0ab2bcc2518aec9c2741541d08e12a59f0794407458f8aae163a963c805078d4aee8288e15072a410a2c7c5430b1d4ae60a9814103ad4ab60a1815503ad4aae48e81d6890303a401241b58fee1fcc3f487eb0902120c35d81b509794a9e0e481cf01ed4a961f48088a28b237c8a252a38302134a94ec02f0e821ca495c5295850209ea93cc087010a447a401c5a3100544a63259128a4d70b6493052698c2e09ea930d10b0aca1672929c5b507f134062d58d00a49f43047f28fad20be038c85a422b858a07f4115524d912e1eca925c68d09a948ee2a286a3262e565a919c689030948b60c083e70111488e0bf921f82f6009290cc4a1173d472ea9591caa25307f41649128912f0b140fe8896a42323ec067520b83824a9a903c323025a075a902cabd25b547ee37681e100ca56ba8fbc11102322322056c1eb015a075a115c22b2a6245720dfc26b037d2b3e56782d1282547c62f691e3919209128eac05700a6075a880c541220146de8fa91a99b5e11528bec549246545de14592aa8fbf11ec3ef91b506993c3ea6f846308ea3c3a554c0a50ba64b8a4c5c1e9245104e632d81391316563401288fb02fe075a4cdc2c1155209d41638aac800f001c4cd47e7800e1f9a8b8c0072afd02c600380b08997001c26547e5800e1f928b6c0072b851fbe00387ee8b23001c2c85157800e53928a8c0072af534ee0038d3a9237001c48d5135800e55f2893c00724c136260038d88a23f001c89a4d85800e3612882c007236d43d600391508c2f001c30b50f3800e4c32077c00701dd23d600388f4975f001c5d750e3800e482a85ec00723a942be0039156a14b001c89340e5800e039236fc0070dbd075e00381d696472c8c58e4bc782f213f45e3433183b60bec19892129167076c182957511651166003957d08b1425e16884a908890e26003899b071129ce9898a72a10b19b48d44357a7b20d5a053c1fd014d33162508cc49b3f15844004cb382d656c23e7c4a317811b5e1e286d18ace1662364c52f0b31142e2a49084838b15248f540078a16071492380068a1732cc6cf86d10d92142c3e781c488c30b44a6641cd8c1611820e2c1c5039a06946598d9f0da21b2428586d6a10f4a3412591eea10b0a2c911508381ae389a150c549054218f283bc567071940662b4859a9f4f14cc9474ec9806648b264cc4ad09463262750c5f30b3d231617188c49cab18fc29291ac9c8f0a2cab54e2f8b0a162450442d785ae29aa713d26922653816168938695032a042518a86996732cc26c94208d5f1abc0494cb39966389c70294229c4f136c28584ef09da2a42702ccb30a1613d49fc4da3808619fa6b7c4a319a532ce26c94148fab192437587d4995332a427684db196529ce6b78a7909be29ca654ccaf09be32a26b7c4e109ea32ca69ccd3909de53b269cca7309b629ba69ac4a923e134ce15c82bb05b209f268dc4f110a5219626e91ae85af529452741bf85ae2194a3a82b70d8606fa5fecdab1b0d2e9630685450d4a16ac31f882b22261e049df4b958a9211d420486a30e1220da58bc4f1255d28ae34493ee8fc31bc42ff477f814624b239bc1e101461bc42ea87e10fb21dfc39b87f3103e46c411f80c9018e55c428c934f0bfe0114014840f0b5614fc1d182210b924dfc40c43db89e60f6a444c5f3111126d646f815a933701646b7494983061a549844945a5e24a5a4a0c1e523c2069249dc0b7004924d610692ba92670b6451541a982f213f40d449319b5610ccac2492f82d6077425f492d83c2493a495d39306e924a62b48567124f017401249258d121ab2433c10f10cd248e06480c7008e00a403f806b28160262490c4f12b891f9e2b5956481971f9c0f340198032032a346c0190d19247e00c959a830300640c04239803208e248ec01925d1044e00c811292370064ab0491980324a8a48bc0191369242600c94f6920f00648434905803251c2481c0191a65213e00c884e9203006499b48fb80324ce247cc019264123de00c92948bdb00642f648f580322e92479c019243d23be00c91f691cf00648be48e1803243d246fc01921e5009600c80248a7b006429e48dd89ea501a46bc0d70c1a2ff2453c8a708352356018835684d3072c134412383ba048a431c2d110c52256325889491a70c9c5ca44a58dd612923f6c1e30fd9096e090825a91a31bd4a6048cb8d125192141c2db259d04c609882828bcf179ca27429781d20a5a464c0192431231e0ee9204918b07c495248bb85f253220b9c173296122de05b94b49167076c97248af8dde51aa453c42109f60fe244ecdb11ced) (ReplayFast.packedGroup 6 0x1bcc4394d65a7863594b0a53138df257422d9c5b3262558ce28284209f773eec1fc55658982114a300c6012ac958c667c840d1abd585e2c5961718ed58beb0b8af0ac5b418476181911e4558ae76581911e5d58a68e38edeac4f13f40d6508388f6420a32cc659251d196e32c865b262e0f841c64f319e62427ab12c4ef09da29aab11cf211d82064482f5621886a587e36a86cf0c3e240a364c5350d912b7656e8aeb05fa2c7a608c3091821291e5238a8905fa2952b0ec1c3034938be7178a930b16281ab0dc90308690c363d1830cac332bdc64285871905585e2c4858515e5585623c90a2ac2729d42c38a76a2a7076448747fd9856161c8e6470da39a30ac2c3952e831b150c0c640838ffa1c34041418d831a0d6a3a6c60d0e99420e14590829a670e648a9492f89c224ba5d2c12d1a65217e1448ba488cf119c42f45978382165a412c40d1049246e0f2891aa64311cc99047df80661f7ab08c0a9019d391e23d8e46a85b00c4a1641d580760752afcc68f2bf1459e0ee9166815b0c940564d358dda34d2ac3c61b2b0d4c8e26084150a5a0fdc010852f08ad42f60fd90bc87bb0d141ee4bbd805a2ef2113c2c9044d356e3759322904b16ac4124be588d22f92040c1f10101035618d80d482f705ec6ad531b8dd64c6ab07c4f328211d361a2874cab1703ccac5560d98ae31643158c50a32346448654f139f0640142d595349e233c442398f12a28b07948f4914486af00cc1ab4f11a13a11e47884fd5a08e3e748508ba51fa938167028beb059231aab05c2d9221558262278c56ac0f410c23d8f02ac0b402c23d8ef8910b1d9444254f1a9e2106ab01d6032c0a0b34aec8b0cac0b2b9c1678c56ac072ac4aec8b98a7734ee42e15499a9322972965c7d925960f3c2db560187e20fcc299801b043157fe636830b14a9523630e943122bd2f9e98b82b8857f2f9c15f948cabfb40ac8058409204d548658e952115d54e3e9c78ae6abf703c40eb55f984e648daafbc9fb16020c2457255f594ba0b2451855f39c0610347075545a39a4e3c62b54a7825e55149795311a94e4c42aa2c6d92ac954cea99954495832b5456082c715c1321e5d48c850c5a321aa99d53306120bec5715545941655144fc55c184e20bc2198c6ef066152be35989250a053076a5782749713570462584a9188d19463288b88917722ec60e55e3abc64712af8c2fb184957be4778d8cabdb13b462c53e1924a061271cc40d080238e25fccb5903fa2fe2988cc1314a20c0c62c520fa7c2483c787420ba622082a662cbe9094e12b466255eb94422e5c1848bb0abd303bc3f2420b841613b42778a78abcf13c42758c6c8a1b143436f55e58bca15b2af1c6cd0a19578614082deabbf021c1f955dda3aa0862aedc5950a79164690393170b21576616582d104e9574634486de9ebb4194749840d2085386eae88e1b043a3d72ae8c223043e376aae7c47b08d24112ae5c1190222009209cc323027157260778456920305ec48055c5a0be41441c89042ab87481c0438900ab5f0c84ad755358a8e54d42e247898f12206aadfcdab2b7d42f651790bc97fb2ff49bd55bd8d1a4412addd04b1c2208847a94f4b9e96088470155b1960213d44fd55afa4464ab2acfc1ab035a00d448e552794b2549a992d3251401566e0e3808911c1563622a8edeab0f0bbc078827eaaff1a54a2f557d8646238401281d701e20aea5dcc4f514c516362a18bb90b19032e57680cb15dd55eea6a8c50aaeb09aca02556d89de13b45054d3995ea18ac5794a83950634e2a3fd47f13fa13ac500547f89de51fa3f3c3c70fce51f2ab5cab115562acc54c87db157136762058d9ca9af2bdca6b8b549b430e746d05565a2a2560c29e538ba71631aaab0d5bb15cd5546657853718a229bc80e8cac93370c840eb42c18582266aa96d0d10742424aa95c62b15d5543650489f5058e27e2a83c6cb0dba181aa7bc4db152153d602c812f07194fc636293f09e73088479c54f187f2132421054ed810e06041fc54e5a15a424c1c990d0a9bf0e0401254d783fa2fca072c8df004a03940ae4ee59dca3e042858fa2a9a311f425854c9990a541c57b54c1864614f498b8617283152d62228b98a0eb0cfc5724e91a0ea3a42a58d4f111a1439ea6a8ae6a0eb101c8734f09a09a3c242858fd09ebf3d7c70e822120e92dee28189250a11266e4cd827505a22deaa52cad315ea0b1c597549f8aca19728ffc1eb289e47fa5d5c275095a2eaaa4bc85318a1523e19f8c42a8eb4c5c15b5471a62e4a6aa35c1cf0382482c1e0815c9c4f11ec7134d8d8b6e14f264bc1c303a20562099cd8d0266325aa32c6eb0ce151566ff8fdd072a3f62a27c11912094f7e2b39582a15f0c8436f90af27bd511636c81d1092d0bd634782f4a883381c1cf900aa8771b34a1d543d8cd63e82a1dc5b7262d50d620d842107ca1412a11d135238d50861f1875ea82b001c1c55413804202ea591c86116454b4e8ea82149d6300ec87f92d29b7f07048fb911c87370e6c6df83a11d615036a3d8ae52b7a2c02a05c12b00b9501616c929a87373a7c755839b1b794fe6023855724114fbe63384dd18a14f8623d8f0ea7bf1a3c29e450d8a1a195c29e53d9836e030a9c9c1b50a254e464f289990c5a278a9c5ca872876334a8c9c3250fce464a984c5332611)) (q (ReplayFast.packedGroup 6 0x40f24f3c8e723cd277e9ca81608c27184c816465ba93e441231dd04708ca419a17acd210952533202cc2f502be0164128863b0cb61d4c3f2c56725d5196ea8e854d23f24982313d65115ca2abc1668afe85eb409402c825104960bd42eed4fd2c9e0c5466242f582be016431d805928822fa409793df25d501662ca815f00b248f40af825105ea30dc02c859504960f146d591a108b70944971850910a22b1c053c29923e9016602c825105ea30dc0af965b2376164c2ca86030c0a092c2ee83b1007a105422d89e7014e2c8c31394c10b6a16cc1f282f723da54cca6a90c714b22baa313c60504a25954a8693e5294a13d486340a78c0a180c2ca815f2cb601642ee83b108b649448de841507f6094417a8c372376164c12581112846029c31394c10b6a0f9417b86b320be431ca7b8d208c4f092c14085f3042e391410e8f6e814f0f3c14c86b305e2196c702849d0952189c60480a716e5196ea6083e50fc9177602c825105ea30dcb2d815f2376165412583c51b56277c32d85dd16460a6497182f12a66417a32dc2c1025a47d415c865b01d2520a2eec24b04a2057cb2d82f500b20f144ef8dab186e46ec30186050222508c2ee829908423d3c97182f123ea3c4c230909b2bfe0b243528bf08bbb094421084d9201e0bdc2ee49df8b2616543018605062a0b0408c811119f256f4af1405982be16544ef923d0b2a0bd44ef8c5d0c06094412583c51b5645ec02c8ac698bb057c128824b062a2b1c16081192b5530de0af90e92cb1279e160811d025a0074074928d0565277e725841c8fcb1774a7b8cc109464cda313cc5d05a232f22eec5dd0946127461992af18d517762ee8a8b18e24ddc61b45dd85a212a463243e993be12a424e89e685eb057c2ca82f507d2468430286030b2a164cb2d815f23760e3c12885f30502046408881170f820f14afe82991c120bc42ee95bd2845177635985dd0c2634821f4c15f0b2a0fa48d0445b825e529c9eb915107ca476a1f4d2510be61814301859505ea116c21083b1237a0fecb2d815f237609441408111022e40941f4942305324b8c17886270bb90fa6a5393d707ca0fa47dd445b8be6181430185950b260bd48dd924b083a4a94928875f02be0f14a7a816103ca4684b2d815f02221f94541903b2022382c819901f205e00b422d928a8bbb177480246278c4e34822eecffd1f0e400217ac15f0b2a0bd48d081170a12403c8f342f582be17742ca9037234210541fd815f2cb646ec2c98595071e180c3028111022e559480782f50a7a479ca1a42f584a217cc30b93e505ea38243098d211a4540de12585dd082a0f140af965b24a246ec2ca92cf062a46842c985950c06181408c811119f2403c28645ddacb649440af91bb0b26165430186050ebe392c9b883c529ea05840f2903720ee007428194230bb940de8d081110a0656f42ee4e4b8c06164c2ca86050496106c72594c121d216dc807c5930b2a245c34685049c97057c01e83b124a246ec2c9824b042e392c92247cf84ea12a43e74e4b8222249e0448907124d39167278e451c963e1e231923a9d13103c7434059a8760ae40e780592cad38268078e09206e3a244128f869e271414ad48d209a473c4c7fc4cf98a720fa4a6f965499c706ec67c8d231abe209467154cda99a57fab31c40720350e1eac283869c3f0e8c70f5661a9ea0f22b2fc1ed0df60cf2b2ed3f12215560e0978d872b06086ab2dc1c303a20582b2cc1170581595e3af907685872bfc56282c3155d49460e09250acab14f4a4f85b2a8af515c4bc565387020172b28d5d918960b3c5cb564faa3a129c70252a5a47a057a8b3c025254a14f23e7c7cf04e9176e2ed9166abe71f346da8f4b2be610341108f50ac9b10d405b928ca27b11bc2398ef6a06b152c8f743879b5e0e141c3856f05713d3e70b821d1eb139862f78e609cd3382481a900f074244f47048f4f206a3a2480782212945398605c82448d271a4c29e4db59cc236d4111821d1cd156f630186050fca123cade564b9e96404ab24d3170569559e2a1854720793d2670082211e913a2e77f90130a163f026f0cf8b1bc2088479b4e619d1636e41108e60aab70724122464181da09fa31dc03d2acd189e235955a8a3f190428f863a8b8f189c4004491a25e201424884930ae2171a09bc315042a36ac10b81372b05591e2b3859aac8b03b413e4c4185fe0c2c6204903920610bab21d50704a958f6a998a492c7a161caff54f789de13b4a7b5619a0863e44832942d1d2557feb0c8c1b060631eaa55d4ab243e0bc229dc53b2bfe2e72b1fd63f189a0c2c5274fed81ae03647f65641a60e09529d8c46f1e213166210841b098e494a617cc4b0b0e312253ccc2f18b20bec53c4d219a42291c9d88c6cac7f0c1c1828a6aaaaf11146235349a692555c5d8563daa6629242c394cc9a433484523563b8bda0912b1cd41b0c0d58de2c38536a5832a449608a8c89771fac25d563588de1174822562f963e2c5c5755619a99a297225dc16b0975585ead485049983331c26f8cc0ab4f071cad355fb8302135aadac6d5287548be019922e81db03b4afd45e18bc215d2907d5b515fd3c3e90784791e1d266eb0b962e84f3363c29c8d7281e303c4076899b04f1585613a955d155e161c5d6555d8b1655721b2c3652c3157462d983f6a787) (ReplayFast.packedGroup 6 0x47c60a892209e0f47c478353398c364c2a629c4eb09b6314a177c1d705de5912470c8e105754bae0c88ed0a59f18aca6652a59cc20952945d1e304a9492e89a91d0a13311d42319098a47757c462650d7a146119486b523388ea118c712520d9f0e09525e1cbc909be2f0a61ad55918da0be461a4bd389b613b45e95205848a0952414c82929b947c62358475208d412689782de8a1b04bc24a86c50a19186655e92db0c313c1e835846f2091186691b82f10c3250c26a4cd491e0d47662c385faa37b161c8b75151a186119484750ed89d657b2874c33f14bd431eafc82f10bda556a6adc5871ab542f613891f0a1370cfc575450d8d9a1b542865067a1d609ec094815a81e703cca915037811e0312414c8290bf540b696d8abd22bd407e0c88e2ea03b1b3436a86d90a1936860dd8da1040d3eae2538b9c81e303c413d4f8fa60e20147304f879cc2201435a4f67a40a340a6b7cb5d13b62fec6568cab0eee2c1251cca87150a28e450a895b0eee2802663cd6f198d3cb692b880507853c564db82fb12c134de1358d372ae9391672285c49e27085c85e868b1e25364629585330a6a3644a384f1383f628bc10b821525a642f400d801d24653a968768e2d081e36f26b4caab13e60bec55644e9a41a3cb42328f14844f1a3426b4059844e01641288a591ad2089ca7f84e89ab3356454d82749caf395c23d8ea49dd3043c08a81a11192384a02cc2271c160162725c0a72a19381670295209c53310c64282cd1751383e327951c9ad359741604d23830656a4138957e982b402c232902295db27e4047896a89d354e470740a7abea0b441628a3c80b3029c576805909360944284885115ce2c3c4fe8b050612485a053cc1515da089c1288db51bbe386c053840f081a1424714821d1ecd029e5639603014e46dc27485091e1e348260ac22729fe2bb4113805904a217cc60a849b1f0e558260ad5f31a452bb61288e4b1dd22bb411380590936094c9f884210836355c88584d9079e0db4a2b950d294a007c6b487f30ffe0f7c3f587b1250a36a45774aed844e2bb47744bf19af63052576ce1b04a226a49f8910b05822bb45f84ee9844e53fc725ce4b044e016424d825104a626a49f884210836442c26c83cf2a3a0b041e3850506da0f7c6b48aed17e2386a6b4d4572a1a529400f87f30ffe1f643d88d691b522ba2725c3fb044e383a6b9c9cb09ea25526b8c5ab0b523e3a646cc8d1ae214f2671c291050a3ba264bc3eb0a05317647386ac8713001c0eb83890166009202ec8df00b92bb617b923715b30a648f0464fa62e442a2eec64f15d9116e57295f72b624792198ca610662307a1c1cfab1f31089e302860304a2016424d854d044e116cac0859d24c212c42b2856725de0e0c7258ac722f6509c42843838ace15941c1842f03a6482c2658111248d116e11385dd18ba47d48db8ad908b6491a56cc0590936250412892e30a1221447878ad9195a3144537901d195d31762ee8059095e164c113854d04a218143018ac7058245ec64b845b822e116a2eec2272a724b8c2f9838f18ba01641da85930a9a126c12886050c06046c0fa85dd2622296608b8940844f153402c84210836089cac093a90b3a12c42b2856725de4f2c6b984c1241600841c183f8844f4b8c2c9854d049618143018227025a5304a1a94bb128204549224227844e01641da84af0b260e3c20d854d04a2181430185f3058207d42ee8c97022e338ca998a5899c717cc52c8bf1a99a118416495f5274a2fc252cca591c29325e64b8de12ca9089e97185f3071e338c62e8059095e164c20d84210a9a126c12582510c0a180c11391b72982407ca1a8b53822e491a113c4d90a9a15dcb2a8617226a407c92381172bf23c4ca9994cd088a1bb43158b53044e2fc280fd1e112822c2c3498d209c9754e47254baf89de111215fc2bf175e09d2807d2e704892ebe5be82c7172d1a4e5d786929ff32bbc5798aed22322b526e1d34318c90d2e6d784b08653370c1948dc7073a36f2194c39f07463aaa108c34b04220ca234bc1790d2d3eee8e38b0a9f0f1424afe4f4f867e2bd27a6c6a50d4e40ea6b6c6a51ad9339667286a519e934466888816803f078400f4f3d881a38a2773c40d1dcd3bf6b1f95ea9def4ce477e8ef68697404c1a58e029dcf00c49d34e818b564e9a734c08507ed392ea12948e9c8b44fc1ac4e0f8be6348a705c6f72c7138260e7959a9baf375c111821d1e79378630b829c9a475404814900b1e9a528c74349e9a3ce24944f44cf988364f44a7882f699830a241498ee6997b1b342ba4c5d9c023fe48028e81104a3e0a5b9caad15aa0c0457a4a59a0ca410c74988251f21177685786cd23b248dc13882f7004a071c0e4805c80b330dc52c8059049609446d58c5d0bba38c4a8e91bb16e6057a2eecc5d0496094461b85dc98bb29641258dab00b217cca298e0900b229641258dab28a604dc61b8be896e74fc44d48b73253530261258daa94b3094402c8a59181230dc62e4ad9ac062c1457389fd04d63d8c56c4c5d80b24fc4a4a953c986f01641e64aa18a2a43ec5504c0984a2092c1e685dc814f2b1c053960295434c0499580a31541296602c85f31cd229641e694fc94b339a4b25846f29fe29625b9c2f703a92966b258de12be6559c1aa87b9102a45247078f510442))) (q (q (ReplayFast.packedGroup 6 0x4cb6a4e90751c5e266c9968852a14f167c8539062a7ef58f46b28d20a7df16ac2e450a7a64a527483a90a72ae6266a992d32527ed4d4e066935300da213c9f7821b100a14d42b893db09314fbe9a9807503d644ec50e80ed27de24c2992d51526494f6e0f5884f2b91287650e913a95f72be45888b1d14022c6c0ee95d491672abc57289fb15f222cc57d512ba7b644aa7add0011f9a3d6c0059070abeb016c01251e5a3ca2ab2af9cabd2abe1412853caf1242e281a80ace4304464342357d04320c638547ab86af1ff5374635991fd1ba13da6295947c8aeb135c36785749c033f648538f69001640526edcddb1c02002c6f9503188ca40c2abdcf0f2af54f86aaf93e0aaf70ff4abd55f18a9215042a290a69bab0a4c6ea54ada95a293a833d12320cd3c661ca8f18abdb0ffc68045c98a8a172489f9132a6af0ab49ab8752aa4304bc0ae5197805a465a7a4c15f248e468429595209c37386c7a455eb8b3e0d945638efeabcf0a449c14effa02640c477f80d91c4d577e7d790d11fd2217c831505b8992577a79cd0711c3208847ad4b07961a2c1c8734e919d22416a6f1cf391bc50e6e1cd8eab1cbe142c73e47098a921c2286fd0df1d563b542048ed0a1bf579c853840b21bd579e207840d2145578eada9404aba752748144fa7a3ea3e9ca3a55c390a62e8a90cd219172d527619f8c2ea61316146c55067abf214f2617c99b185d24068368e1704423d6230dc61b20cd05fe0bf8900980f527452e409b8a364d0c3fb87f91076208c04d8671180e1afc3f0502182ea408498495d0a947245c4d44f019f860a2c7804fb98c0a16ca65ec6ad197a317279fcfb91e7e08846f84aa183c22a82a23cdbb1d354fae7638f27032241929f4ce4f1eee088486e4d9d9b3a33f2876d5e721da3142934d4a324d13b6676c828b1e85398e14482931dad0aee28093eb27d21224a2f41358daa4dec15d8135288d36ee6dd82211cc556f670a81911b81373652e84a314ad216e6e6885b09d156c608b8508a8e7004c1bec01d06f94f669ec884a8427084c47c40c3818606dca39521f85e24f3490f55ab9e8a37e41108fe8aa5b05a41765421a38248822bac6df0aea1a325ddd421176613b45dd542189d613c45e450d7a842141283bd0770789116655e82f10392116284cd09921ad47de0e081cf23ee057256ecb0515ba58ba953c245254e478a1bdc37b2c3553de042961a97a718449fd4bc397a62f0a9d8c54d2a594c4e24d93b09dd30c9477450598de2416235dc31f262508be35d822e9ecb1bc47b241338a5e04ca3a3c1d90e8d24ae1a1892aa7df07acae148d78516235a31ec5490c79314e62993eea70f0af49c353fba9ee4feaacdc5cf0ba2200285ec4e116513b762f78cd986fa4dba547ccd9152e137c547486f84de4c5c15c85ed10dd0df61be94b296172c2c274821f1db909ce13990bcaaff3e1480d8ffb2046038c7de5567813a24b266cc4f509c23362308c6112c59556e363833ca83303a4568933904ed382670482b68cab14d432a9418aab301bc11c554980e601bc012501d8d8a4072a9ec1e113255316361907aa987530c33694c48ebb08743ae552389e6574aa33d1ef0656193a36bc6d7079948ce0f09466a367127466a4ef5a46646ca671cce31de940ce819866920715486b3081608bf31bac2fc550d85a20b244d25089807636224dcc0ed04ed254e844895313720bec4b14b0f961e09d2a7fcf910106415aa7ad06121a6323aa76d3eb24415256a4a8b0c8bd71d7c21885eb07154d1623c84631e3d434e82f866920c5117e781845f20b918469968610a187430c2348f22a0a73cbc23490d29e2b3c544e45047a68a0b7a81fd03f20a6411a9f1c01727bb4f7429a93e2a9bf06447624c1188f23042a6ec1c9086a53b2a5dcabd07ed52ce49d8434a9470c8413b54218302089a9b7c02512765082992cc910b0e324a2b5c56b26dd31f66418c8518862bdc4318c7c940b281499245918b220b7aa4ccf0d1e4a0e846e7491f923e4bca30dc2770c360bda99bc05501754cb60ca81971cb148ee00992448227044c9a5405d80ba0092620d56d2649292e91d8f0305163f1a180cc41152e0c045254ef1965e13d45044c8fa66e13bc9964c8199020a4c1458fca99033bc41448f0494cb114476f44f7802a07e2271c4e314c231fc2728c8089c7138c64784e714c5138e27184f714c95256504808f12f1504e8ad8d8928260472a41ccad0946329aa20c6192a652e2e5c58b9705f62882a1dc2f913ed4d1698b93caa4770a241498eec984b14ec32886191e1d304623a8f008e231c4479a42ef957a4f341fb42ada92a0ab41ce83a31c450ab6848839f1c8109a615682af05de09a40eb4a6ba68a3044a598a6a98230c2c17f8c2485af0b5c91d8c1105c20c0c16b4bbd86da34b2587d489293129064fe830b161d234e64f830b14d122ee03f8bbc8ca3194452088d3117519464698651148150d637686e70de2336a49dc0b3127550c62ea8a9ca84f2e6452882ff182550965db8b35132e3b4c5bf4a4385f2290a583c4a3160d1fbe07687eea7bf310c1828a60a797552416f53a78376081c1cf839d19e547c628493eb23e1068e0d181a103ad4e969bd902d225d4dde9bd902d263132de5ab89d119261ddc5fa4a3d947a303c1818be2985b30b453b8303196d) (ReplayFast.packedGroup 6 0x143454c80a3019243e43fc93ab04e91436125896500be2aec3788d7b1f1e2aca271c0c9013a10d2247c40b08123b3a246d1a91ecd106614592cc86e313fc0d642bf802e007403b4271809602ea124c39f072238ca0cdc1d9011e066a108c5dd158507ae2228af082ff1034a2341398b12336a094c1291cba58aa094cf051d2e064c83540e58d7e4fca067d345218502ae2468e5a80eb36dc6d88dfe80e3123c2b786150cb901b6a0d8cbc800f001c0728253015601d40a6814f040e09c423795630375001e055807100da001c0f580e50276043c067959e81cb02ac038806d000e07ac11c40cf91f6068a066d49d265a41d2055c00710ce001c0f5837081533a441498f1a800f094c00380cd0155001e0548007040e02ac03a825300be033cab18da0819f53f45178323064a0c7c5fc84a9027102ae0f5918b015302a40558253019b01d42cf40ab800e07ac46280a9000e07aca69927b02b502a612480ab00ea558c055817f000e03348e580a9019e093c03a81290276447cadf800701560844054807500e201b40f5825301ca213c043875f2836141420c83fd14e6138a094c0ab019a02a4127807500e201b400381eb04a605740e38129025e15ac9fe94150a6a396c9b782be89c72b1c1b29038857f24cc1408edf2bd63814a9c422b8a0a48b4284417f815601d4ab180ab00ea02a406782bf045605fa198c2b30cb24a6a115c13b053207dc7d3417f819e02ac036807501520afc0038071049e08ac88f813b01f207aca8e80e5109e05fc0438e830836310c64284e306610afe1278281000e07ac129815d126604bca8e829d08aa563499287cd1dfd08ae0f581cf02ba044447d40cf819e02ac06680ab0152001c0f580711b12057409781c700ea558c8e594150a5649d2067c24f015207ac0558071019e362403a800703d6057409682bf025e04a4129956324ea14bc0788fbb264a3a2a067c0cd015502a605580752ac602ac0a0814d00ea01c4036800703d602a416e80cd03ae06040bf8295019e094c99295de842301d4976852b00ea4ff497685330a6a4f6c286413995f2311c5ab932504562fd2067c253170a3b7c10880f32a7d02a612781eb049202ac0a0807500e201b400380a9239603346d581d705be56e409c957d27fa021c2f540a9815607ac124825300ea050415e800705be03340eb884f02fe02a445980cf17d241b4a1893248157001c0f580ab118b534c0b040ab800e07aca69815b0492093c05595630536468c01d9211055a4a1c3e9852b118a03acaee9049057a4f2c36286cd0d5a50345f489008157001c1e681eb237200fcb0880aa918b3bf48e780ce8a1f4c9471781012c2911669bd93310719084635993f6819f2e2c057d4ad060a290a055c29b136902a6897948d17f9001e1088075231a0844057800700ea07ac06794d3015202ac8ff91b8815f001c108807503d6467406794d3015202ac90591ff2342491c7b4409b95ce2a7ca588b02800f093c1088075000e07ac057836124220344257928704920ebc1dd8151057a126c8dc828105b20a54ae092d308b21acc04d86110fce291ca66862b21d111661fd80bd082a1164ad5850f0d321f9c45dd2cf1a411f9e8318f5704423852287c60d0a1e1f9c76290d119963eba3f3c60d1b3615043f388bb05c6099c3c494ca917737ac1108f3a8fcf3cfc46290b88a1f511c7af90631c2a3e44014953a88b3136484d809b09f211147fc40af9a0e001a04dc5372ada026a056d0bd1411026e29b84451a71001e127800703d6084425780af0136094c4288151057a126ca8d86b30dfa5544787845508b24c44b034007849e084403a9287028a07ac10884af015e143c03a83c7000e02b46d5809b04a6054415e849b10a21acc37e95612aa21f9c6b28f0f2b8e1a54386961309de3ce2057c25300ea07acb08919f0836316412780af06560fe457d86fd1b0a1ff62a68598815f01d40f580cf0156093c8cf961104a60f1c3f3950f15f61bf204dc2110a061424344824f03d6136412982bd095e01d424d9287019e1ff42bb86c9065602bca2f917b09ae005c22a91cf248a0b6449286e12a8a111404d81dd14a11ff6108807503d6033c055919d250e140c2848689049e13640a882bd095e0e3c24d947d0a6602bc8bd84d708aa473c8f9844518a245ec12980bd02c6581c3fe8e41216e424445d8ec4a3e754bc9c75151a3e65192853c50310a13576105915084e3167c191831f264a38146ae4211849208420bdc27102f52bee27c8420842308440a78143049e429c24d825309624d4c1a58afb27bd50c67178baf185d2bee2cf95d31c962bec7628f250322418a9efd0a7028612c49a9834b019a01c403695af049e126c12995151c0a54747259505158213bc9ef8f6328625042a8ac59f2a2908460f5919f0422033aa31d463289f18ac55f4211a14e482c05580a904a6167c127849b03d6513cab195732ba60842ab9c2c10c4e0e1c6ab5515a0ea4cb481453df9ec6266a818c03b05323622809d55717ea0b146234e6789ea399a57dd51d185e162c2c482c518150846258859f09362bec83a8211265a1224818901297534f7c5d4532d867e266a717ce2f13f629a42c38a66a14f093c129859f02a20af424d90a7265a558c307859f265a3c948688faf21221a949f750a7849e094c15e849b214d)) (q (ReplayFast.packedGroup 6 0x362c81784652021362e23a846320193556409881922261ef42ee800106b92f765ee82f08b6f17a42db4c4fa3de0cacb244c2ba7a61942613d5b52535307e192831f17a1304e51781fb029e33dc0a8805897a3001c12a467b9e9a4004351900484c319ec1308bd097bb0c840de81c902ee42220b3c03102cd2d36019810b236a0d7255bc1e5244242fcaa491c09563001c9024aab885a0f0a04dc09b155d23d647a890894f305dca0c82f0948b3fec3359062941f152431f49b3966e07f45c042698c2e09a227ec18108ad12662d5914d2291100e8158e871ff63be494c9022875b40acb318e86874f09bc32a43a58d4a0c4210cc54d203100260048041046208d410c409b84ea2ad41d383a528c60e3c04d859e874f2ad4558800712ca35540f089b30a2a1fcc3f5955d28c61bdc1d3832f155651648ba8ab8874f19ac2bb8ab1156a0d4c6aa89b3071e10e411b83a71e1e42740a89010874f2ac455a8353071e08dc6aa800712ca26cc0f085150fee1fcc3f58a45074a55743e5866b28c611a427e8ab908762adc09783ad074e017c156812f0376100c78681a302a2458402c4403a00e054478543ad86da126436691e6874b2ac455a8353000e25946aa81e1136614543f987eb0fee1f2c1c78a0f075a0e941b68a45046e100c25892ef2632190c9f982bd05822264a314a45956a10e4a3184fd15724b6ca2c93051555283e55889b3071e2ad41a98237214526ce2758ab48e1b259455d8d311531113e36282af24d10df65228da113660bec8e6837d057a0b64a978bdd0c96283c6278c1318561c3498d88211076113ca324a0f982636844d982fb148a0df4a9782d917ba30ac3868a0f1f1e2d32507c0071da626f21becda113660bec00389bd141e29e435984d9182630ac386837d169a1754a03437d9b4226cc17d8c130e1a001c6158a0f14f21acc26c89bd06fa3494627437d9b4226cc17d952f000e26f45228a0f14f24f4c609870d183e47340ec941b1856309c8f786b309b2362c6e98065188609040fa84350ebe3e3c1be8573276e23e41f7853c9ba738346e98ac7053250126c5c1fb000e26f402f822918531d9c3fd91be984f001c4de8e61201e313c02f890e983f07dc5224c13941e29e48f38da113660bec00389bd03b247345078a790496528ca978b4d1b36310a4d9d1cd1826283c53c89b317ba0b1caa586b2936738d43868c131c52397460f8c13000e26cc71a8c2b1b42076ca048871184e362c24d9529268630a2745c6ef05a24eea71ace35183e473472ecc13095a54bc168833e9c6b38d450792e314f138d65078e0b14f136866d08e33800e256218bc6f3062e0b1c325934710e138a6168952e9b4329440ef8a0f14f2368470585772a5e473437782d1066a1eac3b191e7294638a45304da194a236846154e2980ca08b26d0d1cd0be6078c5078a792a5e1c34168886326864b144298a6d14e229845c6c4d923da3aa2522d427171a291417c8a22971b0bec1828b8c9b37028c6b0c6ed095a01946b04a0f941e52a45284a0f8612283a6b2d1cb25da0ab269cc1c1039e0572684c47b22f9332e2cf91f900b132f600383b929c532161cf910898bb04b47d34bfd8c0652ca5fcc359153e1ee203bc00700ed2fa6068811c971748ec9464b678a9a591a5a9c471073e3b22584c54d15f7159c1da859c9543085416c9248953f01f48818725102a4da404c830304cd29ce539830b06122ab2539c9f3060e27e23d0c6c50df64f2a188d36b05c61dc43d083108d0f342443845b78d0e16da532c33f15a9291e02c82549487530ca4549e986ca4322499c1e522ad24a66e78dc12532390a3f7c54708090dee0399558869715341b1834b16a60dc40d69627269613641bd9547000e15dc195859f0b321b241e08565148e586c1f8917b13b632846928caa86f72d4cad3934b2c4e0dc41b1834b0aee001c0f291d322da47a485f832b0b3e16648f786c906f60fdc2b2892922f62e940fa827b05be292c12394252ad512ae0e5961c86c74664683434ba3324b8c04dc36314861bdc04d89e922f5026e35984d914e629947b0824b16a6094404d94d71886214c15e8e2906960794499409b830e094c12886f722ea290c125869914ca424c2f9851d10321ca404d860314e63d840dd8b53211e2a7c711933b24ca44dc2a693e524d60794138832f0fde12aa54fc21d00ca214c4de409b960a2bdc54f8b0915ce25bc26d84a70136008c550802926d9299653982531486092c5a986f722ea0944532933b24ca0afc89b854d27ca506c0f2827107e649ac914827f035a45e4255c4d90dee479c14e84ab057a525a539c6f70ad2153462e4a6594861bdc8ba80592b020fc49d482bd16a6094435991e7283613648bd9497269612ac2b3854d11cd12ae36986cd148e4bbc0f284aa948f50e45324a4396a64d2c2a685e3086a159c2ce47d58baa1f52055c0ab03ad26d649d8e1292034db496c826691f7174c2ea8b6684d309a407842ab8a5e14ac15548c5800e22ce01b94e2839b0d1c0e6486782d64802255c4c32bd10eb61a984ab07590f461e8926c909f183406b8e348f9b1b942e093348cbb1bc4931931a8cb31bc4a214615a0ee0f322f5c40d080917762d58232880b00c420292c286df0dbc6d4448f891e43822b5c5d50fc1123e2479461214114364b281e100be) (q (ReplayFast.packedGroup 6 0x5f4ac5806f052a487c14d815302e64d6c00381f700be3bb415e8255273e08d495c809d0482107426c800707f608c4282869927a601b497986e108be3b04b118fad219643242a0802f1201117e1f482a71b9a077448a80c8846313641fd84b309f22924a7f417d81e61074037829b02a605cc9ad803702fa382c4d495fb0a0905f60a080372b22055c249806f052a03cc20e829b02a605cc003805f1dda0a0415e8255273e08c40c0817d11924ae2118c4d90a0a506c95381fb0462493c59183e9044a1d9c3b287350f5a031422f8a5b150a425c549445f8322457422f8c688463493c59183e9185208920b9c037047201bcab140f39a0e03ca084c1530282021404380b12c864ae2079c231052a0bbc0ab80371dda0a6c084817305ba054c0798085010e4ae20b9c1bb08e2081a079cb851dbe05cc012805121c6562c0d680f282e73b7c0b9837d0e9a1304853474da626123a084c74d1d261d3477682950502221406b8109209a22267ae8e2682133bb414a874d110a035c14081091f1a1ce62068e2682133bb406b8f5d0a8a001c776802f05020b7408487390e7a444c40a8d9911124522442cfc31fa23dec6d8942d19ba4fbc0c38fcd0d3214223a6ceed052a0a0444285450d4a1d3442f8e7b005e06446d889008e9b1a9456e8e6d0e9a39aa56ec6a50a8a00bc0c8884f1efa36c44e6cfa70a4a1722442c157006e3bb414a88851f023edc7d18e7303221f7c1c7839100ee01447d448859dda0a5414088851d5a39fc019939c910b3fac085c191005e035c30682e32356042a3a6c54900663bea200cfe11cfe01fc0c8840102cd08062a480d70c1a0802395c88504590d764389531045908c600381f722f6055c16c80371dda0a5414d828105ba054c118824b07da0d74037921f04723c141be8509170a2b745fd8a6f195e2d740fe8e6686bb45ec02f94e3057e058c4e691cb2b8a56049d4891f2c520d747e990931eca3e621aec03306ba1efc3a1872b0212310c06b8e7a84630b740a981f722f6055c16c80371dda0a5414d8281241a095411894e30b3e472c63e4231846a45ec1c7806f1e5a487c11c837d170a3c246b88f8f077257c473a802f0e9a0d6c8f587b5001a035c88982311ef51d367a9904b1f863e3482085590e993e3e1c783c30ac6478c068835720853a5e1c794e3207d39d67478e9b1cea3a5c1bf92251a253da60be80249e7354cc03289528e131c241a6480d8a822032785c235042d203635384751e1518061fd917b101a131c3004eed85363bb47934f199e32373a776cf691f1e103479c829b052a0a047768f651dc53e9e2a2863f244a21227c7c29b1cb13da614d8f0d05363ce41408f691dc605b60b68f649ed30a6c14a8eec9ecb1a942a285ab04ce204c7a6d1130f023d32680c2e31a013d3630693be9e7f15149dc863e9b3f0d0c6cf4f3985363c0a78dd58f10013c2e31f922510851b5e8d286d697ef2fdc0df8c20847f175411f48838dd6220a782d4a323cd1cee1be90e68e3314d49db821a812300a4081873d0e761c9438c809100cd09e699187c1002a005c13c4eff810a24ec1fa4efb81ae1834a0b4c85852a457a233c39f08cd04ce29c8132852f0a5c9744867805a3212272c4e510cd3a462a793b0889f1b542274aa180a63bea1f6c04f154102ce05983ec9cbb0ee44624e4583c6001c9194e3583c23d92691c3bb08412f662a38e449727006c91642efa2460bba225c53508952a5e5c98d22952b569475483e1203a16549f841c585220712548c4fb05452a3629e83e52bdd212e0db884a94e7017c52c4a4d83c2031c37689148d830c6c371864b0d8128fe01e90fe8df7483c557460187ee53dc1f845e78dd61b9464f456b94e62bd455f83051415105e20b86fb152d105e2b584d927f60f7c5ec83b1082d15ae00385e7152a258c2bb8a3f237e49fc3fc8a1b104615aa2f3c595152e179c54684af025e0de48c495a5288a0f843004a3f800e258c0f08577152a1bc48df87f3231e1fac51f8a0b256a501c50d86bd08660f3c9608a88947f12bc09795292ade49f451f8a1b013a43dc50546fb8bce2a3425786fb1522297c50582d1149a0cfa548c5e7151a07b48c1927b267d29362548a888df7001c4b18a7f014a078402f83b914161bec42e8a5f152e179c4878a8d152a361c51f824d1436032495495788df71bec54b483d8192470c3f046fb94160ee42f382c9151a361c51f45e78bce29fc50585770c92001c4b181e109462a243198a2d26861bb499487f910461fcc74582c914be28fc0df93b7149a347454886fb24be2a5237dc5930b2a0934477868d0a7a4b2c50d45e789461924003896303c21bb42bb85e707820eec1da930714362d1c54a883d14164a34745912900b2297c16d8a3e8bcf128c324800712c60784376857714163a2c52f81ed1c6a164c37d85950c0620f4126928d143644a451f812d05b64564a6091f502ba01cc2f384809c6b128c003896303c219242bb8a0b1d16297c0f68a9506562d1c9a194f314360b242e680b9147e1d7c8ac920700e601bc1dc94dc9493254c4968a489c5311cc8294bf3805e0d643df874317e61012621c02f1b0606445f9c00d02092d56111866f10212bde7dc832a939b2bdc4e68b55188649345f94dd3808e4dd49b2444b8ca6112a6d0d61f086d0ad690e82b49b17) (ReplayFast.packedGroup 6 0x35c306809705ca0c6404c800f062e02442d881030cbe154c31c912119fd16c62a085f70cca344428e45538d4a183406b85410c9618e49de8832812303040484103805e211c08187b10e7a1e7c19a8312862f154c2d2914a81333bb401783fb1b061c9c39f8098854f3f9c20a8fde81333bb414093c080f70fec26985b10d4a01ec04bd3b5083101ee2a086a50c1a00bc03d863901ae0b9418b8cff277a1e1a03dc833106a20bc39487a3102a026404b83130a3a01ec37982a6862f1a9401781030e7a1c943cf8815012e0c4c28e85f5062d16c66fe84151bed089e776802f0a820d7414a82811fd6433c0f980d70c1a105485c8345044e20d468990cb075e42b42ab87550b623ec2368cec70da2105476146d18cb61a942a083fb052a39ec75a8d011cdd196e74990650cb61054830465b81ee418c2a28eed005e0d7414a82810da2417c1d7904f1f8e415c82881f301ae183432d46d187f63bb414a828108e64a744198d131f8d05f60be90428cb716a42ab82270ea905f6751817d212514de3c0841882fb03dc0be909089a716a403f91ad25b2360a0bec0f72be20fec776806d02fa1a94480872b1bc90d76ab184d32086196c77686d10a6e134c1ae8ea30e5700ac2a086a507f624047cc46d189a601b4ab18e228cb7558c26990928a6f03dc26995632121134e776835d07f644cc3df874308f60a0408344c7850205ca20bc3a1098d0d76ab1835d05020a54776806d01ee105a263c22128b5105e1fd84172b7a024c1d0844b08bf142c7e3444b8f7620743df87430f6a1e040c882011cf5105ea6f9062840311ec10043a581ae215a1aec74d1dd9089e3a1810282db3f440c88e7e828b05140ca81931d350516975907081ef03dc2a685670b3a0a0414d82951dda01b407b83b1071e2c240b68b85028a4b8c210817d23824884282937f0966072c822850b1f91072e06c912a82db051412880f7076205142b38b090a9a01b414a829b20ce1084971942102d905f601783a482db34849bf8ede828b03dc2a686d081ef03dcad181cb01ee1814301816d0a9a01b414d817d25c6164c0a2841d1ac6089c1ae41458b264b8c14a82f104a21814301854d07f601b4776829b050210540a2868d151a134c6b19134828b06b40a282f517a641821aed2210a09089e113868d226a2a320e5c2dd0a9a47bc07b806d1a2a0a6ca8d8007252648120a2c1ad028a04a401593fb20d6436c7658ff127323eca0bed56301ed05b607b806d0536558c1dd91c0828b385c6fd8e4f02da37b207bc421028a0d741c7829b052a3bb4036854d039603dc91082d905ba16742b292ef09360fec15e817d09f24dfa0bec4d9071e4ea4129828108ae034495d817d0322389c20b417d888a05f21d2c02b006636f21aec3a5028a0a542a680f70896061c24d8577057a108420d84d908be4b8c2c9937f0a0a0f94346835d0a7a187c16e864303ba4e2c29b8e8b1b85117e24d8af905ba0b64809444b874a3bb423d874c882f3a3c7568e771eca39b21dcce570322573a1d2c14509360a6c14a81cb01ee094c2bb82dd05b248841d28a4f12ae29a44fd8a3303be192c74543a5a4424b8c20b84210a0a56a445d96072c310d761f2844b0a79051614d806d0a9a03dc1e293a911de0b743a983c50b3a15949d482bd078a4bcc6b19293220a108420d8435098e136492980212c523314aab40f783961534036829505361b242cc951b23de167c2b2800705ba51dc210841b0dae05149c280f706b907a60f481a486bb07d494543578a8a152482641cb8396021c20d41cb839215340e585350a7253c421a85e30b31072e0e581c90a9a01b4b0d94f118b214cc195859d078a0b64257865a80db0b74036434fa0fe3e541d28e9e81e711e4714406d9dda0a6c0ab806d01e611ccad94231800e538cac5912682fb27e44aa8a5d112a28c2084d4350a3103ce0be806d02a60504003815701e60b6401b805f1dda0a5414d8281057a117c118806f0e5604245428a8714aa28044ad858706b9042600382bd05360a5477682d901e6055c0a0815300da05f401b828108be08c4037872b04aa017c084834f260e25c458e8aeb16221bbc4394109800e01bc1c783fb0772106c084802501a20d5c3a6cea30322410a395c41b1e0a30fc28283e71ed10d3e1259307069e27046358c6922a6316a1a7c34f13c6333c9e18cba869f1ba43d5876319da08b2118c00700be1da4118834f188e2be46498bf50dd21eac3b18225045a07f4992824b16ad0d3e003872b12e22c7457586e90f5e1cd43a6824b1cc22c6c1a78b108e9b2bac00389710f662a8a395c72b180631ac3a687650f5a1fc23a6c225045a07f4992824b16dd1cae2c5822d0eca1eb437489c1112a2faa374c1db2765117e1fd9221047201bc028958b092633147ea8fed1c4d08c65438a551402256c531858b0dde077c395417d80da1084079406d80da558a0b9c6a50a8a3952036c29b01e6054c0b9803726b6055c776829500de01b420a86b3243e05f4a6695331a420bd409484790c56425c52f417d8d6653d2036c0f3083a1364037829b02a605cc01b959126b6001c0ab805f1dda0a5415e921f02fa562c03695cd1c164fc4a8392f325720274118905f07d211cc66390d30dd231aa118cd21299a54cc4a982f50dda425c5f8406d81e6107401b959102ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e61408eed00ea0514036854d012217cc00781030a8a1a940be802b0aee183406b81f300f60af431f863908f61bac683859f0b320cac8f7838f0aa2159c07b818b00f216942e98f6b125641e20c5c54505ca169c46b407981ee151430681f3031633fc3c285290b523e5402381f3031633fc3c387c70e160dd49b18079084619241fa8d7d2665062e18d864b266503de1a18f94801f151417185ab08321e0c88185dd001e16642a888d68123051403a82810122025e2d58f4d052902461408eed00ea040c2a281450d4a00ac0c9809108f63bea048c2811dda01d4081802b028a024403d8f9f1cda4a6414d8f9b1f2e130428184c100da01ec1a5850081231a942a28479032a213a036c06d05023bb403a8103028a064caf890930122064406b847b245e2d341d0860e8123183401580d71daa3ab423d83a1101a48bc1ad831703161ed4350884d0a6d01b60c995f100ea18340a2810300da3bb414086a5012e024419480991d4e0e9475540918d4a064404883111c8e11cc7ce4097828a1a940c9807500da3bb4140809701ee06441888e471f4103de352860d1d5650fc04c4097828a1a940c995f100ea1834081807b1dda0a0407b83171cda0b8c3a68096862f0e8404c40f78d4a00ac06b8191253202441888e4708f23e6c7cf80f71f2e0a6e20384d281ef18340f984c101ee0d3c14d847d2aca1144010853907ed0a6e2ab83431ba64d9403c87c310060fda07bc48901ed0a56409810c828b3bb40c98295050201d414d814520850a6e0c980751dda0a0414d42a7a09a0e7c784429ba09a035c4444295852a01ec683810300ea01b477690430a160e7c95d8b0920bd0a5603d8d0700ea3bb40368e8f29f2142a0b6c4a32a6d051606b87388207040c0368e148207051403d81031dda01d4036816c844f151caf6416d846e0a040b6847b10be37aa0b6c60d01ae379417193f51b7905160368df100da3bb403d8103046e38b423d80751c3a0a040858dc8820701d403d806d1dda0e3c0818e1d1be20b8c20c87870f7a34246838e2c820701ec683806d020601d41c78eed0a163842081c38f00ea01ec0368eed0502183435280991a0e36f40c883111bc90266019847b0e1102460178191109d01d603d806d1dda0a541408145012237cc68380751be9024614a8091013201ec1c7823702063f4c7f2839516123f6a081c39f1fa5024603d8d0701223bb40158145052a3f0c08181911ced02467768295028a151404c854d00f601b414082bd012205b41138b090ace3f2c5a981870b321674971820b0a123f32113cd4108f600ac2a2835b0f6a1c041a885771f8a011c422837326c63d0c2ec85230aba52f4384869f0d3647e4999849b078905b6776829508f600ac0a2854506b61ed404887b9102a1eec40e870105021a94384852302da4d8c73c8201881a05ca0b6c2811dda0a540a2802b0a8a02645848fe516a60a54776847b028a15141ad82810895024623e8eed08f600ac0a2854506b61eec40e809102da1a9489c819505020a54776847b0e1218240a2854506b61ee440a8fe71fc64e146748fde82db0a547e340919dda051414085450121051604c8577052a01ec0368eed05020af47e88dff1a9a00ac0a28ff51a1e2c247ec94551fba152423d835b008e1ed4380820106ee11f40b6420188f6148c2ae855b297a1c24371869d266505b614a82811dda02647e8806d1bfe051403d8ff51a1e3f64584945504023fdc0b6847b005615241ad87bf0e863f44898922f1fde0344ab28400840311ec2a481951d91051614a809900f605141008fd8828b15240a242018a9a47720a2ceed00da0a546ff828102da2d4a03ac47b0d4a36dc03a89cc82071a942a28e77113a24047be4099852a01ec0368eed050202647f58201028a3f1c2a28fe70812040a04cc099052a01ec100cd071fa5064e01f807b222905160a28fe88133026414a8eed08f601ec0368feb1fd2051463f8db11cf505161d08df881333bb423d8549006601ec140838f1a121ed43df87bb0fc61d0c40e809901b2542c22485072261026614a80991fd503deab280212b3102667768295071e0d4403683cd078e3f1c68487b9102a1eec40e847b05021a945078609098e0ffc7f195931fbd01ee1408eed07f60d741c7807b0a92026407b810388f60dfc3dd881d0f7220540b940f7852a3bb41ae838f08be01ea04cc29500f60d441ae838f01320a6c784409987f60d741c7807b0a923bb41bf87bb103a1efc3a187b50f020a54140820102da0e3c048c47b1d9101ee03d84d90d663bb423c829b01321a9c0484099a0ca01ec26c86b31dda11e414d86a3013206b454481931d25026635184d90d663bb423c829b012306540d68a8880f703dc03d809120c63bb407b814507f60a540c88eab1cfa026476a409180f63bb414a80910206064473d8eed03220fec1408f651cdd05f6239802b1df5040e03d809120863a4c1ae806d1dda0a54140810320c2105482b410382060ebc82f8e15074a3f1a081ce1500fe16a41a2802f0a823f1c82881f301ae18349fc409185364faa03dc17d0cb603dc1fd829500f6024473e8ed51da202662a286a5082a3aec6808e70812303dc8688eed01ee0fec26990b7082a433203dc65b06ba0e3c1fd806d1dda0a5414082bd0a821b4401782270d4a134c03d82a703e6) (ReplayFast.packedGroup 6 0x11349514443978a110c66740f39e5603ca231c16905d103ce079905308c63ca2118c3fb02ae20e4a9c83fb107208c4307821f0a3b39942068f748a0f072482d8d290a72586a118c3fb10723d8410f860e80db01b411844d380da4ae2265c06d0c81131e03688f4895701b457b449980da49e2247c06d126509a6036826888fb01b42ba447980da40c223bc06d2111119e03689b888bf01b4aee444f80da4082225c06d2495068e03681a2889301b4a09438980da0e22218c06d1bc1108e036964481db01b4076441980da396a205c06d0b6510260368e12880f01b4956440180da4b4a1ffc06d23a90e960369170873f01b4265437780da34ea1bac06d22690dce036912686bb01b46c4435780da203a1a7c06d223d0cce0368d84865301b4882432580da185a077c06d01dd0c8e03690a4864301b436f41d780da075a18fc2432a4902ae03680aa862f33246688c6906662a12186d3fb09c213bc27a8ccc85cb2bfc580862b15f10ab6007833c855701b42f89134854f00548884295806a1f4a13ec1171285084e2b8821284f353b40d6423980da043c08a81a1136908ce0a882ac845730bc4cd8ae4840f00f41e240e5911a161407241d3800e26f20e8c06d03ca4aaa0e7d5850432355a0e1c0b3004906ee1ef8436832b10b420d419383ca08e20c5c293081a1a944e64001800208ca0bec00f055607e20b3c00f0539051600792748217178c983964c820f152c2b383b10b3504162a587c0820709445a740d798a231b42e08c6880db035cab1806c81ef0d1403f87d081af1b7403686cb01ee035c1dd8d7881af03dc06b965a81ef01b41df9507183d025620a827880db33f407b81bb0a921b2c36986ad145e0c84191831f020a02546d98d7700da357c10f82c12a66045c255406d80da4e0204ac037081a025469e939b1aea46b4352881327de444c685936b25ee352a04ac40d00620c9418f80951a4e1a9400382550be6147440c87bd06b20e3c1c994e31a5d02562068031020602f46b68094820716ac5178559081a00c41a081ef06420c8c192831f04aa17cc2e2849917b2204c304838f0726444c15f94e3020504160dd803101ee152436586d30d5a0d0451781ef231a0414206810719e6338467285590b564fbc8a1914b19be4e9c67386090c164d746774107881a00c4190831f020e34f49cd8d750d4a24048a181871e71041e2068031145e07ec36e81d3063e105c2f99204820b152436586d30d5a28bc190831f1b6633d46bb8d3f0742088403e9533030e12ac20292f71a9e002c8789630820709fc6b3936b1a8903de0038a2f03f6035c18f832504aa016407b83c1057e304c932832106464ea413f829c81ef035c51781fb03a21b64192831f000e095402c8e5d24ca125c07b8a2f03f6016401b81c3040e06ec0e886d30642074c191831f02ba01bc08b95cb23ce08ac17a8d9d08422b1c6a840f7998a081a06bc323063e003c16f40a991de179432a95e481330a149af4091801e46e203dc93b086101d603a800f2372424a03ac09900f6003c9228017002a49ec932807519ea37246f88e1d00fa02447288dd50a9211ec08581671bfe0fec71c844f1b4e2bdc8828d8f00f248c4724409180fa102c23b854902cd01d60548b09001e491400b8091089e4d5404c807b002a46e42a6800700ea0c9c128824706720cdc364951b1a7609a41708abd290a240cae883fb01ae44cc149830d0f7d035e74e83571f2611ec03e816680eb02a4007800701224d549228013002e4f742a6844f1612126c00a91b924f60b7c06b937708aa03dc364832b2a360954902827d1cc207249a58abd07f20bdc75e8075184a348cabd40f78c0618142c990af1a75035e054800f01224d5492280170a9a113c584809900f6009c8dc859f2b024ea488286010a9211ec89987bf0e860414083800d0526059c74e4091801e4914009854d210e035c2cf95810121035e2a680a901ae16640079265272e491400990870656411c19c8d85048e1594a8d86c9000e2c2404c807b002a46e493d80f706961aec081961b039e4cc423d8a388207494c62c917b1496288a07bc54d0b32003c9329397248a004c843832b208e0ce46c282472a36001c03d8017002a46e493d80f705b64854a1180751e1e28e207bc1e913161a5a06bc38f01522c242a6800f248a004c843809900f646e493d8251208e448c06b92e31dca3c2403e8651035a47c41fd85490809035e7598e7f072a1f7a054c00f01ae46e493d80a9054e41ba054d27b1e66026403d854d0a9202a4149856527423b2206bc00f248a005c22780a9813211ec2a4810301ee003c93d92651ac60d0403d9245004e00548dc80a91eee3edc83781ef008a01f4149816725fe0fec2478eb701b22bdc6c790d4815311ec2a4839f16a6119c5f9829320d20fec05480d71d31040e04c807b1d9e3a742a4829316a503de00792450026153484340d795ee363a04cd27b1e4d0246128904680f749ec9f54075a3e2141420d83df18b1003e03d8d0700ea003c8494075828a01b42a6800f05023bb403a8103005602441ca838f0b3a159c856409188f615249e34079871e167a007c06d0a9a01d4306814503e63bb414085450d4a02442f98079105620cc3de8193001e0d0404c9133071e16ec78d400f80ea0514776806d0a9a02442f9800f1f31)) (q (ReplayFast.packedGroup 6 0x364a038c0070ed1014636a8071086d007e00f965f000e1a5c34e859f29c6014234ec1ed02c2460c095956326ad1a5e01b803b02bd007e00f869d12850146ab191ca803f597caa78007003e0144812859f20da0b9410f82231eb21da470b405183da0cf43628696803f07b419e86c500a2597c34f86e12a9e3314123859f000e409400f86a121b9007e71782e503ba1b2c64f89d50da213d400f46cb8b0e1b2a368c9d519364ad45ac46a1800e1a844ea8c9b168e2d62350c0070d961a844b689d712ae0b2418189a72aea26c2365cc9d15fa299c18182c917ed1a865a386a516b51a7eaa7869f03da0cf4362965f2a9e001c36580510d411b2e535899511b2236c5d88a21175a4bf471a824716651a863168b01059e3264812469f91a609d234ed54f022e517234bccc500a304bc028849684b32abc5728ac504b22b5a341ce89205519967fd866f20c50e8e1d1910087d712249ff84c526b201542044385891206bc8cd946f1a060e141f58a968cbf1efc39088668cb71c44421465580de01cc91143778d8a1b3436a930b06ed112e8ad844a8c87151c5fc464187be569231fd6150b3e4322318ce1920e2088c800462584ee4ce413d4617a86a146a2b7d4572a1a15ba304c03f0be117d635190608be3003c92245e583c220f22b7c97913920b144d5449f883645ec05b4207840e064a1abd5391d0e3e14815900b00fa1fba19ac643100d0636334818c856b44ec1c6856f0569093635290ce82b743042348f20816f02dc1268a5102b60cfa126c251049902de05b860914e1093605b8a7114ee093453b89fd2c2629d40ad80b714e21924a32883f0ff60cd43008958866b29d40ad8a77016e29c432489fd2c26519442087b1066a093c528433582b621c4719424d893e29ba0adc15b14ea093452880b714e229dc003895913fa584c2518b470be9056e0ad824d8bca29da05bc335016e093453b415b84a2294205bc33504a2001c4ac8a77111e224453a812f095e17c40f689fd22b253bc0ad9613146a0af416e8ed31446284c05b8a6d06f202e435a93d706ae02c451f84cd07920cac1fb4609893a29ba300c4a32ae109361268a608bef0784072424d800e256412685f714e909360f0824d13fa366c50945f78dda001c4ac84ad26521fe4411858522de17d61238a12866b29dc52885e5066917c653b89fd000e2564037805f095e07841288a752c26243c53683792a52560c51a8ed31cc2284a19ac6ef000e25640ef83350f5e1feca7593288bcb0b444fe41258bb2049414e45d9837a24f22e2c00f04f916cea4184a9093a32c22d8c4551b5e06ba2d7c1ed025a33c2028c007025e46048e2815d00a244dc00c45a5a8f21f822cec4191dbd166e1238a988aeb001c4b24321864215d40af459797fa494a2bac25325c60afc2ba4321a836045c08c811127a6153437b825321ea0c843448917221a01640a39137030a131a2bac29d27a6479cb05921a8ae335a42b889f905fe2b522b8c3052875157687d95708ab7004c00d801d098d154e09e891a8a6f4c4c788932108ea3cba294d6251772325228ec1ed267d122e199859c889700d403b40ab898a02aa1bac3750896476c24584c30641138e018854727a908be123922a8103175405185b90b7a34c449691bf00521fcc8c78797236208fc9b3936d008a4d343918081045d12de28e8f6089270f049304427a1e6108a1cccc35173a2e3c17e8bc8872f39845e842a38d9e369c3af425ba4de56b2124d22102ea2ada103c115027607420ffcf6d00d5040e7188103073a0922081c10307320e5c71541039c3e41f2062c207020607fc10380c516ba346c4298b7109e6137437b8a1522ea2daa062c207018a0fec0ff800722ba1ebc3d28b6f0dde17cc1c7898710a60cfc26c849b09462da454a8b65014a21cc02f8421083a0d7c1e78427084a17641b6936325e64f5c1e5891f0f8a194c1f2881523b6565c03a815e83ff081c0ff8102840f02cc5e841ff8a522dba0e1c58711061afca3240b396da03145b788cd119e001c4c381e11546161c15182bd05b60b749a18b41166e2da405b8b651d521b5405940b78c960c6c2c381e10dd6174c440931b121e349488d80291042209c030878d0f4a096c316926d0c62189403f84b70b5e07fc38593410d0502ce16d9215042e04bc05980b700de594a059c4af06f24f5c329812f03da2db4059815b00be01cc10381c308ad081e003898701de113404e8b6b125a138426c87dd142902ce0a691db01d602cc103802485472dbc5b68aa30b0e001c4c381e103da03141518b37059e4d0c5b4812f29de12bc0ae805f00de243c5b28ea906f21b549eb849309320062151cb6d03da36945b8833d0d8a1b1c27184d909ea137c50a82a316d5138e5b78aa30b0e001c4c381e1018a34946828b651d522da49a1947305921a945a08a45251a582a062c007130e03145b280a516ae2dbc003898703c2358455140c596de2d5c25680c4892704bc2498597086d03165ab8b6f119a233c00389870dda078499487f70ff21f2c87c882309c62db42c2853715460194a1794f301ca0314a288545059e212459b87b51b4a566c3108b708a6f001c29b898689c7178c5ab8007130e2dbc37693290ff243e40f08aa300ca47ec1b684e28a6f1bb499487ff0f622d3c67d8aa28a530b445514523804a) (ReplayFast.packedGroup 6 0x4ae08b80e30d66068408a81f90a5e001c5e391db27a6506c8cc852b01e207548dc810f03ca226494d812b058247142ad84c7204a086c2d9928b1d06126402c40e3822a045c0fc852f0a5a491c8dc810f03ca040c0a7813f02a204d40d081a302560cf436180e309f63bfca2f82bb1aae45eca778c8681c7040c09a8117027e068c8dc850101c64cf447b40e3826a14041fd8115022e07e429791db03ca040c0a8812b067a1b14128852b1dd2068422f8007047204fc0d184d9029e14b492391b92be203c40ea8187003601541fc92ef071e05840ba8ddb050a06ac7018e211bea3794712828f01c50a166dc8db50e1a0a146db41ab9bd210120bace531c5637bc6e3807d0bd505868dc95f102c23564af88db5005205d403e84051c0256ec9cc8fd682eb375c7c541619ab236d411082231e96101403e8f36826b045408b81f90a5a46e40f281ab02ea04d2095c151029e045408b81f90a5646e40f2800703423ba422f8a468207040c0a6811701e207549238a428207045408b924703ca04ac0818161003e1cac3404103822e04ac0f28251022a07e429592472372043c09e8377123a040c36b838886ef045c92391b906ee01540814377803604f408a811703f214b48dc8323034604d60bc923f02370ff420f811a825703c40ea810f022a045c09a88c9025604f416f89350aa504ae08a811703f214ac92391b903ca05848c0812b02060f341c54135822a045c0fc852b237207940038255026a277c02c4135800e095408b80f103aa491c8dc82df020636ac09a87a10c0d040e08183c928b903c608b800701e20ddc923825513524c2a1bbc377022e0b6c53c437786ee03c60bb810f022a045c0f288c926160bc4903868f01e10dde0bb810f022a045c0f281f917ba14ac53c837708be442a17ecba305fa2e4239ec1e303c227222f5c5490bd51ce61448f648e57237c0e392811a0e0f32205c539293e102a1f1c3e308351c9e98e938720491c8e0f08d608e231bac8de4417805a105a383c1ef1b3d1c061478cc08ca700545c941338ca604ca36fc54d23dd1b761238daa8d2746646e84681a3723d2232ac6f927c119362379084889f05e422740c3811e030a135c26b295511e61c78d64866304b41984407819a40a217cc27103ad0bce1208406839711a40e540ad84ea265c5db8b350eee2dfa040c081015a3bc45978a0905e62b8417c84791656193412789788c9b05a418186e70e8a46fc13a88c70dba1fca23cc25105f302b404086de85e7020405686df05e62a9404080ad1de222fc45e824f12f21b2c1288b2a85e702b404082470dbd037602f91de815b0374003864d15e60be40408681157a02b44298a090cb22ca4a0f87f921f20af475e81c9038e06f434582f312f2077432a847902b1195602f865522d22c4c0388e608d03193406e8bd08c9b001c4bc82f90d16037459588bf117a091c552864d237e136439944bfa4b24caa17cc08114122c742778ae101ba2cac0038979237e1ffc3d882f915e60bec93b42f9810228240ee8b1d09de2b8406e8b2b000e25e48df87f5230a1dbc6d2827481bb037478294fc82e305c434940dd84a22bcc0408a09163a13bc87287f921f203720b8c655237503761288af304a625e4040824b154a0be4a4a91628103061c45f88bd097e2cbc373868116561c04127824712f22a940f0831d014617544908b0d15222ca426f932f1a6224b4a0791c90fe61934014853f0102463c3f58ae1236208fc0b8945900fa2a7c022870f01ba1c1a380c4bf165e2bcc3808275060e1c8a380c00712f22bcc25f8b2f163a13b487e879929251a06129897903c212fc5978701161a1c443fc90f904a22bcc393824b162e2a9418387b314e609d225fc73d0e7246649708ae102e21a04125824715e6078c32c8b0d0e56354c25f92f116251cf6003834b154a1cf412a86f7233245d41978b0d16522b843ed919516251cf6552897903c222fc45e82510df22cac8cc9175161a2ca443292dd0c9a2b8239ccbc716511cae2758b1c8e4f0af43808b0d04a22bcc1a48b1c8e231b9c933470184a22bcc58e870109b213b42108363165d1c0638087110e462cba380c2f90e011c8e58e84ed255d1c4617c8b2f064e0c1c184949304ea1e6450442f9a55e0be43888a0885f30cbc1b88ae1022e0be413a471185f60cbc570470184a22bca36fcb2f15e64a7c50446dd8f2e03e46d6800f04ae0a7236cc46909090ee607c83b88da707b4a734129825202da261c1ad098511c681284711df11b4613a8c4b060a29a2365c64d237d1a862c995da8d3f44f4812447fa61a3ccc2398f1688bb03144cc8b471789111e305845d08fe111a34ec4992b95199699e808703ad0cce2a683330b3115b628488510987184405b40d581820352236cdab0ada10d207ac167208d02c6217807b01d2587a01cc54f26b6418c83280392ac60ecc04880f501620e3c29f90511ff63a4c7c881f906860a647e3800b0c1a3d5c8a7823518ba4d42058c5510aae15647aa804f251e475c9ca81f9028e572c14c80b12bc503d6ab183bd20be03d4048935b035a3c0c33290610c2211b45434125ab6a382207ac09101ea0a748dc40f58a9e49d4ab183bd26b602447ff82811e060ecc83290631d2614fc0178be520ba4b6c30e845501ea130c6c381248d2f4d6c0af465f8cbe))) (q (q (ReplayFast.packedGroup 6 0x38c0c944c381c628fa1d1c6690745128623795b288db252c27a897a862b46fc3fc90f903c245a41118d24849f15c48f24023849e31441058c7f160a001c4ed81df0dea008c1258cab15523284983836d23f632b2011cb05041631fc03280c50046028c3d9849b0942217444b8ca7057a0c545fd424f841631fc582824f04a2091c4ed8cab018a019408b80b703b255a45ed86e517f621e4657420b995a082c628824708da32bc376820b18a20944062800713b607845828cab256a045c97e80b688db082c628800704a2553c12382db1add082e23684c7064e525c26c820b257e32a2236ccad000e276c0ef84c727661ebc3fd8b0508da32ac43187ed237e32845c685b288db11b45fd8cad000e276c0ef84c727661e9c8c787ab10762c142618ca12af2092c06244c3898616cc90a8ea927e216544f344c38bc622bc2bb887688db32b400389db03be131c9d987af0ff62c142368cab098613a624d93aa898732b400389db03be4ecc3d787a50ff61bbc2618ca1265216cc6c3836d04964a8406244c38dee54a42d9844509b2528c355446d995a218c3f68ca1093654a42d9420780de01cc103446b842a014c23642f98842106c921850509920f9c17c436781c6250a03cc59f0a9a0514a33925706ce01e48bd8007078249942e288510656546c75c88930a1109a619b826880f313f427480790986499401b8cbd000e15dc280846b00de167a235c4c301c602dc9328111006e32f400385770d3a01ec23589d9133e2772235c4c324ca00dc65e81110d3a01ec2358577095232946928cb48a03044402f8cab13b631fc280806f19421a7403d44c38986143601b85f08987499427e80071a72130c12a854d0ac606ac12244c3a4ca00dc27e84c3228a36942844501814a174c2f244fd8782167a274c59f26b642341c7905f1d823eb486580310c8507ae58d81eb09fa2cb20f5c08109d2281c003850d25c22b7c0718b1b0a022c9c26d897703c21d6c25491190fe607ac59087eb057a541450e92971282250c6d783cf076e24c2286c4e9022e281a280c4e9140e069607181e502f20692274cb1b09d22aec27fc633010113a658d84e909fe2cb46d28af1163613bc87287ff0f621404a82915c8a0313fc5968da515e22c6c69b8f6315bd13fe58d84fd8c560202274c4a90101076e0ed84e12791131e58282d11959127e909918721c912662548c948027004c00d820d1231119e2e986f125f50e4e6ab838f006e01dc0258007239605541b9807102ae514c89b80ad0726095490293070bd21b54a78910b08cd0e4e003838f1aae472c0aa803706e601c40ab9453226e02b49f8910b0726178c2ef94f108cf117c5634393815a0e3c6ab91cb000e055ca29807127e2442c2b780370936017caa6860710ee1b846bd94e521661a9463194a505a232fa056c38f08ce001c6ab91cb29ca053caa190b32cbe12640aa80372a9e0dcc0568ec50c1e0644a0e90c5022e127c05b84cd2c6502b61c783931d5e02b480f4499a1221d3408b8e2e891f00dc0aa955b2a99119e8e581571aad117e428905b22f5117647386f90d59042e6d5810a88a712a424e8a8a889f58d431d444b81c6112a21ec33126a1075e332841a81df075c07784fc8737087c040413386c204cc74a438b81e634821c4c4af08a90dee30291ee81d303a4071811c86ef183414486a5141d0c8e007817d00264f8a17ec915206d0aee968879102d9086e185821a85474f4c75442858446088415442498e02338a11cc23909b213ac26e92bf163108e61fd947e84371b9c42592b683d3038c4a041ab83ee47ba0d1cac114c9068616c88f8827304e464f41359d4a04d20bac275298e09d4a678c7a82c352fc17e41359b8a3cf4728412bab0247e47074117821e0b748dc82db015a038c0f291e904a2001c09581ad269613ec27f9229156e119c0ab84af091e04d452582750dda045c54d4135865615341da9621114d045e1e38805048e09d408b885b0fce4e4406289b3178a1a94941412b821e0b748dc82db015a038c0f291e90256055c25781ad245207a49a590bf23e2119c0bc845306961be43568247045e113c151917b149655ac42d8bb2825702b408fc0e30491045e5c389a1167a1ddc5eb410f815a038c0f2837b128102b607180ad021e0a74071800703ca02b44a0833d0d8a01c48859229003e340c01b94e325dd043e07180ad1282007c0a181e5067a1b14123810f24920ae2087c0ad000e038c4a0810f1496001c07180ad1282043c1239351003e126c128859f030e1434118961504ea167c9728a4520523c948688fe9005e4e648dc90832879043e15f8624815b02b40ab82510b3e0b6c16e80e303ca48a49a5846701c6043cb0a863f1e4a11cc5d5410f81c6292a056c2db01c607949148247035a02b427f810f09620b749a58467093609442cf8187000e46e408b961508ba13a4244839b023e3bcc23d8fd6823f09d4a2e862b087a379c188811e822f045c08ac1151e060a247794117a64a51746ac86330c6a04e208ac28b05263f3a056c1e505ba038c9a582db2452119c128859f2372292c00396150136183c056410f81c65082078d4c30101038e08a811703f214bc296852b01e2075492391b9021e038c5e391990d664f4c8ed81a1025605440a68323238a2a8477f93cb04a21b5c8bd8cc513d1) (ReplayFast.packedGroup 6 0x3a8c848817b2016003c8d1852f04123f4c0be90eb03aa3d8414f82e126d21db43ac8f35029a388a104c6a505120b8c306831127ea061c5f4417ba122424c82186a502c63e642d5828f0cd605ec7e9818b8c1a3d349d6417ba12219ac821828f053209d20add08126e6214206ac47b031501a615e90931f6243447938e9103e201f40348f750646142c7f540699a121edc38287b50eae11ec1a0802904420114104865b220201a437f80a301a903ce93692f9237d02264d48254804b153c0a2935b00be00fc683910d1a3e0da400391b90072009414c806f04fa051c34e95cb243e107461384d9011203cc128954f0a0a0cf432986c5013a4bcc1f482b103b2032487c87f9021103ce037869d083a1364088807b04fa001c02f80f304aa23241a7958b27ae056ca0d83e916460ac490281d903f605ec70284a9093a0aec18a8cd482f708943b387650e6a1eb48ae94c322d23182079ce0b05e902262a7803f221a46e40128299028a01bc34e811106d2341c20e921f1a3e09f401c828126b6001c04480f31c16056ea6194cc81e70954464834f2b16493a044d025048e10f4a6190c907363dba012c54f028a00fc0038d1f23720a7413e8025091a02240ad825103da16bc0ae890706d603cc3088a3882b702242a7814523720a7401f8025091a347c2ec827d221a01bc01c800706d2341c9ad82551c1626a49f885e105ee09ac20a90d68113153c0a291b9053a00fc012848d1a3e176413e8d3900720da4683935b048e09cc122826b0daa1b1ca0d841508fa1412012c54f028a347c2ec91b9007e09f4886806f000e34e414e803926b60da4683831f2b061c6421a84550426091c12582150112237c012817b04d61364a618403010230cc78a82bb02b60c548d9426b8d660e2a044c03f0a9e341c8dc8145053a443468f8d3900de176438c803904fa0da4ac184550426085412380210ca6022413f836b1d7a03cc1868e05204d0856107826d22cd084e03780071a724a3c10a82130b5e09ac32984c71a42141407943ad87f60eb470390171d0e1a0c813923d012a3be429390228817112c003803500ee013c6d282bf28364a2a0c2c2bf06e644dc0c243b385820b7c34f4381ab6612842398f0c86c33c04144836086df2ce40fe8b8286c30a4c775435f925238ea1abc5c109e23412196c2391ef10ca63018562862f0d5c17cce8703223fea15dcbff058a3182158c45315010126024863719d506ae2e981aa854b1024088818483b716d430283290562102a0e3cf6b00d506ae37585fe833315342b491b913ce06aa029c01b00a606142044133a56a2ad2061c0c30886333c0cc8133038e2a1400389e10d120d7c0118247011e031439980a309b229320ccc13301862f140f5800713c2071c54281d9199205ac0cc8ccf059e0d7c011954f011e139c12382db018a300405181fd0c96031c3a387310e5e1e348c282a5050e066a0ccc0c3088504ce00389e1038e2a140ec8c6901862f1418281eb05960cb43d787fb0266076c6644133800e27840e38a8503b204cc63480c3178a0c140f582cb065a1ebc39a84e90dea4f64011927f0f660312099c1eb000e27840328c910332071c542800713c2138466484f30046030c5e281eb18d20b2c19f849b09b20764182832d0f5e1e943fd8ccf0a0204cc661419998d207ac0618f1d1789030e0618cc3199e07ac18b82c903323344140800713c2071c54281d9126e24e427a84a3057651a42ed825705ba30c4b0b867a81870c5c667819919a21b8c0f581c7150a001c4f0812f112a3244257836105ba07b4123918102ba0cf402f80f90d8a030ca3b802307660be21b0c1c7150a066466884f5199e07ac18b82c910a631a218bcc01062e06fc61881ed05b206646688ccf0502071c542800713c224dc49c8247067a1b142ed910b0936128c09b8cc2862f3004667819919a21b8c0e38a8518d20d841b794e9062e2524618436f833233441b081c7150a31a46678c010dc6001c4f081d9011e0dbc69b8c3086df36a43d488310f4e1e5c3d78749061219dc1b792b111e21aa48aa91770f1245221b0c1c709ea2a120cccda518d20d8460082d903310d8666781c7150a07ac16886e90f5e1e9400389e1070222541b088531992324424d84a309b213cc66181330045148e27992548a03128c46843818ff6071c0ed8a8486c3333c193833f057a381416681991789071e00381170a0231a2099c133038e107a1afcda5178a1acc27c8cc92a9e091c15e82db03d603146678c0103fa160c3fb878d2682536c618825723f9071e00389e10c8232e405283cf084a0db40e380730789071e09784970d9a0f9c291806f078904ce90a812f06c20d7c646868d150a4b2429184f502660e0466883e5038d160e376800713c2078428c941f09b22a142bec0e30359071e27c88cb038e154e8f684968a030c9c12a855301c6214c26c81ac89d327848b48cb8833307ac0038da513c231a40ef850104aa333c9d987af0f4e1fec3a487970bbe34dc6188da518d2001c4f081df03322a142748366833308d41408699126e24e42ca82fb200640142be85831f0616ac2e188131032444c4008741221e366413081988bbf4f4c36f960a8b2b05940b494371861156e07191d28aa7091c634850183d60b4466744fd8d6e1af42ff44c784aa4a34a8888768327)) (q (ReplayFast.packedGroup 6 0xc9472c435f81223a8a192cea3064a00bc0128dc12b46558c1d78eaf01223b142a092e510210c9601580251b810c465d68c211a6e5472187c08f11d10bd60958c9b05a22bf216bc5d1229d08de16b85ef2a3a0c3c6df812d057a156c003812b240a34dc18894c9046e0bd47ae916b04465502188c1f7276e083c29e820d03ea36fc1f08c270532478410a42f58256167ca6482370c1d0b5ea8e812d057a0c3c2ad80070256167c1c38d3705ae08ac4dd8c49188a293c4409063032e349216bc2d705ea0bec70a94d520c641447499065005214fc5aa430f80e25474003812b057a442c36a82bf006e232490242f98952031217acad705a2308a16bc9fb05a229a20e2c64903c2023c27980c7013a06dc0dc8437033612141e780d908d20714208412baa3a189c9db812d057a07dc477812b1a6e4fc443b910b253601c40ea855b02be0b5c24d809508b50b8e6bd8c8a8577529c66242b1804200548f141cf80e2073a14dccc509624092143c64b101509f623d84651e3d09ce13982891dde0d82139d5cf1e0509b612586de84d73cc423794fa849b11eca4c422586a2058a104c3171df1068e8658fad0e723f920bfc17f2b7506761cc92290a7506661f883f30a5a13da086c5030d761422082c66b010102ae0558456820716142c4808081bf3bd401140b581c6153c0128103007a001c4bd8b1f141607e414c80892cbe091c49f81ed0cb231045538ae3010253bc19e84a9063a028c0b48b250d8a44b494d812715a502260fc9533243e419c91b80b50111032e0ad80db005e00e406f810301224f4c04094c309361acc1b184d9007a153c68381f906d613e414082992a9e4a6c25793ff020a48dcabf81a31c0a392c17d80cb158504160ad802f01b600e43598d0709f2037c081809127a60204a61803d075e0d8c25793ff0a9e07e414c929b2a9e506c1b5842f0502126c70581eb000e1364345957f034615bc72582fb0cd6349457440df8d6600f408284f907f6152c1b592e3076233dc81a85990d92037c2a891db215242d48658f6f21820d0c2d4854503de3462081c0911ff603c467b905f0cda0202078ca450101037e1d88cf70a961acc9e992e3247a13e43649439164500e601c80c181be03042fa40df8182419201cc15b005e036c06f80390aee024407840398072040c08383b10d4a4142083c6a520c5040e86883b1215900e601e8039219643442a583bf26e20dac72183fb21723b1c014906500ea40ac699828f0cda1c7438d87930e4a0b5418492388073040c10486a50071040e1b6803d00be0f2c2a5836b020e040c3529056820f1a94749410386da017c1e580470d320e3c03f802926e20fec071806b0e2e445cac484b30a09037e0ad802f01b6037c35280df075e0eec1c7906320a20d0c2ab854f007a0dac82b85a9020603a47e34103a0c614fc0f9860d17aa468c52240df877643442a083af215a0ef472183bb1d8e00a406f40e9853203a206fd0d102a220449c4902a81b7558c0ad40c18d4e093202dc04f00b60f2a05ec1c911921002017c15b005e015e048803f80ae00948dc829902fa341c1fd8097017a00fc39c9014817b40ac39c8fbc812f02547fd4057a6b633dc8dc82810532015c12882630dbe084c0818097043a390c0608dea80af46e414c828126b633dc02b8107042602f47218deb1c2a03066fc8e3d0b5619b408640bd80ae33dc8dc8299020e084c3a5854b007a08740cc90651eae3e4474990510686011c05e87731032366442a823520c242c41b58124817b3a4c0148f9100fa35ac8dc82991f8e41947bf80f90e3e1ca4385806701b6037c05e80bf01821d3c12a9185046a341c6cc83fb22264db440988550339066667b91b90532015c0838213043a0a0436f8096821b1514352860d0c7220bc40a91ad07f64dc204bcf751e763d147b785ab0d4a15147a6860d0cda4eb202bd1b905320a049ad85f300ae04348158f851ff6025c7de410d8206043410e8e431bd6025c6fc410d9eea3cec04b8f448207385410e8f5680af33dc12591b90532152c01e8199181242c4092821300ae417c3368103191e0dac830405799ee46e414c8c09049642c494680570a9651d410985a30ad2419c0cc810d04d6432a086c5f305320a043528545021a204c40b881d044a3f94135c66d02065332112cf4d0c1a3eb4336863884274d6c2a5902b1f0a3fec7de9025075a1ce2104ce430d4a38520bec2131f0903d629e832501e900be0be815b041200ba109cfaf044637aa04ace150446418a01fcdf904463fa2017c03f0a9e00bc8158e430446084c868402f844a00bc135853f04463fec77c8f8508063a1c17c802b05361a94480901b0d060254813426b9e4a418c7d78ec50056064414d92990a8a1a9448090b7218a103c04a90cc805f39046e78e151bd60d7c6e0853f005e064414d86a5120238dc20780951c7d0996a8195011bba087c72042258a9e00fc109d12502bd0826048815a82fb00940ad417b8cc2199c335911a82b73a8c84990431f3205ec786802f0e9a05f47e9816325321a9414d908b02b624020bec17b1e1a1d34751802f1f32410c849828726d61dcc3a093c082f7424c7cc85ab20863a8c01d81630d4a05ec2f8924520160a0414c8fd326d60b8c3068f4d0ee21e744158785061e18e4163826482f700ec8498f992086) (q (ReplayFast.packedGroup 6 0x4e240404027a6a234dc9c494cc803b007400a90d1000202440ad8031049617cc01383ed029a055c7ba90cb08fe15641ce818c804f000400e80151f6201f483289a923ce0944868809102b6089400785f31c860e840138405082e061c7ba8651064648da013c015003a4344048815b1c860e8483289a923ce0944007800107f645ec01381f90a5a01a402480e30ca1009e048801d20ca056c112803b1e4e4fac23d82931d910076000809102b6103400a8225006217cc00e814d004e51247c88359227e451a013c40d006216ac1198bd8803b0004048815b081a00c400a85f3005a16ac7408bd90942055c12640158a9a005400e80272ac6332a013c0150be6000403a809102b610342f880270a8a49ec016807d0b5645247408bd910321284b0387291612360c78c402d9dc603547c8401d849615342f98001071e164c00e800f00ea024493d85f11716056c013840d17b2168c301860504a203d200ec24b002a164c2a68251003a491c14c89e7005a01648fa835100ae33dc131821300725292016c01d248e15342c9829920ce00544f380e3022200ec128810b21624a3455083a722760494a3891c7005a30dc01f836b01023104a99886120d500b607183bb00a610241f284c908be3574105401d802a057c1dd84af00b22e2c858928d14b20e9c00e91c7053a1a8414083bb02c6056c257854d005a0dec0ed80cf08362dea00ac24b002a053c30286030a9a05149328251252200942e28321006601bc2c981710d3a45ec20d802306fa14247834033802a49940a782990c0a180c2a68e5d004a560415d905f2322068a00ac605252249942a68145006e094c14e80150782036c0aa848b2b0e0dca00ac6050a9a0514932860308620a749488e5d006e00941298d392c360e04140816302b600b42459137002a31648bd8022805b17cc000838f0d42168c7738f2727d63b2200ac253091644dc15f92610b2e1a5413f400d8836008a000c02d1d8e39bc2d58e93000e3a1c00a8003013202d40068e5925ca217c352828f0a3e39ec415883303aa444c3de82e100020d32006c007016a02647498e6f1d8e3a1c00180151d8a150c019828d06b647ac76487b50f760034889881d0bba4b94181851e816b00540018351071e50fc054c8b3072502667498e6f1d8e026430c85ab1d0e000c00a8ec50a864b9423d86a5051e39640ea818b1cf500b6001802d08f611bc72c81511d8102661738002805b003c00a8ec5000639bc749802d05c2026475a80a905de0124191852d0a7216d47328145257a370414f865a815300b41708ec70b56000c00a8ec50a860fec6aa91ac81333b1c00186a5044d012655e8007001e0bbc191819907ee39a4730909527a24654367826904a900b676385ab03e2003c00180151d8a150c1a0885f1cf60c8c8af81d51cca3afc72c85590c16469c89c401580060d44016800f24f617c403a8e59002a005c23d80491d2639bc42f86a50b5639ec2e4827b04ee0fec8bd853929750126016927b1cb201241498e9280930a7c001802d24f639642f8801500ea003c1a880491cf60abc04c85250c163afc13a86210b920fec428917b0956363a04cc003005a49ec72c847b0be2009c03a8e931cde1a942d587091e7e0e3c750404988f64d82016c0490ad200b4054928e805b370404c8ebf1d0e00b472c8291000611ec2a480490ad215341a88aa1015242c45c58dab074e3abc29e961b072a168c7638e931d921a942e4861107f645ec2609600815309b4024ce65005a3964743854d000602d414f80a901b637040248afb1d5d036e2a68492815302d46d780031d0e00b472c8e65015239ec148854900663b0432f866d1b822f949328ebf026209bc8e340b59d0e00b472c8e650a9a02d46e080371cba3a4c06d860b1d7e000c7438e650152123473d40db9d5e001c148800308f6152401980db1d820f040aa8ec706e61a945ca8a0f1d8620ac41987070f7a16a48998eb507f6141a06dc3910c9902d60018e87005a39640548e7b0a9a087432f80991d823afc05a8eaf0ace0ed41c240b588f615241ca919719d502a6148940081333a1c0168e590522000c2a49513071e02d2024c21d072a0122016ce8700060d4406d8dc101323b0401685fd08ea3b0c1f58eaf015239943ae8e7b053216c2054d247053200b40018e8701323b0423a8ec306a217f42a686df015218141ba402d9d0e000c06d8dc1005a0a849238e93053239ec16988330f7a0d341c783950432302475742d380060ddc76342a180063a1c06d8dc1005a0d447328059043a011416987bf0e420a8403542d39d0e036c001835100b23704016834d05430e3c1ca8b671d5d026606d8dc1000615246c9846f0cda1eec40e924701320a6473d40db8006499472e814f05020a647578ec11cf60e44237866d0c7a0a8414f92571cc902d63f295d6800702d41af8ea3004a057c01c8ea301b600bc7638e93016a3b042a283251d0e19b414780251b820da431c8835105a1e5438282d3053e000c76283cb0746201473240039d260c94743802f051e02d4760866d1d4600946e0803901b63b1c2a283690c7220d43ca82d5064e20cc38f882b0fc6032c8838d330006111c75f80e328810da6306860b1cf63afc14c84c2864b30ec75140b59d460c942a791a31d460c9406580db19ee00e401780b4864b) (ReplayFast.packedGroup 6 0xaf4071838506e2026c1c3836502060cb21c3cf250526418a1c2c00f1ab10e06071815e850f0c6c143437f879e12e21bdc42b19b10dde2ae930086eb10ec03643739dee47446c54369982235221afc20f17a10d362c294d8867742ecab84333a06619ac33690d8836f43bc0db9254865f0edc98343218a1a0054364854d002a009c1e085631a721b7c1908325802a2ac2190c015004e0f042a685631cba34e421a926500f24d6c14e94c50ffa159419586df066633e419d910b09950c4600a8e3f00f2433217ac31d01461d42094d24310a216cc09442a58812052c09f80e30836108433284c90549001e003933685df001c23642e7800e1cf2171c00728990b86003928a84e3001c13842d5800e54f2169c0071e290b2e0038a38857f001c22442bb800e2bb215cc0070add0ace0038d72855f001c4a942a1800e202214fc007296d02ee00380ba8537001c4364291800e21aa146c007133109fe00389a084f7001c4c94277800e25ca137c00712dd09a6003896684c7001c4a54255800e25aa129c0071345093600389b68497001c4d74233800e25a2113c00712990896003897c843f001c4c84213800e260a105c00712fd0826003898483bf001c4df41db800e27420eac0071375068e00389d68333001c4b64193800e273a0c6c0071301062e00389e4830b001c4f1417d800e27020bdc007138d05c6003899c8277001c4ea4131800e2622095c007131d043e003894e8217001c4bd40f5800e26b2078c00713e103a600389a481b7001c4aa40d5800e257a067c00712a102d600389608167001c4ab40ad800e26aa055c00713d901de00389ee80e3001c4c6406d800e270a02bc0071391014e003895c809f001c4e5404d800e25d2025c00713d500ce00389c4804f00cc038803502ae46e40134041803a0e4a019c015006e01dc0208035000e22cc00e849b00da01c40198da5009608c401280ad0112179c027805329a20132029c089000e017c2c382e313a9013e003803502ae123a026c15b21563c947b9822506fe15849d7404b803a001c45980331b4a009405682e4806700dc03b804b000e22cc00e803502ae126c038825503ee21a4327802500660e4ca8e4035806e01dc025803509a6014c0fc852d0a5646e49328007057e44dc4598071009a013c08b865507265172027d2a529e211e422f8c7c809b00dc01a805303f214bc8dc9265000e22cc036825100ee012c0a982bd009a001c15f82df1b0e58a466280571902109c211832f0a763a5ca2e4035806e014c8dc926500ee013400388b300da01c400f89430166013c01a80ab27a60ae2027c01f009d02ce01b81f90a5646e49328071000e4a9423c86270411014e01b80770096013400388b300da01c4007801f003a014c12a81f710d22f9c01283932a3a0822029c00f003a007c00388b300a6013e9f8812b009d00d69328007116646e401a40ab800e3a5ca29856b161e576416787270d4a2e9a036c44b029e053400f814701c6001c09d803700e20a640fb956300ee0dcc159804b002a48142cf82550daa1b3c86385ed030a187c266806d083e0ff45638365205102a601d80e881330b2c1668080812f02740dc93a28113030c64d809714ce022462484a909de2ebc7b194330621022604480992a9e327204ccc9b0c56030a04bcc9b018612a404c8097067e312204cc09705ea312204bc10f0113025c15e80c3000e0b744e98c491936077c9d987af0ff6022469a8a668113001c4e981df27661ebc3fd80c301c60d2443d80891905025e5d680c30c66326a044c371193901d6003896280d3153cace40599ffe020202bc33f04a22e72027d2f3053500d61609452804f001c01391f5006a00542cf829d11660e4c839820916fa2abc1648274806b009c00382bf002a053c0a6803500ee013c02b801f04aa478c367923680af00d403b804f000e538c00a840b029a053c07180270b3e0e4ca618c9f14d2308c1818ffb1eae41947e3800b020d009e00382bf226e005401380e3029e053401a84810816538c0278007002a007c12a91e30daa442c2cf83932986547464f8c4b14d20c247fd4027800e0afc0ad805f002a009c23a84a102ae0554b02827d0c3a11542cf8489072600542cf847b1e4a3c8c33580ab1936559c4ea4027802a167c013404986720b7416d9268804f009c003805f002a030c02482bd118a0e4c57c8057048e0b6c65b405793a200540619641188e4f0c6444049800e530c0548c92804f001c459801d000e055c02f80150726009c123954f018602cc64a8c93264a0c742ea90d120521a6c0bd402789360054b2080268067005420340278186311c4e88c890de635ea00ec59f002b17cc0008015003a009c019802502b600c42068053004a01240ad4053804a094c1c780a880932f6429085ab1f5e3e14335858c80670054013801d049617cc00080332372056c02c8031081a36ac1c98bd90b563ebc0be858f1f4900ce00e80150066025c078403384a20004013801d002a092c2f98033005e05f41328351006210342d58dab07262f62019c01503ea382c0fb801d1352094c52c953301122b6417b4027803a00548158027202a00ca013c015003a4194815802727124b5a013c037003a005412582512056434470580272712020410f8f75009e064a013d06521a2009c7ba821f0067))))) (q (q (q (ReplayFast.packedGroup 6 0x941c782472a9e0ab421e86c300f2106cad84079804a00dc26a841f07fa0c3403c8333185a3d6a058c6c527a641ec328407382ae01cc1de80b1065e069caa78117248502c60aa8143095e053c0ab807307f60ef41e0838f0836108433284992a920344af8815b0002100c13e88d50f761ee440e881502260a04147906301623c0a089d1eb1e4e0804781407382ae00041de815b071e0e1c0d3823500e640ac27187b52226134a039c3b7070e069c98383bd0782126c1378073028601bc089845f05e608c2089d603158e0e8408981d084df0edc1c381a7260e0ef41e0849b00be0204137800102b610349c444d39b323e121c3d54f070d09be246826f1af62c0a1c3c3bd029e0e1a260c117034d126626093852aca14e4651400ba04e002c7b8436582be046448442f586ca02ea0d1cc9f0932068a13dc27b047d068e0d18089193e4eac3ff87b10de2078458092b519f6134c5ad40438de2507c3fc882321f21fcc3cb918f0ffe05ac27081e10baa0f6c05182f5047e46c49f6877f256a4d3ca0380430ab214fc03e44d3848e31320aec1e501c60572266cac9156634dc56d44c7955a4a7c4f944bf820607aa25dd307034d12e656b89fb05fe2aba00ac0150a1d0d7e00a835e895700543fe4089802a02221cbc015072d0dbe00a836e818700540614079802a01e20f5c01503d5128600a86168557005415541cf802a073a06bc01501ad124e00a86de821300540844219802a0862247c015189d0b8600a82e0891b005432c40cd802a0332245c0151c5d122600a93248457005411542cb802a0b2a243c015290d120600a86c886570054195447f802a546a23ec015159d11ee00a91ee88f300542cc4475802a1bf2239c015145111c600a8b9088db005461e4465802a2ce222dc01518bd05ee00a817a82e300540b840d5802a035222ac01514b5114e00a8bec8897005463b4449802a3062223c01518a9110e00a8c72886b00545bb40ab802a02aa03bc01500ed01c600a8070886300545f0442f802a2f5a215c015142d109e00a8a3a884700545a1441d802a335a20bc0151815103e00a88e2881700544724407802a31ba202c01515250fde00a8b5e87e7005465a43f1802a2eda1f6c01518f10fae00a8c0c87d3005466d43e5802a2f3a1f0d55f0df20b6c1d243bf84ea005406180c517822ad418e87d4875b15c402c43ab91ce3632180c30104e903ae2a39141106d02c6af38ffa80f701ec07580b0874f0904470427184e2134a1d1cecd02a2397a1d0c1d329aa34dc1be439d804e07a2136c26d2a9104d609a90de87371cec1be80948733294c53e909714f50bf627982fc872b11c41c540bb81420322042c08501750ad615a8804817b02f4479853328e10e4e04b87cf0889043608b810c87235614a408244800f0214003438b82b600947034387822e15b21c2c35107250dd636e83c6826b04d411195fc86cb010c022931e869707646a3432da132437c01142eb801e40920e9c01518ae582401181d32c190b5625d87f284f7011403e4261846a069a090c1210cfd01f62d5807d005201ac33f87170e36444c4008a9f04c21772136c08509a5074e0e993ab0ff2208c573869911fa23fc62a888323b2173c2e8862f0c46452a04bc2d5012e09ec00a8ba304da287c5ce84ef01e60f3ca36802f15590b561368a1f04f62e640478000851713bc92a41c5a5e224ba04bcb9b012e2e5c0e2801505164c1a0e2c275002a2e8c13d8b310baa09b450f81d91119025e16a8b9b012e2e7c25795290581025e1368a1f04ea069c05c85ef0c920e3c00a8ba304f6180425187f70fe61fe43f487eb10462ab48ec88830b9e07145cc87150866025c0178ba1079e0cec9428690838b00545d1827b0c021fe487c87f50fae46143fb87e90946023c17581c485ab09d416a84a917390b5613d826d143e076413a801517460b54187cb3b20121afc8a842d5802a2e8c2c38aac80070d4c001426d85aa09b408f8b9685ab09b45cb82d5093612bc13a8b9d0dda146c3f987eb0c562e9c5e3830f09b62e82187c0e303ca2f1c91494a084db09ec187826d00ca2ab2187c035071e038c0f2849b2a424862136c01504f60b541368b9b17460cec0518b31155a538498a42eb85162e5c1b68ba304f60b541758b9b06f22e7c174827485d712fc69642e98946192424381b906ed0a2e5d18aad0b1209ec5d1836d0de20b5455680651f560eaa136c26d1af609ea136c6ed04e909761ba803284b738d428c425183ca539a0e7c38f039d07060ec830e817b070405e41a7802a2f420bbc2510b3d05961458efa82c321bcb24413983b61fb4623404b801e005407181e506562f441a586fd0a9a09b4a8d934b0b2100d61c7804b01c600d4a10409b81c6096a025c04b071e00542cf849b057a038c066838680970e3c02580150b3e126c00782bd04ea038c1b881ad09b2570ca5a83630b0a183a025c38f002a167c1c7804b071e003c00a82bd03ca038c914934902ea4b14196816101ca18b416a404b801e026c00a82bd06ca012c09c90628097012c115906280970b9c13a81e501c6457419f88530f5e1e9c24d84d909be1cd43cb825b034e4afc02f816502ee335c02589470f66489c61c81030a6220a434382e905d617442de825d229d0d9604d858b20c50cb663c85f7009d026e00a81eb001e) (ReplayFast.packedGroup 6 0x1fb455e95d90ae104760a084d90d662eec13f8bc3023a0f3c1ef8467177d034605d80d109b213ac26d82610302060e3998689176a4664513418184c2034427680bb02f32eec5168a91178505c6254827481a308d40d380bb01a2045c08740d182821bc40f091bf256a045c4f940bb81a209d2030c06101750376277815d0c5e05e2068c1dd028213bc8d787f9104603742ba90970e22034404b40dd828213bc0ae862b0c5e03720aec5790ba2504206ec1dd028213bc8d780dd07f605740b888a1113e05e627786230cd63414a0885cf229505c615e87ff0f621fe4411814119f6476444180970ba2173c31586230c5e05c48a5954f11d505c6aa788ec82bb12a40ee814109de46bc3fc88230fee20ec0ae81c30ae905760a084a903ba0c3c2c3815d02e20394450889f0df203740a08a2b1572010c2cd4171828207742548171061e161ca2741718c5609fa0aec4a9175e025a06ec4a902e2025c5d7817102ba12a427780972bb20af40c381410de2580c160824f0aea04b475e808f2a4606f406e81b682e3057437c8187295d05762548171175e057404b417182ba025caec944e82bb13bc0ee8141235e1fe441182470c562afc3888b3c82ab192c164858728c9051e2d386750cf2452a0a2c4af2a51050e51584f92469050613a86ed0286025c0b881eb022e07b4239824708ca028c3918145085e1be4aa782db1e260dbc0a0855f02a608ec2d6814682a7023c291414782e200bc7ba91432a6a00c414541418286025c13a811708e61df43fd8140828b05c40a18097048e1194051811708e6103c20592fd115a4adc3f9847107e21fac55e83e523724a141e7841a828709d40a187ff0f6233ec0f5414384ea234425480c2828334d40614129895a0d3208ec4fb02f206b426884c3083d046e097815c8227174c441890f103e087444d40ffa61e1292077c00b1c0d0346123822481630de42674085a3b61a1435640278016009a03cd063002a3c0a037c58b097d0046173801118f6069452e92fd09ea1fcc3fa8797230a2af460d94cd0e8a19dc23188f104ea00de12b80f902cd0046008802589f21aca008c1d300222f1c52e8025005b060c75e402588961bc402b8c1b183a21d2008c01103522972008c1d318d60a0455e8c1b09d6015c047844b05ce46bc3fa81690de243bc07f80fd07b61fe441190f90fae1fdc3f484b3121a242c06384b5038206e404f80a100be318438186ff0e1600443e187b50ee600942df85bb1b2e0f74208835106a6544c6ca8c4b005a17fc2bb93e7090631c41bc84af079100b63f987970fee1fa4486890b08961afc35e85d1090a0bb43aa8c7104be0de42578d8717dd00968d787f50fae49742e783dd082500662ea88dc801b101405a831514f9002e005800d003201cc69c811f004a017c1c780372b4212acaf880c3298600040ad8185150e023430893eb06b6136401687b50efe50aa01bc00b001a0064039811f0186009402f832107860db4a618185150e0d2c65d401982a601cc08f80370be2003c15e800d0186002c02f801900de091c2d780c51ab2175403c9063045a1d843b1918f0f16208404288590bf21a946024085818617540c29577180501e60618587030a300c54381d917b501be039811f018606748318d590b0e31ac669929f150d006600c8073028a14ac01b85f1004a4f4c8e2806f00f20c8c1cb93ce80f301bc0398019001e0af400593d3238a1acc26c8a4b072501be00c807327a64714a0d800f001a002c123833907c21ab43398a4b077d00660a9814100de0514297852b001e00dc81680ef1542006403c93d328361aec9e54079803201cc08f800b004a01e49bf8247006e054c0378141028a14bc07781c900e6047c0078025023609b4042844d025101e60a2852b006e054c03781410a5e03bc550800f205a01cc01285f1072e0b7c22c83c2803300dc0a9806f0282051429780ef08a2115c0108073028a14ac550800f274a072401b85f1004a0b7c123871304e100360058025006e01cc29b8edf001a0514007852b0a5e01bc08f814102a603bc0e48aa10032114422b93a500420ecc1238505054609c200cc00b00e600945c28edf0c3200340078037028a14bc08f852b00de05040a980ef1542321400c802100f20b6c61588e080f301cc76f8537023e0ecc19c892526fd006601281450a562a8476d80371dbe14bc2f8826b0c32003c5c2962911924e940d38339124a356418085870c660dba006c00b00e600340128b8500be0e541478edf1ece059c932938304d50036039811f00de002c01b8d39004a3b7c30c8b85236e0c7c00681f7205a02c494d400d8b5e069c76f91b7041e176429b81f9053a4edc10a937307561422005c14d028e038c03780a9004a00dc039805f071e487c00582a724ca047493a835d003257c4073852b0a5a2a848fa800d00f2091c73083ad05820fe41fa838b0c26172c1fd8355018614ec3da90631f0640147fe857b039901e61ae8aab057d0036054814d23ea038c01b811d01ce01bc153801900e6051c012838f001a553c19e86c300f2135c282400d80e60b043098e830019002e0378037029a01cc06881a723ee0d3c0c0869d015207dcaf180e3004a017c1c781130a062a0c7968fe700160c42089c06f0d3a009420d40d180de1a7403980a9006e487c0a6814701c6)) (q (ReplayFast.packedGroup 6 0x366224814102d213e42238153033606e436c40d182f612a49d587f70c560fb43fc90f90fd203bc16c845303ce110c81b84f903a5020e021844b0dda18cc04b84ef02f612a49d587f30fd61f643cb84af01a20af423e8daf289604dc89d81451b0e44bc224823504ae116c1b6843928b2029421284290d7a54b40a9808281a3010c257844b09520baa050c4a9285234d2023d1190495010e050804303c2034404b8003059e08ac02381e1059e039431980c2808f011c04440a1808608ac00e8003089600446258c7500ca02840e984dd005e434420684b48143312c115804301a2025c00181e108961bc455480652ad22d4463085ef017202840f280e3003a0dc4914817520c50286630801118ea112c37881e112162974603941f2a4624b425a94111a0a1fdc3fa80a1011a1af42e787cb230a2f2c49783cf01ee10dc07d844106da0c2c07583a881a3010c115800301a2391406c844b0022242c6258a5d0de255a45548c75180e01945a88c61283e24b425a94111a0a548c2f780b90fee028404f808d0d7a1f2c5e5892f079e03dc1ec84370882445c1b687b5106e0ea206cc0d11c8a010c11580d9171202241878b47046e2d2a06cc0430006019400e91fb095a0db49d587f70f960e14a2840d381461c8a068c04303c208ac05f82bd006a0224625804797120c3a021c1d500ae011c0218035017f009c52c404382f6075425680031c8a40243fb87f30fea1fe441d87eb230a20c4411815520b203a41058d3701a21acc02184d9017e00ca021c1d509f2074c021817c81a3092c06d817b0de20a6c02782b3055e034205fd3b71a6e092c94b83cf0b6e4f4cb05820f03ee14f2023c05703aa05ec115801d0006025c167804700ae025c16781d5006a40a2023ce4501c9010e1a9802e8057009c1e64025881a00ba001c00309b206042be89f8800707ac12a91bf0fe61fac01289f9000600ac1b192e101c62b541b88ae7178e2bbca489296805705c457a4003804a27e40f58255237e1fe441187f30fb203e40158ae901e60f3c0238af50f9a07ac12a91bf004a00ac57480f3014a010c3fc90f903c2000c1c78922808f09540f5837125122b9c1e88aee8057010c1b6802513f207ac12a91bf0fe61fac01581a725c21ad456a83cf252e2f1c577404381f200944fc81eb04aa46fc3f987eb0fb234b4574802b034e4b8456a9627128a2bba015c02b01f2009413c89f8805700944fc81e501f207ac12a91bf0fee1fa405f800306e24d2c9148207034e010c88e8b72804b02fc0c380472a6600ac57780d3004a074a069c18705760002021c0032ade4c1c82a836d042100ae0238ad503d609548df87f30fd64a5c1e79459017e0c0c3fc882300060e3c04086eb115222ac0ae8043153a00ac2198aeb15d2267c21f933507aa175a015c8a903d6000c1c782551156011c56a91bf0fe61fac94b945902d21fd48c280810dd6548c0a9819b07a600ac05080d90cfd011e0f58255237e1fe441190f90fea4614001838f01021bac45488ab0d962af454e8aef02ba05ac0238ae70382548c0a9819b15d202840e2802b0cf219f427e857f2719011e0f582550102057455e8aef237e1fe441188a911560fec02386bd0cea19e433e84fd0bae4722023c1eb04aa02040ae8abd15de22ac45486cb153a46fc3fc882321f20784001838f0dd624bc5e583cf08662ba405285d31afe06ac995916907ae0f54023857f011a03849be40bf83d609540f08003071e020437588a91156034c56a8abd15de05e48df87f30fea46140c189f9196605ac68b808d0116009c70a8d6b017d060e0698ad501024b84a958af482f3034c56a8abd15de138426f89f925c22bd2069c17913f206040f580810dd609540bc89f902d20c640f08003071e22a445591bf118e49cc3f9808d011602fc0138e14817f02fc38780d31b4505e612a81e103d6060c11c91af0fe61fd44188d2b15ea038c78187eb030a05e208fc4af023d06160d48aeb15de11a4a2c418383a605c48cc8af4830313bc5754003800605e604b80810c662baa001c1eb01022b9412a81e10006039415e839c80070204115825503d62b940b889f9115222ac57581792972037415d800282f30204115801d0c96198456182d9205105c6a95808082cf0de425d41418886030c2038d1d089104ce0138dde820b0924082411d9cc20e42087c02704c904160b380968177418c04a8104800f10b40034037a5fa1fd48c287f30f2e13d43a28dad11e200dc04bc0bb051a025c0d380bb0282047413a810f2a9e0b6c5c087771569043e08780bb1791047604b80bb0189043e04b80bb018a045c08e81410baa27cc0878827110609d208ec1e1028202ec378813325f9043e3fd92fd021d025e1238096821f02ec5124097821e4acc08784d9012e4afc5e1409784ea050404b810f03c204742c395d910c620a49a192c50d462f340d1956f177d04762638abe821f02ec0a091bf0ffe1ec4123809710e2576455a40d18cee03440cf86a922ca45543238645229d03463cb86f1033e36b4354934d22ca18a430682d6817702ec0688097023a214c15e802703d102ee05d80d1012e04740a0810f03c646bc3ff87b110e257644f940d181a202ec08b82471419047605d84d909da13ac26d811d030605e208ec17109b613b405d8141012e04740878a2729aa) (q (ReplayFast.packedGroup 6 0x142021c38f003a003c0379063009e0094021405381ca18b40ee8a0a809f009c02b8097009e009400780530c66077407280c280a7091c029842b01a60352029c0e50366078411385d50362555407f80cf03f656dc0294057809e0094007806f071e00746d282dd207a3834032906300ae1a9403a405783ba039403b862b0185013e1c782bd003e003c02782cf012e015c01382bd071e12c403082992275018615e838f003a091cab1826508d6073a02bc04f004e0af40f6838f003a0a0c8f0824708020992028c1eb00de015c1778b4726520144351925a80af07ac03785a5025217540838051848e2a9a027c38f057a0094007806f003a418c021c01f2a9e126c0f5806f1882091c021810b168e2a9a021c1eb00671a940944025822e0e3c0718035004e0942007c00f0086009424d838f006a046c6624025801e00940818032804b010c012800f09360e3c662812f009e542430c849527ae124436a86570239013e1c7801d20c5011ea668abd1a6e2a3c42980a7058a0c246074043848e009600781a7022e02040128043086a02ac202806503b2028c064872d21f2463c3fc851902121ae4aa7855f05b607f420b4043804a020408186f1094e010c05a8a1903c255a2021c0472821009604080250067129c06140258de2129c2888025016a55a450c40258de2136427084f5004a55a4062402581e200461508732801f02041c7801d0022069c01281030066010c0278081004a040ca0881dd0a2a1af42e685d511f61fcc3fc812b0fd643e4032800f206e0cec1b68b61013a10dc0dd83cf22e62dd2027d063004a010c0c784ef29e6011e2ea80c4808702d45a38a18806700442604025886a02ac051806503c2032487c87f90942145437c84d90d621a2420e84dd09c20fcc8cc840480230204012824700060cfcaec82c529aa004420b84051a6e0bec2364025871e00cc040801d004a0af4123810f0102000c16295d9002207ec001810301024024a6a87f70ec6010c0568d3705a5010e03282288067091c1734025867e091c001401983d64c2404040118006026404b82bd017d003e0329314801351b40174005801e025a001c0830de2010c00180050022242c486805705ce31ac63a84db237e1fcc95a87d90fd62d4400485810af60064096802518e2480c21d849d183606d41b6803318c202e435a916d079e3b8452e40338876136c8df87f921f2018441187f30fd61f643789169265603cc1e8933500c601fc0a384e5097a05bca01402580ae12bc0a28d87177a318200cc0030106010c0028c6b05ce1bc402b801118ea136c8df92b516a200242bd85810ff2208c3f987d90fee1fa4486890b17de0c6c0128c71025e12bc00c8c610ba634b41e8836d092e4cd40a383348033059c021400980ae004463a84db237e1fe441187f30fd61fdc3f48d2509fa318405c800917de00646388025893a079a00ccea90162014421c837e8013004463a812d028a31c490184e5183645b452e40058106010c0018587000a05f425480250a261fdc41d862b009e002401985a50952055407485870de21afc2e9867103be0b3c0a2809700da34dc0234009800a000c041817d0952009428987f910461c4410587f71076055407487f5230a1fcc3cb876300320a4414d858700860e3c5e3802d1c8a036c1258123012e0b64a7994d909fa05742e785bf0c464f4cacd87552536442c38b877504ae07ec107952d221e00240338228804b13b427784db009e036c5e380328033020c0e9801903be174c0be84a90006161c2d2401982fa12a402184bb02ce069c1b6806d24fe00cc12e84db2725001604180030b0e010c01281d3013e001452a80d718da13d497e80191a4a1fcc0628c5b0fd610cc93f83cf250a319a06bc0830006161c02180d70936128c632812f02ce316c0528d2522fe13641b6855281af07842c39571061e19745a387f3059e381462d80c50fd6025c69b81430866305ca9380d6800b161c1c784a92ae22cec3fc85cf0ba218ac31786231046476406c914b000a450c01740d9868200ba04fc1d30b0e027c254957116761fe42e785d10c5618bc31188232332476448989112295027e0f280e303c21bc41b8922918da305c04f85191a4a1fcc95a8c5b0fd60314219927f01af0f3c94b8c66813f136426f92bf18cd00961fd802509d643b462984f3178e2952012c3fb03c2020c0018587235e34143fb87f90b7e17042dd87e921f2018401280030106161c6828d2503c2010c04f9343061e12a406b8c5b0546319204fc083000612d402f86f100860af4167809701c2027c24d84a902be036452a40e1857a296204fc587059e0b2415e84b500c6017c3789255013e501c2e886bf1a0a03bc0db80e101ae244c488862301fa4822077c587280e174469281e1071e0e644458a551462188c0a2892b05d2295a070d255037206dc07c815f020a1acc25783891a0e140c25981cb0772526a06cc0f9036d03460f082fc810703440418455023e010a068c08308aa05ec0f080d125c22f1c0a040d18896030c31583ec8107000c021844b0dda030c04180d108fa101c32480c30c66025c277817b09524eac3fa91850fee1fa40f0862b07da34dc06c86b281a3101c32480c30c66025c277817b09524eac3fa91850fee20ec3c687e903c218ac1f686b301a2350c99384531a6e) (ReplayFast.packedGroup 6 0x12bc062949f08fe17c420d84212be60e9400b839f04e5006e01384810042069c0f6801b252614742ce80c4803700640d382dd248d00660d381ed008600640108053003a009401383652306006c1f18614804b069c0f6833d0d860064240801d008601cc012828300a90096010802508410156082946b23c20bdc26540538032069c0f6804f00a6001c082802702b2120497a4053804e0064923815e8033014c00c8055034e007c00591b90799015602b8097034e553c007805480af001c0d381ed007a01cc8f080c5020a10040d791b9161501565ac862d16b500660138019034e553c08b803d1b6a015c0af849b1b6a01547038ef92a2e06442158a1b044e2864ab886a51ab5015e14c803900ab04cc6eb80950b5636648898813235900660d381ed001e014caa78117007a4d4410b84010a6a46ec8f08009018a00fc5ac818d0a52006201fd4ef23a200fc77a909904460dca006c631001a3efc7c487392075014e0d381ed025a013c19e86c5056e009c14c8282809f013c0138282809f001c8ac8331022e0a52021c03d034e084c26080b703b22d8406283f70b0e084c254830f059e18ac04b8da516c500f60d380c5007a3694040862b154d00f627f80968043152c23d86092ac60eec1d8935b009e4944a0580212b9646e2010d35b2ac60eec304854b08f60ca423c92510656193c90a91bb0702013c01e848107620d4401080432a9e07b419e90950996249c91e836b07ce0fec1868053005e2c8a029cff120d6436c39c8fb2809f1824ab183bb0d2d010e15881a68083030c5a3818a801301040048031029e001c24d80e302320444ad885031b4a2af40d388c908121f241cd917901950106004800700663694ad8403389b2126c02140098062053c003849b07f6038c0a88033007602a40fb8111008200e405e8409009e14142648008809f13646d28043888a000a020c013000e04440a5813f03ee02a401d803302a2038c018814f012a010402991f5116e010c26c8505157a1184027405380361364afa80bd07fe1a4c2828abd098a13242308c271b42013e0018247067a1b84006c04f001a0b2421380cf062a28da027c49b009e0c0c02882c907d203c4669930316f101461f58c0501ea4c0c5a2404f83ba145c3f9918f009e0b241298b3f0862044c5ef404f947a2d24126846d25be43da020c0070222052c0fb80a9007600cc0a880e3029e136424d80f9120a487c02080bd0ca6102428280871b4a309c00180a705a20b1424f8be280873694a0d82e0808300cc0a8814f0062099201cce072a2e00e4110903d1f821ce47c540399ea23d0439c8f368067004c00381110232052c09f81510062053c054803308360f1c0eb837b120a316402a9237054900ce003801302a2038c0fb80a90102123425781190062136424d8351075e1054092807b0066000452280cb164a282c5698b150216062418d8127014a44b2019c351007100c60a8802589261204054800703ee123c01d8013076a33dc1c7814f0502038c08884af23a2527c23f82e11b4a043428283fb0966056c000816300620d643da87e300463ef460a93c52045008e0b1815b00620d643dc87bb103a1efc3908025004638547ab821d038d00967218f75043a07fa011c81502b600c454f838302e5004e0078013003a054426c800701c6052c08c81111b4a1424282833d0d8e091c04480230332076c09d80b30b0e267c0c9893b0e29008e0d180890032020464992d516b100660d180890032161c1724019820e3412009c4d9000e126c0d38003046e1112003c007008200940a880330032004c29585330a6a15cc3278ad120e6025a003c041004a072401180e322b60a9c0198019095e106c216800709323164a8782472326172c23a4041804a072401180e322b60a9c00c8041095e3ac421693790719010601280e3054e0064020842d26f25652020c0250392038c7588022804b052c07184768047038c0198019029e025c0a8814b00460ed42108851016e00040128305032e074c71f9027219a553c1118a40804b009435740238066108442880e302a2025c05b8023001e13bc8308ba90616553c0d140338aaa00660a780192372491c1e3402d8006026419f401980d200640a58151004b038c8ad803b015211dc90f8241154236449154019808202a4923802502a2053c07181a72a9e24fc53580190df50096923814f02a2091c8fa80e30076009417893cd0392039c02e4025812e02bc12c80199c36418a009c1952901003e00780430006004c16892c48027010c0018025001e004c00c80970132013a00cc013071e07ac0218025001e01bc00e801920c654cc55e8a050066000ca5292c48033004c1c7800f00860094037801d1a6e54cc8314013871e07ac0218003034e0094722800f00de007400c82cd058e19b404b86b320c61364872888d0fe61af42e987eb005a27fc00989f4805b000c1668097058e069c17d84cd0026547c7c3802d079e221c5664013a8364f4c15e910b00260d7c9db81f503ee068429e83ef075500661c793b329fa0062027c1eb00a6025a021c04f091a0094007806f071e0074021833905b60b74028805700c3025c08a941b2abe0e9202bc38f003a003c012804f091a01bc831804305b60b7402880970672054414493d3124a506c0428297238a51ec7f94051895a)))) (q (q (ReplayFast.packedGroup 6 0x69c97381f503ee07a4257801b04864b1c69b820d06be4edc29e8035007600cc1be83ab10a2325ca3e403b812a3d74583402f8006392c18494a505a2011a016c02b00e600548f081a725ce07d40fb81e900360d4468383fb005e00b49db963b006b083410a8104805b000c04082c703d6392c15c8e05114a228c94f80dc805700b4015403380061184a99402d802a009c8dd815f06a20d9c00d91b905320bc406580bb005e54ca00dc02d002a0e3c019849b003646e418b403380160f348dc802d805a00ac24d833f000500b61a8802d0066126c00a80090cf61acc0178f4e8067005400591bb24a200b4088811903d2069c683829907f63b7417883cb00660c9401c941b2a660162019c05b056900b600a800b02be04141c48402805302640014015804e003c0148117000a0a0401482db045e00b419c80250066001c03c82db0502506caaf806105120f8425c801500ae3b5a019c029000a0a0416d822f005a1a64012809101120ce401980f9027a468c49293d32abe14bc8ed8495006a12e466293e90076122c2c382ff184500ee1d1909f1c9a54647da4035a0c6113c24440338052001414082db004a0cdc28e91c1252601746628c80805b0014012802c805300a401a8025000a0af404480e30502000c04d849b019a418c18381a306e204e41a4948e8053003c0148149000a0a041538025005a00ec0548477034e0b7c9e983a6805b0a04a2e4029801e009400282bd01120a0401491c1093604e406690630c661b42014c28100523af405780788053000c77e81a320c64a7c2454025804e00b408b800500a600b401282db01220a04003849b006601341c4885b048e0064165802906160104a0d83e08083030c020858719a500b60028053093600b202ec0ed0c3500a6af8838f000a38548318dbb1ebe05fc6f195bb0052024c41281f10b560d0407587b50af6171a026c115009a0a241498e6300af08846e5404d9c2a088476c404580060a0418383052912121c14f856b0b0e3984a048a7e80870bdc36783248067010c0298045057a00ca021c043008b02441ba40438646001402982810122001c24d82bd05021acc08a8c2506d24e2cb1b80c2807b069c0078236806f091c00c4025848e004608b838f003207ac00886f1004a00dc1318a0b10fe21f44fa81e1010200f44fb8c4104b500f632581e10baa248405186f1063a19dc9a686c122361684423872d0ef615fc2bc879b27da00f406440378022009400c81dd03d61bc42ea8117063a02040218117009a07740f585d5071e028c02b84f525fa00dc8e48d310efe1fcc2dc808d008a01ac8c787171d0a08f202bc1eb07b6028c0f781dd0de217541c7831d11862b4c32582050406015c3f987f9231e1e5c40390f9104608f427e93ed01924d3c2bf807c80af07ac62091be809b07740f585d5071e0134051855f0ef21df48c7878d0ff61cd440f957125fa4fb406487e10cde198c46188c115a6022c04682a905ea0482026c1eb0de2175418e804382160bbc134864b00861fcc9a68807046619d455e804c804b07ac37880190baa045c0f6831d05b6015c0df833d01021b14b0581fb1b5651dc01281dd00ba042c177823304ee05b433b8649248101760f585d50abe1df43fd92fd0c022c92012c1eb0baa009202bc2db009d00961318a030abe49c43004011aa9e0b6c24680810df200640f585d5022e0c74012826304d20774325801100861fcc40386730d59004626c84e10021010e8d781ea804b553c16d82bd091a020434c81eb022e00640518737008600941a18347068a21fc95083db116a22c40a188b909c20b54a0f404383d607bc0f988a3047e1e3ca6d402583d6553c16d848d01021be400c85d5022e009402b80432566472202bc1eb03c2028c04085d5018e0ddc69887350952136456587330ce60a1a021c38f2566028c2ea91bf280e1dfc3f9853f0af2463c3cb803d84f646c2012c3fb295d006600c803c803740940038ef88033069c00d8019004a10d409585c106ae045c50c821b2a46023c04b822305ba3a32012c025003604aa012c01b034e00946d280970086045c50c4043803610d4378801909e6023c0db8101018900965bc801b8032010c2c3805706ae006c03186eb00be069c08b80251436023c27981532c1e34148df81b703721afc2df87f701f21e341418b45059236040508164804b069c021858700ae078401240578032003c0d3818d022e015a021c01900e2069c08b842b011e006c02f86ed03c213cc0a98519036e06e43fb80f90f1a0a0c211864b05920a1405080c48037069c00c801b00e21bb406881170855006e2c3801b034e045c00c804300af089c0ee960f09e6174c8d782090ff2208c2fd85c1043e553c15e9343054604c2021c019034e045c0f0952306ae286c012d54f057a0be4187401b8032069c007811701120634a918a108033069c00c82dd001e025c00d8025029a0544021805381220f32021cb590c660312012c0c5034e006416e809705b6009402181af1902024423783608087024476f40258032024401e801902ae031400d81a705ba025c007833905b607b408b8043045e216c7b3811500a612bc01285350a5e0aac22e924280a72d642c38088804b11448e384191456490c171401b834e006416e809706720b6c08b8043004205dc240801b02a2) (ReplayFast.packedGroup 4 0x11fc98b801704c20c945d281c91d7a2af400c8505061a4182003c05b01c6009c004805b000e0112004c01b004a016c19381ed007600dc008833d0d8a1b1c004910b005e00cc0068039012a04cc6eb86a50a8a1ce4133881b0f460c4c02881fd1e8e088c6ec400d87f648f408681348013006c01281ed067a1b1c36286e1006e0044a77805b005600b401d805d005e00cc49f80471e16010c29a91bb23a2126c004805f07f6336401f800d00ae13d4020405fa47a0cb409a822301bd017600d8037004a07b419e86c50022016c01d8033008e3c2c02185352376126c004867b007e010202dc027003600940f680372aa64784021801b006e099400840458db60f3200cc0450031004611a8010809f0a0411a804e80a308d4028400d846a0032003c281000d00f601e809680b30064973809680af08d416540538502491a026c2810585011ea028096808708d4200403b9b4a025a01ac245003100ce14c8096805f07dc04b402d8222025a015c119012d006e00d802b0052025a015c015005601cc0f4849b003607dc0d392e7005a04fc00480a908121acc01789352bc6021cae5402f8006392c702802f242d00b600a802b00e6069c973800303ee07a424d801b23c200b41928869008605847258e05242e506c019402d805a00ac039801523c2)) (q (ReplayFast.packedGroup 3 0x1dac0299261020a005c94a4009804e0014000800f007a553c00f81a30da6004c0604007812a0b92002c015003a0006013800b0002014c0034001801200dc00c8007000a12040058021071e07b4016801129de471c24984ab0ace003401180008033001c0108005001200dc25585670902002caa7802d242a00448e383c5093600c433d8d8b008100368b5821d096d002e00384810012001400381ed05060cf436180548013002c003800509260024029847f04c2482c01a4009800a001c249847f064a098402c4005800e49ec002876b08fe005c004804914950026003804b000a001c15e95e106561204249854d0ed6) (q (ReplayFast.packedGroup 1 0xe000801d004e00140f48007000640a42458d0d0911001e0138005000207a4004800b001e00a4aa78037009e001c02682cf11a5002e2a693a90432) (ReplayFast.packedGroup 0 0x3c0008027000a001c001954f003e068c36980130cf5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31274 : (runProg 6 (evenMask 217) (s31274,get4 s31274 0) p31274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h40 h48 h58 h76 h82 h84 h86 h88 h104 h106 h124
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u94 := (R u88 (R u86 (R u82 Z1113 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s31274 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,(R Z7639 u94 94),(R u1 Z4 1)⟩,⟨Z926,(R (R Z5066 u84 84) u106 106),Z926,Z926⟩,⟨Z1931,(R Z5635 u106 106),Z1931,Z1931⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6818 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4124 u84 84),(R (R Z7741 u40 40) u104 104),(R u1 Z211 1)⟩,⟨Z1288,(R Z5172 u106 106),Z1288,Z1288⟩,⟨(R Z2210 u47 47),Z5756,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u63 Z3140 63),(R (R Z6971 u70 70) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z478,Z4520,Z478,Z478⟩,⟨Z1507,(R Z5276 u84 84),Z1507,Z1507⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6082 u70 70),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3318,(R Z7118 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z659 79),Z4803,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1800,(R Z5514 u106 106),Z1800,Z1800⟩,⟨Z2660,(R (R Z6544 u40 40) u104 104),Z2660,Z2660⟩,⟨Z3553,(R (R Z7421 u85 85) u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3828,(R Z7665 u118 118),(R u65 Z28 65)⟩,⟨Z980,Z5105,Z980,Z980⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z5669,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u58 Z2966 58),Z6840,(R u58 Z2966 58),(R u58 Z2966 58)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4199 u84 84),(R Z7761 u118 118),(R u15 Z305 15)⟩,⟨Z1343,(R Z5214 u84 84),Z1343,Z1343⟩,⟨(R u48 Z2247 48),(R Z5789 u106 106),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u58 Z3190 58),(R Z6993 u70 70),(R u58 Z3190 58),(R u58 Z3190 58)⟩⟩,⟨⟨(R u15 Z524 15),Z4600,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5300 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2514 49),(R Z6286 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3359,(R (R Z7153 u40 40) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z704,Z4825,Z704,Z704⟩,⟨Z1834,Z5537,Z1834,Z1834⟩,⟨(R (R Z2699 u84 84) u124 124),(R (R Z6642 u40 40) u104 104),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3602,(R Z7450 u85 85),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z88,Z3864,(R Z7689 u94 94),Z88⟩,⟨(R u88 Z1161 88),Z5127,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2090,(R Z5707 u124 124),Z2090,Z2090⟩,⟨(R u58 Z2991 58),(R (R Z6866 u40 40) u104 104),(R u58 Z2991 58),(R u58 Z2991 58)⟩⟩,⟨⟨Z364,(R Z4249 u84 84),(R (R Z7818 u40 40) u104 104),Z364⟩,⟨Z1396,(R Z5235 u84 84),Z1396,Z1396⟩,⟨Z2326,(R Z5838 u106 106),Z2326,Z2326⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R (R Z7017 u40 40) u70 70) u104 104),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u76 Z599 76),Z4684,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5436 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u58 (R u49 Z2543 49) 58),(R Z6405 u94 94),(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨Z3418,Z7320,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z744 79),(R Z4852 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1864,(R Z5566 u106 106),Z1864,Z1864⟩,⟨Z2767,(R (R (R Z6724 u40 40) u70 70) u104 104),Z2767,Z2767⟩,⟨Z3642,Z7575,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z147,Z3980,(R (R (R Z7714 u40 40) u94 94) u104 104),Z147⟩,⟨Z1254,Z5148,Z1254,Z1254⟩,⟨Z2141,(R Z5730 u124 124),Z2141,Z2141⟩,⟨(R u58 Z3075 58),(R Z6920 u70 70),(R u58 Z3075 58),(R u58 Z3075 58)⟩⟩,⟨⟨(R u1 Z424 1),Z4404,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1447,(R (R Z5256 u84 84) u124 124),Z1447,Z1447⟩,⟨(R u48 Z2352 48),(R Z5970 u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3264,Z7064,Z3264,Z3264⟩⟩,⟨⟨(R u76 Z616 76),(R Z4766 u124 124),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1751,(R Z5479 u124 124),Z1751,Z1751⟩,⟨(R u49 Z2610 49),(R Z6488 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3508,(R (R Z7355 u40 40) u104 104),Z3508,Z3508⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4886 u106 106),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1900,Z5595,Z1900,Z1900⟩,⟨(R u127 Z2837 127),(R Z6781 u85 85),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3688,(R Z7610 u118 118),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3773,Z7644,(R u1 Z8 1)⟩,⟨Z940,(R (R Z5071 u84 84) u124 124),Z940,Z940⟩,⟨Z1941,(R Z5641 u124 124),Z1941,Z1941⟩,⟨Z2912,Z6824,Z2912,Z2912⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4144,(R Z7746 u118 118),(R (R Z244 u70 70) u85 85)⟩,⟨(R u58 Z1295 58),(R Z5177 u106 106),(R u58 Z1295 58),(R u58 Z1295 58)⟩,⟨Z2217,(R Z5761 u106 106),Z2217,Z2217⟩,⟨(R u127 Z3153 127),(R Z6977 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4544,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1516,(R Z5280 u84 84),Z1516,Z1516⟩,⟨(R (R Z2400 u106 106) u112 112),Z6150,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3324,(R (R Z7126 u94 94) u118 118),Z3324,Z3324⟩⟩,⟨⟨Z679,Z4807,Z679,Z679⟩,⟨Z1814,Z5521,Z1814,Z1814⟩,⟨Z2666,Z6556,Z2666,Z2666⟩,⟨Z3561,(R Z7430 u85 85),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3832,(R (R Z7670 u40 40) u104 104),(R u1 Z36 1)⟩,⟨(R (R Z993 u18 18) u24 24),Z5112,(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R (R Z2002 u40 40) u47 47),Z5674,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u58 Z2976 58),Z6844,(R u58 Z2976 58),(R u58 Z2976 58)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4209 u84 84),(R (R Z7777 u40 40) u104 104),(R u79 Z328 79)⟩,⟨Z1366,(R Z5222 u84 84),Z1366,Z1366⟩,⟨(R u48 Z2254 48),(R Z5797 u106 106),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3201,(R Z6997 u70 70),Z3201,Z3201⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4620,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1618,(R (R Z5305 u84 84) u124 124),Z1618,Z1618⟩,⟨(R u49 Z2524 49),(R (R Z6308 u85 85) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3378,Z7158,Z3378,Z3378⟩⟩,⟨⟨(R Z720 u94 94),Z4833,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1841 u40 40),Z5542,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u49 Z2706 49),Z6656,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3615,(R (R Z7459 u85 85) u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,(R Z7693 u94 94),(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5135,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2108,Z5714,Z2108,Z2108⟩,⟨(R u63 Z3024 63),(R Z6872 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4336,(R (R Z7824 u40 40) u104 104),(R (R Z378 u24 24) u40 40)⟩,⟨Z1403,(R Z5239 u84 84),Z1403,Z1403⟩,⟨Z2330,(R Z5844 u106 106),Z2330,Z2330⟩,⟨(R u127 Z3251 127),(R Z7023 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4724 u124 124),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5452 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u58 (R u49 Z2549 49) 58),Z6430,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3456,(R Z7332 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z748 79),(R Z4857 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1868,(R Z5571 u106 106),Z1868,Z1868⟩,⟨(R Z2778 u22 22),(R (R Z6729 u70 70) u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3651,(R Z7582 u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z164,Z4000,(R (R Z7721 u94 94) u118 118),Z164⟩,⟨Z1260,(R Z5155 u124 124),Z1260,Z1260⟩,⟨(R u58 Z2146 58),(R Z5735 u106 106),(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨(R u58 Z3085 58),(R Z6929 u70 70),(R u58 Z3085 58),(R u58 Z3085 58)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4416 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1470,(R Z5260 u84 84),Z1470,Z1470⟩,⟨Z2358,Z5994,Z2358,Z2358⟩,⟨(R u63 Z3268 63),(R Z7096 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4772 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1762 u106 106),(R Z5488 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2624 113),(R Z6504 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3515,(R Z7360 u118 118),Z3515,Z3515⟩⟩,⟨⟨(R u79 Z787 79),Z4895,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1907,Z5599,Z1907,Z1907⟩,⟨(R u127 Z2847 127),(R Z6785 u85 85),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3719,(R (R Z7615 u40 40) u104 104),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,Z7648,(R u1 Z18 1)⟩,⟨Z962,Z5092,Z962,Z962⟩,⟨(R Z1946 u40 40),Z5653,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2930 49),(R Z6829 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z268 u22 22),Z4155,(R (R Z7751 u40 40) u104 104),(R Z268 u22 22)⟩,⟨(R u58 Z1304 58),Z5186,(R u58 Z1304 58),(R u58 Z1304 58)⟩,⟨Z2236,(R Z5771 u106 106),Z2236,Z2236⟩,⟨(R u127 Z3164 127),(R (R Z6984 u70 70) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z488 76),Z4549,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1525 u22 22),(R (R Z5285 u84 84) u106 106),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u48 Z2467 48),Z6246,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3328,Z7132,Z3328,Z3328⟩⟩,⟨⟨Z688,Z4812,Z688,Z688⟩,⟨Z1820,Z5529,Z1820,Z1820⟩,⟨Z2671,Z6588,Z2671,Z2671⟩,⟨Z3579,(R (R (R (R Z7437 u40 40) u85 85) u94 94) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3847,Z7675,(R u1 Z42 1)⟩,⟨(R Z1046 u22 22),Z5116,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2025 u104 104),(R Z5690 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u58 Z2980 58),Z6851,(R u58 Z2980 58),(R u58 Z2980 58)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4219 u84 84),Z7788,(R u79 Z340 79)⟩,⟨Z1382,(R Z5226 u84 84),Z1382,Z1382⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z5805 u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7006 u70 70),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z550 79),Z4640,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1629,Z5420,Z1629,Z1629⟩,⟨(R u113 Z2528 113),(R Z6320 u85 85),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3394,Z7164,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z727 15),Z4839,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1847,Z5550,Z1847,Z1847⟩,⟨(R u49 Z2719 49),(R Z6682 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3619,(R (R (R (R Z7472 u40 40) u85 85) u104 104) u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R (R (R Z7698 u40 40) u94 94) u104 104),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5139,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2130 u106 106),(R Z5718 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3037 63),(R Z6879 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z406,(R Z4344 u106 106),(R (R (R Z7830 u40 40) u104 104) u118 118),Z406⟩,⟨Z1412,(R (R Z5245 u84 84) u124 124),Z1412,Z1412⟩,⟨Z2343,(R Z5851 u106 106),Z2343,Z2343⟩,⟨(R u127 Z3255 127),(R Z7031 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 Z607 76),Z4755,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1712,(R Z5462 u124 124),Z1712,Z1712⟩,⟨Z2594,(R Z6450 u94 94),Z2594,Z2594⟩,⟨Z3463,(R Z7341 u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z752 79),(R Z4861 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1873,(R Z5579 u124 124),Z1873,Z1873⟩,⟨(R u63 Z2811 63),Z6742,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3665,(R (R Z7586 u94 94) u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4012,(R Z7727 u94 94),(R u76 Z178 76)⟩,⟨Z1267,Z5159,Z1267,Z1267⟩,⟨Z2151,(R Z5741 u124 124),Z2151,Z2151⟩,⟨Z3096,(R (R Z6943 u70 70) u85 85),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z449 65),Z4440,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5265 u84 84),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u48 Z2362 48),Z6016,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7102,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4777 u84 84) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1783,(R Z5493 u106 106),Z1783,Z1783⟩,⟨(R u113 Z2635 113),(R Z6512 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3522,(R (R Z7379 u40 40) u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4903 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1918,Z5607,Z1918,Z1918⟩,⟨Z2855,(R (R Z6791 u85 85) u118 118),Z2855,Z2855⟩,⟨Z3756,Z7623,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,Z7657,(R u65 Z23 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5100 u124 124),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5660,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u113 Z2955 113),(R Z6835 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z272 u22 22),Z4168,Z7756,(R Z272 u22 22)⟩,⟨(R u82 Z1322 82),(R Z5208 u84 84),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2241,Z5778,Z2241,Z2241⟩,⟨Z3177,(R (R Z6988 u70 70) u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u76 Z499 76),Z4560,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5293 u84 84) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z6264,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨Z3352,(R (R Z7138 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z692,(R Z4819 u106 106),Z692,Z692⟩,⟨Z1827,Z5533,Z1827,Z1827⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R Z6632 u40 40) u104 104),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3591,(R (R (R Z7446 u40 40) u85 85) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,Z7682,(R u65 Z65 65)⟩,⟨Z1142,(R Z5120 u106 106),Z1142,Z1142⟩,⟨Z2083,(R Z5700 u124 124),Z2083,Z2083⟩,⟨(R u58 Z2987 58),(R Z6861 u118 118),(R u58 Z2987 58),(R u58 Z2987 58)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4235 u84 84),(R (R (R Z7801 u40 40) u104 104) u118 118),(R u79 Z346 79)⟩,⟨Z1392,(R Z5230 u84 84),Z1392,Z1392⟩,⟨(R Z2316 u47 47),(R Z5820 u106 106),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u63 Z3234 63),(R Z7012 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4663 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u88 Z1650 88),Z5428,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2534 113),(R Z6332 u85 85),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3412,(R (R Z7296 u85 85) u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z735 15),Z4848,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1854,(R Z5557 u124 124),Z1854,Z1854⟩,⟨Z2755,(R Z6719 u70 70),Z2755,Z2755⟩,⟨Z3635,(R (R Z7486 u85 85) u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3886,(R Z7707 u94 94),(R u65 Z129 65)⟩,⟨Z1236,Z5143,Z1236,Z1236⟩,⟨Z2135,Z5724,Z2135,Z2135⟩,⟨(R u127 Z3062 127),(R (R (R Z6894 u40 40) u70 70) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4381,Z7843,(R u1 Z415 1)⟩,⟨(R u76 Z1423 76),(R Z5249 u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2348,(R Z5868 u124 124),Z2348,Z2348⟩,⟨(R u127 Z3259 127),(R Z7057 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u76 Z612 76),Z4759,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1735,(R Z5471 u124 124),Z1735,Z1735⟩,⟨(R u49 Z2598 49),Z6474,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,(R Z7348 u94 94),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z760 15),Z4868,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1894,(R Z5586 u124 124),Z1894,Z1894⟩,⟨(R u63 Z2823 63),Z6766,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3680,(R Z7595 u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z194,Z4028,(R (R Z7734 u40 40) u104 104),Z194⟩,⟨(R Z1283 u81 81),Z5164,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u58 Z2155 58),Z5751,(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R u63 Z3136 63),(R Z6962 u70 70),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z459,Z4480,Z459,Z459⟩,⟨Z1501,(R (R Z5270 u84 84) u106 106),Z1501,Z1501⟩,⟨Z2382,(R Z6054 u70 70),Z2382,Z2382⟩,⟨(R u127 Z3294 127),(R (R Z7111 u40 40) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4782 u84 84) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1796,(R Z5508 u124 124),Z1796,Z1796⟩,⟨Z2652,Z6534,Z2652,Z2652⟩,⟨Z3539,(R Z7395 u118 118),Z3539,Z3539⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z5062 u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1923,(R Z5615 u124 124),Z1923,Z1923⟩,⟨(R Z2880 u40 40),(R (R Z6811 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3761,(R Z7633 u94 94),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,(R Z7640 u94 94),(R u1 Z5 1)⟩,⟨Z934,(R Z5067 u84 84),Z934,Z934⟩,⟨Z1932,(R (R Z5636 u106 106) u124 124),Z1932,Z1932⟩,⟨(R u88 Z2892 88),Z6819,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z213 1),Z4132,Z7742,(R u1 Z213 1)⟩,⟨Z1289,(R Z5173 u106 106),Z1289,Z1289⟩,⟨(R Z2211 u47 47),Z5758,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3149,(R Z6972 u70 70),Z3149,Z3149⟩⟩,⟨⟨(R Z480 u12 12),Z4524,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1510,(R Z5277 u84 84),Z1510,Z1510⟩,⟨(R (R Z2396 u106 106) u112 112),Z6106,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3319,(R (R (R Z7121 u40 40) u94 94) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z660 79),Z4804,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1808,Z5518,Z1808,Z1808⟩,⟨Z2662,Z6546,Z2662,Z2662⟩,⟨Z3557,(R (R Z7423 u85 85) u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R (R Z7667 u40 40) u104 104),(R u65 Z32 65)⟩,⟨Z990,Z5106,Z990,Z990⟩,⟨Z1977,(R Z5670 u124 124),Z1977,Z1977⟩,⟨(R u58 Z2968 58),(R (R Z6841 u40 40) u104 104),(R u58 Z2968 58),(R u58 Z2968 58)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4201 u84 84),Z7763,(R u15 Z308 15)⟩,⟨Z1356,(R (R Z5215 u84 84) u106 106),Z1356,Z1356⟩,⟨(R u48 Z2248 48),Z5791,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u58 Z3194 58),(R (R (R Z6994 u40 40) u70 70) u104 104),(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u15 Z525 15),Z4604,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5301 u84 84) u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2515 49),(R Z6302 u85 85),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3372,(R (R Z7154 u40 40) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z710,Z4826,Z710,Z710⟩,⟨Z1838,Z5539,Z1838,Z1838⟩,⟨Z2700,(R (R Z6644 u40 40) u104 104),Z2700,Z2700⟩,⟨Z3604,(R (R Z7451 u85 85) u118 118),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,(R (R (R Z7690 u40 40) u94 94) u104 104),(R u1 Z90 1)⟩,⟨(R u88 Z1162 88),Z5128,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2096,Z5708,Z2096,Z2096⟩,⟨Z3018,(R (R (R Z6867 u40 40) u104 104) u118 118),Z3018,Z3018⟩⟩,⟨⟨(R Z375 u40 40),(R Z4251 u84 84),(R (R Z7819 u40 40) u104 104),(R Z375 u40 40)⟩,⟨Z1398,(R Z5236 u84 84),Z1398,Z1398⟩,⟨Z2327,(R Z5840 u106 106),Z2327,Z2327⟩,⟨(R u127 Z3248 127),(R (R (R Z7018 u40 40) u70 70) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4688 u124 124),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5440,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),Z6410,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3420,(R Z7321 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z745 79),Z4853,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1865 u104 104),(R Z5567 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2775 u22 22),(R Z6726 u70 70),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3644,(R Z7578 u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z153,(R Z3984 u84 84),(R (R (R Z7715 u40 40) u94 94) u104 104),Z153⟩,⟨Z1256,(R Z5150 u106 106),Z1256,Z1256⟩,⟨(R u58 Z2142 58),Z5731,(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨Z3079,(R (R Z6921 u70 70) u94 94),Z3079,Z3079⟩⟩,⟨⟨(R u1 Z426 1),Z4409,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1452,(R Z5257 u84 84),Z1452,Z1452⟩,⟨Z2353,Z5982,Z2353,Z2353⟩,⟨(R u63 Z3265 63),(R (R (R Z7075 u40 40) u85 85) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u76 Z617 76),Z4767,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R Z1759 u106 106),Z5480,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2621 113),(R Z6494 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3510,Z7356,Z3510,Z3510⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R Z4887 u106 106) u124 124),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1901,(R Z5596 u124 124),Z1901,Z1901⟩,⟨(R u127 Z2840 127),(R (R Z6782 u85 85) u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3697,(R (R Z7612 u40 40) u104 104),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3774,(R (R Z7645 u40 40) u104 104),(R u1 Z9 1)⟩,⟨Z941,(R Z5072 u84 84),Z941,Z941⟩,⟨Z1942,(R Z5650 u124 124),Z1942,Z1942⟩,⟨(R u58 (R u49 Z2920 49) 58),Z6825,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨Z249,Z4145,(R (R Z7748 u40 40) u104 104),Z249⟩,⟨(R u58 Z1298 58),(R Z5181 u124 124),(R u58 Z1298 58),(R u58 Z1298 58)⟩,⟨Z2218,(R Z5766 u124 124),Z2218,Z2218⟩,⟨(R u127 Z3154 127),(R Z6979 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z484,(R Z4545 u124 124),Z484,Z484⟩,⟨Z1519,(R Z5282 u84 84),Z1519,Z1519⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6158,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3325,Z7128,Z3325,Z3325⟩⟩,⟨⟨Z683,Z4808,Z683,Z683⟩,⟨Z1815,Z5522,Z1815,Z1815⟩,⟨Z2667,(R Z6562 u118 118),Z2667,Z2667⟩,⟨Z3572,(R Z7431 u85 85),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3842,(R (R (R Z7671 u40 40) u104 104) u118 118),(R u1 Z37 1)⟩,⟨(R Z995 u24 24),(R Z5113 u124 124),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2015,Z5677,Z2015,Z2015⟩,⟨(R u58 Z2977 58),Z6845,(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4211 u84 84),(R (R Z7779 u40 40) u104 104),(R u79 Z331 79)⟩,⟨Z1369,(R Z5223 u84 84),Z1369,Z1369⟩,⟨Z2256,(R Z5799 u106 106),Z2256,Z2256⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z6998 u70 70),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4624 u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1619,(R (R Z5310 u84 84) u124 124),Z1619,Z1619⟩,⟨(R u113 Z2525 113),(R Z6310 u85 85),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,Z7159,Z3380,Z3380⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4836 u124 124),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R Z1843 u40 40),(R Z5544 u106 106),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2707 49),Z6660,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3616,(R (R (R Z7468 u40 40) u85 85) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R Z7694 u94 94),(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5136 u124 124),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2121,(R Z5715 u124 124),Z2121,Z2121⟩,⟨(R u63 Z3025 63),Z6874,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4340,(R (R (R Z7825 u40 40) u104 104) u118 118),(R (R Z379 u24 24) u40 40)⟩,⟨Z1405,(R (R Z5240 u84 84) u106 106),Z1405,Z1405⟩,⟨Z2338,(R (R Z5845 u106 106) u124 124),Z2338,Z2338⟩,⟨(R u127 Z3252 127),(R Z7027 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4751 u84 84),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5454,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2570 113),Z6438,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3458,Z7333,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z749 79),Z4858,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1869 u104 104),(R Z5575 u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2779 u22 22),Z6735,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3654,(R Z7583 u94 94),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4005,(R Z7723 u94 94),(R Z165 u12 12)⟩,⟨Z1262,Z5156,Z1262,Z1262⟩,⟨(R u58 Z2148 58),(R (R Z5736 u106 106) u124 124),(R u58 Z2148 58),(R u58 Z2148 58)⟩,⟨(R u58 Z3086 58),(R (R Z6933 u70 70) u85 85),(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨(R u65 Z441 65),Z4417,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1471,(R (R Z5261 u84 84) u106 106),Z1471,Z1471⟩,⟨(R u48 Z2359 48),Z6000,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 Z3269 63),Z7097,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4773 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1763 u106 106),(R Z5489 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2632 113),(R (R (R Z6505 u40 40) u94 94) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3517,(R (R Z7363 u40 40) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4896 u124 124),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1911,(R Z5601 u106 106),Z1911,Z1911⟩,⟨(R u127 Z2849 127),(R (R (R Z6786 u40 40) u85 85) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3733,(R (R (R Z7616 u40 40) u104 104) u118 118),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,Z7649,(R u65 Z19 65)⟩,⟨Z963,Z5093,Z963,Z963⟩,⟨(R Z1948 u40 40),Z5654,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2932 49),(R Z6830 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z269,Z4156,(R (R (R Z7752 u40 40) u104 104) u118 118),Z269⟩,⟨(R u58 Z1307 58),(R Z5190 u124 124),(R u58 Z1307 58),(R u58 Z1307 58)⟩,⟨Z2237,(R (R Z5772 u106 106) u124 124),Z2237,Z2237⟩,⟨(R u127 Z3165 127),(R (R (R (R Z6985 u40 40) u70 70) u94 94) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z491,Z4551,Z491,Z491⟩,⟨(R Z1526 u22 22),(R (R Z5290 u84 84) u124 124),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),(R Z6250 u94 94),(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨Z3335,Z7133,Z3335,Z3335⟩⟩,⟨⟨Z689,Z4815,Z689,Z689⟩,⟨Z1821,(R Z5530 u124 124),Z1821,Z1821⟩,⟨Z2679,(R (R Z6604 u40 40) u104 104),Z2679,Z2679⟩,⟨Z3585,(R (R (R Z7442 u85 85) u94 94) u118 118),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3848,Z7678,(R u1 Z44 1)⟩,⟨(R Z1048 u22 22),Z5117,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2027 u104 104),(R (R Z5691 u106 106) u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u58 Z2981 58),Z6853,(R u58 Z2981 58),(R u58 Z2981 58)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4220 u84 84),(R Z7794 u118 118),(R u79 Z341 79)⟩,⟨Z1388,(R Z5227 u84 84),Z1388,Z1388⟩,⟨Z2295,Z5810,Z2295,Z2295⟩,⟨(R (R (R Z3228 u94 94) u118 118) u122 122),(R (R Z7007 u70 70) u118 118),(R (R (R Z3228 u94 94) u118 118) u122 122),(R (R (R Z3228 u94 94) u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4652 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1630 u24 24),Z5421,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2530 113),(R (R (R Z6324 u40 40) u85 85) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,(R Z7165 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z728 15),Z4840,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1848,(R Z5552 u106 106),Z1848,Z1848⟩,⟨(R u113 Z2738 113),(R Z6702 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3620,(R Z7479 u85 85),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,(R Z7700 u94 94),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5140,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2131 u106 106),Z5720,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3056 127),(R Z6881 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4348,Z7833,(R u1 Z408 1)⟩,⟨(R Z1418 u12 12),(R Z5246 u84 84),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2344,(R (R Z5852 u106 106) u124 124),Z2344,Z2344⟩,⟨(R u127 Z3256 127),(R (R Z7032 u70 70) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4756,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1723,Z5463,Z1723,Z1723⟩,⟨(R u49 Z2595 49),Z6454,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3465,(R Z7343 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z754 79),Z4865,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1880,Z5580,Z1880,Z1880⟩,⟨(R u63 Z2814 63),Z6745,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3668,(R (R Z7590 u40 40) u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4016,(R (R Z7728 u94 94) u118 118),(R u76 Z182 76)⟩,⟨Z1268,Z5160,Z1268,Z1268⟩,⟨(R u58 Z2152 58),Z5744,(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨Z3124,(R (R (R Z6944 u70 70) u85 85) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z450 65),(R Z4444 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z5266 u84 84) u124 124),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u48 Z2363 48),Z6018,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 Z3273 63),Z7104,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4778 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1787,(R Z5497 u124 124),Z1787,Z1787⟩,⟨(R u113 Z2636 113),(R Z6514 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3524,(R (R Z7380 u40 40) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5059 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1919,Z5608,Z1919,Z1919⟩,⟨Z2859,(R Z6807 u94 94),Z2859,Z2859⟩,⟨Z3758,Z7624,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3817,(R (R Z7660 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z5101,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z5661 u124 124),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2956 113),(R Z6836 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z273 u22 22),Z4172,(R Z7757 u118 118),(R Z273 u22 22)⟩,⟨(R u82 Z1328 82),(R Z5210 u84 84),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2242,(R Z5786 u124 124),Z2242,Z2242⟩,⟨(R u58 Z3182 58),(R (R Z6989 u70 70) u94 94),(R u58 Z3182 58),(R u58 Z3182 58)⟩⟩,⟨⟨Z502,Z4580,Z502,Z502⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5295 u84 84) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),(R (R Z6268 u40 40) u104 104),(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨Z3353,(R (R Z7145 u40 40) u104 104),Z3353,Z3353⟩⟩,⟨⟨Z693,Z4821,Z693,Z693⟩,⟨Z1828,Z5534,Z1828,Z1828⟩,⟨(R Z2696 u84 84),(R (R Z6636 u40 40) u104 104),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3596,(R Z7447 u85 85),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3860,(R Z7683 u118 118),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1150 u24 24),Z5124,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2084,Z5701,Z2084,Z2084⟩,⟨(R u58 Z2988 58),(R (R Z6863 u40 40) u104 104),(R u58 Z2988 58),(R u58 Z2988 58)⟩⟩,⟨⟨Z349,(R Z4236 u84 84),Z7803,Z349⟩,⟨Z1393,(R Z5232 u84 84),Z1393,Z1393⟩,⟨(R Z2317 u47 47),(R (R Z5821 u106 106) u124 124),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u63 Z3237 63),(R Z7013 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4664 u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u88 Z1652 88),(R Z5429 u124 124),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2537 113),(R Z6336 u85 85),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3413,(R (R (R Z7300 u40 40) u85 85) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4849,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1858,Z5558,Z1858,Z1858⟩,⟨Z2756,(R (R Z6720 u70 70) u94 94),Z2756,Z2756⟩,⟨Z3637,(R Z7567 u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3938,(R (R Z7710 u94 94) u118 118),(R u65 Z130 65)⟩,⟨Z1238,Z5145,Z1238,Z1238⟩,⟨Z2138,(R Z5725 u106 106),Z2138,Z2138⟩,⟨(R u127 Z3063 127),(R Z6895 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4383,(R Z7844 u118 118),(R u1 Z420 1)⟩,⟨(R u76 Z1426 76),(R Z5250 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u48 Z2349 48),(R Z5872 u124 124),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3260 127),Z7058,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u76 Z613 76),(R Z4761 u106 106),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1736,Z5472,Z1736,Z1736⟩,⟨(R u49 Z2606 49),Z6476,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3501,(R Z7349 u94 94),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z761 15),(R Z4869 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1896,Z5587,Z1896,Z1896⟩,⟨(R u63 Z2824 63),(R Z6768 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3682,(R (R Z7598 u40 40) u104 104),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4032,Z7736,(R u1 Z195 1)⟩,⟨(R Z1285 u81 81),(R Z5165 u106 106),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u58 Z2156 58),(R Z5752 u124 124),(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R u63 Z3137 63),(R (R (R Z6964 u40 40) u70 70) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z465,Z4516,Z465,Z465⟩,⟨Z1503,(R Z5272 u84 84),Z1503,Z1503⟩,⟨Z2383,(R Z6062 u70 70),Z2383,Z2383⟩,⟨(R u127 Z3299 127),Z7112,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4783 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1797,Z5510,Z1797,Z1797⟩,⟨Z2654,Z6536,Z2654,Z2654⟩,⟨Z3540,(R (R Z7412 u85 85) u94 94),Z3540,Z3540⟩⟩,⟨⟨Z917,(R Z5063 u84 84),Z917,Z917⟩,⟨Z1924,(R Z5618 u106 106),Z1924,Z1924⟩,⟨(R (R Z2882 u24 24) u40 40),Z6813,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3762,(R (R (R Z7636 u40 40) u94 94) u104 104),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3769,(R (R Z7641 u94 94) u118 118),(R u1 Z6 1)⟩,⟨Z935,(R Z5068 u84 84),Z935,Z935⟩,⟨Z1933,(R Z5637 u106 106),Z1933,Z1933⟩,⟨(R u88 Z2903 88),Z6820,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z233 65),Z4136,Z7743,(R u65 Z233 65)⟩,⟨(R u58 Z1292 58),(R Z5175 u106 106),(R u58 Z1292 58),(R u58 Z1292 58)⟩,⟨(R Z2212 u47 47),(R Z5759 u124 124),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3151 127),(R Z6974 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4528 u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1512,(R (R Z5278 u84 84) u106 106),Z1512,Z1512⟩,⟨(R (R Z2397 u106 106) u112 112),Z6130,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3320,(R Z7123 u94 94),Z3320,Z3320⟩⟩,⟨⟨Z669,Z4805,Z669,Z669⟩,⟨Z1812,(R Z5519 u124 124),Z1812,Z1812⟩,⟨Z2664,Z6548,Z2664,Z2664⟩,⟨Z3559,(R (R (R Z7427 u40 40) u85 85) u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3830,(R (R Z7668 u40 40) u104 104),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z991 u18 18) u24 24),(R Z5108 u106 106),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R (R Z1999 u40 40) u47 47),Z5671,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u58 Z2969 58),Z6842,(R u58 Z2969 58),(R u58 Z2969 58)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4203 u84 84),(R Z7764 u118 118),(R u15 Z309 15)⟩,⟨Z1363,(R (R Z5220 u84 84) u124 124),Z1363,Z1363⟩,⟨Z2250,(R Z5794 u124 124),Z2250,Z2250⟩,⟨(R u58 Z3195 58),(R Z6995 u70 70),(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R u15 Z530 15),Z4612,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5302 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2518 49),(R Z6304 u85 85),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3375,(R (R Z7155 u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4827,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R Z1839 u40 40),(R Z5540 u124 124),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u49 Z2701 49),(R (R (R Z6648 u40 40) u104 104) u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3613,(R (R (R Z7454 u40 40) u85 85) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R Z7691 u94 94),(R u1 Z91 1)⟩,⟨(R Z1181 u85 85),Z5129,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2102,Z5709,Z2102,Z2102⟩,⟨(R u63 Z3019 63),Z6869,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4316,(R (R Z7820 u40 40) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨Z1399,(R Z5237 u84 84),Z1399,Z1399⟩,⟨Z2328,(R (R Z5841 u106 106) u124 124),Z2328,Z2328⟩,⟨(R u127 Z3249 127),(R (R (R Z7019 u40 40) u70 70) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u76 Z601 76),Z4700,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5442,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6414,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3452,(R (R Z7325 u40 40) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z746 79),Z4854,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1866 u104 104),(R Z5569 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2776 u22 22),(R Z6727 u70 70),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3645,(R Z7579 u94 94),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z160,Z3992,(R (R (R (R Z7716 u40 40) u94 94) u104 104) u118 118),Z160⟩,⟨Z1257,Z5152,Z1257,Z1257⟩,⟨(R u58 Z2144 58),(R Z5732 u106 106),(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R u58 Z3082 58),(R (R (R Z6925 u40 40) u70 70) u104 104),(R u58 Z3082 58),(R u58 Z3082 58)⟩⟩,⟨⟨(R u65 Z434 65),Z4411,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1454,(R Z5258 u84 84),Z1454,Z1454⟩,⟨Z2355,(R Z5986 u94 94),Z2355,Z2355⟩,⟨(R u63 Z3266 63),(R (R Z7080 u85 85) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z618,(R Z4770 u84 84),Z618,Z618⟩,⟨(R Z1760 u106 106),(R Z5481 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2622 113),(R Z6496 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3512,Z7357,Z3512,Z3512⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4888 u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1905,Z5597,Z1905,Z1905⟩,⟨(R u127 Z2841 127),(R Z6783 u85 85),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3706,(R (R Z7613 u40 40) u104 104),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3793,Z7646,(R u1 Z12 1)⟩,⟨Z960,Z5088,Z960,Z960⟩,⟨Z1943,Z5651,Z1943,Z1943⟩,⟨(R u58 (R u49 Z2921 49) 58),Z6826,(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨Z258,Z4148,(R (R Z7749 u40 40) u104 104),Z258⟩,⟨Z1300,Z5182,Z1300,Z1300⟩,⟨Z2219,(R Z5768 u106 106),Z2219,Z2219⟩,⟨(R u127 Z3162 127),(R (R Z6980 u70 70) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4547 u124 124),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R Z1521 u22 22),(R (R Z5283 u84 84) u124 124),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6234 u85 85),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3326,(R (R Z7130 u40 40) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z686,Z4810,Z686,Z686⟩,⟨Z1817,Z5523,Z1817,Z1817⟩,⟨Z2668,Z6572,Z2668,Z2668⟩,⟨Z3575,(R (R Z7434 u85 85) u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3843,Z7673,(R u1 Z39 1)⟩,⟨(R (R Z996 u18 18) u24 24),Z5114,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2016,(R Z5678 u124 124),Z2016,Z2016⟩,⟨(R u58 Z2978 58),(R Z6846 u118 118),(R u58 Z2978 58),(R u58 Z2978 58)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4212 u84 84),(R (R (R Z7780 u40 40) u104 104) u118 118),(R u79 Z334 79)⟩,⟨Z1370,(R Z5224 u84 84),Z1370,Z1370⟩,⟨(R u48 Z2259 48),(R (R Z5800 u106 106) u124 124),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R (R Z3225 u94 94) u118 118) u122 122),(R (R Z6999 u70 70) u118 118),(R (R (R Z3225 u94 94) u118 118) u122 122),(R (R (R Z3225 u94 94) u118 118) u122 122)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4628,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1627 u24 24),(R Z5311 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2526 113),(R Z6312 u85 85),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3392,Z7160,Z3392,Z3392⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4837,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R Z1844 u40 40),Z5548,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2713 49),(R Z6668 u118 118),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3617,(R (R (R Z7469 u40 40) u85 85) u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,(R (R Z7695 u94 94) u118 118),(R u65 Z116 65)⟩,⟨(R u88 Z1217 88),Z5137,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2122,Z5716,Z2122,Z2122⟩,⟨(R u63 Z3031 63),Z6875,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4341 u106 106),(R (R Z7827 u40 40) u104 104),(R u88 Z385 88)⟩,⟨Z1407,(R Z5242 u84 84),Z1407,Z1407⟩,⟨Z2339,(R Z5846 u106 106),Z2339,Z2339⟩,⟨(R u127 Z3253 127),(R Z7028 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4753,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5455,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6441 u118 118),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3460,(R (R Z7336 u40 40) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z750 79),Z4859,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1870 u104 104),Z5576,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2806,Z6738,Z2806,Z2806⟩,⟨Z3656,(R Z7584 u94 94),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4007,(R Z7724 u94 94),(R u76 Z172 76)⟩,⟨Z1264,Z5157,Z1264,Z1264⟩,⟨Z2149,(R Z5737 u106 106),Z2149,Z2149⟩,⟨(R u58 Z3087 58),(R (R Z6936 u70 70) u85 85),(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨(R u65 Z446 65),Z4419,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1473,(R Z5262 u84 84),Z1473,Z1473⟩,⟨(R u48 Z2360 48),(R (R Z6004 u40 40) u104 104),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z7100 u40 40) u104 104),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4774 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1765,(R Z5491 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2633 113),(R (R (R Z6506 u40 40) u94 94) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3519,(R Z7368 u118 118),Z3519,Z3519⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4901 u124 124),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1912,Z5605,Z1912,Z1912⟩,⟨(R u127 Z2850 127),(R Z6788 u85 85),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3735,Z7618,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R Z7650 u118 118),(R u65 Z20 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z5095 u106 106),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1955,Z5655,Z1955,Z1955⟩,⟨(R u113 Z2952 113),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z270 u22 22),Z4160,Z7754,(R Z270 u22 22)⟩,⟨(R u82 Z1316 82),Z5191,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2238,(R Z5773 u106 106),Z2238,Z2238⟩,⟨(R u127 Z3166 127),(R (R Z6986 u70 70) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4552,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1553,(R Z5291 u84 84),Z1553,Z1553⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),Z6254,(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨Z3341,Z7134,Z3341,Z3341⟩⟩,⟨⟨Z690,Z4816,Z690,Z690⟩,⟨Z1822,Z5531,Z1822,Z1822⟩,⟨Z2685,Z6608,Z2685,Z2685⟩,⟨Z3587,(R Z7444 u85 85),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3849,Z7679,(R u65 Z63 65)⟩,⟨Z1129,Z5118,Z1129,Z1129⟩,⟨(R Z2028 u104 104),(R Z5692 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u58 Z2984 58),(R Z6854 u118 118),(R u58 Z2984 58),(R u58 Z2984 58)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4223 u84 84),(R (R Z7798 u40 40) u104 104),(R u79 Z343 79)⟩,⟨Z1389,(R (R Z5228 u84 84) u106 106),Z1389,Z1389⟩,⟨Z2300,(R Z5814 u124 124),Z2300,Z2300⟩,⟨(R (R (R Z3229 u94 94) u118 118) u122 122),(R (R (R Z7009 u40 40) u70 70) u104 104),(R (R (R Z3229 u94 94) u118 118) u122 122),(R (R (R Z3229 u94 94) u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4656 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1631 u24 24),Z5422,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2531 113),(R Z6328 u85 85),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,Z7167,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z731 15),Z4844,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1852,Z5554,Z1852,Z1852⟩,⟨(R u113 Z2743 113),(R Z6715 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3632,(R Z7480 u85 85),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3884,(R Z7702 u94 94),(R u65 Z127 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5141 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2133 u106 106),Z5722,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3057 127),(R (R Z6890 u70 70) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4352,(R Z7835 u118 118),(R u1 Z411 1)⟩,⟨(R Z1420 u12 12),(R Z5247 u84 84),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨Z2345,(R Z5860 u124 124),Z2345,Z2345⟩,⟨(R u127 Z3257 127),(R (R Z7034 u70 70) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z609 76),Z4757,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1733,Z5464,Z1733,Z1733⟩,⟨(R u49 Z2596 49),Z6456,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3467,(R Z7344 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z755 79),(R Z4866 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1885,(R Z5584 u124 124),Z1885,Z1885⟩,⟨(R u63 Z2815 63),(R Z6746 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3670,Z7592,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4020,(R (R Z7730 u94 94) u118 118),(R u76 Z185 76)⟩,⟨Z1273,Z5162,Z1273,Z1273⟩,⟨(R u58 Z2153 58),(R Z5745 u124 124),(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R u63 Z3127 63),(R (R Z6960 u70 70) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4452,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1496 u94 94),(R Z5267 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u48 Z2364 48),(R Z6022 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7107 u94 94),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4779 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1788,(R Z5501 u124 124),Z1788,Z1788⟩,⟨Z2645,(R Z6522 u94 94),Z2645,Z2645⟩,⟨Z3525,(R (R (R Z7381 u40 40) u104 104) u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u86 (R u82 Z907 82) 86),(R Z5060 u84 84),(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨Z1920,(R Z5610 u106 106),Z1920,Z1920⟩,⟨Z2860,Z6808,Z2860,Z2860⟩,⟨Z3759,(R Z7625 u118 118),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,Z7662,(R u65 Z25 65)⟩,⟨Z978,Z5103,Z978,Z978⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5662,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2958 113),(R (R Z6837 u94 94) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z300,Z4180,Z7759,Z300⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5211 u84 84),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u48 Z2243 48),Z5787,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u58 Z3184 58),(R (R (R Z6990 u70 70) u94 94) u118 118),(R u58 Z3184 58),(R u58 Z3184 58)⟩⟩,⟨⟨(R Z510 u106 106),Z4592,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5296 u84 84) u106 106) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2510 49),Z6280,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3355,Z7147,Z3355,Z3355⟩⟩,⟨⟨Z694,Z4823,Z694,Z694⟩,⟨Z1832,(R Z5535 u106 106),Z1832,Z1832⟩,⟨(R (R Z2697 u84 84) u124 124),(R (R Z6638 u40 40) u104 104),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3598,(R Z7448 u85 85),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R Z7685 u118 118),(R u65 Z70 65)⟩,⟨(R Z1153 u24 24),(R Z5125 u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2087,(R Z5705 u124 124),Z2087,Z2087⟩,⟨(R u58 Z2989 58),(R (R Z6864 u40 40) u104 104),(R u58 Z2989 58),(R u58 Z2989 58)⟩⟩,⟨⟨Z353,(R (R Z4245 u84 84) u124 124),(R Z7810 u118 118),Z353⟩,⟨Z1394,(R (R Z5233 u84 84) u124 124),Z1394,Z1394⟩,⟨(R Z2318 u47 47),(R Z5826 u124 124),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3238 63),(R (R Z7014 u70 70) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4668 u106 106) u124 124),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1655 u94 94),Z5430,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6338 u85 85),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3415,(R Z7304 u85 85),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z742 79),Z4850,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1859,(R Z5564 u124 124),Z1859,Z1859⟩,⟨Z2764,(R Z6721 u70 70),Z2764,Z2764⟩,⟨Z3639,(R (R Z7571 u40 40) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z139,Z3950,(R (R (R Z7712 u40 40) u94 94) u104 104),Z139⟩,⟨Z1242,(R Z5146 u124 124),Z1242,Z1242⟩,⟨(R u58 Z2139 58),Z5726,(R u58 Z2139 58),(R u58 Z2139 58)⟩,⟨(R Z3068 u124 124),(R Z6896 u70 70),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u1 Z421 1),Z4388,(R Z7846 u118 118),(R u1 Z421 1)⟩,⟨(R u76 Z1432 76),(R (R Z5251 u84 84) u106 106),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u48 Z2350 48),Z5922,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3261 127),Z7062,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u76 Z614 76),Z4762,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1737,(R Z5474 u106 106),Z1737,Z1737⟩,⟨(R u49 Z2608 49),Z6482,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3505,(R Z7350 u94 94),Z3505,Z3505⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4873,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1897,Z5589,Z1897,Z1897⟩,⟨(R u63 Z2826 63),(R (R Z6772 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3684,(R Z7603 u118 118),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4121 u84 84),Z7738,(R u1 Z200 1)⟩,⟨(R Z1286 u81 81),(R Z5170 u124 124),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2189,Z5753,Z2189,Z2189⟩,⟨(R u63 Z3138 63),(R Z6968 u70 70),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z466,Z4517,Z466,Z466⟩,⟨Z1504,(R Z5274 u84 84),Z1504,Z1504⟩,⟨Z2384,(R (R (R Z6074 u40 40) u70 70) u104 104),Z2384,Z2384⟩,⟨(R (R Z3316 u112 112) u124 124),Z7114,(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z657 79),Z4799,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1798,Z5511,Z1798,Z1798⟩,⟨Z2656,Z6537,Z2656,Z2656⟩,⟨Z3542,(R Z7413 u85 85),Z3542,Z3542⟩⟩,⟨⟨Z922,(R Z5064 u84 84),Z922,Z922⟩,⟨Z1929,(R Z5623 u124 124),Z1929,Z1929⟩,⟨(R (R Z2883 u24 24) u40 40),Z6814,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3763,(R Z7637 u94 94),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3771,Z7643,(R u1 Z7 1)⟩,⟨Z936,(R Z5070 u84 84),Z936,Z936⟩,⟨Z1934,Z5640,Z1934,Z1934⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z6822 u40 40) u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z238 65),Z4140,Z7744,(R u65 Z238 65)⟩,⟨Z1294,(R (R Z5176 u106 106) u124 124),Z1294,Z1294⟩,⟨(R Z2214 u47 47),Z5760,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3152 127),(R (R (R Z6975 u40 40) u70 70) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z482 u12 12),Z4536,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1513,(R Z5279 u84 84),Z1513,Z1513⟩,⟨(R Z2399 u106 106),(R (R Z6144 u40 40) u104 104),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3321,(R Z7124 u94 94),Z3321,Z3321⟩⟩,⟨⟨Z671,(R Z4806 u106 106),Z671,Z671⟩,⟨Z1813,Z5520,Z1813,Z1813⟩,⟨Z2665,Z6552,Z2665,Z2665⟩,⟨Z3560,(R Z7429 u85 85),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z35,Z3831,(R (R Z7669 u40 40) u104 104),Z35⟩,⟨(R (R Z992 u18 18) u24 24),Z5110,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R (R Z2001 u40 40) u47 47),Z5672,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u58 Z2972 58),Z6843,(R u58 Z2972 58),(R u58 Z2972 58)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4204 u84 84),(R Z7766 u118 118),(R u15 Z320 15)⟩,⟨Z1364,(R Z5221 u84 84),Z1364,Z1364⟩,⟨(R u48 Z2253 48),(R Z5796 u106 106),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u58 Z3196 58),(R Z6996 u70 70),(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4616 u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1606,(R Z5304 u84 84),Z1606,Z1606⟩,⟨(R u49 Z2522 49),(R (R Z6306 u85 85) u94 94),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3376,(R (R (R Z7156 u40 40) u104 104) u118 118),Z3376,Z3376⟩⟩,⟨⟨(R Z719 u70 70),Z4828,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z1840 u40 40),Z5541,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2705 49),Z6654,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3614,(R Z7458 u85 85),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3871,(R Z7692 u94 94),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5131 u106 106),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2107,(R Z5710 u106 106),Z2107,Z2107⟩,⟨(R u63 Z3023 63),Z6870,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4320,(R (R Z7823 u40 40) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨Z1401,(R Z5238 u84 84),Z1401,Z1401⟩,⟨Z2329,(R Z5842 u106 106),Z2329,Z2329⟩,⟨(R u127 Z3250 127),(R (R (R (R Z7020 u40 40) u70 70) u104 104) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4703 u124 124),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5443,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2547 49),Z6428,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3455,Z7329,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z747 79),Z4856,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1867 u104 104),(R (R Z5570 u106 106) u124 124),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2777 u22 22),(R Z6728 u70 70),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3649,(R (R (R Z7581 u40 40) u94 94) u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3996,(R Z7718 u94 94),(R Z163 u12 12)⟩,⟨Z1259,Z5154,Z1259,Z1259⟩,⟨Z2145,(R Z5733 u106 106),Z2145,Z2145⟩,⟨(R u58 Z3084 58),(R Z6928 u70 70),(R u58 Z3084 58),(R u58 Z3084 58)⟩⟩,⟨⟨(R u65 Z437 65),Z4412,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1456,(R Z5259 u84 84),Z1456,Z1456⟩,⟨Z2357,Z5990,Z2357,Z2357⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7095,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4771 u84 84),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1761,(R Z5486 u124 124),Z1761,Z1761⟩,⟨(R u113 Z2623 113),(R Z6498 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3514,Z7358,Z3514,Z3514⟩⟩,⟨⟨(R u79 Z786 79),(R Z4892 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1906,Z5598,Z1906,Z1906⟩,⟨(R u127 Z2846 127),(R Z6784 u85 85),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3718,(R (R Z7614 u40 40) u104 104),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3794,Z7647,(R u1 Z14 1)⟩,⟨Z961,Z5090,Z961,Z961⟩,⟨Z1944,(R Z5652 u124 124),Z1944,Z1944⟩,⟨(R u49 Z2927 49),(R Z6827 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z262,Z4153,(R (R Z7750 u40 40) u104 104),Z262⟩,⟨(R u58 Z1301 58),(R Z5185 u124 124),(R u58 Z1301 58),(R u58 Z1301 58)⟩,⟨Z2229,(R Z5769 u106 106),Z2229,Z2229⟩,⟨(R u127 Z3163 127),(R (R Z6982 u70 70) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4548 u124 124),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1522 u22 22),(R Z5284 u84 84),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6242,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3327,Z7131,Z3327,Z3327⟩⟩,⟨⟨Z687,(R Z4811 u124 124),Z687,Z687⟩,⟨Z1818,(R Z5525 u106 106),Z1818,Z1818⟩,⟨Z2670,(R (R Z6576 u40 40) u104 104),Z2670,Z2670⟩,⟨Z3577,(R (R Z7436 u85 85) u94 94),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3845,Z7674,(R u1 Z40 1)⟩,⟨Z1038,Z5115,Z1038,Z1038⟩,⟨(R Z2024 u104 104),Z5679,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u58 Z2979 58),(R (R Z6849 u40 40) u104 104),(R u58 Z2979 58),(R u58 Z2979 58)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4216 u84 84),Z7783,(R u79 Z335 79)⟩,⟨Z1371,(R Z5225 u84 84),Z1371,Z1371⟩,⟨(R u76 Z2277 76),(R Z5801 u106 106),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R (R Z3226 u94 94) u122 122),(R (R (R Z7002 u40 40) u70 70) u104 104),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4632,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1628 u24 24),(R (R Z5312 u84 84) u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2527 113),(R Z6314 u85 85),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3393,Z7163,Z3393,Z3393⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4838,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1846,(R Z5549 u124 124),Z1846,Z1846⟩,⟨(R u49 Z2717 49),Z6676,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3618,(R (R (R Z7471 u40 40) u85 85) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R Z7697 u94 94),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5138,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2125,Z5717,Z2125,Z2125⟩,⟨(R u63 Z3036 63),(R Z6876 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4343 u106 106),(R (R (R Z7828 u40 40) u104 104) u118 118),(R (R Z401 u70 70) u104 104)⟩,⟨Z1409,(R Z5244 u84 84),Z1409,Z1409⟩,⟨Z2342,(R (R Z5850 u106 106) u124 124),Z2342,Z2342⟩,⟨(R u127 Z3254 127),(R (R Z7029 u70 70) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z606 76),Z4754,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5457 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6442 u118 118),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3462,Z7338,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z751 79),Z4860,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,Z5578,Z1871,Z1871⟩,⟨(R u63 Z2808 63),(R (R Z6741 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3661,(R Z7585 u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4008,(R (R Z7725 u94 94) u118 118),(R u76 Z176 76)⟩,⟨Z1265,(R Z5158 u106 106),Z1265,Z1265⟩,⟨(R u58 Z2150 58),Z5740,(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨Z3091,(R (R (R (R Z6939 u40 40) u70 70) u85 85) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z447 65),Z4436,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1492,(R Z5263 u84 84),Z1492,Z1492⟩,⟨(R u48 Z2361 48),Z6006,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3271 63),Z7101,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4775 u84 84),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1774,(R (R Z5492 u106 106) u124 124),Z1774,Z1774⟩,⟨(R u113 Z2634 113),(R (R (R Z6508 u40 40) u94 94) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3521,(R (R Z7378 u40 40) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4902,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1913,(R Z5606 u124 124),Z1913,Z1913⟩,⟨(R u127 Z2852 127),(R Z6790 u85 85),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3738,(R Z7621 u118 118),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3814,(R (R Z7653 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R (R Z965 u81 81) u84 84),Z5099,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5656 u106 106),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2953 113),(R Z6834 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4164 u106 106),Z7755,(R Z271 u22 22)⟩,⟨Z1317,(R Z5192 u124 124),Z1317,Z1317⟩,⟨Z2240,(R Z5777 u124 124),Z2240,Z2240⟩,⟨Z3175,(R (R Z6987 u70 70) u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z497 76),Z4556,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5292 u84 84) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6256,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3351,(R Z7135 u118 118),Z3351,Z3351⟩⟩,⟨⟨Z691,Z4817,Z691,Z691⟩,⟨Z1826,Z5532,Z1826,Z1826⟩,⟨(R Z2694 u124 124),Z6612,(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3589,(R Z7445 u85 85),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3854,(R Z7680 u118 118),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1141,Z5119,Z1141,Z1141⟩,⟨Z2029,(R Z5696 u124 124),Z2029,Z2029⟩,⟨(R u58 Z2986 58),(R (R Z6856 u40 40) u104 104),(R u58 Z2986 58),(R u58 Z2986 58)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4232 u84 84),(R (R Z7800 u40 40) u104 104),(R u79 Z344 79)⟩,⟨Z1390,(R Z5229 u84 84),Z1390,Z1390⟩,⟨Z2303,(R Z5816 u124 124),Z2303,Z2303⟩,⟨(R u63 Z3232 63),(R Z7011 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4661 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u88 Z1649 88),(R Z5424 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2532 113),(R Z6330 u85 85),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3399,(R Z7295 u85 85),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z732 15),(R Z4847 u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1853,Z5556,Z1853,Z1853⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6718 u70 70),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3633,(R (R Z7481 u85 85) u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3885,(R (R (R Z7705 u40 40) u94 94) u104 104),(R u65 Z128 65)⟩,⟨Z1235,Z5142,Z1235,Z1235⟩,⟨(R Z2134 u106 106),(R Z5723 u124 124),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3061 127),(R Z6891 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4360,Z7837,(R u1 Z414 1)⟩,⟨Z1421,(R Z5248 u84 84),Z1421,Z1421⟩,⟨Z2347,(R Z5866 u124 124),Z2347,Z2347⟩,⟨(R u127 Z3258 127),Z7055,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u76 Z611 76),Z4758,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1734,(R Z5466 u106 106),Z1734,Z1734⟩,⟨(R u49 Z2597 49),(R (R Z6468 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,(R (R (R Z7346 u40 40) u94 94) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z757 79),Z4867,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1886,Z5585,Z1886,Z1886⟩,⟨(R u63 Z2820 63),(R Z6764 u85 85),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3672,Z7594,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4024 u106 106),Z7733,(R Z190 u84 84)⟩,⟨(R Z1282 u81 81),(R Z5163 u124 124),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2154,(R Z5750 u124 124),Z2154,Z2154⟩,⟨(R u63 Z3128 63),(R Z6961 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z455,Z4460,Z455,Z455⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5268 u84 84),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2366,(R Z6038 u70 70),Z2366,Z2366⟩,⟨(R u127 Z3292 127),Z7108,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4781 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1789,(R Z5506 u124 124),Z1789,Z1789⟩,⟨Z2647,(R (R Z6526 u94 94) u118 118),Z2647,Z2647⟩,⟨Z3536,(R Z7390 u118 118),Z3536,Z3536⟩⟩,⟨⟨(R u86 (R u82 Z908 82) 86),(R Z5061 u84 84),(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨Z1922,Z5614,Z1922,Z1922⟩,⟨Z2870,Z6810,Z2870,Z2870⟩,⟨Z3760,(R Z7628 u118 118),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,Z7663,(R u65 Z27 65)⟩,⟨Z979,Z5104,Z979,Z979⟩,⟨(R (R Z1975 u70 70) u118 118),Z5663,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R Z2961 u122 122),Z6839,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4197 u84 84),Z7760,(R u15 Z302 15)⟩,⟨Z1341,(R Z5213 u84 84),Z1341,Z1341⟩,⟨Z2245,(R Z5788 u124 124),Z2245,Z2245⟩,⟨(R u58 Z3188 58),(R Z6992 u70 70),(R u58 Z3188 58),(R u58 Z3188 58)⟩⟩,⟨⟨Z512,(R Z4596 u106 106),Z512,Z512⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5297 u84 84) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2511 49),Z6282,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3357,(R (R Z7152 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z695,(R Z4824 u124 124),Z695,Z695⟩,⟨Z1833,Z5536,Z1833,Z1833⟩,⟨(R (R Z2698 u84 84) u124 124),(R (R Z6640 u40 40) u104 104),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3601,(R Z7449 u85 85),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3863,(R Z7688 u94 94),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1154 u24 24),Z5126,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2089,Z5706,Z2089,Z2089⟩,⟨(R u58 Z2990 58),(R (R Z6865 u40 40) u104 104),(R u58 Z2990 58),(R u58 Z2990 58)⟩⟩,⟨⟨Z354,(R (R Z4247 u84 84) u124 124),(R Z7813 u118 118),Z354⟩,⟨Z1395,(R Z5234 u84 84),Z1395,Z1395⟩,⟨(R Z2319 u47 47),(R Z5837 u124 124),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3241 63),(R (R (R Z7016 u40 40) u70 70) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u76 Z595 76),Z4676,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1659,Z5431,Z1659,Z1659⟩,⟨(R u49 Z2542 49),(R (R Z6342 u85 85) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3417,(R (R Z7305 u85 85) u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z743 79),Z4851,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1860,Z5565,Z1860,Z1860⟩,⟨Z2765,(R Z6722 u70 70),Z2765,Z2765⟩,⟨Z3641,Z7574,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z141,Z3954,(R (R (R Z7713 u40 40) u94 94) u104 104),Z141⟩,⟨Z1248,Z5147,Z1248,Z1248⟩,⟨Z2140,Z5729,Z2140,Z2140⟩,⟨(R u58 Z3073 58),(R Z6898 u70 70),(R u58 Z3073 58),(R u58 Z3073 58)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4396 u106 106),(R Z7849 u118 118),(R u1 Z423 1)⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5255 u84 84),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u48 Z2351 48),Z5958,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3263 127),Z7063,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u76 Z615 76),Z4765,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1750,Z5478,Z1750,Z1750⟩,⟨(R u49 Z2609 49),(R Z6486 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3506,(R (R Z7351 u94 94) u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z766 15),(R Z4883 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1899,Z5590,Z1899,Z1899⟩,⟨(R u127 Z2834 127),(R Z6777 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3686,(R (R Z7605 u40 40) u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4123 u84 84),(R Z7739 u118 118),(R u1 Z201 1)⟩,⟨(R Z1287 u81 81),Z5171,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2191,(R Z5754 u106 106),Z2191,Z2191⟩,⟨(R u63 Z3139 63),(R (R Z6969 u70 70) u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z477,Z4519,Z477,Z477⟩,⟨Z1506,(R (R Z5275 u84 84) u124 124),Z1506,Z1506⟩,⟨Z2394,(R (R (R Z6076 u40 40) u70 70) u104 104),Z2394,Z2394⟩,⟨Z3317,Z7115,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z658 79),Z4802,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1799,Z5512,Z1799,Z1799⟩,⟨Z2658,Z6540,Z2658,Z2658⟩,⟨Z3543,(R (R (R Z7416 u40 40) u85 85) u104 104),Z3543,Z3543⟩⟩,⟨⟨Z925,(R Z5065 u84 84),Z925,Z925⟩,⟨Z1930,(R Z5630 u124 124),Z1930,Z1930⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6816 u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3764,(R Z7638 u94 94),Z3764,Z3764⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31274 ok31274)
