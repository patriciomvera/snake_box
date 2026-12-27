import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s34742 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 1004418179181199434) (lf 57349)) (node (lf 6936696433977169445004) (lf 12080930868) (lf 765702102780821540) (lf 6936696433977169445004)) (node (lf 1564735) (lf 8855401011470265925660) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 1004410478170505224) (lf 16577798375) (lf 16577798375))) (node (node (lf 13745036271621) (lf 3359035) (lf 6125057697579801018376) (lf 13745036271621)) (node (lf 125356406513826) (lf 13086851144) (lf 8560199070791429079082) (lf 125356406513826)) (node (lf 99740291233317385788735498) (lf 1080983764853276712) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 138554573168874) (lf 738671709124853780) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 11745239183) (lf 3490145) (lf 8707908112678497615880) (lf 11745239183)) (node (lf 63225610002451) (lf 963849490866438160) (lf 8560235117180634153034) (lf 63225610002451)) (node (lf 47834326425623) (lf 131955220676686) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641320629) (lf 1044925280483532836) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12147925125) (lf 981891930814890000) (lf 7231862348601457147924) (lf 12147925125)) (node (lf 8120623157) (lf 1080947480969412632) (lf 8120623157) (lf 8120623157)) (node (lf 1827023) (lf 981897974504865864) (lf 1827023) (lf 1827023)) (node (lf 70926889558125) (lf 122607492628530) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1597575) (lf 3195149) (lf 1062964973599031378) (lf 1597575)) (node (lf 1319063) (lf 13826023502) (lf 8707745998485074772004) (lf 1319063)) (node (lf 581699) (lf 14362001448) (lf 581699) (lf 581699)) (node (lf 66527500509225) (lf 1044957718224109576) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 83572078723204) (lf 3342661) (lf 8560036922513145774088) (lf 83572078723204)) (node (lf 1035923583015338118) (lf 981897981551394894) (lf 9002956961756329164850) (lf 1035923583015338118)) (node (lf 59928551661581) (lf 100067638165556) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040714415) (lf 891794096455729172) (lf 16040714415) (lf 16040714415))) (node (node (lf 1224996691971768328) (lf 3260781) (lf 7453223273088327909388) (lf 1224996691971768328)) (node (lf 33538661834789) (lf 10200875032) (lf 1099005860212703324) (lf 33538661834789)) (node (lf 16711868569) (lf 810743595539005486) (lf 16711868569) (lf 16711868569)) (node (lf 8121147447) (lf 882796792805621798) (lf 8121147447) (lf 8121147447))) (node (node (lf 1253401) (lf 107212584878104) (lf 7231925398996240449556) (lf 1253401)) (node (lf 8120508441) (lf 810733698323644444) (lf 8120508441) (lf 8120508441)) (node (lf 843811) (lf 1135024762163740748) (lf 843811) (lf 843811)) (node (lf 139104664527037) (lf 1004418178241675324) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630683653) (lf 3375385) (lf 1099005865245966440) (lf 4630683653)) (node (lf 4362346525) (lf 107214061240366) (lf 1044925280483508260) (lf 4362346525)) (node (lf 1630279) (lf 100060658843688) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 765688908842614796) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476787339) (lf 3359055) (lf 8560090965708674318344) (lf 11476787339)) (node (lf 10994736881380117200906) (lf 1135039060579942512) (lf 9002956967253887303740) (lf 10994736881380117200906)) (node (lf 15101190289) (lf 131953610063926) (lf 15101190289) (lf 15101190289)) (node (lf 17248952557) (lf 1062930883168428052) (lf 17248952557) (lf 17248952557))) (node (node (lf 5570256915) (lf 3309941) (lf 7748479264659274694668) (lf 5570256915)) (node (lf 103915996995749) (lf 10201137176) (lf 103915996995749) (lf 103915996995749)) (node (lf 120410684874907) (lf 1080962874132234292) (lf 120410684874907) (lf 120410684874907)) (node (lf 2039929) (lf 1098969576328912934) (lf 2039929) (lf 2039929))) (node (node (lf 3959644179) (lf 89620667236380) (lf 882786896999645204) (lf 3959644179)) (node (lf 7010609527555859234970) (lf 113260167282716) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 9298167939321234718810) (lf 1990851) (lf 1990851)) (node (lf 2105583) (lf 1004413780731969604) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4764803079) (lf 3326245) (lf 630578720796672008) (lf 4764803079)) (node (lf 15101075617) (lf 107214598111286) (lf 1044926379995136038) (lf 15101075617)) (node (lf 8486466157489704943750) (lf 123151745351720) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224444023324234301610) (lf 945832893937762316) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 86321394720907) (lf 3490135) (lf 7748524298456525225992) (lf 86321394720907)) (node (lf 131403384938639) (lf 1080943082922639376) (lf 8707908145663846449220) (lf 131403384938639)) (node (lf 14698602707) (lf 136352327729216) (lf 14698602707) (lf 14698602707)) (node (lf 16443662547) (lf 882795693293994020) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182836929063844724740) (lf 3441023) (lf 909804096717406220) (lf 10182836929063844724740)) (node (lf 1499191) (lf 9297969744653746339864) (lf 1499191) (lf 1499191)) (node (lf 68725987057693) (lf 9298140900131284402234) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255266907) (lf 1062972119015325738) (lf 8255266907) (lf 8255266907))) (node (node (lf 18143888187405) (lf 107214463729704) (lf 8707809040083765051412) (lf 18143888187405)) (node (lf 106115557187765) (lf 8265006121918684200988) (lf 106115557187765) (lf 106115557187765)) (node (lf 15638241477) (lf 860268901815189512) (lf 15638241477) (lf 15638241477)) (node (lf 8658034801) (lf 1004413780866187334) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 155655) (lf 3285391) (lf 1044957722653294666) (lf 155655)) (node (lf 846763051944411276) (lf 13087752250) (lf 801730899799851044) (lf 846763051944411276)) (node (lf 516143) (lf 9150593952646429409308) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 909832137216704520) (lf 16040911015) (lf 16040911015))) (node (node (lf 40134926082057) (lf 3350935) (lf 7231862342004387381256) (lf 40134926082057)) (node (lf 1368103) (lf 123156241842248) (lf 1062942977796309034) (lf 1368103)) (node (lf 981897982089117834) (lf 1135039055815114792) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211051) (lf 1004393986301149204) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745222791) (lf 3195235) (lf 6936642381429482881036) (lf 11745222791)) (node (lf 102816619602099) (lf 8855401004873196158992) (lf 1062960569982353482) (lf 102816619602099)) (node (lf 12618104422856248573974) (lf 131955757547606) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114405) (lf 1062939679261450276) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838675991) (lf 1135014318145765392) (lf 738671708923527188) (lf 5838675991)) (node (lf 3691323417) (lf 1116976278525280280) (lf 3691323417) (lf 3691323417)) (node (lf 1585320401457348640) (lf 1080981565829988424) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 68727329366077) (lf 1062972119552196658) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1335443) (lf 3326221) (lf 1098993765584724050) (lf 1335443)) (node (lf 1269911) (lf 14631329882) (lf 8560181053094384680996) (lf 1269911)) (node (lf 1630403) (lf 16643981352) (lf 1630403) (lf 1630403)) (node (lf 108807751456828358694338600) (lf 1098953083654234120) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1812045835) (lf 3260743) (lf 7305676339897124077576) (lf 1812045835)) (node (lf 22542605918217) (lf 1135020368882270286) (lf 9003074055346641010738) (lf 22542605918217)) (node (lf 43435743043599) (lf 12080218164) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657386792662171752) (lf 1004413777510744084) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9731940489) (lf 3375473) (lf 8707601870102859120652) (lf 9731940489)) (node (lf 64324987412517) (lf 83567715876888) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711950489) (lf 7084369478396991160372) (lf 16711950489) (lf 16711950489)) (node (lf 7986798647) (lf 945860936248999974) (lf 7986798647) (lf 7986798647))) (node (node (lf 10330320810210796666888) (lf 981891931351760920) (lf 8707664924895688933396) (lf 10330320810210796666888)) (node (lf 67623924949035) (lf 85767007567900) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892581) (lf 1117015860944044108) (lf 1892581) (lf 1892581)) (node (lf 1153060609606910140) (lf 122608163717180) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 11074084997) (lf 3473693) (lf 1099008059235991647) (lf 11074084997)) (node (lf 6509830169) (lf 1080971124630487086) (lf 9003056033251550101540) (lf 6509830169)) (node (lf 47834057990151) (lf 105557948629032) (lf 47834057990151) (lf 47834057990151)) (node (lf 8255266891) (lf 846753702135431180) (lf 8255266891) (lf 8255266891))) (node (node (lf 13624500363) (lf 3490127) (lf 7453331357280361742344) (lf 13624500363)) (node (lf 1053944578863022218) (lf 6715299469142098378768) (lf 8707908141265799938108) (lf 1053944578863022218)) (node (lf 15034073232) (lf 12482838586) (lf 15034073232) (lf 15034073232)) (node (lf 1974505) (lf 1098959680724262932) (lf 1974505) (lf 1974505))) (node (node (lf 12013707411) (lf 3449251) (lf 9002857861673805905932) (lf 12013707411)) (node (lf 134702322573477) (lf 119856968712216) (lf 134702322573477) (lf 134702322573477)) (node (lf 999919527894007962) (lf 9298167918430513791028) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8121131113) (lf 1004410480452206634) (lf 8121131113) (lf 8121131113))) (node (node (lf 12550643867) (lf 963877533110681628) (lf 7748524305053594992660) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 131951865233436) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726437) (lf 122606552866852) (lf 7315726437) (lf 7315726437)) (node (lf 2056431) (lf 107764958068804) (lf 2056431) (lf 2056431)))) (node (node (node (lf 79187223900077411688054791) (lf 3162411) (lf 6051198663690790535176) (lf 79187223900077411688054791)) (node (lf 417827) (lf 1008906383028650038) (lf 7453286339975785627690) (lf 417827)) (node (lf 57729259970569) (lf 113254932774952) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930637) (lf 76972190040076) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 79174300680324) (lf 3490139) (lf 7748542312855034740744) (lf 79174300680324)) (node (lf 16174669969) (lf 100065222246416) (lf 8560199086184591867974) (lf 16174669969)) (node (lf 1728709) (lf 14630469704) (lf 1728709) (lf 1728709)) (node (lf 16309182643) (lf 1004411579561197604) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516071190675) (lf 13086818339) (lf 945832893736435724) (lf 99516071190675)) (node (lf 100617327796375) (lf 8043600154838469885976) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839492374438441861148) (lf 1116998268757803072) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980599003) (lf 860290894866645042) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237020685) (lf 10939367464) (lf 1098959680724238356) (lf 51129237020685)) (node (lf 139100906021045) (lf 963856087936204828) (lf 139100906021045) (lf 139100906021045)) (node (lf 15906676901) (lf 860277697908342792) (lf 15906676901) (lf 15906676901)) (node (lf 8657838145) (lf 108858027245638) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1098989367538212938) (lf 1106053)) (node (lf 778273) (lf 1335368) (lf 846766896073637924) (lf 778273)) (node (lf 1564847) (lf 11677319208) (lf 1564847) (lf 1564847)) (node (lf 1908841) (lf 945830694914506760) (lf 1908841) (lf 1908841))) (node (node (lf 79791760605869319544422404) (lf 3506497) (lf 738665111853760520) (lf 79791760605869319544422404)) (node (lf 56628003266567) (lf 113262784528460) (lf 8560172053591711318066) (lf 56628003266567)) (node (lf 51132458688581) (lf 105564793733166) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449960527) (lf 1004400583371014164) (lf 7449960527) (lf 7449960527))) (node (node (lf 1187857) (lf 3342691) (lf 666609716838957068) (lf 1187857)) (node (lf 8929043885775664726162) (lf 85772107743256) (lf 9003074068540780544074) (lf 8929043885775664726162)) (node (lf 14430036119) (lf 138553095848026) (lf 14430036119) (lf 14430036119)) (node (lf 139104664461493) (lf 1099000915631702052) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5838921751) (lf 10939990040) (lf 6936723450620822208532) (lf 5838921751)) (node (lf 4362510361) (lf 8265123213309972791320) (lf 4362510361) (lf 4362510361)) (node (lf 2105569) (lf 1080987063388209224) (lf 2105569) (lf 2105569)) (node (lf 114852675792889672658288700) (lf 1099000916571226162) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 872488965) (lf 3490065) (lf 129749620613212) (lf 872488965)) (node (lf 1237135) (lf 16107724912) (lf 909817290856939556) (lf 1237135)) (node (lf 55530505183301) (lf 837768490630152232) (lf 55530505183301) (lf 55530505183301)) (node (lf 136905372803301) (lf 860268902083624972) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5033287691) (lf 3424585) (lf 8560054936911655288840) (lf 5033287691)) (node (lf 57727112241161) (lf 1135024766928781398) (lf 8560172059089269456956) (lf 57727112241161)) (node (lf 13893198023) (lf 136351522422836) (lf 13893198023) (lf 13893198023)) (node (lf 132507192107241) (lf 105013293318164) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187977) (lf 3482023) (lf 8560036924712169029644) (lf 1187977)) (node (lf 7852236853) (lf 1008889885857480728) (lf 7852236853) (lf 7852236853)) (node (lf 51133398278171) (lf 864790089602433076) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712130775) (lf 91265841201190) (lf 16712130775) (lf 16712130775))) (node (node (lf 88520954912905) (lf 1135014318682636312) (lf 7453331363877431509012) (lf 88520954912905)) (node (lf 103916399648923) (lf 1134992876326158364) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876131) (lf 8855401038958056620110) (lf 1876131) (lf 1876131)) (node (lf 1056879) (lf 1062972120223285308) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13221601413) (lf 3473695) (lf 6124949611188743929864) (lf 13221601413)) (node (lf 10805813401) (lf 878304193998700596) (lf 6936777503711955402790) (lf 10805813401)) (node (lf 98531217785703672605851654) (lf 981890277923356712) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846266603) (lf 1004410478438940684) (lf 16846266603) (lf 16846266603))) (node (node (lf 42333143965709) (lf 3227987) (lf 9002857859474782650376) (lf 42333143965709)) (node (lf 61026049810471) (lf 85771570872336) (lf 8707755023276515573828) (lf 61026049810471)) (node (lf 16107962512) (lf 131953878499386) (lf 16107962512) (lf 16107962512)) (node (lf 7852679219) (lf 1004393987374891044) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013756563) (lf 3219847) (lf 8560172032700990390284) (lf 12013756563)) (node (lf 134702859460757) (lf 138548666662936) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332555817037) (lf 864791189114060854) (lf 53332555817037) (lf 53332555817037)) (node (lf 141303956283625) (lf 1004418177033715754) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12550627467) (lf 1080971123422527516) (lf 9002902902068126203924) (lf 12550627467)) (node (lf 68723839311931) (lf 7084360458003596869660) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852630117) (lf 122609103093823) (lf 7852630117) (lf 7852630117)) (node (lf 2023647) (lf 1044942872669577284) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13355786375) (lf 3359023) (lf 7231790284410349322248) (lf 13355786375)) (node (lf 1466531) (lf 1135014320695902262) (lf 9002857878166480322602) (lf 1466531)) (node (lf 50033081294923) (lf 136347495530536) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429788193594314408012) (lf 1044957718492545036) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1171471) (lf 3277149) (lf 9002920909869565952008) (lf 1171471)) (node (lf 16107552912) (lf 123154966773776) (lf 9002956972751445442630) (lf 16107552912)) (node (lf 16443400341) (lf 16912449608) (lf 16443400341) (lf 16443400341)) (node (lf 13724936103172250681444) (lf 945860936114782244) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 86321931657349) (lf 10939924496) (lf 1044912086343974924) (lf 86321931657349)) (node (lf 855784546461073558) (lf 864774696171208728) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1826911) (lf 1116998268757835840) (lf 1826911) (lf 1826911)) (node (lf 16846250203) (lf 1004410480989077554) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736280084) (lf 119859854393384) (lf 6936723459416915230756) (lf 85837127663781805736280084)) (node (lf 139101174472861) (lf 1116978477548503068) (lf 139101174472861) (lf 139101174472861)) (node (lf 9003074085041038983332) (lf 747672311309844488) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17249050817) (lf 1044957722384859206) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1597573) (lf 3260681) (lf 122609640112210) (lf 1597573)) (node (lf 778263) (lf 1335372) (lf 7305793448880598712356) (lf 778263)) (node (lf 17248559293) (lf 12885426216) (lf 17248559293) (lf 17248559293)) (node (lf 66528037642341) (lf 74773166784520) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 84122371432581) (lf 3195205) (lf 6936723444023752441864) (lf 84122371432581)) (node (lf 100617059360903) (lf 136352529055820) (lf 9002902918560800620594) (lf 100617059360903)) (node (lf 51132458688525) (lf 117659421818926) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194343) (lf 1004406080929234964) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035172900632860393480) (lf 3260777) (lf 6125057699778824273932) (lf 10035172900632860393480)) (node (lf 4094074931) (lf 8043483061248158040088) (lf 8707908153360427843666) (lf 4094074931)) (node (lf 2040023) (lf 136355548954736) (lf 2040023) (lf 2040023)) (node (lf 2023543) (lf 1004400584578973734) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 878304192119652376) (lf 6936741465019331723284) (lf 12282159251)) (node (lf 8120606745) (lf 9298167903037351002136) (lf 8120606745) (lf 8120606745)) (node (lf 942181) (lf 1008919572671742028) (lf 942181) (lf 942181)) (node (lf 139105067180221) (lf 891816086688284732) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1409392645) (lf 3227925) (lf 134155384815708) (lf 1409392645)) (node (lf 8191210140627507527822) (lf 16913031292) (lf 945846087875969060) (lf 8191210140627507527822)) (node (lf 11953940559313576148996) (lf 981883680853491752) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136355080093924) (lf 738667311078342668) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 9597722763) (lf 3244363) (lf 7305712368694143107080) (lf 9597722763)) (node (lf 7046766601) (lf 1135026965952036954) (lf 8707773033276978577468) (lf 7046766601)) (node (lf 13893165199) (lf 12214403126) (lf 13893165199) (lf 13893165199)) (node (lf 16175194345) (lf 1044916484390510612) (lf 16175194345) (lf 16175194345))) (node (node (lf 3422724115) (lf 3178869) (lf 7231925394598193938444) (lf 3422724115)) (node (lf 33538661720085) (lf 95667712540696) (lf 33538661720085) (lf 33538661720085)) (node (lf 50033349713947) (lf 1008905279020531764) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577781975) (lf 1062954526560845862) (lf 16577781975) (lf 16577781975))) (node (node (lf 720660063086346376) (lf 10469531676) (lf 8707709960891962720276) (lf 720660063086346376)) (node (lf 138001394393243) (lf 102265050841116) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892515) (lf 8265123247394833252438) (lf 1892515) (lf 1892515)) (node (lf 909407) (lf 891820484734795844) (lf 909407) (lf 909407)))) (node (node (node (lf 1105927) (lf 3195173) (lf 7231754255613330292744) (lf 1105927)) (node (lf 10805780625) (lf 927848737702264884) (lf 8707709970787567370278) (lf 10805780625)) (node (lf 1035945575865442498) (lf 1135012667535654952) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943787) (lf 909832137485139980) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887797105876965343236) (lf 3359063) (lf 8560172030501967134728) (lf 9887797105876965343236)) (node (lf 11745452175) (lf 864770297587630096) (lf 8707773037675025088580) (lf 11745452175)) (node (lf 12470512453668972421186) (lf 113262583201856) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7718199347) (lf 1004400584444756004) (lf 7718199347) (lf 7718199347))) (node (node (lf 29139004497941) (lf 3506557) (lf 891789698207891468) (lf 29139004497941)) (node (lf 1098981675319574676) (lf 810731500911099928) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 51133398229021) (lf 8043708257722201391158) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056315) (lf 1044940128319766570) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 1335336) (lf 8707773011286746021908) (lf 1286173)) (node (lf 35738221977629) (lf 9297969746852769595420) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852564517) (lf 860264503768612872) (lf 7852564517) (lf 7852564517)) (node (lf 8658067577) (lf 1062972120760156228) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355901063) (lf 3162419) (lf 666607517815701512) (lf 13355901063)) (node (lf 10773348921001831055364) (lf 1116999922454822970) (lf 7453376411968333201450) (lf 10773348921001831055364)) (node (lf 99740291233317385855918146) (lf 1135020364117164072) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 139104396091621) (lf 1098983321835044876) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301723143) (lf 3375457) (lf 9002956938666584981512) (lf 5301723143)) (node (lf 1466419) (lf 6715425569931664982032) (lf 8707908146763358076998) (lf 1466419)) (node (lf 16443285653) (lf 15033172044) (lf 16443285653) (lf 16443285653)) (node (lf 13724936101522781798452) (lf 105014367060004) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10268876933) (lf 107212047974416) (lf 9003056020057410568204) (lf 10268876933)) (node (lf 9076653868811560468630) (lf 9150449835259330035736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 119852807848008) (lf 778319) (lf 778319)) (node (lf 2072701) (lf 945860937054306354) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186381) (lf 136352529055784) (lf 8707610890496253411364) (lf 103914386186381)) (node (lf 9298023808194401697948) (lf 1116978477548535836) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7047274567) (lf 1004400582565707784) (lf 7047274567) (lf 7047274567)) (node (lf 17248952513) (lf 1098987173548294214) (lf 17248952513) (lf 17248952513)))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 111057050501194) (lf 90117)) (node (lf 720662262378037388) (lf 13087703092) (lf 8707628904894762926116) (lf 720662262378037388)) (node (lf 532543) (lf 9298122869240100470812) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 891817738707189768) (lf 15638257863) (lf 15638257863))) (node (node (lf 22541666230281) (lf 3391803) (lf 6272631650169745866760) (lf 22541666230281)) (node (lf 125355399856260) (lf 113262784528456) (lf 8707773023381373927466) (lf 125355399856260)) (node (lf 129207314800843) (lf 1080987063388209192) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554371817700) (lf 1004392886789505044) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13892722831) (lf 3514795) (lf 9003056017858387312648) (lf 13892722831)) (node (lf 63225878437907) (lf 963849490866470928) (lf 8707809069770579001418) (lf 63225878437907)) (node (lf 65426781003799) (lf 136353267253326) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980549875) (lf 1044957720103157796) (lf 16980549875) (lf 16980549875))) (node (node (lf 6641530511650192507012) (lf 1008913528579162128) (lf 7305649324896429572116) (lf 6641530511650192507012)) (node (lf 4362526761) (lf 1116976278525247512) (lf 4362526761) (lf 4362526761)) (node (lf 1843297) (lf 1008919572671742024) (lf 1843297) (lf 1843297)) (node (lf 70926889558109) (lf 1044940128856637490) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 1204363) (lf 3244301) (lf 1062964968028889170) (lf 1204363)) (node (lf 1319055) (lf 14362632278) (lf 9002893903664964468772) (lf 1319055)) (node (lf 614467) (lf 14630469672) (lf 614467) (lf 614467)) (node (lf 108807751488355205487820872) (lf 1062954524547579912) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 83572548509830) (lf 3162439) (lf 8707610875103090622472) (lf 83572548509830)) (node (lf 1035927981061849222) (lf 1008919579315667022) (lf 1044932977064902706) (lf 1035927981061849222)) (node (lf 59929625468941) (lf 102266661453876) (lf 59929625468941) (lf 59929625468941)) (node (lf 1974385) (lf 1004411578487455764) (lf 1974385) (lf 1974385))) (node (node (lf 9731956877) (lf 3309933) (lf 7748371178268217606156) (lf 9731956877)) (node (lf 33538661834773) (lf 810731499300388888) (lf 1099008059235991644) (lf 33538661834773)) (node (lf 2040033) (lf 9297978763947629002798) (lf 2040033) (lf 2040033)) (node (lf 7986896983) (lf 1004410480183771174) (lf 7986896983) (lf 7986896983))) (node (node (lf 13745439023113) (lf 927848735823216664) (lf 7305712375291212873748) (lf 13745439023113)) (node (lf 1531963) (lf 819740897712603164) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 1008926169741606988) (lf 942187) (lf 942187)) (node (lf 1153060609606975724) (lf 103360267542588) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 4630814725) (lf 3424537) (lf 1099005860212703327) (lf 4630814725)) (node (lf 6509830173) (lf 107214061273134) (lf 1062939679261425700) (lf 6509830173)) (node (lf 47834058006599) (lf 1080963973643681832) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742763) (lf 860285394758287372) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624270987) (lf 3408207) (lf 9002812823478508863496) (lf 13624270987)) (node (lf 837765199679471754) (lf 1135043458626453624) (lf 1044938474623041596) (lf 837765199679471754)) (node (lf 16174932113) (lf 136351656640566) (lf 16174932113) (lf 16174932113)) (node (lf 1974509) (lf 1062972117538930708) (lf 1974509) (lf 1974509))) (node (node (lf 5570453523) (lf 3342709) (lf 846753701934104588) (lf 5570453523)) (node (lf 103915996995733) (lf 10201169944) (lf 103915996995733) (lf 103915996995733)) (node (lf 138003407855771) (lf 1135006070465986612) (lf 138003407855771) (lf 138003407855771)) (node (lf 66528440393833) (lf 1099000915765919782) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6107389979) (lf 107212853280796) (lf 8560172037099036901396) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 117658213859356) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990819) (lf 9298276025712291807322) (lf 1990819) (lf 1990819)) (node (lf 2105567) (lf 945863686705791044) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4764852231) (lf 3162407) (lf 8559919828922833928200) (lf 4764852231)) (node (lf 303139) (lf 107214598144054) (lf 1062940778773053478) (lf 303139)) (node (lf 57729259987013) (lf 131948912115752) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 1004418175020449804) (lf 1941613) (lf 1941613))) (node (node (lf 86321394720901) (lf 3539287) (lf 891787499184635912) (lf 86321394720901)) (node (lf 8781505959233624260750) (lf 1116971880478474256) (lf 9003056050843736145988) (lf 8781505959233624260750)) (node (lf 16309248211) (lf 138551351017536) (lf 16309248211) (lf 16309248211)) (node (lf 16443662515) (lf 1004410480049553444) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182836931262867980292) (lf 3473791) (lf 8560199054298754662412) (lf 10182836931262867980292)) (node (lf 3691405351) (lf 6863008534118911098904) (lf 3691405351) (lf 3691405351)) (node (lf 68725718491165) (lf 9298167921729048674362) (lf 68725718491165) (lf 68725718491165)) (node (lf 8255135803) (lf 1098983323848310826) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537319477269) (lf 107214597963816) (lf 9002956945263654748180) (lf 33537319477269)) (node (lf 106115557187741) (lf 9298023790048298139676) (lf 106115557187741) (lf 106115557187741)) (node (lf 15638241445) (lf 666607518017028104) (lf 15638241445) (lf 15638241445)) (node (lf 8658034785) (lf 945864786217418822) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 155659) (lf 3293443) (lf 1062960569982378058) (lf 155659)) (node (lf 846764701413179532) (lf 12886237248) (lf 8560090981101837107236) (lf 846764701413179532)) (node (lf 1581247) (lf 9298167905236374257692) (lf 1581247) (lf 1581247)) (node (lf 16577781959) (lf 909801897895477256) (lf 16577781959) (lf 16577781959))) (node (node (lf 79790579942186610048679940) (lf 3375425) (lf 7305649318299359805448) (lf 79790579942186610048679940)) (node (lf 30239724216359) (lf 131954482479176) (lf 9002857882564526833714) (lf 30239724216359)) (node (lf 1053955576127045770) (lf 1135043453861691432) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211047) (lf 860280997248581652) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892706439) (lf 3228003) (lf 7231790286609372577804) (lf 13892706439)) (node (lf 133603213615283) (lf 9298122862643030704144) (lf 1098989367538188362) (lf 133603213615283)) (node (lf 14430134471) (lf 136353804124246) (lf 14430134471) (lf 14430134471)) (node (lf 136905641205941) (lf 1062972118612672548) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3691175955) (lf 878287699444989976) (lf 8560027921910960783380) (lf 3691175955)) (node (lf 8120623145) (lf 1134990677303197720) (lf 8120623145) (lf 8120623145)) (node (lf 12987084341976450695200) (lf 1135024762163740744) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727329235005) (lf 1098976173398417458) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1597587) (lf 3375377) (lf 1099000918718709842) (lf 1597587)) (node (lf 1269903) (lf 15033720928) (lf 8707755005684329529380) (lf 1269903)) (node (lf 1663171) (lf 16912449576) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487591464) (lf 1098983321566609416) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 2885787659) (lf 3293511) (lf 7453250292487068925960) (lf 2885787659)) (node (lf 57727112241189) (lf 981902379597906006) (lf 7305793462074738245692) (lf 57727112241189)) (node (lf 12322848423038629232654) (lf 119858847760436) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1657395039200723052) (lf 945860935041040404) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9731940489) (lf 3408241) (lf 9002749775282748817420) (lf 9731940489)) (node (lf 64324987412501) (lf 83567984312344) (lf 64324987412501) (lf 64324987412501)) (node (lf 136354475983000) (lf 819754093328646196) (lf 136354475983000) (lf 136354475983000)) (node (lf 7986667575) (lf 945847187588923430) (lf 7986667575) (lf 7986667575))) (node (node (lf 84122774184073) (lf 1008895936929988632) (lf 9002812830075578630164) (lf 84122774184073)) (node (lf 94905178124558541550665754) (lf 1008892084880736284) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925349) (lf 1135030259721961548) (lf 1925349) (lf 1925349)) (node (lf 1139548161054703804) (lf 1044940129527726140) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13221568645) (lf 3490077) (lf 1099008066416705644) (lf 13221568645)) (node (lf 4362346513) (lf 1116999921649516590) (lf 9003074047650059616292) (lf 4362346513)) (node (lf 56630687883271) (lf 105558217064488) (lf 56630687883271) (lf 56630687883271)) (node (lf 8255266859) (lf 1004406080392364044) (lf 8255266859) (lf 8255266859))) (node (node (lf 7453250302387237781643) (lf 3539279) (lf 846751502910849032) (lf 7453250302387237781643)) (node (lf 8633913991695749628042) (lf 7084234350616960499728) (lf 9003074060844199149628) (lf 8633913991695749628042)) (node (lf 16107815056) (lf 12482871354) (lf 16107815056) (lf 16107815056)) (node (lf 2105585) (lf 1099000914557960212) (lf 2105585) (lf 2105585))) (node (node (lf 14161191059) (lf 3473785) (lf 7305793435686459179020) (lf 14161191059)) (node (lf 134702322573461) (lf 123155503644696) (lf 134702322573461) (lf 134702322573461)) (node (lf 1126021967331868826) (lf 837769591349788726) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 13872528070710259515496) (lf 891817740988891178) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14698127515) (lf 981870486713819164) (lf 891794096254402580) (lf 14698127515)) (node (lf 1548349) (lf 136349911810076) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 105014367084580) (lf 7852597349) (lf 7852597349)) (node (lf 2056415) (lf 107758515617860) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9597689991) (lf 3244331) (lf 6272559592575707807752) (lf 9597689991)) (node (lf 1351843) (lf 1008913531129298998) (lf 801734198334734378) (lf 1351843)) (node (lf 1477237857281687560) (lf 117653516156968) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 110016824881924623630630988) (lf 122604942491660) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 85771571798154) (lf 3178845) (lf 909801897694150664) (lf 85771571798154)) (node (lf 16174817425) (lf 105562780467216) (lf 945864779573641286) (lf 16174817425)) (node (lf 2007251) (lf 15033172040) (lf 2007251) (lf 2007251)) (node (lf 2007157) (lf 909832139095752740) (lf 2007157) (lf 2007157))) (node (node (lf 10268876947) (lf 113262784528419) (lf 8560235083095773691916) (lf 10268876947)) (node (lf 135801968418983) (lf 8264961083723387158552) (lf 135801968418983) (lf 135801968418983)) (node (lf 105181121531399715726917660) (lf 963875879145537600) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16980598971) (lf 1004406082942500914) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569877) (lf 13086851112) (lf 8707908119275567382548) (lf 51131384569877)) (node (lf 139100906021021) (lf 981870486714122268) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443547845) (lf 738665112055087112) (lf 16443547845) (lf 16443547845)) (node (lf 17249050873) (lf 122608834805830) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1138821) (lf 3408135) (lf 1099000918181838922) (lf 1138821)) (node (lf 221207) (lf 589891) (lf 8560136017098110894116) (lf 221207)) (node (lf 1581121) (lf 12080021544) (lf 1581121) (lf 1581121)) (node (lf 66528037642343) (lf 1004418174752014344) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 79791760605869320014209030) (lf 3522881) (lf 8560027915313891016712) (lf 79791760605869320014209030)) (node (lf 88858040197222780681601030) (lf 117660831105100) (lf 9002893911361545863218) (lf 88858040197222780681601030)) (node (lf 59928551710789) (lf 11677532206) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449927727) (lf 846758098034458644) (lf 7449927727) (lf 7449927727))) (node (node (lf 9346855575561) (lf 3178857) (lf 8559955859918876213260) (lf 9346855575561)) (node (lf 8929061900174174208146) (lf 6715317487938654404632) (lf 1044950569250947154) (lf 8929061900174174208146)) (node (lf 135804116066455) (lf 131956428636256) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549813) (lf 860280998456541222) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893331) (lf 13087473688) (lf 747678908178284564) (lf 10268893331)) (node (lf 8120705077) (lf 9150566928849641881624) (lf 8120705077) (lf 8120705077)) (node (lf 1843361) (lf 1135030259721961544) (lf 1843361) (lf 1843361)) (node (lf 114852675792889672121417788) (lf 882810542942093372) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1409359877) (lf 3522833) (lf 129757338239068) (lf 1409359877)) (node (lf 1564823) (lf 16644333688) (lf 8560199067492894195748) (lf 1564823)) (node (lf 11953940561512800755778) (lf 864790088797028392) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1117024664621465828) (lf 666609717040283660) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 2885902347) (lf 3457353) (lf 8707628889501600137224) (lf 2885902347)) (node (lf 2751766537) (lf 1008926176385433690) (lf 8707746011679214305340) (lf 2751766537)) (node (lf 16040714443) (lf 138550545711156) (lf 16040714443) (lf 16040714443)) (node (lf 16175194349) (lf 81370236551188) (lf 16175194349) (lf 16175194349))) (node (node (lf 1319057) (lf 3506545) (lf 7231889365801174908940) (lf 1319057)) (node (lf 3557072917) (lf 1080947480969150488) (lf 3557072917) (lf 3557072917)) (node (lf 67626206978123) (lf 9150449850652492824628) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130743) (lf 122606687322150) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805780629) (lf 107212853018652) (lf 7748479269057321205780) (lf 10805780629)) (node (lf 138001394393267) (lf 95667980976156) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925351) (lf 9298122896727891165262) (lf 1925351) (lf 1925351)) (node (lf 1056863) (lf 1098983325056270396) (lf 1056863) (lf 1056863)))) (node (node (node (lf 11074183301) (lf 3490079) (lf 6272523563778688778248) (lf 11074183301)) (node (lf 10805813393) (lf 878307492533633076) (lf 9002812839971183280166) (lf 10805813393)) (node (lf 98531217821732469624815622) (lf 1008911876090232872) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726091) (lf 891817738975625228) (lf 15906726091) (lf 15906726091))) (node (node (lf 42333143932933) (lf 3277139) (lf 7305793433487435923464) (lf 42333143932933)) (node (lf 11142328850567594852366) (lf 7084252365015470014480) (lf 9002902928456405270596) (lf 11142328850567594852366)) (node (lf 1728595) (lf 136351925076026) (lf 1728595) (lf 1728595)) (node (lf 7986896947) (lf 860280998322323492) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161240211) (lf 3391869) (lf 8707745985290935238668) (lf 14161240211)) (node (lf 134702322458773) (lf 6715425574329711493144) (lf 134702322458773) (lf 134702322458773)) (node (lf 68725987057755) (lf 9150449851752004452406) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712114409) (lf 105014769713194) (lf 16712114409) (lf 16712114409))) (node (node (lf 14698111115) (lf 1116999920441557020) (lf 7748542319452104507412) (lf 14698111115)) (node (lf 33539064504349) (lf 810733699665920028) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315693637) (lf 122609640030271) (lf 7315693637) (lf 7315693637)) (node (lf 2023615) (lf 1044957722250641476) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11208351879) (lf 3457327) (lf 7305577260705321746440) (lf 11208351879)) (node (lf 1351717) (lf 107214866546746) (lf 7305793452179133595690) (lf 1351717)) (node (lf 58829979623499) (lf 138546787221544) (lf 58829979623499) (lf 58829979623499)) (node (lf 13429788191944845590604) (lf 1062954524816015372) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3154255887) (lf 3293533) (lf 945830694713180168) (lf 3154255887)) (node (lf 131954281660560) (lf 131951059927056) (lf 1044943972181180486) (lf 131954281660560)) (node (lf 2007237) (lf 13825065036) (lf 2007237) (lf 2007237)) (node (lf 112434676557187077582389300) (lf 945846088077295652) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 99516339658901) (lf 13087408144) (lf 1062926485121892364) (lf 99516339658901)) (node (lf 1107989974220161190) (lf 864774696439644184) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 794719) (lf 1135012667535753280) (lf 794719) (lf 794719)) (node (lf 16846250171) (lf 891817741525762098) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280076) (lf 123156241842216) (lf 7231871364596804927524) (lf 85837127663781805736280076)) (node (lf 139100905971869) (lf 1134992876326420508) (lf 139100905971869) (lf 139100905971869)) (node (lf 1892455) (lf 1004393985495842824) (lf 1892455) (lf 1892455)) (node (lf 17249018097) (lf 1062958376529264710) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 1044950575089516626) (lf 1138823)) (node (lf 778255) (lf 622659) (lf 7453367401470543560740) (lf 778255)) (node (lf 1153027620231151776) (lf 589864) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 66528037642313) (lf 122604674056200) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 684626317392527492) (lf 3227973) (lf 7231871349203642138632) (lf 684626317392527492)) (node (lf 127005875364007) (lf 138546787221539) (lf 909824987438334002) (lf 127005875364007)) (node (lf 59928551710733) (lf 131953073193006) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194319) (lf 882810540257738772) (lf 16175194319) (lf 16175194319))) (node (node (lf 1224988445433233416) (lf 3309929) (lf 6936714439023520940044) (lf 1224988445433233416)) (node (lf 3557187621) (lf 8264843990133075312664) (lf 9003056058540317540434) (lf 3557187621)) (node (lf 1761433) (lf 138554572243056) (lf 1761433) (lf 1761433)) (node (lf 8121147507) (lf 860290894061338662) (lf 8121147507) (lf 8121147507))) (node (node (lf 12282159239) (lf 878307490654584856) (lf 7453250299084138692628) (lf 12282159239)) (node (lf 4362412057) (lf 9150666008041444212760) (lf 4362412057) (lf 4362412057)) (node (lf 827459) (lf 981902372551442508) (lf 827459) (lf 827459)) (node (lf 141304224719085) (lf 1004411581171810364) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2483134469) (lf 3277077) (lf 1062977068226936936) (lf 2483134469)) (node (lf 1318945) (lf 878300895061114926) (lf 8560235096289913225252) (lf 1318945)) (node (lf 11953940561512599404548) (lf 1008905279020367912) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136355549880550) (lf 1004392886252634124) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 10403029131) (lf 3260747) (lf 7453286321284087955464) (lf 10403029131)) (node (lf 1400875) (lf 1117015865977405536) (lf 9002920938456868274236) (lf 1400875)) (node (lf 16040714383) (lf 12214435894) (lf 16040714383) (lf 16040714383)) (node (lf 1974511) (lf 1044957719029415956) (lf 1974511) (lf 1974511))) (node (node (lf 5570207763) (lf 3195253) (lf 9002812825677532119052) (lf 5570207763)) (node (lf 64325524299813) (lf 98966247473176) (lf 64325524299813) (lf 64325524299813)) (node (lf 104576584825608357357961242) (lf 1135006070465953844) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781943) (lf 1062940778773078054) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 13087506460) (lf 9002857866071852417044) (lf 1269787)) (node (lf 102816351084699) (lf 105563585773596) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 9150566962934502342742) (lf 1990891) (lf 1990891)) (node (lf 115457138689183988937637950) (lf 1004411581708681284) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1006706695) (lf 3227941) (lf 7305541231908302716936) (lf 1006706695)) (node (lf 12953329817) (lf 981891933230809140) (lf 8560172046994641551398) (lf 12953329817)) (node (lf 963883583311200390) (lf 5100863528) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846250187) (lf 909804096918732812) (lf 16846250187) (lf 16846250187))) (node (node (lf 9887797112474236461066) (lf 3408215) (lf 8707745983091911983112) (lf 9887797112474236461066)) (node (lf 16040452267) (lf 79169937801232) (lf 9002920942854914785348) (lf 16040452267)) (node (lf 12470404365078690807826) (lf 117660629778496) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 111830139851395719213236274) (lf 860290893927120932) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 83417800140907063963435012) (lf 3359103) (lf 8560181039900245147660) (lf 83417800140907063963435012)) (node (lf 1098977826827436180) (lf 8043591147639215128600) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 68725718605853) (lf 8265123229802647207990) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615731) (lf 1044928579018416170) (lf 8389615731) (lf 8389615731))) (node (node (lf 15944730714125) (lf 548904) (lf 9002920916466635718676) (lf 15944730714125)) (node (lf 68723839311925) (lf 7084369465202851627036) (lf 68723839311925) (lf 68723839311925)) (node (lf 6778560549) (lf 630578720997998600) (lf 6778560549) (lf 6778560549)) (node (lf 8658067569) (lf 1098986074036666436) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13356032135) (lf 3227955) (lf 8559955857719852957704) (lf 13356032135)) (node (lf 88255274414891845003001860) (lf 927848738507571264) (lf 8560181056392919564330) (lf 88255274414891845003001860)) (node (lf 99739700883462732043010058) (lf 981902372551442472) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1135039063399416036) (lf 1098955282677751820) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5301985295) (lf 3408225) (lf 1044909887320719368) (lf 5301985295)) (node (lf 32439284441139) (lf 810727102864588816) (lf 9003056051943247773766) (lf 32439284441139)) (node (lf 134154513055892) (lf 16107044940) (lf 134154513055892) (lf 134154513055892)) (node (lf 13724936103172250566708) (lf 90166329573412) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 12147957909) (lf 107212048007184) (lf 9003074034455920082956) (lf 12147957909)) (node (lf 4362526773) (lf 9298023787849274884120) (lf 4362526773) (lf 4362526773)) (node (lf 1843423) (lf 123151745384520) (lf 1843423) (lf 1843423)) (node (lf 68727732084845) (lf 1004418177570586674) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 88521223348365) (lf 138551552344104) (lf 6936741473815424745508) (lf 88521223348365)) (node (lf 1135012671898730652) (lf 1134992876326453276) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047274535) (lf 1004406080123928584) (lf 7047274535) (lf 7047274535)) (node (lf 17248821441) (lf 1098987168514957382) (lf 17248821441) (lf 17248821441)))))) (node (node (node (node (node (lf 155653) (lf 3227907) (lf 122609103241290) (lf 155653)) (node (lf 846764701413228692) (lf 12215148598) (lf 6936777502612443775012) (lf 846764701413228692)) (node (lf 516155) (lf 8265123215508996046876) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 891787499385962504) (lf 15638257831) (lf 15638257831))) (node (node (lf 40133852274697) (lf 3506491) (lf 6567779555349635563528) (lf 40133852274697)) (node (lf 1026919682161262724) (lf 117660831105096) (lf 9002920928561263624234) (lf 1026919682161262724)) (node (lf 120410416439435) (lf 1135030259721961512) (lf 120410416439435) (lf 120410416439435)) (node (lf 138554573168868) (lf 860278798225293332) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 11745222795) (lf 3539297) (lf 9003074032256896827400) (lf 11745222795)) (node (lf 92487031301390908245950482) (lf 1008885487811264528) (lf 9002956974950468698186) (lf 92487031301390908245950482)) (node (lf 12618104422856248672326) (lf 138552290541646) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980582645) (lf 1062939679261188132) (lf 16980582645) (lf 16980582645))) (node (node (lf 1237015) (lf 1080971122617221136) (lf 7453223277486374420500) (lf 1237015)) (node (lf 4362526745) (lf 981868287690899480) (lf 4362526745) (lf 4362526745)) (node (lf 70925010313249) (lf 981902372551442504) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889492573) (lf 1044957721042681906) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1335435) (lf 3260685) (lf 1062972121699680338) (lf 1335435)) (node (lf 1564833) (lf 14362894422) (lf 7748524313849688014884) (lf 1564833)) (node (lf 680003) (lf 15033172008) (lf 680003) (lf 680003)) (node (lf 108807751488355205487820840) (lf 1062924286098661384) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 83572548509828) (lf 3211591) (lf 9002758780282980319240) (lf 83572548509828)) (node (lf 8486322024707295297670) (lf 1080977173353726030) (lf 1098976173398655026) (lf 8486322024707295297670)) (node (lf 1695823) (lf 105565196386356) (lf 1695823) (lf 1695823)) (node (lf 62129856946281) (lf 909832138022010900) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731956873) (lf 3342701) (lf 738667310877016076) (lf 9731956873)) (node (lf 64325524299827) (lf 819738698689347608) (lf 9003074085033454960744) (lf 64325524299827)) (node (lf 1843353) (lf 9298023799943902789678) (lf 1843353) (lf 1843353)) (node (lf 7986896951) (lf 1004411579695415334) (lf 7986896951) (lf 7986896951))) (node (node (lf 18143619751945) (lf 963859940656201752) (lf 801722103706828820) (lf 18143619751945)) (node (lf 33539064487979) (lf 864776894657396764) (lf 33539064487979) (lf 33539064487979)) (node (lf 876579) (lf 1135026961187029068) (lf 876579) (lf 876579)) (node (lf 9445872513900345131196) (lf 105015977672764) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9463472261) (lf 3375389) (lf 1099005867393450088) (lf 9463472261)) (node (lf 2214797329) (lf 927848737299611694) (lf 1098968476817260580) (lf 2214797329)) (node (lf 56630687899719) (lf 1116992771199516712) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449960523) (lf 1004400582834143244) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476885643) (lf 3440975) (lf 7231970428395444469768) (lf 11476885643)) (node (lf 1053944579064422562) (lf 684626310882066448) (lf 1062952873400959036) (lf 1053944579064422562)) (node (lf 16175079569) (lf 138550679928886) (lf 16175079569) (lf 16175079569)) (node (lf 17248952553) (lf 1098959680724000788) (lf 17248952553) (lf 17248952553))) (node (node (lf 10134659219) (lf 3252619) (lf 8560136003903971360780) (lf 10134659219)) (node (lf 134702859460787) (lf 113259898847256) (lf 134702859460787) (lf 134702859460787)) (node (lf 138003407790235) (lf 8043708256622689763380) (lf 138003407790235) (lf 138003407790235)) (node (lf 8121147497) (lf 882810541734133802) (lf 8121147497) (lf 8121147497))) (node (node (lf 10537361555) (lf 107212853313564) (lf 8707745989688981749780) (lf 10537361555)) (node (lf 9224227824150620029082) (lf 119857237147676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8929278100447367282850) (lf 9298276029010826690656) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105535) (lf 945863680263340100) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4764917767) (lf 3260711) (lf 8707493781512778776584) (lf 4764917767)) (node (lf 319523) (lf 963877534855512118) (lf 8707908129171172032550) (lf 319523)) (node (lf 40136939708425) (lf 136347495497768) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722712141) (lf 76971988475916) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 702640716170477700) (lf 3359067) (lf 8707754990291166740488) (lf 702640716170477700)) (node (lf 12953444497) (lf 1134986279256391696) (lf 9003074065242245660740) (lf 12953444497)) (node (lf 14698569875) (lf 622664) (lf 14698569875) (lf 14698569875)) (node (lf 16577880243) (lf 891817740586237988) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182836931263069331460) (lf 3506559) (lf 8707773006888699510796) (lf 10182836931263069331460)) (node (lf 30239992635415) (lf 7084369463003828371480) (lf 30239992635415) (lf 30239992635415)) (node (lf 12839492374438441861196) (lf 105558217130048) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 16980599027) (lf 1098971775352168490) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129505521677) (lf 107214866432040) (lf 1044916484390486036) (lf 51129505521677)) (node (lf 139101174472891) (lf 85767007830044) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443613413) (lf 1004384089891045384) (lf 16443613413) (lf 16443613413)) (node (lf 8657969249) (lf 945864779774967878) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 1062972121162809418) (lf 286739)) (node (lf 270359) (lf 13087801408) (lf 9002812838871671652388) (lf 270359)) (node (lf 1564859) (lf 9150666010240467468316) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 1004413776705437704) (lf 16577781927) (lf 16577781927))) (node (node (lf 79791760533807327459983364) (lf 3408193) (lf 7453223270889304653832) (lf 79791760533807327459983364)) (node (lf 30239724199943) (lf 136352529055816) (lf 7305793456577180106802) (lf 30239724199943)) (node (lf 1053962173196812426) (lf 98967723868206) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211023) (lf 1004396185324437524) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892968591) (lf 3260771) (lf 7453151215494289850380) (lf 13892968591)) (node (lf 6863008549520194945170) (lf 8265123208911926280208) (lf 8707908148962381332554) (lf 6863008549520194945170)) (node (lf 16577650899) (lf 123159932829786) (lf 16577650899) (lf 16577650899)) (node (lf 16712114357) (lf 1098983323445657636) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838659603) (lf 89620398538776) (lf 8707601874500905631764) (lf 5838659603)) (node (lf 8120623129) (lf 7896134288639582126104) (lf 8120623129) (lf 8120623129)) (node (lf 12987084341976450695200) (lf 1008926169741606984) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68726792364093) (lf 1098983324385181746) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 7158066364012550996100) (lf 3440913) (lf 127550328922204) (lf 7158066364012550996100)) (node (lf 1564827) (lf 15033983072) (lf 9002902910864219226148) (lf 1564827)) (node (lf 1728707) (lf 1135002771930857512) (lf 1728707) (lf 1728707)) (node (lf 108807751488355205353373736) (lf 1098953083654496264) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5033271307) (lf 3342663) (lf 7748398197666958622728) (lf 5033271307)) (node (lf 2751782921) (lf 1080981571400237142) (lf 7453367414664683094076) (lf 2751782921)) (node (lf 12322920488879339945998) (lf 123157382692916) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200723048) (lf 945837291984273428) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10805715085) (lf 3441009) (lf 6936723446222775697420) (lf 10805715085)) (node (lf 4094074917) (lf 927825091356852248) (lf 4094074917) (lf 4094074917)) (node (lf 1794139) (lf 9150404814656219037748) (lf 1794139) (lf 1794139)) (node (lf 16712130803) (lf 1004418176765280294) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893333) (lf 1080971123154092056) (lf 7231970434992514236436) (lf 10268893333)) (node (lf 94905178124558541550600218) (lf 1080949679992406044) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990885) (lf 1135043453861691468) (lf 1990885) (lf 1990885)) (node (lf 1153060609204256956) (lf 1044957721713770556) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 10000375941) (lf 3522845) (lf 5460866824533992112136) (lf 10000375941)) (node (lf 6509830161) (lf 1135014320159031342) (lf 6936741474914936373286) (lf 6509830161)) (node (lf 98531217821735768226848834) (lf 927847081589604392) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7181262891) (lf 882810539720867852) (lf 7181262891) (lf 7181262891))) (node (node (lf 1155085) (lf 3162451) (lf 8560136001704948105224) (lf 1155085)) (node (lf 1433647) (lf 9150269686876188377104) (lf 7453376426261984362564) (lf 1433647)) (node (lf 131956429406352) (lf 113262180548666) (lf 131956429406352) (lf 131956429406352)) (node (lf 1990771) (lf 860278799299035172) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 3506553) (lf 7453367388276404027404) (lf 12013723795)) (node (lf 103915996881045) (lf 131951596797976) (lf 103915996881045) (lf 103915996881045)) (node (lf 1126021967331803290) (lf 9150422830154240180278) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 136905775554793) (lf 1004411579963850794) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12550627475) (lf 981891931620196380) (lf 8560181044298291658772) (lf 12550627475)) (node (lf 35738222026805) (lf 138548935098396) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047258181) (lf 122608700391487) (lf 7047258181) (lf 7047258181)) (node (lf 2056383) (lf 122608700588100) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10134560903) (lf 3309867) (lf 6567707497755597504520) (lf 10134560903)) (node (lf 1368227) (lf 1080971125167358006) (lf 9002812842170206535722) (lf 1368227)) (node (lf 1477237857281671176) (lf 119852807847976) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 13429788193594314408036) (lf 1044940126306500620) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 85771370446980) (lf 3195229) (lf 8560199052099731406856) (lf 85771370446980)) (node (lf 12886327440) (lf 9664266256) (lf 8560235114981610897478) (lf 12886327440)) (node (lf 1728661) (lf 16107044936) (lf 1728661) (lf 1728661)) (node (lf 66528306159669) (lf 909817291058266148) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10537312403) (lf 878287698908119056) (lf 8707809035685718540300) (lf 10537312403)) (node (lf 135801968418967) (lf 9150404799263056248856) (lf 135801968418967) (lf 135801968418967)) (node (lf 12839492372788972978204) (lf 981890277923455040) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 16846315739) (lf 882810542271004722) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569869) (lf 113262784528424) (lf 9003056024455457079316) (lf 51131384569869)) (node (lf 106115557138589) (lf 1008892084880998428) (lf 106115557138589) (lf 106115557138589)) (node (lf 16443547813) (lf 1004392885984198664) (lf 16443547813) (lf 16443547813)) (node (lf 17249050865) (lf 1044943978019749958) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1204357) (lf 3457287) (lf 115461539463250) (lf 1204357)) (node (lf 221199) (lf 1597512) (lf 8707709969688055742500) (lf 221199)) (node (lf 11806492703664705601568) (lf 12214255656) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66527500755017) (lf 74772965220360) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 79791760605869320014209028) (lf 3547567) (lf 8707601867903835865096) (lf 79791760605869320014209028)) (node (lf 88859811084653856798556166) (lf 123156241842252) (lf 891810588928819250) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 11677564974) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449731119) (lf 860290892853379092) (lf 7449731119) (lf 7449731119))) (node (node (lf 18143082815497) (lf 3211625) (lf 8707529812508821061644) (lf 18143082815497)) (node (lf 8929061901273685835922) (lf 7084252369413516525592) (lf 1062964968028864594) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 136354475212896) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547829) (lf 1004396186532397094) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893319) (lf 878300893584719896) (lf 8707610881700160389140) (lf 10268893319)) (node (lf 3557105689) (lf 9298140881439586730008) (lf 3557105689) (lf 3557105689)) (node (lf 843877) (lf 963883575726948428) (lf 843877) (lf 843877)) (node (lf 139105067245805) (lf 882808887433527356) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 2483101701) (lf 3178773) (lf 134153237332060) (lf 2483101701)) (node (lf 1826967) (lf 16644595832) (lf 8707773020082839044132) (lf 1826967)) (node (lf 11953832472922519257092) (lf 98960878764072) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1117024664621465828) (lf 1004384090159480844) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5033385995) (lf 3162443) (lf 9002776794681489833992) (lf 5033385995)) (node (lf 7046766629) (lf 1080983770423492698) (lf 8560181066288524214332) (lf 7046766629)) (node (lf 13893197967) (lf 102266795671606) (lf 13893197967) (lf 13893197967)) (node (lf 16175194349) (lf 122605479362580) (lf 16175194349) (lf 16175194349))) (node (node (lf 1204243) (lf 3539313) (lf 7453250294686092181516) (lf 1204243)) (node (lf 7852171301) (lf 1116976278524985368) (lf 7852171301) (lf 7852171301)) (node (lf 51133398212635) (lf 98961147363380) (lf 51133398212635) (lf 51133398212635)) (node (lf 16577880279) (lf 1044940128051331110) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268876937) (lf 10469269532) (lf 846758099980615700) (lf 10268876937)) (node (lf 103916399583387) (lf 98966515908636) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990887) (lf 8265123242996786741326) (lf 1990887) (lf 1990887)) (node (lf 1007727) (lf 1099000917242314812) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13221666949) (lf 3522847) (lf 6567671468958578475016) (lf 13221666949)) (node (lf 12953329821) (lf 107214463893556) (lf 846767995585265702) (lf 12953329821)) (node (lf 98531217821735768159698950) (lf 1080969471201902632) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726059) (lf 891789698409218060) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887580933094851559428) (lf 3293523) (lf 7453367386077380771848) (lf 9887580933094851559428)) (node (lf 11142328850567594819598) (lf 8264843985735028801552) (lf 909834883042984004) (lf 11142328850567594819598)) (node (lf 63228026216531) (lf 12885491776) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255332435) (lf 1004396186398179364) (lf 8255332435) (lf 8255332435))) (node (node (lf 14161436819) (lf 3416479) (lf 9002893890470824935436) (lf 14161436819)) (node (lf 846776247694688404) (lf 7084360455804573614104) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 53332555816989) (lf 1116992771199664182) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249018089) (lf 93464864456746) (lf 17249018089) (lf 17249018089))) (node (node (lf 14698373275) (lf 1135014318951071772) (lf 909808494763917332) (lf 14698373275)) (node (lf 68723570860085) (lf 810733699934355484) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315693605) (lf 14966030399) (lf 7315693605) (lf 7315693605)) (node (lf 1958079) (lf 1062957277017636932) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13355835527) (lf 3506479) (lf 7453151213295266594824) (lf 13355835527)) (node (lf 10773132748219717271556) (lf 981891933633462330) (lf 7453367404769078444074) (lf 10773132748219717271556)) (node (lf 50032947060747) (lf 981897974504865832) (lf 50032947060747) (lf 50032947060747)) (node (lf 13429788193594314358860) (lf 1062926485121916940) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 5301739535) (lf 3342685) (lf 8560235080896750436360) (lf 5301739535)) (node (lf 131954281660560) (lf 136349106503696) (lf 1062958370959097926) (lf 131954281660560)) (node (lf 1613973) (lf 14362001484) (lf 1613973) (lf 1613973)) (node (lf 13724936103172250681396) (lf 1004418176631062564) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10537345173) (lf 878300893047848976) (lf 1098955282677727244) (lf 10537345173)) (node (lf 1107989974220161174) (lf 8043645190834743672856) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778331) (lf 9298140903429819285568) (lf 778331) (lf 778331)) (node (lf 16846119099) (lf 1004411580500721714) (lf 16846119099) (lf 16846119099))) (node (node (lf 86322065875085) (lf 123158389325864) (lf 747687704271306788) (lf 86322065875085)) (node (lf 864795044787683484) (lf 981870486714155036) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 7449944167) (lf 860280996443275272) (lf 7449944167) (lf 7449944167)) (node (lf 17249018049) (lf 1062958370959122502) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 1044950569250971730) (lf 1204359)) (node (lf 86441664369572614215221262) (lf 1597516) (lf 882795693092667428) (lf 86441664369572614215221262)) (node (lf 1597507) (lf 622632) (lf 1597507) (lf 1597507)) (node (lf 66528037642281) (lf 1044940126038065160) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 684626317392527492) (lf 3260741) (lf 7748380183268449107976) (lf 684626317392527492)) (node (lf 819750800901554310) (lf 138551552344140) (lf 9002920932959310135346) (lf 819750800901554310)) (node (lf 59929625468997) (lf 136351119769646) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194287) (lf 882786897200971796) (lf 16175194287) (lf 16175194287))) (node (node (lf 1224996691971784716) (lf 3178861) (lf 7231862344203410636812) (lf 1224996691971784716)) (node (lf 3557187605) (lf 9150287705672744402968) (lf 9003074072938827055186) (lf 3557187605)) (node (lf 16711950551) (lf 138555109113976) (lf 16711950551) (lf 16711950551)) (node (lf 8121147495) (lf 1004406082137194534) (lf 8121147495) (lf 8121147495))) (node (node (lf 14429905047) (lf 107212584845336) (lf 8707628896098669903892) (lf 14429905047)) (node (lf 8120705065) (lf 9298275989428408090648) (lf 8120705065) (lf 8120705065)) (node (lf 876647) (lf 1008923970718318668) (lf 876647) (lf 876647)) (node (lf 141304224719037) (lf 1004413780195098684) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4630618117) (lf 3293461) (lf 1062977062656868447) (lf 4630618117)) (node (lf 2214830105) (lf 878301994572759086) (lf 8707809048879858073636) (lf 2214830105)) (node (lf 15369543813) (lf 864791188308672552) (lf 15369543813) (lf 15369543813)) (node (lf 136355549880548) (lf 860278797688422412) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 11476770955) (lf 3293515) (lf 7748434226463977652232) (lf 11476770955)) (node (lf 58827831894059) (lf 1135030264486920288) (lf 945859282015502396) (lf 58827831894059)) (node (lf 8781650092016033906830) (lf 119858981978166) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177961) (lf 1062930883168165908) (lf 16175177961) (lf 16175177961))) (node (node (lf 5570224147) (lf 3228021) (lf 7231970430594467725324) (lf 5570224147)) (node (lf 64325524299797) (lf 100065759117336) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357895706) (lf 981883680853688372) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577650871) (lf 1062972118746890278) (lf 16577650871) (lf 16577650871))) (node (node (lf 3959660571) (lf 878297595318222876) (lf 7305793440084505690132) (lf 3959660571)) (node (lf 138001260109995) (lf 10469572636) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925315) (lf 8855446081551400173658) (lf 1925315) (lf 1925315)) (node (lf 2105595) (lf 909834889686761540) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1543577607) (lf 3260709) (lf 7453115184498247565320) (lf 1543577607)) (node (lf 12953329809) (lf 1008913530995081268) (lf 909818390368567334) (lf 12953329809)) (node (lf 1035941177349128326) (lf 113254932742184) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250155) (lf 1004413776973873164) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887797112474035109892) (lf 3424599) (lf 9002893888271801679880) (lf 9887797112474035109892)) (node (lf 11745419407) (lf 981863889644093456) (lf 1044942872669552708) (lf 11745419407)) (node (lf 12470512451469747699730) (lf 123158187999296) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577896691) (lf 1004406082002976804) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182728842672787832836) (lf 3383707) (lf 9002902897670079692812) (lf 10182728842672787832836)) (node (lf 9002857884217955877012) (lf 8264952076524132401176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 68725987057741) (lf 9150449853951027707962) (lf 68725987057741) (lf 68725987057741)) (node (lf 8389615707) (lf 1044957720505810986) (lf 8389615707) (lf 8389615707))) (node (node (lf 33537051025429) (lf 1597480) (lf 945837291782946836) (lf 33537051025429)) (node (lf 68723839311901) (lf 9297996768450533867548) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906709733) (lf 1004379691844468744) (lf 15906709733) (lf 15906709733)) (node (lf 8658067553) (lf 1098986069003329604) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 7305658333200028598407) (lf 3277107) (lf 8707529810309797806088) (lf 7305658333200028598407)) (node (lf 10773348927598900822020) (lf 1116999922857476160) (lf 7748542331546732412970) (lf 10773348927598900822020)) (node (lf 99740291179273090748661770) (lf 1080981565829988392) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1135039063399416036) (lf 1099000914021089292) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731956875) (lf 3440993) (lf 1062924286098636808) (lf 9731956875)) (node (lf 63225610018867) (lf 8265006115321614434320) (lf 9003074066341757288518) (lf 63225610018867)) (node (lf 1761367) (lf 16643981388) (lf 1761367) (lf 1761367)) (node (lf 139104933028083) (lf 122606553104420) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537312389) (lf 927848735286345744) (lf 6567779561946705330196) (lf 10537312389)) (node (lf 3691421737) (lf 83567984574488) (lf 3691421737) (lf 3691421737)) (node (lf 1827035) (lf 136347495530568) (lf 1827035) (lf 1827035)) (node (lf 68727732084829) (lf 105015306584114) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 103914654638221) (lf 11678277678) (lf 7453250307880231714852) (lf 103914654638221)) (node (lf 1135011022429913244) (lf 7896134290838605381660) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 6912794663) (lf 882810539452432392) (lf 6912794663) (lf 6912794663)) (node (lf 9482761497348356702400) (lf 1099000917913403462) (lf 9482761497348356702400) (lf 9482761497348356702400)))))) (node (node (node (node (node (lf 90119) (lf 3260675) (lf 1044946171204460618) (lf 90119)) (node (lf 846764701413228684) (lf 12483584058) (lf 7305712384087305895972) (lf 846764701413228684)) (node (lf 516151) (lf 9298140883638609985564) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 1004411577682149384) (lf 16040911047) (lf 16040911047))) (node (node (lf 40134926016521) (lf 3522875) (lf 6936714436824497684488) (lf 40134926016521)) (node (lf 1026919682161262724) (lf 119859854393416) (lf 945849386410852394) (lf 1026919682161262724)) (node (lf 1053962173398212802) (lf 1117024657037197352) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 747678908379611156) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 3162467) (lf 6051198665889813790732) (lf 13892706443)) (node (lf 92487031319405306755432466) (lf 7896134284241535614992) (lf 1044946171204436042) (lf 92487031319405306755432466)) (node (lf 12618104422856248672278) (lf 119861129461846) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104933028021) (lf 1062954526426628132) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3691192343) (lf 1116999919636250640) (lf 7748371182666264117268) (lf 3691192343)) (node (lf 8120705079) (lf 1008889885857775640) (lf 8120705079) (lf 8120705079)) (node (lf 1585337444088922204) (lf 1008923970718318664) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 68727329366109) (lf 1062954527366152242) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1597579) (lf 3293453) (lf 1098993770618060882) (lf 1597579)) (node (lf 1826977) (lf 14631067738) (lf 891802892347424804) (lf 1826977)) (node (lf 1614019) (lf 16107044904) (lf 1614019) (lf 1614019)) (node (lf 108807456308923179341512744) (lf 1062972116733624328) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1138699) (lf 3227975) (lf 7231889363602151653384) (lf 1138699)) (node (lf 2751782949) (lf 1117005970372755534) (lf 9003056040948131495986) (lf 2751782949)) (node (lf 61028197556295) (lf 12080185396) (lf 61028197556295) (lf 61028197556295)) (node (lf 70926084186217) (lf 909808494965243924) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1187983) (lf 3285391) (lf 8560027917512914272268) (lf 1187983)) (node (lf 29140480991253) (lf 864774695634141208) (lf 29140480991253) (lf 29140480991253)) (node (lf 2039961) (lf 6863008549512073887796) (lf 2039961) (lf 2039961)) (node (lf 7986798679) (lf 1004413778718703654) (lf 7986798679) (lf 7986798679))) (node (node (lf 1677893641) (lf 963877532842246168) (lf 8560090972305744085012) (lf 1677893641)) (node (lf 32439015923739) (lf 85766739132444) (lf 32439015923739) (lf 32439015923739)) (node (lf 106994141370981130044981282) (lf 1080987063388209228) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153060609606975676) (lf 103360469106748) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 10000343173) (lf 3391773) (lf 1099008064269221996) (lf 10000343173)) (node (lf 4362346521) (lf 1008913530592428078) (lf 8707908128071660404772) (lf 4362346521)) (node (lf 47833655336967) (lf 102259682132008) (lf 47833655336967) (lf 47833655336967)) (node (lf 7449960491) (lf 860290892316508172) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624369291) (lf 3457359) (lf 7305757404690416893960) (lf 13624369291)) (node (lf 1053937981793255562) (lf 83572547584016) (lf 1098981670956793916) (lf 1053937981793255562)) (node (lf 16107962574) (lf 105565599039546) (lf 16107962574) (lf 16107962574)) (node (lf 17248952553) (lf 1098983322371915796) (lf 17248952553) (lf 17248952553))) (node (node (lf 10403094675) (lf 3424633) (lf 8707709956493916209164) (lf 10403094675)) (node (lf 99517816152213) (lf 117657945423896) (lf 99517816152213) (lf 99517816152213)) (node (lf 1126021967331868874) (lf 8265123228703135580212) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 70926621122665) (lf 882798991828877354) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10537361547) (lf 927848736091652124) (lf 9002893894868871446548) (lf 10537361547)) (node (lf 9224227824150619963546) (lf 123155772080156) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 122605479125012) (lf 1876069) (lf 1876069)) (node (lf 2056439) (lf 1004418178778546244) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4765048839) (lf 3326247) (lf 9002641686692668473352) (lf 4765048839)) (node (lf 352291) (lf 981891933365026870) (lf 9003074048749571244070) (lf 352291)) (node (lf 57729259986953) (lf 138546787188776) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792478797) (lf 105012756447244) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 702640716170477700) (lf 3391835) (lf 9002902895471056437256) (lf 702640716170477700)) (node (lf 16174817455) (lf 98965710602256) (lf 909835982554611782) (lf 16174817455)) (node (lf 8929206034056095482002) (lf 13825065032) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 891802892548751396) (lf 16846315699) (lf 16846315699))) (node (node (lf 86321931657363) (lf 3539327) (lf 9002920912068589207564) (lf 86321931657363)) (node (lf 65424633258023) (lf 819738699897421848) (lf 65424633258023) (lf 65424633258023)) (node (lf 12839366271999406604316) (lf 1008911876090298432) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 16980599019) (lf 1099000916034355242) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537050976269) (lf 13086818344) (lf 1062930883168403476) (lf 33537050976269)) (node (lf 103916399665309) (lf 927827290380369948) (lf 103916399665309) (lf 103916399665309)) (node (lf 15906676933) (lf 738665109907603464) (lf 15906676933) (lf 15906676933)) (node (lf 8657969217) (lf 1004418178912763974) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326211) (lf 1098989372571549770) (lf 77978150488493595035746308)) (node (lf 270351) (lf 589859) (lf 7453331372673524531236) (lf 270351)) (node (lf 1564855) (lf 9298275991627431346204) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 945860934235734024) (lf 15503777959) (lf 15503777959))) (node (node (lf 79791760605864921497911300) (lf 3473729) (lf 7748371176069194350600) (lf 79791760605864921497911300)) (node (lf 56628540203047) (lf 138551552344136) (lf 882803389674061874) (lf 56628540203047)) (node (lf 8634058124478159274122) (lf 102266258800686) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 860285395295158292) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600842263877932630150) (lf 3309923) (lf 7748299120674179547148) (lf 7600842263877932630150)) (node (lf 8929061901273753084066) (lf 702645107438092312) (lf 9003056054142271029322) (lf 8929061901273753084066)) (node (lf 16577650887) (lf 131956025983066) (lf 16577650887) (lf 16577650887)) (node (lf 16980549861) (lf 1098968476817285156) (lf 16980549861) (lf 16980549861))) (node (node (lf 5838659591) (lf 107212584583192) (lf 9002749779680795328532) (lf 5838659591)) (node (lf 4362510377) (lf 8043708241229526974488) (lf 4362510377) (lf 4362510377)) (node (lf 1585337444088922144) (lf 1135026961187029064) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 114852675792889672658419804) (lf 1098976173398679602) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1089541) (lf 3457297) (lf 127558314950748) (lf 1089541)) (node (lf 1826971) (lf 16107462768) (lf 7748542328248197529636) (lf 1826971)) (node (lf 1613893) (lf 819754091852234792) (lf 1613893) (lf 1613893)) (node (lf 136905372803303) (lf 1099000913752653832) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2885804043) (lf 3375433) (lf 765686709618032648) (lf 2885804043)) (node (lf 7046766631) (lf 1117010368419266646) (lf 882808887232200764) (lf 7046766631)) (node (lf 12322920488879339913230) (lf 131953475846196) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200706664) (lf 1004418175557320724) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1187981) (lf 3457393) (lf 747674510131773452) (lf 1187981)) (node (lf 4094074901) (lf 981868287690604568) (lf 4094074901) (lf 4094074901)) (node (lf 51133398278219) (lf 864790089333997620) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130791) (lf 105014501277734) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893321) (lf 1116999920173121560) (lf 7305757411287486660628) (lf 10268893321)) (node (lf 103916399648939) (lf 1116978477548240924) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876163) (lf 8265105228598277226574) (lf 1876163) (lf 1876163)) (node (lf 1056887) (lf 1062954528037240892) (lf 1056887) (lf 1056887)))) (node (node (node (lf 11074117765) (lf 3359007) (lf 6051162634893771505672) (lf 11074117765)) (node (lf 6510092321) (lf 878301994975412276) (lf 7453250308979743342630) (lf 6510092321)) (node (lf 98530627489893313900199942) (lf 963875879145439272) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040960235) (lf 882782499154460684) (lf 16040960235) (lf 16040960235))) (node (node (lf 42333143932939) (lf 3195219) (lf 8707709954294892953608) (lf 42333143932939)) (node (lf 25841409253391) (lf 702640709391581200) (lf 891820484533469252) (lf 25841409253391)) (node (lf 131956429406352) (lf 123157785346106) (lf 131956429406352) (lf 131956429406352)) (node (lf 7852679251) (lf 747687704472633380) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161207443) (lf 3187075) (lf 882782498953134092) (lf 14161207443)) (node (lf 134702859460773) (lf 136349643374616) (lf 134702859460773) (lf 134702859460773)) (node (lf 9224371956382669815962) (lf 864791188845625398) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130793) (lf 945860936517435434) (lf 16712130793) (lf 16712130793))) (node (node (lf 14698111123) (lf 1008913529384468508) (lf 8707754996888236507156) (lf 14698111123)) (node (lf 35738222026781) (lf 6715425576528734748700) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258149) (lf 107764958093380) (lf 7047258149) (lf 7047258149)) (node (lf 2023663) (lf 1044942878508122180) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208302727) (lf 3326251) (lf 6936642379230459625480) (lf 11208302727)) (node (lf 1400995) (lf 1116999922186387510) (lf 7453331375972059414570) (lf 1400995)) (node (lf 1663051) (lf 123151745384488) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144652) (lf 1044912086343999500) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 85771571798148) (lf 3244381) (lf 8707773004689676255240) (lf 85771571798148)) (node (lf 16107700398) (lf 9664299024) (lf 8707809067571555745862) (lf 16107700398)) (node (lf 16443400389) (lf 16643981384) (lf 16443400389) (lf 16443400389)) (node (lf 68727597867061) (lf 1004413778584485924) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12147925139) (lf 107212047712272) (lf 9002956940865608237068) (lf 12147925139)) (node (lf 135801968320663) (lf 9297978751853001097240) (lf 135801968320663) (lf 135801968320663)) (node (lf 12839492374438441746460) (lf 1008911876090331200) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 16846315707) (lf 882803389875388466) (lf 16846315707) (lf 16846315707))) (node (node (lf 85835946946058649289785356) (lf 117660831105064) (lf 9003074038853966594068) (lf 85835946946058649289785356)) (node (lf 139101174472885) (lf 1080949679992668188) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369543845) (lf 860278797419986952) (lf 15369543845) (lf 15369543845)) (node (lf 17249050849) (lf 1044943972181205062) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 115455097012306) (lf 1335429)) (node (lf 188431) (lf 622627) (lf 9002857874867945439268) (lf 188431)) (node (lf 12953559201) (lf 12482723880) (lf 12953559201) (lf 12953559201)) (node (lf 57731273269289) (lf 105012488011784) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 84122371432583) (lf 3178821) (lf 9002749773083725561864) (lf 84122371432583)) (node (lf 88859811120682653817520134) (lf 123158389325900) (lf 8560181060790966075442) (lf 88859811120682653817520134)) (node (lf 59929625469003) (lf 113261375242286) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194347) (lf 846758100181942292) (lf 16175194347) (lf 16175194347))) (node (node (lf 10035172900632860393480) (lf 3228009) (lf 9002677717688710758412) (lf 10035172900632860393480)) (node (lf 1482805) (lf 702645109854011416) (lf 1098993765584699474) (lf 1482805)) (node (lf 1843415) (lf 138553498501216) (lf 1843415) (lf 1843415)) (node (lf 9298276040563618513076) (lf 860285396503117862) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12282175639) (lf 878301993096364056) (lf 9002758786880050085908) (lf 12282175639)) (node (lf 8120606761) (lf 9150593950447406153752) (lf 8120606761) (lf 8120606761)) (node (lf 876645) (lf 981897974504865868) (lf 876645) (lf 876645)) (node (lf 139105067245757) (lf 1004410481660166204) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 4630585349) (lf 3195157) (lf 134148203995228) (lf 4630585349)) (node (lf 1564815) (lf 16912769148) (lf 9002920925262728740900) (lf 1564815)) (node (lf 97926681079912863791333380) (lf 98961147199528) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131957033582820) (lf 860277698176778252) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 5033517067) (lf 3195211) (lf 7231925392399170682888) (lf 5033517067)) (node (lf 57727112224777) (lf 1117012567442522202) (lf 909830484996472892) (lf 57727112224777)) (node (lf 16040714439) (lf 105565330604086) (lf 16040714439) (lf 16040714439)) (node (lf 16175194345) (lf 1044940126843371540) (lf 16175194345) (lf 16175194345))) (node (node (lf 1812111379) (lf 3424627) (lf 6936777489418304241676) (lf 1812111379)) (node (lf 7852171285) (lf 1134990677302902808) (lf 7852171285) (lf 7852171285)) (node (lf 67626072694859) (lf 981883680853655604) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577880247) (lf 1044926379995160614) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805780617) (lf 10940022812) (lf 8560136008302017871892) (lf 10805780617)) (node (lf 138001394393259) (lf 100066027552796) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892547) (lf 9150566958536455831630) (lf 1892547) (lf 1892547)) (node (lf 974959) (lf 891820491177246788) (lf 974959) (lf 974959)))) (node (node (node (lf 13221798021) (lf 3178789) (lf 6936606350433440595976) (lf 13221798021)) (node (lf 15100813469) (lf 107214463926324) (lf 8560136018197622521894) (lf 15100813469)) (node (lf 118211393151111) (lf 1116998268757737512) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943819) (lf 1004411577950584844) (lf 16040943819) (lf 16040943819))) (node (node (lf 81000833945388945089052676) (lf 3342675) (lf 882780299929878536) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 9664004112) (lf 8560199085085080240196) (lf 11745452199)) (node (lf 50033618214931) (lf 12885524544) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255332403) (lf 860285396368900132) (lf 8255332403) (lf 8255332403))) (node (node (lf 1220629) (lf 3441021) (lf 7748524300655548481548) (lf 1220629)) (node (lf 1098981675319574692) (lf 810731500642664472) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 68725718605901) (lf 1116992771199696950) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153058410315284712) (lf 122606955757610) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8043618171440365453450) (lf 327715) (lf 8560199058696801173524) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 7896017197248293535772) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564549) (lf 129757338239039) (lf 7852564549) (lf 7852564549)) (node (lf 9445859000902036996286) (lf 1062957271447494724) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11208417415) (lf 3522863) (lf 7748299118475156291592) (lf 11208417415)) (node (lf 10773348927599102173218) (lf 1080971125435793466) (lf 8560172049193664806954) (lf 10773348927599102173218)) (node (lf 58829979639883) (lf 1080977167783411752) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091627) (lf 1062972117002059788) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3154239495) (lf 3318163) (lf 8707809033486695284744) (lf 3154239495)) (node (lf 16107700368) (lf 138548129792016) (lf 1098987168514932806) (lf 16107700368)) (node (lf 2007189) (lf 14630469708) (lf 2007189) (lf 2007189)) (node (lf 13724918087124272316468) (lf 90166128009252) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 99516071190661) (lf 878301992559493136) (lf 8707908114877520871436) (lf 99516071190661)) (node (lf 1107989974220062870) (lf 8265006119719660945432) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778327) (lf 117653516157000) (lf 778327) (lf 778327)) (node (lf 9298289549712696230074) (lf 1004413779524010034) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914386186389) (lf 131954482479144) (lf 8560036937906308562980) (lf 103914386186389)) (node (lf 1135012671898730676) (lf 1008892084881031196) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 7986815079) (lf 860285394489851912) (lf 7986815079) (lf 7986815079)) (node (lf 17248952545) (lf 1062972120894373958) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 1044957723190165586) (lf 1335431)) (node (lf 1319067) (lf 13825761358) (lf 8560172045895129923620) (lf 1319067)) (node (lf 565315) (lf 13825065000) (lf 565315) (lf 565315)) (node (lf 62129453998121) (lf 1044909887320743944) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 79174032212100) (lf 3293509) (lf 747672311108517896) (lf 79174032212100)) (node (lf 1035927981531652258) (lf 963883583041880142) (lf 945853784457363506) (lf 1035927981531652258)) (node (lf 51132458639373) (lf 138550143057966) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943823) (lf 1004410478975811604) (lf 16040943823) (lf 16040943823))) (node (node (lf 1224996691971784712) (lf 3244397) (lf 7305649320498383061004) (lf 1224996691971784712)) (node (lf 7852171315) (lf 9297861658262689251352) (lf 1062977062656868444) (lf 7852171315)) (node (lf 15101255833) (lf 6862999539014284247086) (lf 15101255833) (lf 15101255833)) (node (lf 8121147479) (lf 882810541465698342) (lf 8121147479) (lf 8121147479))) (node (node (lf 7896026202252887867526) (lf 89620398833688) (lf 9002776801278559600660) (lf 7896026202252887867526)) (node (lf 8120705049) (lf 10469310492) (lf 8120705049) (lf 8120705049)) (node (lf 942183) (lf 1080981565829988428) (lf 942183) (lf 942183)) (node (lf 141304224653501) (lf 945860937725395004) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2483200005) (lf 3326229) (lf 1062977070374420584) (lf 2483200005)) (node (lf 2214830097) (lf 878304193596047406) (lf 9002956954059747770404) (lf 2214830097)) (node (lf 125357547602052) (lf 100060390408232) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925227) (lf 1004393985764278284) (lf 1925227) (lf 1925227))) (node (node (lf 13624254603) (lf 3342667) (lf 801715506637062152) (lf 13624254603)) (node (lf 10994736874783047434250) (lf 1117024662070427760) (lf 8707809062073997606972) (lf 10994736874783047434250)) (node (lf 16175079631) (lf 123157516910646) (lf 16175079631) (lf 16175079631)) (node (lf 16175177961) (lf 1062954525352886292) (lf 16175177961) (lf 16175177961))) (node (node (lf 3422773267) (lf 3277173) (lf 7453331359479384997900) (lf 3422773267)) (node (lf 64324987297813) (lf 105563317338136) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003407855819) (lf 1008905279020564532) (lf 138003407855819) (lf 138003407855819)) (node (lf 9150697582724241866934) (lf 1098983323579875366) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6107144219) (lf 878300893853155356) (lf 7453367392674450538516) (lf 6107144219)) (node (lf 138001260044443) (lf 10469605404) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925283) (lf 9150593986731289870426) (lf 1925283) (lf 1925283)) (node (lf 2105591) (lf 909834883244310596) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2617319431) (lf 3309861) (lf 7748263089678137262088) (lf 2617319431)) (node (lf 15100813457) (lf 1080971125033140276) (lf 8707809049979369701414) (lf 15100813457)) (node (lf 1035945575395639430) (lf 119852807815208) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772246187) (lf 945860934504169484) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887797112474236461060) (lf 3473751) (lf 7453376393276635529224) (lf 9887797112474236461060)) (node (lf 16040452263) (lf 1008885487810969616) (lf 1062957271447470148) (lf 16040452263)) (node (lf 12470512453668770955282) (lf 131954281152576) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846332147) (lf 882810541331480612) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182836931263069331474) (lf 3408255) (lf 7748542315054057996300) (lf 10182836931263069331474)) (node (lf 1098981675319459988) (lf 9150395792063801491480) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 53332555702301) (lf 102259682246714) (lf 53332555702301) (lf 53332555702301)) (node (lf 8389615675) (lf 1062942977796333610) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237069837) (lf 107214061027368) (lf 8560235087493820203028) (lf 51129237069837)) (node (lf 68723570810909) (lf 864776895462899740) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443580645) (lf 666607515869544456) (lf 16443580645) (lf 16443580645)) (node (lf 8658067521) (lf 1099000917779185732) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1122313) (lf 3309875) (lf 9002677715489687502856) (lf 1122313)) (node (lf 98967120789636) (lf 5100863523) (lf 909820589391822890) (lf 98967120789636)) (node (lf 99740291233316286277107722) (lf 1135024762163740712) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 131957302051044) (lf 860277698713649172) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 9731956871) (lf 3473761) (lf 1098953083654471688) (lf 9731956871)) (node (lf 63225878454323) (lf 9150449830861283524624) (lf 945866978596896842) (lf 63225878454323)) (node (lf 65426781003847) (lf 16912449612) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712114419) (lf 1044940127917113380) (lf 16712114419) (lf 16712114419))) (node (node (lf 12147990677) (lf 963877532305375248) (lf 6936714443421567451156) (lf 12147990677)) (node (lf 3691421721) (lf 1008889885857742872) (lf 3691421721) (lf 3691421721)) (node (lf 1827031) (lf 963883575726948424) (lf 1827031) (lf 1827031)) (node (lf 68727732019293) (lf 97862910967858) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 103914386137229) (lf 13087653934) (lf 7748398213060121411620) (lf 103914386137229)) (node (lf 1135012671898681500) (lf 8043708243428550230044) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 16040927463) (lf 882780300131205128) (lf 16040927463) (lf 16040927463)) (node (lf 3162371) (lf 945866978798223434) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p34742 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2132a31c24f27b5518612c81b8a8bf1dac1e1458f8ae6163aa2ec6050c71516e34c86970b895166207819706e1251e4a48946a8af515ca2c8b27070e2c92a2cc39f071a30f2a2bc3a107160e745b25455a8aa515c0f581ed2099515e83c81e720c15156837905703d2432aa29c4930942459aa11c5ef284551463df87c70f45513e20f804102c2509421c4b6d988a2db2a26ccd317954f6e2b987e90b164f6c20a4cd399c20f3c6694d53809a02921e2c40d0789315e10f8229037121be444886e988b315c1cd83851889315e62b83891aa5512e113823503712db65b68b3507062de2a24d44104a208a41025447803a026aa22c06f0545510e30686090fad0c161348304a88309440dc543f8ed60f12a1ec7f108352d9e5b3838316e150ee2f4828294f7246c40dc8f7103527b64f689a3073629eaa1cc26d0c0a0a7a9b3c40b04b60fbc20d4871a6ce21c2a1bc0f305a90f1e20683c6a677197c06482c8850f09ac2f68349050d34b6696914ca29f1734314514d84ce02ac1604d339a6645348a7849322e54536699914d0922454a8b2c4690b9a10e28a6c4971a6745948b0849d229934b69ad881e96bf4cec5af8d331a520e7c6964d33870a0e346994b5fa6762d7c5a9838716a950d60298182a867126424a92dea86300f421d542f84ce02dc160542984d650a221dc5d30875200625085d30c86107c13380ab007a200244fc8f7113d0a162f78057050950b62f68716907b04ec01f833f27064dec0b046c791ee20f235cc6c70d721f5a13fc04f04fd50ae1d086f6a853013c14354278bca1e8438b5425914220fe444883ea847015c1415421893a127c832541f8b6616d43bb541d8b5616b43bb533f8c1e4cfaa0dc5dd0c0a4f9aa0cc40b0ff6098420d54178fe21ea2a0ac68f081203cc169492b92a6255449553ff84d60d4c9ff54138ba200d49d354118ba21e24339540f8baa190c13380ab275a0afca06d35b10ad502e43c8834a8134f9c3f587d6a80f10a42c0857f08c1501617180c3021a122aa01c0b7057d21e64a78878a80333e43348d16a7ff014c1425223a44617642ea92e4a44748842e89222a7fb171437e867aa7f70554273408d806e10dc04693f9902e22629fbc037086d4fd605f8488a7e7072c0e38488a7e3222c9f7c95d10e14fb647d93eb92aa211a9f4d36711814f9e3b387650b8903be2aa8cf681d703ac00980ee854309b415053e5817e122a99fc26d267d4f8e3b487a8a7c31a3c35653df817e12329eec76d09c6152a9edc8911203240c48053d98bc64f5e0278282a7ab1d8c0e183aa8ee710343b986970fad4f4e2be840d0eea1f5a21fc055087d4f4638287a684171ba40aa83108413082410f820aa763169c9d88672a79f0cac9e6c13902c54f2e2e7827aa7934cb49e3c08f12a3216440bc951102d4f16095809ea78704ac07353c1825e03a29dfc89708714ef63b587d6a7771fb43d153b9923e216a9dbc2b726594ed63c384a30ce54ece45188968867107c21953b1923a253c48353af8f0e1be29d6c263007609f29d5c6410cdd4ea60229398a74f098c19d827ca74b107c21d53a38c8619ba9d0c1a102c14e7e07281f503f608e29cec4370ce64e6e44d891f928a247a9ccc12901d14e5e2d885ab058d4e5619d88698f121be2404c809127e1be2400c2c110d2200444b843aa7271cf40ce8374a72304c404f538981764e229c7d32d0c3e19ba45ac8b5129e225a9c6c6a309954e2e45a894f10ad09e601e82670bb609e29c4c01b002602e4095809d036206ac11c53878bae010421d53858276058a9c1c5d9067e09f29c0c243043a162c427895d11f14dfe21286cf0276137a9bec16326f7217441dc92710754de645a894f103d4dde3b4854aa6eb178c14040a5817a0392051c0a50022028a9b8c6330ceb1d3c3aa87d68ce310ac9b845978cea165c33853738c82125c33953718cbe0324245536f869e0d048d5536d8ee60f0a0a3c0bd05ae0b1a0a2c147028a08e29b5c5e10bce491a9afc879129e24e2431d35f10c51eb62c086a109791eae3d587bd0f594ce6138834b2671219e0cb81b89023204443348ab91ee22aa9b4c7bb0d5a256c9b3c95d12514d964a788b4a6c70d4c9b0c5ed2695228e40088a2a6bf253c489535d8c8619048fe535b929e21a2469c80911a524562fc84509007200c48a53598bc222f243ec80910f9229640188a4a6af22e44a288d0a6ab178c1415353901a21b29a8c6c90c6d4d3e135827e917b109c21f480d901a22f2141c26b05054d364a7886290f721ec435c94510d54d2e1358286a69323fc417c931105d1a1612980e304051a0634285ab0d014d1e0cd8199005913962be810301fe00b4272854b0a92196c2455345832a064c01653438ed2072c2a5534181e6047a99fc07b054510562018414a67b4cf41c9837b071e311299ed33d1aa60df462b533d87020e5c61e533ba6764cf41cc838116c94cf699d8d5306fe2de299dc39306f60e445b6533982921b8c1885337844208a41035335838e072c24653338f861f04214842b09794cc625092aca65f172c3a486f0a65b098c13c528ba65e4cb490b831b25154cbe1988319065a4832996c31f066a4812995c391072626ba994c07300ee08e221ac41f08694c9e9939329006200d48835329a64e41a401d904ca64f00cc01c803f209d) (ReplayFast.packedGroup 6 0x8c40dc54e58ec611c429e54e3a68e0ddaa70c0fb095d4f6e120856127b54e7e3ba854e8e531d7c0de84050ac21f74121857311f223ec44093eb126e0eb41d581f103e61e4c3c8939f0156190c368813901a219bc48e935b10f2214c15f83050e521a4c48454df832e0dd2a6ec04d01cd5316a6289350d55536e0e1853ca9b3065c1bb54d780de0a82a6ac6050541534e3ef8414a9a317a414054cf83961532a66c60f08bd532e0df855b0eba14f2a64d3b90ce5531e128817504051abe0ea87750a991aa635787b10d51531612094c38fce1052a60c24f297f1fa420a88911202163aa5ec7e9082952ee417811ea97302fc07653ed83e64fb42c54935912624d2a5bd4ad0b1d52d6221846aa96750cc04f54b18d1a1ab2a57c58b295b240449953fda7fa047aa55c8c1105552a609880a2a94f187c9f054a58d2a0b52a51c6052889528608f93fd0d59527e090882f10915276469889c8a771d7429d549b8b1652663c99497926e23eaa4ad349023d524e49b8792a8f7227c427486f90de2142a1bc90911f150ce035806d047150c6405884ea837177431a5405843a2432a01c11d0d564ff64198934a7ef011407293d18036026a9e7c5d728f54f2e07a811ea77f01249a753b58fba15842c553af925e1aaa443c88712094e9e0aa86e906254e7e3c885d10f254e762eb93be89cb03f427242e188220b829cac04d273d4e0e2f293fca70315cc9c0536f883e4e72046c41f01194596215940496db17449d749678bb24e524b2c5d12769258e24d943292c31284a18495f806e45924aec409286d256ea2b8b6c92ab09b4a0d483d84c620f221dc41f0875254e20f93f6929f1934a014915884224524a4c03f270525162ec93a6927f098c9e5493180824f3a481c045278923de3f593d091d30d349b7414784de051a13ac26304e90b4e20482d28583099c16042bf84ce0afa240c423090122561259340889b108422644538842114a14bc265052d0a5613282948527099414942d588120b5223ec42308f909ee131827a84ef098c13b427d84c609f2183c269060d10de20f843689bb109426e444f8842113a228c42108a11156210845489b3109426c44db884a136a29ec5750a7912b62bc84ac902b225440a4893912a224a443c895110d21de44a887690672254419421d92060872425c9031095232648188c89113240c4744831920620c2007c889001d2186444886090532224414481d91122072405c8f7101523ce47b88f2904f23dc41348d591ee2352407c931101d24be498892e918f24c446348b3926222ca439c93110e51b6e4a486da91bb252446e48b1929222c249bc95512a5239e4aa88e691072554441490992ba2422409c95d102523964ae88e491b3257446c48c192ba2302440c95d1101249e493893e91e3249c47848ef928a23ba45cc9451171208e4a2882290a7253c42947ff929e1ffa466c94f11991eee4b187ba9223259c3dd490f92be1eea486c9650f75242e4b087ba9213256c3dd46db926e1b6a2d3c90d0b4d241e48585a690ab24242d34853920e169a428c9110b4d213e48785a6843b214c10e484790a2087240ac8550439204e427821c80d3204c034480f902a01a2007c80f001d202e405800e900f201c0074805900a003a3ffc7ff001d163612185730b1a23ec4aa8847037a07c44a9875f0f2223e44ae888106560eae20283aa875b10141d6453b8aea14ea282c5770a09141e2bb85068a1315dc28444ab8af212aa257c579095d11ee211847a88ff108c23f4479884611e226fc42509bd162e2b9858a8b0f15cc2c345898ae61622230c57d08c151ae127946aa8bf1034a2f53778afa4ddaa1ec40b287951161369444a87f1034a1f427f84d609faa17c64d285d4fce21593f2a7eb10ac9fa53fb8dd24fea9efc42b27bd4e1e20f9386a92317549d653d5880a4f529bac26b26e94f9621593e4887f109c21f53dd8afa4f72a47c05111794db6206936ca6d717bc9b542e388220b8a140c26b050112f62c084bc858709bc16142c784de0b1a162c26f0589151e2be8546891f10ac247448988561222243c42b090d0dce207837286ef103c1bb4379881e0de21e4c40d07910f0e20683c2878310341e042a384da0a8a14fc26d053d0a9613682a4859309bc164430d84e20c32188c2710621139e21684e6853b09b414e445f8852117a28ac57f0a290dc6207837086eb103c1ba431584e20c52187c271061d0c4e1388312859709bc165445d8852117222cc42908b1116e214845a891710ac245448d8856123220dc40b0835153e2be854e8a9715f42a545498afa15222a6c57d0a994cd62159334821310a4084548d8bd24f5a99dc26f26754ffe2f693fe850b09ac142420b84e2082a9c9c40f2725522e0289358a913177c38b5487860a502c0b1548591fa210e4a48842a907010421c548182c651fea128438a8fb16d438b48e192062382a3dc6f70872227c4a054798272513aa3bc6c7128151d630686050ead51ce33b86790b8911860e9937685c31f5c1708238821301ec3078460820b0424082802c8873107c21c5471803216bc141546f8b6e0084150546b8ae61fa42c54b67a8d62d9c5948385187d2d9e1cd8b66a8db1da43d3546b96e2353c1c48c48a8d316a4141546784d618149aa8011054551962ee8638909b090c48281f1112a)) (q (ReplayFast.packedGroup 6 0x3ce43d095e8abef17acaf555f582c61be43bc95e8abe704ac04e55f183ce058aaf7c131013957a60ec840d081607ac1fd8f1a9e2f1b44af48f169e5304ec09c8f291e2e0556206840f02aa1ba418a55ed8ca619eaaf5c04b117957a6206840f0d9a1b3c18a81551e5156fe208840b2b671afc1774f35ab9a0362789c411081656ca6aec9290d59311662293d9188a572478995a3081a1f1420787d308163cd4adf8e8506a60d1c1a68f3f0eae3c5c78d8749289a0e946a681731aba0e145a755bf988a013cadf95e38bda0a0aadfd5e31e6a1f143e98f3f0eae172c3a48f3f188a568c18b87cd0f8a508ca468f1f1e720104adf8f1706823c6c3d295e78f123472af1cc450822102caf195e582520bb2af1c157046608942058def0372069c59f55c9881a1044ae455e1858a0b0c2d580130505311671e95a3188a0d34742803906823c5c1a78f3f062e102caf095bf28563062af0d5a3069e3cfc2eb95e0988b38f4ad1840d044a08b4207840b1e3631141a98e850402079c5db8bb917760e1c1e8944d0e0e2f32622ce3d1e360894116840f08163114742820103ce2edc5dd8383173d311679f95a30f8a1f4c02993551e6a1d5c3a4840d081651346228173169d3116207840b18895786a118f1eabbf1044205812f05d956fe36881392b7e57761c383852bb550ae36881392bba0c1443f88790d8e24e4a158160abbb0e241c595db82c251dc37b55d983fe0fd2aebc6e3061d572eaea840d044a08b420595caabab17a4a1455d3815603729b0c05326c157461d295cf8c864532ae6c82310b5572e10183f4ab9302f416155c782c24dec49f55c588ce17e4ae1c06108a5570601f95bd82c24dec13d55b988c617e48a7557b808655eaadac60308bd56be49386f6ab5309f437b95a7924e2172ad1d5a31d9a56a420795a71941568ea9d95bd1e2e0a1478f95b92b4e103c2058f3f2b5e3a14ada80412b4634a436895bf860a21fc43c86c7127205841cf86f6ab7b103420795bb861e0c342d680152695568ead1832b1e2d56be79f840d081e525cad7831f1e2d56e6add8f3f0bb2175cadc55bbab7a56ec76655bd8b8e0a02addc5db09e63c7a9acc04b26b156e676682851e3d56de3d083f6ab6b1034207813502720c3478b42f582221a8c17a55b38d920bd2ad3d5a708162c8c29395b296472c8c1c1838916a92c8e5918385186556cead3840b2b6332c41c3838b186556be79f80532696178c79a95ab2b5b1d2465855ab8f8a1f4c3ab55a9ab460c6c78b55a7ab463c5cad3831b1d99569ead18f172b4e0c7c79f55a7ab463c5c9ff831d1d0956960249360ab471034207830f061a525c2d686e3002a3a149a58f3f067e3b32ad0c40f0822567e037829cab3b10143af8908ab37010c2199517a9da4cb2373c6e72a2d56663af8792ab2f00fc13a55958bd6523aac9c71f0e95564607d95188f1f55043c75561849a03d4ab0858eab1f02444a8827a886b017c01b809127f210d2ac6c1d50eea152a3c8c7dd0f21026607e80ff0059025e0e381c50132025c016558b837a56263af83aaab0f1fa4ac15585847e23e447f8813105e076c08c5535849a54d2ac1c24d0b1d56060c4871f0a0d55fe4308850aafb24bc3dd557b8bb610e2abcc68d0d5555dea008d12aaeb154c2b08bc49917186c64554b18c3a52c2ab9c19d0a292c7e2a98b1ea5ab34cc4b192d509424c220a7c153029e08e2ab8c61f08d5301e2ae855f0aa2301aab7c17f040155b60e483e7040155ae20681c904712e765ce85531725549e1a39512a97b093ca5e54db8ec6536a9dac1c9287d4ebe2b186690fb6090c9da93af293518f648495268c7718ec2d4863caad3034411f93b526920472ab3c45f097955960b58179005954a6a94811ca9d30934a74811ea93f011407241ef847e527c0f7556380be0a5a604c24327692fe65fc8c090ac636a25fcc5610aba2fe2ab0c4ad2abf231c47f555d86e21cdc189549782920c323c8c58b292e1e42aadc4e709f554c61229530a9371f74a4d5559885a10ac2a4555783920812aaac01d030553d6a7a88c4aaa7205446553af91fe1ed49d7555180be17eca18458d8ac21632aa7c6c710d9553606c954b90522282aa4c8031131551e3e687a8aa8b011ca19802caa8750cc04d5541a92e162aa9fc60b08bd54f627c87aaaa7717b41405397a69e0a040099396aa73237447e54aba95612b2a9bc8e711f507ce20a81f310962242a9ac0f5023954cea768438aa631a3407a9402aa5f178c31c43ad837a0eb2a96c1c5038e00b21d6c3d7075954ae11c836905c554a641788469187239c461552792521aaaa50c61f010e5282a92c1c502da0812a91c7bf0f8e1ea2a90c8291249547e29280a2aa3b1cd43eb551b88e2546634a84acaa2f1b943eb55158d2a0b4aa89c05326955446314950f90062162a86d3350979542e01e80dca9a70f74a6954aba9560472a84c8b108d5541e11f93b50e530f5c39455058f9e0b8aa81c7dd0b15540647f892f105e23e49f780f30d1e4f844ae82b1023d53fe1ee93da875b1d7c1d654fd8caa0b1249bc7df111b10543c98937111922ce45988fea9f705c40b3802ca9f3232448654f7921653d646e8508a9e7021408f482190062082a78d4b70d5553163f394c4a9df210c41654ed90c22282a75c085024253a69a4858ea9cf) (q (ReplayFast.packedGroup 6 0x588e1198225081e102c3a48fdb069606e4a2b562190b2200c42f881b01220e34314561f8c862592b0ec52f08fd586e9dc866eac33119c36b561781ba156c9b956158822102c17956138bde4f5aaffc5f90c4d50e60378b229d0b1e347424c4584f653b421b4237988a50e411b55df8ea618caad1c13b2b4310342078155062a1b8c813558f827204ec76b81551de152ae9fc8438a8d30cd413d4f83806e10e49fc808e846f31147c18236a71f225c21c4ff3819e1ffa7f6c2b9006e228444c881d100602441c6914e9f6f0e7c65b4f83881e104414e8011081e1044a34829e9ee716cc3414f4b80220a0a70ec81b0dad08deaff82371c3a173c2e68ede9c3b3f3c2ed8efe846f57fc62282370822102c36182ee9c2f16cc33d48c7918e237a704c5a90b6619fa6fbc8030c49352e206840f02920c52617c12b1647011c0da809c922b1c343ab4855964630ba36bc06101211b4e3a48e2a85ff00fc0d382b32b1d0bd62dd8716846f08dc17a83171c120bfc3698eff06523e0a369c3171c121b4c18f8ed68da70c5c70495a3081e10441948df71ee50bfe76f83291ed90bd6ad1841108160bfc7db8fcf1dbe17e4ad08dfd00c2119c15b803504f6217c42c881b05e90c06a87862485ff08dcad18e170da238741808ee505fe0adc36942ffab463fcc17f86d7122a190cb0b8f4a860338741808f071a96010c23182b72c3610e2180ce1d08c617e43688269083e103420784111fda56846f48061006e0a7414f801b0b660b2c76986430602213c77588ab10aa122a7f6c6d1081a103c208938f056e0a7414f95a10dae006c2d98643059637d270ed5a31fda3bfc81d95a11c3a1194aef8e6d09425244a7689529c2f385ca558f829c2f52ac70b42fd80860bf2a55c40d081e1044a55829ca71f010c23182fdaa6609ea11bc40d081e104411b82fd1c2e4e3ca55c01d062a16d414f538f881e104414e4e2380c2069c0484e17ab46103c2088f6d1ee63b5c6fbcf87053a010c0378df7056e373c9964e09881a103c208830f061a16d400e82a49c0710342078fdb2bae3db217ec40d081e3f3c77f904120763e0c20f80430dc60c3c18a834b062e005409a80231d6e09f442f86c7113e058c0b0896103b2069c73680e70256387211bd5a3081a103c2088269046e3f3c7f68eff2076107cad08e1d08ca577c73684a112a6225c450886129220bf414e829f003616cc2f982cb10a6190c7ac4dcb817a0b2a42ac4a508a10c0e05580d8846f08dc18188552b4237f242ac8551a975684711485585fe215248ad5a11c11215602195a32b42245470188a308c6225c21b849d1c2d1b5e17f841f0dae09a442a88a5122b568c2078411053a0a7cad08059003616cc7018e090916118c252891485ff010c20f86d704d2124c32082ff05fa213c4288907113e218448f938f086d1b5ead1840f082217cc2fc82a500de380a17fc4930086568c13e885f113e10dc23195a11c050bf6206840f05fe0bf46a54303846e56846f44237ab4610342078411046e0adc14e829f1dbe3b947838059003616cc2f9803708d20b2c76983011dd6122c25289151146225cafd89528603190c20f8269081a103c24980b7086e225c42987ff06060c046a54237ab4608dc7db8ee50da711a4200c0432a664cb211bc401046e3b7c6e58f070dae1b4c77546d7806e17e42338061084209a42498641086e225c45088991146214c40e96128da700dc6e585f908ce018421082690802585c76986432956246c42786270c521b6436b86d30fc21a9448688e12bf610dc44b88a1114620742299581012157ee24e8ef8a95700dc233889f0871373e01b846710be227c4a984a1092652aa11bc5f908ce018421095a30faa08dc20080352c32373c7ea932d2c2a217c42c8f451036200cb0b808f0c4e12f4afd561b806a17e423380610822102c4508899103a0bd6401808f05ea189ab0cc0350842545c4af54ab8bf2119c030885710be2164451881b10062454048808f0c4e091407a86a52955585e20684110cbe032416556158bf201841348643265a215c42f88591146214c40d96139006245422986d90dae1b4c04886270c521a34ac087e12c232384486560f806a0ca449f55ff988a57fc208840f0b520a7ab06c64310a5582e00888bcac13193423e56078b66122aaffcc452bfe22f2b02c13b0d9e1372b01c4dd2c03234c45455118b9e544449f495192a24cb2affc40f0822004414e55fd894a57ee088938cabf3137c46a885eab8f202c42f55a3881e1044307807b054950e6207841128713ce601f8333034e571a78fc65327bd3a162ea827d27724dca6f7c5e1087d31166228f1f1bde13d47424f2f8036039a71ec41108160bb2622cf2f188a127424f8f391c7a3b36208840b0d8604bc1794c45988a3b3402185db2b460c5c9d288a12bef218413e55f5815a217c41380dc9e7f12c4338444d8bf21132794c50b1e3701c422f4f17815a03726f7cf2f188a3b341318def1e7e25246f78f3f1e2e311476685d91e5200fcad1831710be217436389272be937be7948c451d9a00fcad183171e3637bcafb885f0d8e069c0b055f79bde311476695a3062e0accacb55e98d7e1a0278dcc451d9a00fcad183172bee3c7c2ed8f1b10be09f278dcc451d9a176c794803f2b460c5c363889f02c64e940f5849d1e36) (ReplayFast.packedGroup 6 0x331e3678cc69a471e1c77c4cd382aa10342079497061e1b8c27d4923883e08dc13289231282213c33686f10bf61a8c3a086331dfd331e46a889f09be4e1c332c52d09264f7c7754625881a103cadd8e0306820c5c6698e3d1ff2166c0aa823704ca18947268fc31f26572421286cf0de63d1449c864310a617ec9ec8fce8c4b0c5c11b8265083e18947558e311d2a1b3cae487891d161be4321893910a64f642fd8eb68c4b107c3e286630f9a1e9418b840f0fa6010431286650d9e04ec72f95c927b21d5c7ac8fab0f121bcc69189391a3a331c1c38cc49cbf010472386f312821b1c9c28e2b83d6399a691c40f0822102c69295dd1a45199680d93d91cbd18963e286630f9a1e9418b823704ca1f4c30885fb055e1d243ab86250d9e579c7cf4625883e1bdc49c89411276214c44f8803270e19943124e03862e38f47fc859b052610442058e031d8e39e478993d9208239b4af28e2a9cdb069c7f14cd39c7a334c73c8ecd208d38f6206840f0dc60d241874cd39ff2166c0aa840d0f8a1f4c20586eb1c7a39b475f8e732042010409d86cf066e409c1a08faf27b21d5c669903aa04f1034207830f0b5a50a2736cff91d9a39b2807d34d05293fe6206840f068e525a736ce6d0682572a736c225045a391c10086eb081a1f143e9840b2b7e39b43ab874928993f8e234944e99a71d2466986f728ee058a71ece4d291a3f522cdc2930b36172c2eb8fcf1dbe4f64726459b85260554206840f1c06173471e86e3062a0c3c1a4834b026a3bc42cd8e7e9c7b3c3473c93d92081166e02085cd0ba616642cd823704ca103420786e3062a0c3c00e8317068a0d2476d8eff1c6e3c1cb118ed31c7a20d446684dd09be13f42968f1f1dd602dc3ff80672b6a3b9271ec16303d63be2701c2f91dbe380c1a48fda85270be411b82930bb617647018fdb062e0d141a58f931d360a9c01f8f132b2e217c363816303d63f22149c2931c793d8e00a802301d1383e022809d1bb3006c0744cb583b203aa434c0150046039a369d3a5273619ba149c2930da604bc71846d390d20a4c3698cb51bb208dc0218111054e0ccc13d885f1036022c3638e0e9e2704d4ad14e0f8666010c0948155081a103c7078e2b02761b8c0b1962506293766375815509f532d611b8043054e0ccc13d885f10ba249c3638155081e102c7368e5f027605840d08cb51cf21b3ca2b86f6996b0684207840b0ea6256a434c2930da63f3c7268e9b1e26044417c8869007e08dc153827b10be206c04581291bf9022e02f81a7011521a618b833f1c051bce367886885271b4c0aa8237081a103c99c8d4b292e1b342dd8317068637647e78e4d1f863f6c7c98dcb084a0a9c7a2827710ae217c42e885b1036249c48f8fe31bfa00d41498f931fb6104420582f30d461afc7b18fd4852708dc02f934d081a103c088808b0526331c1c2839f196a0f443794cc7846e0994206840f081632dc663828f057a214a149c2370822102c149838519213f8e0948e3c9ec71e247a7c6430cd93766207840d292e0c5c11b80431bb2250c43082a704f537862d685bb0d05372e20684111b953766207840d292e0c5c6a585ad0d9a16d499c8dd90dee4d448204dd9881e1034a4b840f081605eca2b46d3846e0994206840f055617ec9d0841f0086376499c8d4b292e1b3418b893f10ae217c42e8859269a214c44f892710063d3c6f086d300be11a4b1082969bc3378421c46d39c561b4c37b4f4f9ca639e26f0c4631d9a3d3c3a482370bf637843124f4f9ff239660388c2e9bc34e9437b8665208d37669d08dd91c62010c20f82370bf60aac72c8de100be11a44af8897114222649a6886110060a5c49f8381229d3966206840f008a396476386e3062a008c9cc4e5982aa3aac36783351beb010c11b82ab127e21744938e529bb34e84021841f046e17ec1558155081a103c813893f10ae217c42e86c7113e249c6fa938712be10e42318dd91cb2383c7f18045025601c404e81a102c204d43a483150d9a1bda72cc6cf1ca71d2437b4dd9919a08dc1328e5f1bb2394c09d86cf00e2214c26e84df09fa11cc22d84b11cb137d60218237055624fc42f889f0d8e107c0aa840d081e37d472f8e7902761b8c4af8161062a37640d08015003a57ba6fac043046e0aac49f885f113e1b1c80795c9083e0554206840f1e9e3d8c09d86e302c6257c18a81d91bea005401193c2a01f010c11b82ab127e217c363900f2b4204d40b1962583b25852807c85f0d8e08dc2fd840d081e04ec0b181d9201e0c54b0ac015004604bc073500f8d9a1b8c8075027a742010c11b85fb05560554206840f08220c5c19f830d061e04d401186cd0b761b8c1658e791ec6409c996900f883e08dc1328857119a214c26f86430c9a14b48238f1f201d4e8617c840d081e4e8418b94971c060cfc74d53a182aa3f0c2128e4d046e17ec1558265081a103c20893a1061a525c187813500463a6c36685bb007e0b2c49f8f4510ae233442984df0c8619342968fd51e3e3ef29d0c237055609dc72684110816217c42c86c7100658546fe93a10d4658929d0c1551f8608dc2fd82ab081a103c31287491fb60d2c3718e9b062a00fc00e813b008a04a49d0809cac4b04a41795623881a104432a8dcaac2b08dc15585fb00fe21644018e4d2c461894351812f2c29)))) (q (q (ReplayFast.packedGroup 6 0x195433f493d8b9e24f268fc6c30cfd334e19c81e726fa09f265ec653091530c632f848c97bb190424d887d17a257f43374bd1815a126c06c40a9884a050405487fe979f0ebc189487d815a190443e486f8c8621bcae74b638bf2119c030845096270cf437981e712821b1c9c24af98ed61e92564c5fb2ac524c62fc84670c5121f624d847c8b37235c1aec83f02c10c86250843685771cf4ab942938b5616a4258845d051b006c24541ef807600d482c415583de055443e80430bb60a4c1ae828d1c8638c47238327027209f442f86c71c56058a146c59b051a0c841938e94851b166c2ed8043051a3a5413e813910ae217c46686c7113e058c9d284eb1f3e30c47d2428d8b3608dc146836305750a3602185db04fa217c44f93a50d8e215c9ad88610b360a34ae48e8b074a50bc75287cd045a13ac2a58f1f17b90a363898879083e1044205813902c607ac27590150db20c1c18283a507ae0f3c7a9828d1a49166e2ed80431d1e3da419c827d10be1b1c5898cd28577089411682ba86bb176c0218225045a0d7457c89310b363da413e885f0d8e2b2415dc20505752b267b48e8f15922c4e0f58f7c95933a3c112822d081605941c2820517a1166e2ed80430b363b1c7d9813904fa217c363816303d640d22cdc237081a103c2088b631d2a57242cd8e8a92632be42ed80431c8638c47238e79027209f4368885710be217443c86c7124e0c1c49883d70df10a4e43e81ef02aa0a4c57c835b0bb6010c65e885f0d8e227c9d28ac90f9a10343e2840b17ba1e8c1fc81d902c604e47be849d1f0d2b2657c8cbd10ba249c42f86c70bb6010c206840f08162c4c1fa83f703b21de40b18165027206847c68b5f0e821bea149c40d08160a4c18b95b715910a4e2ed8043197a217c44f93a505263ac45ee84910faa3a92149c043197a217c363840d08162f3c66981d905260fd2669c163027613ac7bc4cbd8bb6010c13e4bcf8272176c021823710ae217c43c86c7113e058c9d28363179e0c12618c55905952f3e36c87cd045a103c275854b202a156465e4b638bb6010c11b8bcf04f92c4e57c841108163a3c76386d116c656cc75b4af996263a3c19f8f8c95932b2475f83271f0d2b262ed804318624e94450886115922be47474c3197ba2b261938ac897bb3ac424e8ebe90fb07bc0aa82371eda393474d8363046e1044205887d055257946fe487d807e0c9c09c8bdd1fb613ac7e18fc90db20c1443f887d0d8e235442e8163059609ec0f5852f0baa3e4c7de87d51fa92f762ec86d104f60c1443c885683e709040f94bdb825e03aa5e7c6d10272215c43c836306092d8e2ed8df496270ca41938ec68fab1e843ea42cb82860b2a57cc5db00860c6c13e4ac98bb6010c7be849d274a2284430893d866609f2165c6d909bd0a3e24986410ce50a3611b8265081a1044147828d10a21ffc31f80a705951f562f286530d0507be0aa81ef1dbd166e1d28d1f0b36349a312cd611ac615545ee459b851630c2278c92712410c6624e843a85771034207840b1a4e34a41e78bce83df3b5c11b83631c6e1f3411681ef0b32174c2eb8f071e1a0c6415d859b0c4a39fc2788ef102863be42a583051e3e21fc77588d50ccb14bc26f4625827201040b0940b0609166e11b8363081e102c7db4319863a0c6473f42bbac463b4c206840b05760e9476d87a107ee0fec1a881d91cfe04e40209486857710342078d270e1a35320f7ced7057638dc73f831903de13dc786859b0da2068411b8363081e102c0a1830510fe21e446a893909be1be437b8741073e2d7c0bf8bdb0ab63be218cc40d08160c5c18c95d91db507be73f81ef0286166e2768ef083df39fc11b83631c6e04bc276859b1de200dc36c830510fe235426f840d081e102c3128b531a4e34a457c8175038607bc5e74625881a103c205817b02fe2d8c5b28ac91626070c0f7c3cf03dd166e11b836309da3bc436c830510fe21e446a893909be227c9d2859b09ee3c322cdc6f90aae3be215dced71c6e04e4020831d025e0aec0b0883b113a4e9476695fb1e0d0aee0d081a7014637a2149c71307f50556206840f0526189471b81551e1a1b8c18a801500464f020aac2930c4a38dc0aa95c91da5055614981550c4a3bc4367859b1c6e334c18b8edf0cca352c73f840d081e0c5400a813500460104015827105761f547838f1f0a5a137c46b883f12791f5614981550c4a3bc4367859b1c6e334c18b8edf0cca352c73f840d081e0c5400a81350046348c5b68ef885773bc43678d230dee1d0415d841f046e09943e687d51dd619346f085a71b9617cc2fd866128ca3bfa6f0c041107624f26e5c41f046e099444e85a7270e17cc2fd84930b8a3bfc2ee8f069a4701044a086c7127b058c0ec80ec92471ffc41a46658cca3c1c0aa85bb0b5a3bc43678317083e248c37c87791bc1248e49c8dcb1da61f3411689230c9a3bac2a58f1e924708dc13288530bf63bfc35f867e8ccb16ec6e58ed30b5a16d40aa8ef10d9e0c5c20f823704ca190c33280052b1e39fc1a18edb0f121be44918939127a227c429891f274a17f433684931dca1a8c775812f198f12c426546658b76372c76986430b5a16d40aa8ef10d9e0c5c6638e7f06863b6c3c486f9124624f446a891f09be1994a084cc78b76055477886cf062e331c4a08d230df1) (ReplayFast.packedGroup 6 0xe340b04883862e0d3c13d8e3a90f71b4c39385cd086e226440185a109ee1d2473e486f9132200c450881d112e228c2fc8b6300c2189ca98808e90d715fc2c086d7086a203e4078e56907315fc2c081a1036a377436b80911cae017c407c1091c7d1eee2f495128e4f010c0208e3b1c6a1c762f4834d2a2510f636a843d1cd51b562be85810ca6121a369c57f0b0211a42318ddd1cae1a4e038845a8b4317342bf85812b72395c0848e3f0bf618a4234845b00e2377221ec491093e3972183c7df0eba2232148c5d30da5078603d94cc83b70fa4a1f40f796322c7c58d40698fda4ef2031d5490c4d0156025805700aa1b54034806320d20cdc02b804b00aa41a409d86cf005e004c07b908d091a14b426f88d7107e4e140f4909081ef015c025805520d200bc07b406380d21b54148830700c60cfc2ec86cf009600bc00994911bc2215c42f885b03d24d944668827123e137c296848d17ba43aa031c02f05221b542ec830719a60cfc13186cf009610944a4883d10ae217c42e88cd0d8e249c26f84dd270a1be437b8575031207840ed81e90fb21d7438f879312ae256446e88890a1214f4056880b00c6385410e43ab80ce0a52183c2910daa176403486cf009601540178013066a09f442b88cd09be14b424690750a5e41e2148c0690daa0cd436785d9005e0154025813b04fa2174493843d0bb21be43bc868320fa1e1c83c40698daa012c02b8055005e18fc1488069027641a483a830710ae4d940c79078860f17641d340698daa0a44367804b00ae0154017801100d241a483a82630bb202b41838857074f0cd413e43078b6618fc21288cd10a61ffc26e84fd08963582034c6d50522012c02b802f00d20cac18380f721190c1e36a85d900d20cac13486cf129220f442b885d10f2249c07cc305071a1bda067c6c30d0101a6025805700d2033c07c830701f2176419f8057009601a406782910c7e1b3c017842511ae250c42884dd0dee1d041d385f9089625242d988570ffe02b4877946521d90e9e00885b309fa117c19f8291009600bc86f8e3d21c50c1e430894881f3015c02582910c7e1b3c84680f911a222e4848818f815a1264b0e40f98096015c26f852f2121033e1318267212a19548414069852216ec367804b00ae00bc00a84250ba22c4c03482630b424234843886f01ed01a62e8863f0d9e109403480cf10a501a6034802f0ba22c4c14885bb0096015c00a8857129242348419085210e0ebc189831701ef38f484840cf80d200bc2e88b13052216cc367804b00ae00442129365119a137c26e84fd08be03dc06787ff0896422c86f85d11292217c42d88271c05033e056908d2176432485590df067e37841d78445019e357a07bc57526ca10149ea87630386221444480f70ffe02b4846853d067e07a46f040f7831e112c84590df067e378443e81e101f20872034c02f0ba22c4c31f86cf084a099c07b806910a503de133863f10ae252407b40698156099c9ad914d00d20afa148c63f0d9e012c02b8055005e004421286530cbe0c1c17c83a720d24254841813b0ba2099c0558b1310d6453415f80f700d2214a07bc0570096247443d4069884a23343ff84df09ba063c07b829108964f544418068874f0c1c17c802f00aa015c0258d4b0cbe194c31f86cf084a098c2ec83a704fa04ec0a0885710ba378c6ef907d20d64d6c429892712ce503c8a686f90dee1a4c3af87d90e3a243c44183aa860f012c02a8307074e050c09d906c874f1764008802f00aa015c0258d4b0d9e194c32f827d10ba249c37b86f90fb2216c48f82630c7e109442b8853119a16cc26f84dd0aea13f43ae845f074e2594857872704c602aca0787ff08121a4c0c780f70522112c40787ba874f42cc87280ab08961ffa183c011005e015402b804b1a96197c329863f0d9e37ac8348de7212a420c842813b0ba2099c0558307074e21ac15f8839123e21ee4b29090907304ec367842511a220e4483880509ba4e140c780f70522112c0f08de890d716cc31f842510da21ac46a880b120e137427e844b12790c1e183887b2b9d37d66fa8329065641a26fad06d067e42126a5c335066e41a249ec45f21151b56025805700aa41fc84b86d5220a24f442b8333292124f6025802f00aa41fc09d8057212e1b5488285d519a6434471890f1002a004c9ad88cd127a0c5c19390c31a96123429684df0d9a37d26a5c5bb0cbe0c4c85a83a32b9d24f6025802f00aa41fc09d8057212e1b548828e2b1bc11b560258e3121e2015c84b826300aa41fc09d8e291c5a10f40178017002a004c213842509a6194c246852d1c864d6c46684df0596136c2d185990d9a430c66985c51a9642d4055914d057e1ffc1d180f71bfa063c1899103062e24f442f86c702c607840ed821d110a1b52721c04b00ae425c02a907f027600bc19988351c56058a718c04b00aa41fc0178e3121fe38f6056813b03d212642978163106a4d94466847f1c6f168c26f46d58daa1b641d54e318096015483f80570666425a715c1e921fd380e48f8bdc9bfb181430190a500ce439a6fac31307460ebcae790b49bd3203c4234de1a6fa52426e5d38509be358e466883490df174418b832b210a0c4c1d183af2106099c4374d6188be41ca6a6d60109b1352e32a958d0591349e19e81e7270934963b485469a47)) (q (ReplayFast.packedGroup 6 0x243c804852f172a3f4c07b8ddf05963e144ac8ebb069635845ff8f029bbf124c32088d111a622e444e847f000610ea6b0c95927fe3aea5ffc9591d762e547e9902f17b2407c48790090a5e03dc2e984930c82010c21d889711364d94466891f08fe0b2c05b8f851eba1b8c0a48313075e3eb43c6867292b32e547e9902f17b2407c48790090a5e03dc2498641008204ec21d889711424d94466883f031e137c0b08e710d9e0c5c8228b7512b12f6681780f7121e40245ca8fd3092615fc2be842d27f63e142768ebb008204e421d88a1107e05740b081e9062e0cac1938e71208a2dd47814b9589d2407c2799045121e402407b86630f961f0c2be902f0f46125c29787871b49209632084970a5e11e21d3c57f0b021a4a07bc82501ee13cc7e940f7904a0e9c738903f121e402427584f7203e3aec817813b0082124429780f7274a16642ed84df1e06235caea883f062e058207bc82509d6407c4879009205e14bc27b8ebb008204ec07b8527207e225c45088cd107e137c0b0815d0d9a0c5c0f594271f592096412902e9013202444e49cb8b523dca412c3a71ce240fc4128fd311ab179ca474825a07e243c80480f70af615f4217849111aa05ec0ba88251a7e2f542aa8d3c904b209482248d59fa641142bf857d1d7613ec0209387085a4fec4508f85107e04e41958160874f0e9c46a84eb203d235627984f7205e243c804852f01ee033411794c71fa600f4056842311aa15fc2be85811d7607a409d89cb17fe05745f5883508861ffc7f8805908b50e9e1d3902e963312549d24825866a0cc45ca43a7a08a243c80480ad207e126458c83a71d7607a406e88251052209c41d88a110be05740068bd8874f2c6448790090932411405684f51fa6175c58b88a11052218406e81ed1f5a1c741d38f02963300e401e8b191d75357e11a857f0fa21604084845906ee352e2da831097b3243c8048499007207a49c3816512923f4c18b8f0326d6015c9a5490f921e407c5ccc57f0afa16042448487004625962dd84e686bb0d74450490f8afa160448793f51ce1243e5ce80f7121e3aec36a903f173240bc6a58f5d0f961f0c2bd8227045e15f40bd817512ca3eb41e3878d03da18945ec83cd08362f8a4b2c17502f6190c9ff904512ca24749ad95cf07460ff26a5c90f1d761b545cc87cb0f862c725cccf03173a2e647ae4b9d8afa1604064865f091d2e664878ebb0daa40fc58c842512c2200445083a310c2524418b8335063641147c28149172f1b8c1894b959f5a1c74781490f921e1b5481f490f82ae2e4c4878fd309e6411433180cd0f961f0c113822f205e080c3d184a30f0e2fea487c039027610944878960972707a48174b758bda50a25b7c52f16d74fd48044b698af615fc5aec7410a55220e2bf857d11052d6e2bf857d0b02116422d85b30036123a5a4c3af07e92cc6021951727492c769ff87a2963313d47e94b17893e4e924abc7130f4d1c0ea3b86f881ef40bc3e587c30fa215f407b87570e061e9c4ab83f307de2c6458b8b930aaa2c7258bd02f0f861f4407b87570e061f2c4ab87a707e60fbc58c857d162e2dd41ce8b2e962f15542a88b16963315ec5cb8b77073a2cc24abc0f70e064114817857b16920cdc4ab8eba8e0740bc2bd870316322e642ab8b868e0740bc2bd857d17222e542ae8b8481ef40bc2bd857d0e062d6c5ae871301ee2da45c8856117292da62aa855b17312d763818b5b205e089c1178b5d02fe08125aec2350fa215f41f9834507da0dd45ae8b6916ea0e1c3868b9296bb15ec2be8b5d16ee2dac1c3870d172d2d762a98b7b16de0e1c3868b9c96b740bc2bd8b498afa2d745ad855116b11c0e817857b0afa1c0c5a58b491633154c5a84703a05e1c0c58c8f0306662c7e27b8eba96330c5c2f694291ce24d8475d81e90e0a2c741cb8b0e8e070c5c3e587c3044e08bc3818fad040e1ea419695d51e051c0e1f883eb062e08d43e887050e1e1c0c5af8b1906ea05b41894b19844e08bc75d82032852256243dc87b20112c4e07d951492b30ccc781428780920a1a4abc7cb0f861bac3d183350f763c0a49ec2431072162a487d42502b92356437888d11aa15fc67a48d591aa4024361903f093604bc73848d58afa1604243848910f616ac00988bd1fa522362c0857b099121ee2be858127ea1b5473884a1207d21be2bd8581098d20e6a5686ac8da7116c22c85a1802216a445e443d9142207443786d68297052c27343259ce21b4c2e6843d1c9616841928e35008210e4450883f107239ac0f581630672223241cc57f0afa04d409d81391cc6391437484e6864b1684738887b087a392c36985cd044e08bc27b84ed1cd6081c73e8e630f161b3c46a84391142227440e892710721be419d83251c7639140a4943491ab168402187bb1c751686738843d1c961f2c3e18227045e1f442d08043008238ec71a8353068e106c73e8757078a1d24ab7944c8b430c5c738887b087a392c36985cd0872228444c883f10c2200c13d85a11c761d2473e8353069238d4722813902c607ac735488da9a238ea441c42d27f510f621e887b856a0ae471d8ddd0e4f0124a1d443d887a1c9c36985cd086e225c450889910f220fc43088030b4221ec4418e34910b0cfc13d48838e821d2473e8883284e1b3437086e31cc6391409d831d060a) (q (ReplayFast.packedGroup 6 0x42479685fb00be2b2414a84350c52189c390868f030e1d1c29a41df8bf2018425381df08a51a4624f803d031e22d49d2453189da384c0a0c1b5295101766fe887b101a03dc276859d0282400481580ad0c821914324902500ba2104709405d89da15ec2c0805d02221b0c26741df8c5202443a187472c22560202ec49f022600f42e693a5114220a45b484691132200c6e9857101ae07b40ef8fa10e3a3bd415b8dbb1f061d0c3a3805d2809044e23485cd00b6044a0a0c5a31bfa21ec406849f007a03dc2e68571274a225c45088cd1052213c6e890130f5e3834234853109be002c004813d02821d843488b69171e044e08982b91f052e3eaa984ac96d3127c01e81e5022a035a3b0c57d0b023602298c4691ba2127c01e85cd274a22644018897269a228c2ce857f0ae216043b0853116d22d8c7f081091e4e017c1588ac9052a10d43148f830c4e1c8434781870e8e044c08a940496d311a46e8849f0ae22da43488761093e00f42e693a5113a249c2d185530de21d0c3a38909121a23e45c7820f0b1d1ebe43d884f202637f4406849f007a03dc2e693a5113a249c2d1857b0afe06d43d783a71fc2118c5b4855316ba1bc25c7c8c909592da62bd8d7a908306d45ec47af836a01fc24f803d0b9a4e9444e88f1124e22844148897119a15ec2be858109b2137c0058135031a2da46da8b8f049206a442088431b02236447e84630b1e1ebc284484f9bfa21ec406849f007a03dc2e693a5112e23342d1859d0f8615ec2bf87d10c8214bc5c984df0012213c8258f911bd23c446e48e2f036a2e526e4c89910062284430881d007a11a415b8dbb127e0e64048484f8b4621ec6fe880d093e00f407b85cd274a2274493884f0e9238fa6ddc5cd08d20adc3144b698af615fc03f8047036a2d7437886f70f060c5c0c181d901ae159c49dc0f529d1213e2d1887b1bfa203424f803d01ee17349d28897119a14bc26f814109b2063409a9365015a11ec320889d11e2249c4508829019a089c1178571109e011c0da893b0de21bdc3c183170306076410380d70ace03d4126858f11f2204c6e4871d1bad24ee0da8b68909f21ec6fe880d093e00f407b85cd274a225c4668b930a5e19042be884f08d235e2427cdf91c4e37a46f6480d81ee3f047ef8749127500362978423031e22ec40688d3109e003426f4db78afe16042fd85f91abf3c8c0848fba92773f7c2768fc70d9e03dc2e58dcd0ae2357c6db8ee304c636ec2ce8e3f1276200c15a86289c7f0cd437b4dbb8a5e1b3c2e58423031e22ec406892711a6213c37884d909be17d42fb85f90efa1e0c0c694f69b6f02b424c85cb1b6e3dc429786cf084637342b88dbb09b2137c006818d1c7e063c45d880d124e213c37885f50bee17e43be878329ed38fe3208de91fb136ee46888cd117224e423f86f10c821e2c7ec871d1f2d36de29786cf1726234446688b9127211fc37886f70c821e2c1948fd91f2e1c747714d5f9fbe13b47e3852f0f861f443ab8d5e8287108c5c98143100d357e2bd857f0afa16046db8dbb0a56110c0bd816b1f7632c46af831f1ee114d629a8533280938f62bf85811e8604247fe414b8afe15f40a54e3182920c4a6fed00510f602b407b90391bfa13d47e684950b964e9445088290af61604264811101b138ae08886a3099938a6029934e9c4315ec2bf84690a5606d470d4dfd807a13d47e64de98bd2549a6acc57f0b0217ec2fc8b6f9e6604247f54b1f80b215fc2c0845a90f7033407b8227045e13dc75a8ea904061264056887b1d862c7c6ac84ef1d3e173401e8b17112e228441480dd03da2dbc74c4d599d6a0334113822f04063abc297857b0afa2f1468681ed2aea3a643d08d10963f02b424c8317163e23346ac8e830b9e00ec5ff885f104e227c06e93a503da3a7c74c84ef068a3abc5c98e909ab32c7c46683491d222e4c2758eae963f0c5c0568499103e215c5ff8e83069e3a640f680dd007a2c7a5ffc5cf27592e4e29782ca96df1e84466936507fa13ac757852f031e0b2c3268e91075e3a3243dc0ad093203dc2e4864116de3abc2778e9f007a4e9444b88a111364d94414891f10f611fa5b7c6410846063c9b2889712c22c7e2798e9e86971b8c0a4834b062521ee056961681ef2c7c5b7887b01ee089c117857d04062f125b7c4f717fd2c7e5ff8b1f01ee2e4c7384b6b802a511a43dcde91fa603dc738803d17fe13ac27b901f205e3aec43d852f03d240245ce86d51eba40fcae9954b087503de5ff857d0b0213ac80f902f01ee2dbc5b540f797fe13dc75d80f70342069c7108d45808a57ca5b5cbff09ee3aec07b857b0afe06846fe852b034e38843868b6b046a1f442be858100e201bc7f88377088635641bf8d449bfb2ffc81784eb203e3854804852f1bf938562be858127e937f6817887b0afa35e25b5c57d0b0237f45b54e038e96251c4854dfd97fe40bc43d84eb203e15fc2be852f1b3521ee6f48fd3092221ea6f4c4f317fd379e03385fd08a11c0e36787032709377e09584c89ac315ec2c0812f0991201e469880697ff03dc0d08bd98f8615ec2bf87d1172b1d5c295495982ae13ea487c1a116b903e636885d7065604e407c40f7921e402407b8641172a3f4c249902f17b2407c2978ddf12b2411436784df0016001423f88b5087525665ec901f205e) (ReplayFast.packedGroup 6 0x412c81c878d1f69112629887870f1639dc2248fb08a6339ac81987891f5211261a681ff07fd0e961a6827e82970c94029805d01ee1f0c3e893630eae052c81c87491a39052e02985330f861f4402993630eae03dc22483a50b46052c38d8fa1205614c4312471b8a5e1c6c70a8f9c8e3703dc38d8e1520251c6e3a48625866205fc658414b829605fc2d695128b4715f468844498af6089c117857d1cfa081c3a48dc51b861554607432580ca017407b87cb0f8615fc2be85811c6a129c7618eb50b920c9476587a30f0e4fd475484230c82125c54d8a9d1b4a14bc75793fb1d221b442d38927265d0e962bd857d109e2f32192c05d1c6a0b2e02795e280cb0174032948d1c69019603283532baa0c9427c8e5080cb1f0c38e87cb0f4e033a02ec05d0daa0b2c2248e8300ba2e7474683a501ee3ad425180cd044e08bc1018643094e17242d18ecb09d613cc7578e9f007a01943c2880126de1b641d187790f1a3a4474c834907f9168e251864304ce20343c38e9f09d23abc212862485970e94224805d0b4603dc5ce8ed51dfa0b2c27a8ee28597128c32180ab0b92107c01e880d1e2213b477a89611002225c450889b07462334414891f069603743398ed90ab60b2a2d1c3a50b460172366d549229d168e27a80f70b922e742d186cd1eae3d2420f84ed1ea2258444e89270e361b3c378471b973a4ffc7b346f18f0e1bc2366c4f501ee13b438d86cd09ee3f7a366c0f709ea13b438d887b0b921e1436684f720561b644008f91074605241a3831290f703dc2fd85f9108313dc71e4785883e190c13387848e37190c13385c90e36107c4068d5920321b3c3c2d47b12c11c6e32182670b923f1c6db871b1f99168e27a80f70b922e7427684f70b463d247e38db71f9a3f7c13386430e37109425187870c4b1b3c9d845a38e822e74237871b0b461d247b345a3894200f442085a30c491c6e2bd857f08c611a45ad852b036a381a2d1c6430156128401e85c90af615c42be858126de168c21b87850efe1c6c44b88a111364d6c414891f2b9e0afcae983030cde10142ad856101e61a946da94f92a3118963a090391c420d4c3124841894200f42768741101a406471086cf0b45203620f961f27362582312c6430e8217249b785a30ef21b34a1645a38c86099c2e4841f086e225c44d8853123e184c33743a581ee3b0c1d285cd0b9621047ec43a581ee017476184491e1613b48128b9d1ec220342d180cd0afa1604243863f0b560e947ec803d271e109413388530db2549c7c443a5973a40cc7b087cb0f8615ec113822f0afa4ffc142904b0f460d341a383c71f62081c7c483a50f161892420c4f920951ebe36786f68893017407b87af1082112476185a310f62e6481245a38afe16042fd85f90b4521ee5b485cf04c615f42c0887b0c7e121a5b4c03b0b9e2da25fec023030521ee212935b10a6453436c86cf07463e241a5904a901b2d6c7fb846309ea3f62224c8410156017401d80f70b9e098c321880d094e21ec7578b5b1d4611242518eb490f72e6402e406580ca118c7514449884a15fc2be858119ee33cc67a84d708921354a18480d9082017401d80f70b9e15f42c08b990912121c00d85b30b56501c43d880d0c8615ec2c0885f10b6209c48f83031c5619ba43dc6430076173c13184a3094221ec27c95eb2072356480c8e1b0d9e10945c9d57f0c8921ee01d85cf04c63eec6db8fc7084221ec5b4c857101921ee321935b10a6573c36c86cf07463dc41a58fde909f345c2aa8d10908301745ce8e8d173a03dc01d85cf04c615f42c08f57173212242438f51003618fc2d98425280e3d342fc884110ae217c429889f0d9e2c5c7b384f91e91210601d85cf101b0ad499647af8daa01723b0d36510f91c8623489528d2317ec02f82b1052919162e793b68b4b173c99645a39fee042479e458588d23fb229ac0530a670d349a745318e9240aa282c655059111de029943a83cb17ec2fc81df9da20424774413faa9610da089c5e70afe1604b05845a80cb15fc2c0846908b601c46f2405d81ee15fc2c0887b00ba3ad47548ecb0b96044c74f803d162e226440184a700ca3a8c08483a71d12379423482b10e92453a032cecb1d6a3a7c2e5803d162e225c9b28499015a0334113822f0406019423f86490c8a16942d1847b084615fc2be84630952077c6c285cb007a2c5c44b8449027e1ffa0efc4d309f504fe0c685cb007a2c5c44e88f1124e371c2bf85710afa3abc21693fb1d2204fc0f2871f03bd079628388e311ba205448581e50b0a159a032c4a70b9600f458b889d124e225c45184231b8e15fc2b8857d0a5e14cc757842d27f63a4413486d108a61d0c3a388530c8a11dc48688e10a621414283846300ca1142298c57b0afe16046d7855517f9129e2bf85810bf617e474481091d45114e36881df863e1bda089c4990afe15f42c084e91d5e14bc0898ea31b36365c2218d78822715fc2c086d280bb13d46fe887b01ee1f2c3e184ed101a107c2e6803d093e0174089900120261b3c9d2889703be214c13182691dde3ddc6f487a3201a1e1c54d41df8afe16042fd85f91e4e04247f04113893e00f407b85cd083e13b42bf85710b0202b43488dd3205614c4234895f0226225c450889911464d349b2881d1052200c23f847d16d214cc15c81df1fce))))) (q (q (q (ReplayFast.packedGroup 6 0x17342318d61109e051c4ac82b5050e3b7471d805d0072079c09d832f29010a1e15c80f908c617343088065008204ec21c8897114221e441f88ab10f6569414383171ed657c47224959828e213c6b080f908c61734308895900ca17b4020813b16b610e4450883f094e21ee6fd887b1bb925660a3884f1ac2203407c84630b9a010409d8439114220fc43088371dba38ec43dc32f2be1051e30885a3028e25644278d6101f2118c2e681e5008204ec21c88a1113220fc4308803106e18a443d8a7e96b700dc07c84630b9a52ac711414792b2213c6b080f908c617340f2861100ca2e64020813b0872228444c883f103a200c71186291bba051c0f48a7f82ba0e640b1495990d60ad44278d6101f2118c2e686111c76017401c813b0872228441f887b02ba0e540b148ab82761b6418e944f07120c1243dce3b03d23bf2435c5ed069e0a02427cd6109d6398c308805d007203e423185cd08722284430881d107e21ac15a82b91dea213c709486b8072388c70988371dea213ead28b99050e0c5c7d08f7b03ce4f3241bc33304f5203e022806f2be52006022806f27891e163208a7f10a519162978e37031d185e0d0809c899b098c4a4940d129d11262f684a683bf22ac42f41479c36044e0198e2281f303e42e58e3d0b9a13cc68e40f9911a203c3088113028e01940d380f882130cf45ad40f981f2044c0a3828501f2109c0848e3d106e1844089814700ca21ac446880f00660c5c0b086c71282394a084c4f301f3042443d84eb1a3a107c446880f12be2274493889708d21844089814701f20192084cd1d111a203c3088113028e019443587850c2e04243228e3c8213044c0a385ed1a3a107c446880f12be16042bf84cd0212226440188a1107e11a43088065006615ec79981df0892068429547858226051c3c28349022654ec0a3478589a61844089814712b20192266cd1d083e2234407895f113a249c44b84690c22044c0a38065099a03e2322c32b1cd903e671e88791a3a21ac0ab857f0afa13ec21693fb0c2e0cac07c944e899b347420f888d101e257c450883f08d21844089814700ca00cc2f68feb034e1126435944f02ba0c5c0f494290f09077e446880f08d207943a082b9229d051e2bf858103bd044e3088d11099a044c276887a82271844688805d0f0a223440780350b9e098c0f284250c8a38f436781131e4a051c4298857066a2c720a3c63f0892051c7f041138c8a38f436784251a221844266805d0f0a01342e78263111a203c0f287cb0f8615fc2be858102122e4c78f8f270226214c31f864d1e2a02f4164880110be227c4af8d1d0bce1a0c07683eb0f4d2006446880f006a173c58e88010676185c1d7884e82272234407889712be044c68e4b938c8a38f436784250c22344402e8785111a203c01a85cf04c6079479e8b930c7e19042248f268c8b10946888611099a191427c8d1c8c8b2234407803512be228443086449a3b15fc2c08d5e9a2321ac446880f19ef0adc79c486b827604e4435887b0dd2185a669c0350c89213e2bf8581109d2f6615b85cf06663ce400482fe911b04c44464b99869e56925cac03f19a521ae2bf857d026a04ec273887a90831e8433e48378afe15f436786d110f64fec30b41478c9a051c7a644a780920a0a0f2c6110bf617e40f284cd106e21020f2c5fb0bf221ac40784a7062e0ccc0f295a5066e38f25b4c01d0621185e2bf85810c2d21ae2fc85fb0c2220dc71e85a30bf217ec41b8e3d05722da46db8469006e129c18b85950b3e0ccc0d381e50bda13ac21c8d5910f6225c450813b119a20fc40e84df02ba15640f4942910d52da62fc85fb16d220de2538611066a0cdc41b4b6989e638f25adc1eb0f161c0a58ec2b704f52a6ead3827a906f01940f24817902e20da427cf9b02123c7230bcf7502123c62253c5fb0bf2213c44184a7101e185c019887b02762a6a43dc57f0b023cb40848fe68c2f185c406c6110b45185e2fd85f90f861f443088e3d0eae1d246588617099a05ec40646178f861f443088757094e15ec2bf8157289614aa253c7c30af615fc3e886110c2e2e5430b884f163a129c2798db7110617e41d38fe710f604ec2fd85f9074e3c94037857b0afe14ac382870d1ab22d6c0b181e91a8a1e125adc5950b3e20d441d88cd113a137c9d285510aae352230bc84f110617e41d38fe7163a129c43d813b0bf616540d0816110761b1c42e889d12822d6c71e84f31b6e10e430b827b050e07925adc5950b3e394a43dc87b007e079258ec1b5101921ee30880650082508c6db484f8bf617e42f982350fa20dd443d84a7109e3c9458e8033288a381a58ec5fb0bf2213c79282350fa20dd42f9944510f6129c2fc85fb109e3dd409c880f1537069c2fc85fb0b2a167c73681611b6e1b1c27989411ca638f2427c5f3109d21ee2fd85f90c22055c02e8d610f09213e2bf858108b1203e2bf85811c0e04246f9480d89ee18445ec4801856e583a3c2c57f0b02203a38dc01b01d907962bf858103c9189605e82c68b4713dc2664533903a22b2192c57b0b021b0c19245318ef21a02266c05d1ac238d2224c57d0b0202fc24743a5817a4f02192c12f0999052e13385c92c1901963e587c300ca0c9458e832500ca01740a583a51cd639dc3c393ff1cf90e9602987c3044e4d8c1d2841b0892) (ReplayFast.packedGroup 6 0x34f62ae85531a793eae2aa81bf2701196632c82c49f4b01b40cf43cd879a305a7d0c4430b1e557ca704f9f872232c2651cf9f176a0f3c6514f9f87b20f345dc4f9d86ea0dcc0cd82a09f370744163487f903621fa7cbc04d03053e4e327867c9f2307241f3830907893e263898b5a9f0f09b413883729f0b193c33f4f8397920f7468d4f7da90a06a272fd2b91cbe4aca7bdc019004e03b27bcc3df1775138e2718dde9eef06447444f759322264c2e24a35946628d42e24a2d945628b42e24f73a452119490f4f718baa4cb27b6c61b0c42309a7b5d0df25d211a496645878fba161a710c1cb04052b4e1218ad28b0f15742c348c39c26230c710487b837a21ea7a6c0fb03223d327b4d5412b313d36221872b1e993d4e7a9852a9ecf3d9c1cf839316753d9e59f839919493d8609d880c9ebb13a428a4f5987ba2f1a7a9c4e105753b662f785ed25c93b4e1d782c49b871f8c2c7484381a22ef2109c15907be30242b088fd11f6210c9f581a9042621ea193cdb71b86119c193484d909a162a56fc249048a2b7a6dbcdb71db23d4c924453380c25714299808e864f0c9c7694f5386560cfc9054f5187ca0fbc1894f4da9ea12ba7a4c2531a913d160c48f3c83b70c240ed4f4384520de279ec4431e731c7c2844f2f8fca163a796c7e50b0d3b666db918a9b87370c76c4f27842e12ba792c3f30f4d3c8e234846724313c762fc95108e2b010c9d24145828a067a2f8c7150be13c6688090ed0936418a4acc5b10b5e256278ac5fd08a93c4e249843a9e2313d427491e502764c4a786c03519a6119c03093c69e1706741bb4f07808609ea781d00f10ad3be688092e108ca4be277ac3eb0f513bc69a48118875717f41d54eefa61a45dc24a92e09dd734cc4b1930d1dd34b5c24e93069d8705447614ee380763b8c1814ee58076036c771d5cd265937d68e7846723d50c9e1398df520fe0c9c8614edfa71611fa76ec3af06b516363ee858c8867453caa48432988731541c38c429db701dc1514bcf868a2f3a76cd22d23060cac9034ed7a44244a424a923481bf037c91a92210922490a76ac07b0541218e2fd869110c6189a769cdf5212d3b46873910308c64372766c1d503960ff2765c0790a22117a761c3b106253afe3f18ebb8492163a75bc0111e5d3ac61c88c189d5f0e646094eab8926254a754d39b08753a9605d81f901d93a3e9238e8f21293a8e00993d09d3f542446248af888652d428488d9115d3a6e677839f19a93a6627482ba9d23307c7488c1a916722cc2c74e95876a0b22748c44318413a3e233922a9d1b0e341d08c149d1732cc3348ca89d13110c2844e83982a30a41c68b209cff05140c14e7d88ce11a496847638ec650da06fc0df243a125c90d40df8926127491840db81be000c06d4e79806e023c739d3f912a539c64a3892c9cdb306461583d1182d399e89f84932279398e731921b09364472731c4a10926448272fc495228d395e05e80e89247248c0b14e53a5ca4c4424a917a9c9b12cc9f24e4b80e21172031c063086d391e0b18e4580160372721c139060938fe00d82c69c7b107c9ce44e5845613920a1c2690285378601d8de09c7717347364e37866e50aa71ac24529d538be2e58e528de31744378408b855a022a379c33d0de5373e2e98dce85ff0ccc17f458d87aa1632715c41122c9357e0a88d5e934f090c4d34b1d8b9e2c72713c03b265920de01f8836908317944204b19807a2c62332c5cd0cc901a620680689a4f00e46934b17807a2c5a147c5d3051d388e12d81b89c4303eca8d4e13838653926f9c5db1be5351639e8d4495930ac456441ef808607ba706c3d72b15381e12094d292c3107c4b0495f883e257a4a7c267129d252613189489c0301249aa4dfd82ae01926fdc7f126cd37e62be93429be7010c21b47218b9a1c826f6c0ab1bd3190c15f4de58bbe1d4ca2e46018bfe18043eb4ddf8396152a6eec333066e425a6ebc5b70b5e18ca6e9c07908b53746114822104053736303845c9b9301d411c4dc784a603fc11c4dc39b860ca419391d09b87468c19f92989b6f36dc953833f234d36de194832723d9365e15382369abf08bc1168d598dce0c4a6a4c581020608e26a2c4eb2ae5269e2aa858a934b26944d385c49a3b23bc4684d119a22127424992b69a234abc24b92ac972703d434684ae971702f41644b5b8f821f243d14a7f84aa106a4acd345037121ee12181f0909f00fc19f8702860b1b44182466588c6520a2d1c55317150a1e09d8664828f233426e40f98c22168c279814710f63b8c2e784eb1f8e0a1c09d80f91ca2213c199880d807e4df413d40f9828e13cc07c83251fb1185e2bd85811bbd03e60a3887b09e63b8c2e7826309d63f1c14380f908420794406813b007e4cb442b89591e9229fc7288e151f8202dc3ff805900c2380402283330256185cade4a7f828e13cc143887b1dc6173c406803f09d63f1c996885f0d8e04ec199884f02c5256601f84eb1f8e4cb442f86c710ae098c5ce8fc10c82214c36c8f71007e13ac7e3813b12b23e5c19c816303d63f324acc34511570ccc609487b89e6184403285ed050e051c27580f91f8e04ec2248e0108ce00cc0d38e23103220ec0ae8161062e50a4728884f83d23f32143c147050e13cc22482b91c010a1e0a382b509e63b8a0a3c0f90c22)) (q (ReplayFast.packedGroup 6 0x1362a13c5790aea190423c444d8af215dc2265411856a20daa06c0ad08f5502ea4e93f8a80f07a49fc8d1d0acd4fee0f48566a7f315d42bb813b09b54fb623d93d1a6ca23aa9e7c1ff29710b069ec8e7a83834d6c05982c103821ffa9e6c64108fd4f26018808ea78f17ec02f88970b0a4d34ab153c59e5e54e428453c38f1217443364a1581f628529dec04900de027a9dbc40f0e661f5a618c0c91861424e03d9092a6530fcc3d547318e621d5a93bc017004a03a2939d3290549429e46a908b89ea080a7b9d27324ee119c8534f23a1163c8c7b950938c1e1172845d0932112118c84553b58dce0c3a9d6c5d92b5147168f391c5092247629d0c33f10194e762f388bca733181415146dd8dbe1b743eb538f81f652929c5c69505162572396c72f0e5a17129bec65517154dee3fa92e88dfb1fcca39872d0dfa1d5a9bccbd126f221f279cc1891e714dbea5b93e0a6d71f94ac14485890a12f29b3c7eb0f45251e3f0958311fa23fc4a3892f0e961edc356415584a6080a04ac203019a0552049c0950002024a5bac34f16e94d8e9c390e70ad94d8666a839d19dd4d0e30587d6a6731804319417182e2059c20881050472071ca7d532f84da0b8a995d33b05c50de6a82837880eb01d422d4e718c361a3c738959290e31a3c16a8871203d4b5698793210a5e4c6a80fc7e1203d285634a959125aa0b52496c68d0fc2186c356892d1266237450a415b807e09ec9bd815a942b23247934a11942228540164e178b52385a738ce710d594bee038809ea5f3194433e52e987da29fa96cc7050ead40863f090208c631c4c3d5462f8c6218bc9f352d5919221d207cc0f901ed4b462ed8165827657020afc165000a057a957c6030c6d4ab6ae38274927b1f9449e522d8bfe577a8a6c61f0d51025e12c8173012e0802427c5d9109d022e019808a8de7174437946b38d664532815c6632055409e3b590269f7b0d247de4ed98bd23b62914c69529c12c7601a8b1c89c71db4271521b8ed2533a785c73d1e153b563078ed49c9b195c72650bd87d64ed221ec46708792e3e2bc8b8ea05f1044a954d578d421a6c1774d518736335a620cc411aae35446b84d5787060e746ab4d51871635426aad02f1e5d353e85e8d5507160e746a74d559aaa0e0c6b44e91855e3a426e6c4b71b992cae5959229243635c2914c39d07422dca7bec2491ef9488615782b523e9486e1cd8b88a43317fc2f08636a04b335c8128bbe8143005c00f80a0a41701bc85a4ba382622e8a903d3a523ef1594873c8ef113531162ed804318892e8e35d8ba2a13f427c87382b705524982304c609053d1aae3f294af0d5542f66248c65070e30fa851c4952b353e262f1863697472e8c7c450418b9e119c0309040a0a3418c1579050a0db30646148387182931066388c4b070e3102823cc191642403e1cf8c289ffb3ff488082af21453ff615c82ad24c9321e6439265248e0aa48804c87990e425415590a2990f0adc85e4c438c3a403a5d1c7c90f8247dc8368ffd208a411c33186870f9e0f2c1f98f850bd242046218c19298a221c5d78247070e2c3ca6c8ba2910f221ca614c43990e3154621839f29b22cca8fbcf850e221e9a82dd05b08c6418a5cdc46908ca4bea49ac6210c3e2e6a443c935110d460e05b9608a13f427c84882ab21f5459689382a92261411612e9044a29b179c7c2513fa0a20aac831511fa24e0ac488c50e7a4820ac48fa5047a08e0b7c12e82eea1a3176c021953296572cac638839f189542f68fc82b1248d42ee1ce838b196d42862e79324a10342ec8509093055e4202850c2b5054e428285dc2b9055a0acc8fb50b58c120a82859c60905be0a82857c3ef12ad425e36786d121793e6e7cd8cdea10b1b3c37c5083a106433484382ab2131420e8419213056247c2841c2a9056e495a836c5ff20d7177431b4c439886321a825cd6507362df2823c2df05de41161f7943ca08300d49e3827aa07f01049e7503ba23a119488f50358baa09ea815c5d324452c568158cd4897712ec58a502f8fca20e2815cbbd079e3322813c3e9078d3d767ae852a96ef1f9412494f0962b2c545bb5025879e332a7cdcf9b17914086797861b1071407e30d86ac9d373a6c5a0501b8bb207a442750158b9e3b8a809c5db2b35403e79694ad0d514026232915aa0031f94a784ffd8f821f3c7fcc7070ead3e6e1e78cd09637517c7cd943e910f1f9c35544bb962a091c1208b1a875b302444383ac821f12ec0874ff7845208c406593449a6709347fb49639a664b544b184a3093e4b627fbc0d10abe4fb27f8d3a705753fb603382969fcf11d4ae34fe382fe0822457c0850c361c7c0c488ae9fc3093c2c74ef19de2162a7efc17328813ec61848fb107893c560338f149fb7011404e495192a202427ead50f04ed3dc623195fe9ed300ec7b848b38ac23da2235c8b308d53f4e07f807c9f9f00d49e44b15849e090c1248b1494fb008c1894a538c0e11624cdd30d09224b824cac99b265632c41cf89949337294c53e839913352dde5bb823d17c13f262b1855b1b453f1e30d90fb1f874bcc23292dc9f7b1b8ca164fbb817602e411c4fb780a20392793c71f08863c9c2844fb5818a08e27d9d4ad1e593ec611483748e37004438d4f258e263c927d7c7d90aba162a7d6c18506f11d8e2b98763134d) (q (ReplayFast.packedGroup 6 0x4ec212803904c60cfc4a48de11fe6215a70ac49b09464a6c90492a5253e123436789490a5a57e26fece1d10bd37562528b629b971fd4a7a4b9d9fe24e4a5c4c2b71e1915fe2bf951c96df1b9c18a4b1f8b5a19ea4d0c6cf0276576a4cfc2dd0541243e1d88314841f176c58b412182762e5419c85991b95046e08d820f0241223611483c483e71f7c0df855b03e514f62a884710b1654dc29e4883853e0a742d98e3e90471fd453f4805858603047da47859342267c01646d58daa3e7c5c446d587260e7c5ac46738f9e482c1bb46358e9245722b8c653091905160a2823889df174c2e685d72649133e15e867a886b16e42d88634874f16fc2d8867a864b16f42d7867a860b16a422f42bd8b6616ac319426984de4cba0f2c73306e903e62ea961b1ed103de34a8f4c816b190c33940a5aa42574a032c05326a901762678fcd04d203dc02e952b074e386a02ec4cf1f9a017477e826900ca010407b81e50b9a107c21c80a5112e0af407c90392a2e02d48028b9d0daa3d5c0a59032857b133c7e6857d0b0213bc0538489200a02d624a8493064902962678fcd04d203dc2e6805d1dfa019402084371136247c44e8927114220a444b80b51c360af480285711cd604ac0528f57016e10d2052c05d1dfa01246fe806501ee089c11780a5040a2dd41824571899e3f3413480f70b9a017477e8065008210dc44b88a11052226c48f82bd200a01240f2841f015a13bc07c90392a2e50ec3c2903289df133c7e6805d1dfa09a403280412a2a107c13287ff163e019c7f54435899e3f3402e8efd04d20194020951501ee07942e6841f04ce19343ff8853163e545c7f5903900ce03e215ed35b099e3f3402e8efd04d2019402080f703ca173420f8b9d1c2a1b547ab8e6b2066573c6f682bd2ba619cc0a583d72a2e3ea45cc9038816b133c7e6826901ee173402e8efd00ca010421b88972a2a107c40280b5200a2e7470a8f571cd60d4e13380ab0ffd02d640284cf1f9a09a407b85cd00ba3bf40328041086e225c9a6951503ca107c6ea857106a603e413282b1086a0a543ff8e790346069407980ad016a54a21a9d03904d2017477e8065099e37f41a9832b11050d4e81c9517113a249c02e8efd04d20194a8a80f7099e3f342e6857b0afe513c48786f6860b40e4a8b94a484d3017477e9375099e3f3402e8efd09de0c148028b9d1c2a3d5c73580ab0daa40cc25085d312c2190c134889b1d6a247c1a9834d0ce640e43c48fa8860b133c7e684ef062e017477e857b0afe208c73580ad092a09a475a83532072175ca8b8b19113a249c37b874102f614aa134c317083e017477e951504d240e42eb9517270e225c450889d10f220fc493816102c61bdc0f38fa906823e041c6830484d3545418b805d1dfa0d241a78f811f5209a40f38163106a1ffc4028e011c35208e02e93d91df913be02e8efd0bc6133c7e6803d27ae39aa267c05d28463bf202ecd6100b90e9e23183a71fd5017602e888d1c350176735803b09de40e42ec805d200a133c996885f113e208c7e6952b0871208e2be8581090e12242d5880a899f54642678fcd0bc215f42c084891017004c45e44cf973a3d5c05585d9007654ac267880b09421b54819480baa9a254a267c5812a3215ec267405d89de40e42ec8e6b007615ec2c080ad00ba54641548f330c0a202c7e6952b092a254c4508829099e0362405c5e126a101760568423100a00ec131932d1016215c7e687ff2a2a3ad46f7805c899f044426744ef900a13ba405c5db2a56428a402c57f0b02017c0308b6e89df39ac277880b200a1254402480b8daa40cc250880589e63f32277ce6b101640145ce8f57015654c47e684ef20321094402480b9cd6108c05695311f9a201640295152109201601d82630af61604405880510be208c66980d90222133c07b55318bb654ac159959a899f1b24267552b8afe1604234846501ee074c7f5508589f23ad2441cf81110613ea54dc5d915364212a93c1ff025e5372192ce6b064a40caa8dc5dd0d7e19f2a8ac13b02725452a8cc2b501ed545e36886cf2a2b3e044419018aa271b3c26f55118bce57b2a87c2e7099554262e782b719a6543c4984f039e064cb23c8c56104861e42a82c1cb04ae0812473c0f32a511c2647388da8dff1c2437f85c483a7180c22c41cf83a6073aa17c045285d53e69fc8fc4a9ef179433d46e18eda1714241854c8dbf1b7c3708ddea9eb096c20d54f1923a4e8aa5bc42b0bca52da0e7c1cf0059153e115854ea73f07549cf54eb87de106a3b6c76d0ee21712a74c4e11b4553962ec878b06764212a70c5d7162d534e4308f68a99b0b5c76a54c5a81a07a445d94c391e2159aa5cd4451df552de32985c4a95f00f4a0688b5086d1ad635a87d6a95715e42ba80b70c9a1202a52c3371c5d52763578b8aa7a3509c9e8942aa92f13a4708548789ea3acaa42c0bf27515206a098f94a85b50b442b5469856a51a2a3bd4351f894f3e02693cea89b077c226544b817e01340745447817e03a271ec44d114638f2a22c33f163950362bc8575281950fe73084ed1c6550de16682f09ac7358c9c254358d9e15d42bb84d89a3b15d42bb86cf2856347426c542b8aea15cca15542d8d9e15d42bb942ca85f02fc016542d919a1362a14c5750aee1b3ca14843aa8571e1c2b25429a93a) (ReplayFast.packedGroup 6 0x6404e8dd70b8216bc2de85b708561c7c4d2897f155a2a143c284d6929716bc2de8427085607e433e896315321c7c54948c984ae009c00c80e9040522be1f395568807100c20284090e522834ae58a3e8eb315dc2ba8aaa8a731d643af875d14ea3e444cc8ab7071a299a256d353088e095c484888b125212b40dd822b0392501429c9333115e4ba450648af882a0f445398a79203e29da29cc9a303122a7a256d29b040a28341e58414888f008400c809d1bae15e4223899d151a2a2c5428979150e06243ec871f0d1a03d4122875d115e2434a0288e11192560429c84ac915f100c2049572888f109c214842d088e1e1422188af129625ac0428985129a261a4b5c427085210b44d789ad129b186c7e3852f25d9252e214842d21c614bc87048af93022ad44d488af156d1e162e085af0b7a109c2db8429085a2694557897f155a2aac042861b28fe3f1a223c5c10b5e16f42db842b088e110c4d28aaf12fe2ab426bc0850c3643b2223c427085210ac7b54431885210ac25f8431098a25b44bc897d26a6145c4c0897b088e25fa218c4bf0b8200ac01085af004e16f42db8019085210ac218898b133a268c28b9353134a26a43c28447888611c42ab92e68863044425f8021083a109c00c8429085610b404e85171296271c54f896b15064d4c0bf808515222a842ab90eb21e6438c83c90d708ea11cc26b84d5088a111c02084312861252e215894b13864d4c0bf8a87150211c42ab91d5034e43aa4a5c427085210ac042894b0886237c86990df21c6124454c494b8a2e10ac4e4935315562a4c238855721d5237e04280f5048a062479e94bb11bd1d2e7bd8021084e0064214842b085a26c456189d526a605fc55c84fb0dd6145c5478ab10e962b0425f84c51552262404e8a9d0886021423890de8e971c7c3f0861b0e9625344a588e1125e3d14554944f27c22932551c0f501e62a8a7bdcf7b14392666215842d13313dee0ec8f7aabcb17042d785bd0b6e28b27bdc5af0b7a109c21586831ef6258aaeec3a113e1576e4c99529085210b4aec82bb0b0614aaaecc3a1071a278aae6c25d083527be214842d13de0aec4f155cb83924a6a0f9c3dd03e556fe1ee9462ab7b10a421595bb898e1344adbc103097929d63af875d14e9291e20184090e52291aad9c44324512a8e551944f148d56a60bd8354ab4b1ca45068dcb1495568e174809eab4308bc3eb4f078bb63c1aacdc73306e556669a68fecab274d9444b8b18ab1f07241e054f1929e124c9ad94f0ab17008400c939082b704ec0ad557f801e22fc2404b318bb62cc27d5c7dd1f5555d601a85d52c364cb2ab9c729148155c632084930cdd557e2529182911b0c241b983710f8e2232755c5d31d5555662ed932c94871a3c3468a43289e2a42aa9c68f0d1a2a9caa6d44f1495552e2e9866f2736254a739ce7301213fb62fe8fecaa930d3c9ff8208aa831f1c3d249f993c2278c1c089f8aa73101c2048a3c957b1544461411d849a04724e6c9cd157a2752394c72905ca2832a9bc11f010626caa99c82f11fe162a355c24d0d554596215842d037e06f4514939f141126664d4939f1331447e88f82b722c954c61c48a6caa57087c20d55298b8216bc2de85b71469548612a83f128791ca63948a0c957b2af42aa8ab8aa3b20c408f5209a48a0c7c9045519885610b46924ab38d1a4002394d44f2a1d1636604858d0e5127364e6855b0ac22aca4e6c9cf0aa62732a8bc027003203a2a8ac17f09f551fe29790f4a89f1a84214842b021a12f29eac229044208129b7c42908561a6c25e535383965562997d2dd21ae4b3e23392ce8f5b04343d652d984a205cc10252a386120792859cb97274e05449bb419b8e66103c1ba8373046a066c85987d6a53f1ccc1b994751f39269e0de82430fc6269c47c88fb11024fac9ea831d03e14a6e12a83ed04093b7633486aa9daf3b741af4e639cc63b5a710c2511c412dee1d0839d16f54a562f2867e997b12c465e528f9d9a0ee4a0f526b86ee482e305873d1e353a7e74f9228a34b090c2aa884c88d7188423550bf8fd64b62851c53f09f530f61c8837f1879193e32786510fad10062ed840085eb16ac17a4af98fe22be2842c0ad01b140e60208436a06717342fd8062a033077409b8162a00b460c9a9894e85fb176c17e4ff3a76637ca7f8cf2f11fa22c4ab84feb8c3e1f949b74dc3849a370a7e6c1971db53ed6a3f815e958f3ed47e68ad701122b1a7e6c087010a2c827dacc1b15da020c5a046cd88d21b343904fa984b6219a6a6cd4d2b89210e4218aec9f0312c46e94de189423784251928e9eaf12c4849465f8192197c1634f4d818612d42444f338d9218ea786c52d18613ad630293509bc3378425184f52349386e14984b1117a385600880132c0e11726f0c4a3093638540098de11c3622f2735c01b00264e426f0c4a31bc2387627992a49bc3128c70a849b2536032493584211bc239ac2f785e124124a8c4a485f910ae052c3678e1c9bc3128c03094232412378470e4e1589d23854251929e9c2b3ad470a80612846128c27992a51bc2482270ac4a3252a38542d588bd0022128c24d85b308ba12c494d4efd8962117275ac4a31c2a16ac735d5eb217d38fe36484d09c2b128c70a8e1d89d24a7a70ac4d3027613cca118e149c374a6c14992949bc3)))) (q (q (ReplayFast.packedGroup 6 0xb1e1f18a7e804f045c50687f50e52009c2de876b07ca106c10f82c7078d10a601b8e72884f1f1c3d3441d9ca6514c96d849b22a9100e68892b925661244962425fa1ae438c23190fa822f54a412f851b022d097e214842d022e0aecaec8429085a045c15d89970716263a08bca25022e111c20e89730fc6107412f81170a4a54642d780270b7a00642138a29143a19fc20185511442513c9b789ff01e208ac20480e9085210b4a6389bb01a245949c091690a024562213c4270856545c4b18a1c883b107408b84478b8216bc2de85b70a4a28b220ec11704be11ac223853d2a3210741c98a5a883b1f8c7f08393083a28eca278a59095611c452b441d849e1f8c20e84d714b2130c8108a5e8a7b1f8c08b82590e3e097ca8c8729141a18643ec853d0e2e296c4df8a51147610743b147178e2e26ea29ec1750a791c5e5048a290ce70f4c2aa89a68c330f94a1e453d87e214e60978208895723e446088fd11ba12aa235c7e32a321d2c6fd817b174628341278fe111fa23e446e88c10a721864235853d138e270c23884ab9e7a110c10b84aa88d714e43f182590e3e2a1c55084431eee299c433807f08d627c230cc5390fc6096438f8a911502110c7bb8a6310ce01fc23589ea8a7b06fc3f18fe111f2230447e88dd049e00ac01080270032186429e87b51e4e284230ccba3144214e6214842b2b6d045e30c825f2a32577412f86730e2e1e1446488af073e14e450683ef11be20aca0c89cf13062a5c55180d1022d237e50683ef0a7206242bb9419139e291c4c181bf1546204a464c78504be19cc457839f141a0fbca0c8983010627d2457c25f0ce60e7c8228a0c8f0b160c3c247d9880a102451f475981ea03cc4e3944f137919ce3398717003200ac0c189bf0eb21e1627e852a8eb3097c213842b085a546452d84fb0dd629543ac8975098a297c6eb8a570982186c2ac8a5908e24c1a3acc8df14b2513c25f8a3b0c26297a38bc25f0e2e1d2e213842d0e26545238bd521132919ce1cc86198b8216bc2de85b71ee9184e3f08e708a7308f4122896c84bf097c51c44ad87c6563a20ec68f0d2a297c2618a58854b0e541d08cb084bf097c15285c10b5e16f42db8a0313260e6451a43f984923eba152c5af0032097c9a585c10e2e0a941fc8a0307be12b44dd43f987b6280a152d58b0c260fe4394825f0b5e149400c934b0a720a942d78019269610ac216946f2a52536484087c713c227d42a386ef08390a9601085b7054a42044fc461387f2097c2e085af0e2e00649a584ad82ea14e4ac58a0d0e52170401580210b6e10a47d482a50622420425645398b5e16dc31c44ad93c20c9c4f3441d93e226cc3ae879087f3104c12f85c10b5e1c5c2928019269600ac215842d083a4e7c9a9831307f24a2c52e93db137d10762e085af04be1c5c213842d083a27340ba84fa883b518c55d839314b9097e12f8525083911ce184835488631a3c810441d883a2a3c20e8ac304be146c55895e50fc627ec0bd84ad13aa090c1ce838b0e5228345388a4d04b6065c7d4843108e62aa426bc6951f4112b64fd839d07161ca45068a7128de4ba43df94d8886327ec0108019013e219c1c58a70883b579420e843113b911cea2784c30ce656f2218d35304be146c0bd8473155e2adc2a98a8d0fba10c4506946b11f223fc460892f095a2afc128802100320e0c5378867013e130c55384432452568c52544ad8c3e554c356443188264ba41f687f908623ecc55f4473a6a61f742b9825f0a36111c310839d07161ca4506946f25d21efc3fc94d92a7229b451e8a6514ce4f84347871f0eba55f2223c02b0042009c00c8a10883b26ecaf287dd04be090c2b0858b11fe24bc20e83cb07ba1ca4506946f04b6106c3df87f929b227743948431088e0e2c51e4447888e0e2c53044478c424f841c58a6c88632a34ad294a7157d10762e085af0b7a16dc51a95e50b6e16bc31c89dd0fba0e74394946f22ca2874a388d33210204c44b94403894a132212fd5db04be5792192c7f925d1097e7bd874b0862111c6eb851704be274c4e189d10c362744213842b064a2714334899b263d097e6eb825f095a16f420e8427085210ac216935302fe13ec20188af0dd653dc53a8a3109ae2a344b48a85150e2a042ab8669238a4c7c97a92df262a4c2430986190cca1354239947a89af1d643c28669084e135c97092df0c36155c55b44d7885214e426b478595322a4c521861b0e3e380a29cc42b0aae124455b861b2619135e98f846325e9111e7bd874b0862008421380190856375c04e8785088e262c4e1896d13a2186c04290fb21b243b424889c4888f1e140108019013a145c7bd874b0862375c2568427085210b49a9817f0a721d6427d840309ae1bac22387d9048a26144bc89811f8e155c4bd47d9884e10a44ce89ad1352186c7e38e030aae290a3c2c5170e963dec21884ad084e10b44d789d3130e05fc122844709f512b63ed87d9157d111e9a98447085210ac464822b095a1a1c25e8aa513462a9c3478a45073e1ca2256d3530a72100c3ac84470dd612b43c284d71c06252c4c2861b12f1252e079894b289e1ca41cf89a29297292430d8a408f0b261c55380f32a9912b69a98539119206ec2018759095a252c10480cd09ae26bc5468aaf130e06240428813023320ac08c44d78042) (ReplayFast.packedGroup 6 0xab49e3442b8ed21e8a1eac5cf28d10f4e2ef922c8753010caac436582a2243a17dc03b12890b4e2e7941085a31fd4a7542cf817e3eda082c019059a09a4082426f84862132109c7dd1165060e12182128053119c2994025856e410200fca190b7e16c401286a30cfe00a400f818304a60b3c0978182804b060c00f827104de00a4a2f8269004a16fc5038a2f098a130c5158a1f0916286490d8abd144d0b3e1048207266a54f44b1418387aa007ca908028803f26dc00f88df03060bac16784c1143d0b3e50c827104de00a4a2f8a0704d216c42df867f059e289c2ac88c2859f1fbc9f140e5a97a4fc416a401f803e09c4137802928be0f4c014827104d612b200fca2b0ae626dc121827104de00a4a2f8a07037a0b4c134840904d609b407291f1240a0b44167801f145e1f941b28a0512f6276421a8a32803f09c4137802928be281c1359205075209a413691f1059e0b4400f801705f628142158a0b05d625d44b889d90eb22642215c57304d21024138826d0fd252f4448888b043a236448442fb85f609a2072ca2b136e09b4072842b0e320bac92a8a2f13b200a413685b90aaa289c3b4941711ee506c4b58a328e3326dc505877514310396072842b854e2762072c017004a03944b889b704da44b40688a1885a71c6413487b705d626dc51589d912e203cc3ef88af10ea0b4c3d8842b143122be4ec82eb12e21f7c13480f3136e090ca8e47df84e209bc014945f0b8616c42df85b912e6020c1e98dfb1ee91ede38c802904d20b34178825d28791c66138826f0052517c13482cd141628ac17682ef0f6e1fa4457888b27de25b2256c71306ad0f5613482cd05d900a62568028830709a416684c505dd00a60c1802904d20b345058a3713b2281c51587df07a252f444593ef07aa0bb438c938f12991c669f782690e3225b6589894d8986287a38cc27104da09a41458a05145615cc168959d0e320dca46cc7191f5922be138826d082a52f412389f3129a26aa256c02904d20b341ea84c505d90f5613482cd05dd060e0c1897885f70a2c4ec41838052282c1c189d8805309a4138802904da09bc00b897f13b228dc14582fb095a0f0c4db87bd115e25bc50081a107be05640c1919085f709a44bf89d9051609c41368a07115e0f5450082fb24a122be45788d912d925e64bc8a0492ff28144ba89d9132225f64bd83a1146525ee138826d2b3525e6138826d04de0f0c1e087c71e8525de110841a92eb09c4136945892e709ac136826f249a0aa48fd496f8b8616c42df85b929ea3dd24a5c7dd0b1d237e4a5896f11be27624b7c269059a1b24178496d93220e34519496b8c3a495a4b4c25b287925361c1945914d1252e00f8017013d237e135826d21012366138826b2b5122be138826b115d0f4e5008a0707a626da1eaca01146e0f5450343678e264ca21b2c3a906ca0d9ca0248c987e64b62457c70d06ad1f660bf82028f6f26dc1e78a0684d327f41348a190f6e1f6493b85bf004a122c2d88017117a1b0c4b14895a23e44fc82747d98f6e09a426547b78b7e09a4012848b05d204bc2df85b10cfe005c3db4269821a1a8413447b7917a258a3c2c5b10b7e347a3bac55f28c51d8e287845e86ab09c4135817307da0d523acc09b0106421a21ac4350c3a484a1e4c1d507911d2e12b82028e53006431786b8878b1f1c3df83e12a560f12257c4431182236425787b71d1110b62169586812f006409480968e2f142c0f046d9878a0f0432e86248cf70b5c1774619817e5372036cc2f02564e24036806b272917066c98bed0ab636322ded20b29b116de1f582048b5f012c04f453d87b62fea238d09721861b6487c44478486090411f8afc879309c41378775079110ae121855f01a23bc2090c1e7024108ee2ee867a822f045c86284672561045e2328463219903c6129820680431fcc364875680330064010402b8d861342013c0f10979008608b8527132500662388027022e170401585b700320c4c223873300421ca47ce40218476006621586a3003216f401085af0b6e0a8c31b94712102277200cc42b0d46006401381170b5e16dc3998619141a091c1cd89f50c6e2794255853d13f510ae00c842b0c32283438b839b13e918662d785b708260bac31b86188e2f0924215836100320684506839b0fd227dc4f789e7098627b426b82e913bd10ae38b842b14191c5e00c82eb2a6227da30cc1170e6616dc3948a0d0fea097420d8757068a3e722dec131003114f61e894be89571fac7fc442b870a0e6c4f1401993ba10ac178947128de008400c81a1013a1b24840442b88561ca2238c523022d11ae234927a885b4d2444a4027804e10ae1cd89dc84770e6c1c889e0804f045c3948a0d0fea11ac20d825d08e208ec013896f01e6277a11dc1170fea106c110946f0a01009e2388729141a009c08b87f5058e11ac216842b273e50644e6823b2a7212ac0c389f5085a10ac9cf89fb1f5627c2238c729141a009c08b87f5058e11ac216842b273e50644e6823b083609741108395071251bc23884090a0225dc07984ab895629aa280c73306ed12ae08b8a7114ce3eac28c818914c911c651e888d147508ee08b87f50836097411d941913aa273c4b695030eb223fc417953688d711ac1ca89dc88d728341f08a02888f111c527839513c5111e1c4837f13c1)) (q (ReplayFast.packedGroup 6 0x4d9446693cd0016136a4fbc03b210927d632080f893e7190476f43118dce0c423ecc3f70fb20fea113c0ab044d150e2a1871893e30efc16449ef82f60d624f6c5d11c6d241e3b481d68b4f02b411345a38ba21904211852f0d9e241c2d388b911a6168a4f5c1310b5d211e2b0855317d5144e289953e836301340d581b1135a211c07381f513392696063848c8e37269438d49e98446539a0bbc40f032e08e20b4c24901123fc2082c16902ee0412080c259020208e20eac1d52675153e24187710a9e12f21e2c30907c20f124f3c6bd13cb177495749e3875e4e9a423c955135a013442380e693c31f5c02e8dcc93bf0f84a0c47158bb61c524eec10505c5276616b865e93ab01dc039823893a3018415c846713a117be2f795ea93a700e40f4938493a3069c0198090939f175ca4149cd8656390a4e4c76b07ca1e9a4e3c0c50471271639987568f231d7c1eb8790938709540e483e3040126fe676848b99ca19a467844898916122432d854a929b177427292f880bb01744a649bd80ba550a303c05d0c0d1ad602e86b480db0174036472980ba1ca24ddc05d2769193e02e864e828b01740a2467580ba19d2402c05d100926ce02e8b6e936301746ac49af80ba4ce20b8c05d02e126b602e8fba8dbb017436e49ab80ba49ca4d4c05d2965269e02e93b6934b01746e3460180ba180235cc05d0d7101a602e80688dcf017437349a380ba55aa0a7c05d029d171602e85c493430174817499d80ba50ca170c05d05c1266e02e9442879301741e4477380ba1dca4ccc05d26e11f5e02e87d68473017411c46ff87e61c4c37f87aa932f01740fa8e7e932b01744a6845c92ef301c4bb49938c063ca2391c6e3179d135626a87230a0d264603794d4844f524401d8f3480bb089c02e498788d2261a4c7c859100657fa4c5c7e3131306fc8d24987856e0bf24c2c6d106c6390c9af94a4930712848094981802255524bcc011054125b60da880e8c8b4d94466864492cb00d41598a9a90f34e1c44b88790272259236bc38d07161b5a4b2c6d11c86175c9c3835d113a0e34ad7486f90de0e541c78b7090df2ca41c88c488fa30fc417b47cb8c0a18da247c965091d1f0e2e680411f691a5601d93ac8b474f3400595128b03186c30f8bae8afb173402093a486bb4e1c020835c8af704bc17844359e0e176ca768714846b10d439040e581f61a5407242278b0215ec67c8979044e16043e1857d0f96168c3e8896d25d2185c1cd82348fa316042be839504691f2e11385812a4226043e586d58daa35c45b983991a611f2e43787cb0f861f4438287a30d7e1d5a4c0c7cb0f863c92113c22712f125fe094897d808a376404f46179ada154c6b9423598e6154c636422f8036027a113c235044e08bc0ba94c70c2e06e24bcc9790b022efa4bdc5270c7525e62c0857d01dd168e2d18b8492ef25c45fd855317e925c62aa85611b4925b62c0857b0afa25b46a1480b8b7616b433f458190de1b0c2c0857d1016121c6b0897090171b0c405497380223762405c80b12e225cc4bb900d09223f624bbc49d092e3f024b9c5ab291d25c64b88e77093240324b8c4a3092e3972405c5ab0afa16049fa8489101625c47ec84a31ca125c624e849f1ced0466122811892df0ad41598f188eeb365c3ba470b9c26239447c8586878b0f147d883750f7a25da35ac6c10d691c06385870103e5202619b81a7134110ee2eb849d0f0e202421d496d9a7a34fc2ab8d4692d71a3c43b40a1814227a24aac0a113b1025611682250129253603c8dc8928b1fc4857491190e6080a2dbc1c90b6d243e78f848d0cb61ea247bc0612861237e128822904020384071824091b301c42d748c38bb20cd415a8e2f2b4e09da459c00100120582457c13b09bd222e3e787c10ead222613192ac823303d40c48085095e046243bc55d1db918b6122808527fa407a315c62d0b2a18aa303c60726851bfe0bf8fe3291a0d7a00cc0190dfd21d600c942e8dc30064370476d80321db20e7c019039d21ce00c952c8c5f006431746fd80321bf2396c0190e5905c600c8170909b0064a71484b80323fda04cc0190131211e00c94fa8e570064ab245c5803255122e1c01928e516fe00c945a89cb00644aa43c9803250221aac01927050c1e00c93e685a300649a3424180324d1211fc01909c900b600c802c83e700642e241918f0e165a050c84d032228cc0508389132106461c5884c814302844b88875003e09a416682ed07da26dc11f83e1140e06f41f78a3701e60bc442684090a42288c2bb81911026211c47c88732716287c25f8240814321d442680a104d210242e185b10b7e16e408881f3140e0e241c583831eea28cc505825906aa0b4417589b7146e28bc3af868f0fb6148451185770e56242448888f910ee4e3c50f84c10483302451541f3803e0f2c13483e707d20f241f089b7146e289c50582411c0e156c0f98307037e2244445884b11124fbc0f894cb271e00e49bc4875909a0df4500484d940a25f431cc5c30b6216fc2dc8a0512ea3dd2050c269051616c42dc863904d20a2c426826b04da028484046398c7225ec502484d92ea2812046c5d301191f7e28d873e8f6f150427d47b183d24d8a3bac237055e3bfa3acc70d06b51c6611695a08427090c109419b8fea066a299c2491fd512b624a94ae886b) (q (ReplayFast.packedGroup 6 0x3941758c19098630541e5809706f6304a04bc95502e6025c46f9440898b09641e5895507b60f741e88c13173e305c0b9840d0392237c55244c38516305459082eb070a3062145c4c505d62abc2618ce105160e5c65244d784b2049c0bb428b955e0bac2618ce105160e2c65b851b05d633744aa80e507962ebc5dd824319aa33843f182e91922336c26b8a78975f065c04b8fde96370c2458d47a58e261e92557c4c316de130c145825905d605ec0988aae96df0e3c1ce8cb0955f219c5bc4aa5824655b2261c52705150fee3b587a485171b2407283cb12aa0bac17484c3098a0fec59f8c9119aa336466e828b0fc61f746708ce30dfa0e546524a038ed21f5a1fdc4c509860bac17483fb0a321cba1fdc39b07f62d2a145c24909ae3aec66d88f90516280a550c73312290a2e144828b1e1632da54fc7c90f512a765a8855d16851bf637e8a2e94f3130c66c4a219eb2345a501d3ef271d0fee12787e9168e2ce41fd8b408eeb33c41ee8bbc87f7135c5a241f787b60f645e640e581ca2ebc17580e529823062072c6c907f6096409880e503ee0bac3ac8b79153e219a1fdc6c902621dd2072c6c90fe607dc17582e902621d64a1184c509861b0c09786bb07f61a640728979155e269a3bac1f70eb2508c17582e909861b0c262812f07f633541cd8b4087f7045c1fd83508eb31d6490982b321991d6615a82b9210d1a6634c90cd055a495a34cc2b9055e42621ffd06f23220aa48bf43fb9daa420c5509423154e2a94510435199f2530466b40e599aa324c65c8ceb01ca339a00cc699003107de17584c507720d4409986bb024e04c436182eb0a4e2de4433817702f607dc1ff83f514f201a21a8c6c90d9604cc35d8127025e04c426284c305d60ba41a883b99832530461243518e5e25541dc8733134e1d5c1db879710d642041a883ff07ee268c3b993d3090e2dba1a8c351068a1d640f243b9877221ac3988a0307360e2465b43b98eea420454e8a6f053e28ac3cb83b9283e072c1fd4baf898a30925d4c1771d8651625bcd0bb19c20e0c6614b739daa49aa397c72f19c20e6c5a7472f873a0e8459f470198322c841c28c148dfb1bf439784aa8d2f1a5c34c870111152dc6144829f133708dc4cd4b6f9ba205f40654b6983f2048a423c60714e117069f989628aab17044238bf30aaa363a5aec4fd16b92c4e0e785489587484486582b72585032e11480cb05a11cb62ae8ac28cf319e433b86c10d7e1cb451187950d692bf60e789a4959f0c0449f4ac38ac62eaa560c041220d2af61528abd071e0e5c5bc4abd957a32c255fc2af056a47ca55ec3a1073a2d52072c28b01c92aee3829366811b0184046497985024d3c2d48978901300cc4044ab98cba0b1255bc65d0fad2ad662494c118c12abe5158349155d2ac63868a2a955f1c3494f4aad954a399a555cc8529823162554cc6f2982312a288c05d0a2208e2553c2931c2a0a0a552c49b26612a8e2d48f4a9543496486782b125912a7e029817b269d168614f85a105392a76840877513360a7a54cc34106e92a5e14c802c8f4b1fb43d24a938cee19e41838a6a95231e643288682951f2f4c2af8d38951b2954a6f4a8b818a3a52119cacf010a2e9a112c225046606e2543c5dd0cfd2a162eb85db2056492a541c0bf09792a060d392d094f313dca28416f82de00b2526c7c7149928f651e88048b871fb42e187d694ef2844751475986d21d621dbc65d076d29363308a548a1b14342954a4183fa2932076c9ad01d91cd600d8a408b87181c22f87350b850ede1db82c494eb10ac2464a738fea2712538c05d08bd29be4ea829c94db29b49a58011002a352c22e4a6d8b5216b45b4845c891312244b14a6b94aa1f5a534c7c707660dd239cc73920b611a48044a678e6612aa532c7eb134d298eb0a8f96875b2ea41d68c4694c3266c1514a5f8fae266c52a82a28e73452c8a8846720b115fe2bf873903e5143628684fa94bb013c72b470b8aba1c2a0a2c5930a2e051252dcc3112c529668aa874922a1295e52b91c320f611948e64a5794ae11a4231907294af41c423391bc94ab1cec39b81f294a30b24527c5bb062929367b180e9033e26b2525c65b0fad29267be8eba948f1c041ad4a458fc21f8c6c84a438e7e1f5a520c023033d051611c8145033e053c27d4a3f876a03142824a3d876a08e251dc7990f3e1f5a312c6250b564f5a51cc50f0fad28868a28a21227904161118231020a06e2289cba31f2501e603c8512946f3c2c295445788ae14aa51acef91cfa436c23190e488d73dcc51a846b215128d62318465216128ce341876503e5288e3968756836706b40d98238822f045c51192aa945f28bc3e384aa9417282c8a24a318e9245d2517c7070fd61e92516c22b04460812515c7c70f7a1d5a514c6a32bfd289e0288e56944b04ec9d04a23a56a11a48634a2188d2415a50fc5e72bd50f2639683c88dbb1e6c36e4a1d8bce19fa50cc03302111446288845a80c717340314a11835e06dc11c4a0d866e485a505c749229128264d680e890e721cc11c4123825a048c11c4a07940e44a42e49126940f173c2ea9176940b34b41814a03967a2ce45a08b4501ee2d1a500d33d2b6232824ffc1e913fb217c01c86c7104e391a0a3c147106922162ec803f110927ee9dc819093f317542ec91ee8017) (ReplayFast.packedGroup 6 0x101e3618a3726f60b9c364809712aa1bf47238699182a2b1c5908cc5173e2b5c6128c11080e061c3ee8c090ae603ccac28a488d331b2404b86991ffa2b1c662878922060abc8524e478e1a28da1ebcbbd07ae3322721c7dd1c6938de32b93de9977025c3518cbb13ae0e245a1427d8c8609f256fc4a121ad2a0e05c8a82852312841484ab7ab922adc5c54a3795be28dc4ad4adf812e0b9c2958f0b02a22b7a148c03d052138569cd8436819708c40654c35818608e25b7d4c116a72eec0688aea967b4ba45254acd94ba013c4ee4acb967a30721e7c3cf06bd0deeacd837a84fb1754b0d827c955f2b2c1cd8aae95972b2c1ce8acc93f72dbc6248c350726319242ac5d513f64cb21bdcb5306f62152694c01d1a512de65bc906c9c27187c68c4d919b22306a5aacc2716aa30aa701caef183a020c5a14cc596a230ac1c48cc49bb333f460e838b1975375e26084bf05ed374eaf083e1272d35661738d59272d0bae4cd82ea8c17424c3054dcda87a1a026e4c4691305371e12d87f90835369604b84c89b2f0a641764d93985230541c08c129ad3319461f8381186934be3018a709987179c21f4b6f96de35a41cb8d2e879b2dbc1e68ca493b70e5c1be8cc2821b1a843d6810d2655275e4eb8c2513b62b5c5cf8c2b2a0e305a6c8cb41074233ba56fcac7184a2c8456b8adf1852304475f8d8f81e6525259eccfd07422d0a0a8c151169e0e2c59e4d738c0207ca6b8c1ff01d535b632a8a1c8c173c2c22c8dd30c160dda562c6a1158935861b9807906e1356617383e12bc12b8e04b80ea958b04341714a79958a2b8c1cf8ad89107414415c82ad22610b1616b888305da0f141628a79058535462f48d2291070b5c4414d4b8fae181c39f4d298036075c4ea4b8383ce057a5c0cb810c3a2e0a61ec12f09a130ee0ff8bda902f053418a46fb85ee0bb409382e28deb1bec2cc86f48303205c0af405380a60a0a0b7c18102dd2d960a48f5094c707fc531437b987a0dea5aac66918392d4e5b28c3b16aa0e0c5a94c3b87360e246944b578c064d42152cc3b054a2e0c1cb8b5685df102c1774d2d872a2d0265bc68f2001292e52582a5169e0e5c59d4c3b9a5a31925eac38f0fea269c5ea8c3398660e541be8b3c98672c841bf8c1497bf30eca608c3297ab2cec6098389194129fe3fc8a7e909b053418948238a7a208c075438f996e0e3c426453d84ba1fd420d42ef88220bb617782ec84ef0aac13b43df8bb24c921eec3df1a622f541ee8d4285df025c17743df8a7a35cc1ef8bde8a7b0f6429e4201845208026a3c1fd03f208e269ec7cf14992cfe2d4947c82a33a341c48cc2829b05340a84b2583d62cfa1bdcb2506f62c9a699c1cb02a934b661a83991651344660d8cef0c3a33b261ec3951879336e20091ac8cfb179432787950cf9121e32b8486996f329459d839b182531ce32b848c967f1e342b6438f872a0e3c59f4b65872a0e3c1be8b64949730a47578b20940b1fac3ab4a038fe2280a32bc657149521be3218a04909b3ac459046c5909a21bc3628d2e98e3269c5304c6199ca33e467d8b430a663252623cca9183a0e545a14bad80862eb211dcbf3047524de3da893694471fac5114c0d97e62a1a3bac77519a9301e25896071c952fee3f587a694d7103c53547019686354460e40e581ca1c025facb4d0736309a39dc73b29ad2fce2d985ab0c6d2ebe8258c5a81cb039465b8389167d2b0601e8ac0975b00ec01f910a96ef1a3c5bb421384262e7a2c0c581181a18845d64213984a30ac1098c16965b17943cd864f0cfd2c7e626839f165916ee2dd8b1e930b33ec60e861d19f90806110820092e30cdc4c24965866a259243cc32b10f11dbe2508bae82e309440b84513812e144a34fc55f12e10c2e3b7830a8a9f1a7c2a74101882204025f1c1971fbd27263f889c894fb0d041d785ad0b5629f4164499b8512266a306c60d0fad2f3e211957e975f190caa541c184ce070258dc7e129612bfe2e994f0824300fc090493d8abe24f2431c2b110c52abe1d08afe8e5f1cbc823436586b60d941af422f802608ba1d6c3ad18dd1b161cd8b568d6f1adc3628718954b35cc2b08bde95472a8c552839316de31c2552cc4b072e35c2551cc3716de34c2336c4f10cd929e62d9801b054121364378c3487873e1c426415182a208e2185c30b07850eb61d68c7294431fcc3ab45a78936169a2c3c55d0b0d255e4ab905d092641924abc4a1092a43ba46fc55d0abe2f8a2c3c7dd2932161a3c7c7dd0f1d0f6e1ed8c2a8f4b3d9c5a78f9f19c115fe2bf87d683ef07dc7bc8ce284270f5c109472983d6203236cc55f0b11135e5108cdc868f014c1a3934e898b0a7c551829c89873f4c39543cf86b60fa418a43cd872e2dbc67042eb93aa0a82174c0e101c600b2145c52b09da0aea072c39b07062cf204bc2e905d603941e5828b1832025c26184c518560f3c1e58955175e135c60981c90799130e14584c316410f3e5cf83cf07b2305c609876b163619dc3d244c385160bac60c84c30722304a261c2eb051630642618c2b012e103c07283cb12aa0e7c61486fd0e661ca2261c09705d60a2c60c82e901ca0f2c1ed83dd07a2304c5cf8c1704a6072418486d92add025e14580e505d6306426184c518560f2c04b8b9f079e0f6460b8c130ed61fb44ab40978516)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22f2741c2cd05d939fe2ec8fce9cfb343492385d1249134362e785cb0b92492a652cd0d194a33e22d3c5a722e11dc6ac6933b05921dc42a345a7a4824c7c2d393069cef179c33f8f851c124e7432980112acd0c2e18581f29ca71a044058d231ca539ce6148f6d18350f7e13d903507bd39c608082ec9b8b490415392608b773e4c70b85ba9b5f3394674855719e1320e6418c6f0cd232122a9cc23184a154c61548e7848a239a6d6ccff177e2bbc50b8a1b1996541c67c4d75893a124c8ea4617a1b6435424d90588aa32a745a5440d8c2e15742a84311881a0c42620c64f1881303e8b89061056e4492605c41f08424b32602c5730aee15e46d74bf997f2303c6d64bb18d3a42d22a8c6170aa235d24bbc72d1ce22ec2306c69f12ee2fdc60585571809182614f8609283e1832607cbf9181e157c6e24e718abe3212733d06f236e0adc8bf4d69948243ec15a90909973206c004809095f3173c7ea8628948732e48d6440f881e290a38dc71b12e5168e24b85a2921f08b448748699d6e21a234fc69f1ad109de2e78276954f1f94a534a038816280a549c3e515f1290e3f68a928b8307e42e0499789622a9a487c21f132d1ff605f890e8b7716ec97c87fd148515866598bb50ac232b272ecac505e52ff60098bfc82fb05f40b6802c994b15645e34ca38f5a0bca621c0d118390cc619887350ae130d66098cad188632ba506cca3194926963f7946c8663269461a8570865b0cb41988a0d22fd0cc6198832f231d1f4e3df87d29ca7409c18a4ad3849a2b4a196c333065a0cd48dd4e518f9e27726b4cfc91ad1391e8da9211067e4b1a70ac0130919375e03785ae80e74cfc3d680729b833b0c10144338b9a10ca206c40d061921d62e78b9490d3255443488749b5734a41504d9388c642e26c8c5172ab535a66d585591b8126be3ca879b135d06060c080909ab34e9c27d4aa58b76385c2f294b71f2612f246fc8df154901ce76a829d0c1201cc25e4d4f829a26ca213c7bf084d3336338833b1e45331694e8495227532fe0f391709917322c64445498c3a1aa2230c1cb0a9101f63b4937708c2151c0e7822b197a01f2473c40911cd32ee068811a9973442424a91b08fa71f1c3e787d30afd269632989a4994307845624c418c0e07ca619d21122fe07a488d4b9b82ea51025b7d04f0572449a5b2c49509424c32574c29915d10e4e1e6839295d3065c0b89440956b341466c83d1199929e670a866e920f0a7c4cd876b120d296e2d485b30b6a38c45464907851208dc14f829d14de266c00d801d120d2936a1090db09464162520c2b3057249024f8c963155119c67688b9b25a6119c97143bd818a27c200cc3bd0a4e00621dec019077a05d400c83bd04a2219c51b83bd003219c412889db90ce2de239bc3cb06a119c61f68dc6877b1b0c57486c914821cdc4ed83cb012e25543388ae30032132434d8a5b28b253643e39451077a1c3c5a48a4d09621ce45b2835094b719c404b84c90d921cdc4ed83cb15c6296c39c8b651881296e25889631881276e39b8a410fda2b8c00c95230f5253643b48a011882296c53c4737948200646e387371bf628da338c6c316de0f2c3648ae3012e1dcc44189db18b619c455a4b6f8d86290400c8b6f2a4653625b7c9db1a9d2d965b78af093b7290436480191b8e37ec4ed8d690e6f5164a6c873716ca3ea24edcdfb210214d47d489da967b2e940688ad894831b0c5208ae98a4a0062520cb3d15c61b2400c809714822ba46504af195e203445e34bd5a2c6124c8a84ae996f25164574908111063ff47de8b53094232e41ce8af495d32e7c615856317a9290659e8ae30d92006404b8dc705ce30cc520908111063ff429a886b09423ea45748cb9810e034486e90d90e922f2a574caf507162ba2520cad7173e30ac6128a41182119c600c82ed13f6258c34e81051bae19c2650ccff177e33e4a7f8cd6967b1b2400c8b3d183530ce6ec8c1d28b23ea41a3908097ab2e7c6158c192b7e309259ed3612102371c29a8fa919de0e2c65c4aaf817212f2550c2ed0d760b8a53cc2ed0d76041252ac48314a9265625c8994948303ccab44393983230a41c98c12938f3aa42cb40c18182271a082c10505c528de6c989db93b632c41c58ca092e305244d840198d8600623b9c84319c9182e3a485cb10110a4622f8a710036075a00cc0190a460a42243ca350e72128c250932e88b31034ac68486851b116422d85b305190a463978019097e1b243b98d9128320544785860b052219c46ac87f792c625c2148c739146a025c351846b0c862b1c14890d321b23a4484d415182a23a0a3b9c7730a4600623b9c019012e03ac39787f71679101e5578a78877b1c4c9dd4019880e0ef452086c9146e1fcc4aa959b0a021ccc0cc8757172e0ecc3b98018877b28dc52087330fe6566c3648757080e14040cc8b970442106c11887f305da1aec17183bd134d19e633c87052b55290651b86c9080e2904a9d8a2b11162f52520c4070d9242046198c12803300644d349d7a8a21d5a1edcc1307b630624b8d0811839101e3648a370fe62a8407286c3080e0f841f78a3726f6025c18b86a31c8e2b8c4eb83170d92025c84088831ffa14d41a08cbb0942378456390dd20e243644b8909a8dfb03ac074801b1481101e20380e48d332d2c66e8385197d) (ReplayFast.packedGroup 6 0x2052355c8ff105e020ca8093cb0d532ecc3508bc08cfb025c56887e31276020c5cf46498cfa2f2403e8ad1049a1f8c324858e8cfb01f45cf858b179a37ec1cb8bb48c932e7c47f882f00fa2b4412682e70c732ecc0798617823e021c5de458b8c2e2b442ae87dd049a162c47f892f0cd221dc35487b50c221e3c3758b9f0a922f2c6e58a7316220e245db46178cd2157430b8ad1049a0f2ca4d87b50d55185e03e8b110492025c5e482e512d62eca303c653252916ee03e809718c114de03e80970a6d0dee1bd87a48b3745543c4913c827f00f409f950a8b035484176454d8ca621022a2cbad158114de59d8c13194e32346578533195910c612484308a2b1c4c21544efa7d25642273c7c1153d130e9a4811a879317741e4941a891f180c77e4489806a2542205c6490a6e22bc9ab848087af0b5c1629396879b1af4606409f802a007404f43c792e6179426586811c122cb47c2876309790efe0198180877743cc02a90608717025c0e6430ba0c245c4233915882fb007c0be4305860a22f214ec5170da509669208467244d08de7c18cde844f157c65242258f3e1a02109ca551a7907de1b8873b29bd07462ea94c91ed1073e303845e8367255c30b4125818e049438c41ad8b022e9c5f8861d17dd064e38c83bf156d05e6542922282ef166c9bf416ba0fa0adc8c64153851208dc4338c57135504962a2848c8203306c1938c12818b03140a683bb14a103fe3e9851480fb04c4097807d02ea09646e881b881fb5164a6c87bf0dca2ea420d40e389de038c97185d125c1038e2e485cb25c9034e9b6830a81430ce4ae040998f8a551a046c49d166101f6097807d003e023411880fd01fe1cac0929460811b04c4046809902f651840c98c57044a096443385270a4a146c03e80971b9a02841af83590bd2394a050c5e50e2616ea04cc08d04b2146c03e80970132219c0bb87bb09ee034c6e680970a4e18ec12c886709ee05ac0bc8157032e149403e801f01c60bb4080815305321cac0e781d10141054e72894d881a7025c0f094d9084e1a02050c0a1141a333458a40a1822e130a04cc08d0a4e01f404c82e51401026604b82591b9a0bb2046c2590a4e149428d807d01c6068404b809905ca106ca1e863b0f7a02840bd88671c46315c263808d02a6197c25883c701a606561eb8cf082a7258c6ec408d812e18ec0468f81091e15344c2860d2585034e52b873903ce0e2a050c25900fa026420d87c10f7e025c293863b287a0b94292851b01c604443fb886729b213dc71481e1098e12f432f81cd014226fc67283b522ed028639c83b5044d023604b863b02220734046409984b202640bb852716f1026662b807d09ee1eac0bd85270a4a146c07180970c7638a4263863903ee0f34609407d8262149403e80e304b2025c28d852701420264a30822510ce064c3408e091016131c3d0879f0f321cfc27d87d709ce12cc2a640998a4e01f40bd817902d619f420581b3013225d451b40a180fa038c12c82ef01a605e40b581ad09da06cc6a480fd0132122405040d384b2025c293863b0796038ca308867032a1f64172829d10de37ec109826b10d60d046e98dd902a6265c42588830716034c7fe89bf1bc2295c4f68670909718ec60d8a351906309c1c593af1855054e04b84c7094a212c01780970c7604440e6815284271f6443783e11bf609644339461032a0b9414e80970a4e18ec8408213183921be12c88670fef149c51b47d98a4e09644ed47858b520a0233ec1ad1ce1169e19b95ac80fb149403e41cd839a39ca148c2a724b5084e1098c2b0cd2309a0e6cd111eda384a03ec13118ae05ec7148c570a4e13dc28d817902f613b40b5815703760f2c0718259012e073420c8f330b4e198c3408e090f0a0f9403e82910cfa306c3ec839719dd1f666588bd31a722a3c522826e8cfb34d46be839718b50a4633d8cb1195a2ed4654855f186901f6116822903c201f414845a7898e0f2c3ec85a70cfa130a3ecc1e109621fda33ec67b196232b4655898b1769073662b852702f205ec11582290342073450046398c722a8c4fd87390ce219ecad683b48c730784258908113e107361b08639039a0bb2113cf2308d61ce451a82270cf73c8c19a867087172e7c5e5838b176d130e5de8cef19d633a4522898882030bb416682690202025c33d80c5098516d60f082e3158a294a247caad1cbd023608b808c87eb0ed48a89177093a45c21dac3b525c2127c98f43b58946128496e41539dde2f549bc8152811b451496492b1219a4ad4250808c86f311ac39c886f1469054e5b292d6820b054c08241cd87ea0ed40e681d107622a5c1bc41298f8e1ef433e4105818e150424740e3820a16d407080e302ea0964a47812912b116d612c810502620f3e0ba8dd1079d169e2158ecc820b04c40978104879f13d40dc410589ea508c2798259012e219c2938105065a0d7c31d8a0105ca16848408c12820b025c28d89e90a4a131c73b94610326149c12c886718ae0894a1184f3022218ec08282e5083216848408a37062e37ec1ad83e1062a353c9ee84b30c1a39cc2d3410589d2149c28d886718ae0894a1182ed1aae28041e787d91dae563470a8104879f064ca1183cf07d24ddc2da82911c2a1eb46188ac4949f0ebc5278ed29d130bbc11c4e159f9a01cc2d485b31c2a)) (q (ReplayFast.packedGroup 6 0x1f42898b2105720ab495392530c0a51944a694670eaa269a344c2f707da0204343c1e9254919f610480808cef508c9494649a8464a4c02780e9017e4a742498e028c7315f48d54613930201ac008890f03f626722e0cf6901f221642ce8df68b17031c53b454983fa26546a3453983be334a273cf0b1daa2e72244d4a90031111619c880c88071efcaa0420780be0aa424440958a4602520e2c29d2126006204ac581038a0d9c04a8097097e02620cfc5252951064e4aa8015003a3d8c48840df81be3d8c189411d8ed63bd206fcdc104110266a878392812b152404a820907e2081c26082f6812b081c2e080df038a025404c40df840e170426081c50a92164c3f7811d2a0a4f54102952309ce1ff4504822b0326013c25e85170a46149431885b501be071408e952309ce1fbc2a48593040a064c10395050ffa08ac25e85170b6a148c30b86eb0b15037e29c840301be0ce4222411d840e13041f8811d040e185c26081f91ec61e5c1f88973038a164c3f787d70c5a145c29284eb1bf2328c3098f4d1a8e067c1b78e5c8c5b143c4234617840e13040e287d10f55170626081c50fde13cc0288b5b28a21e8c28b842b01d225cc3e683051c6e2aba103c207099601f42e0861707e20e3a30ec5e10f95185e0e28549041256543d545c1838a15241f993290e22523c1044539a38a35d48e08497237d13262bb85751b35081e2658549040e14e21c8c391194d0f1e291863a840f081c3e84095838a15243f787cd012a2dd43d1420787e60fc40e285490b2601f429186d50b8204bc10141c5838a0fcc26441c58d861524104812f099605162a48593040e08140e2822d0456082446a84c1097e051490d880b078e3642103c4c1097e05142a487ef07d60fc41f98799040e08b451f82f304731eb456286a114720782103c4c10b26080c853937d2baa025417987ad13c2143c65041458a92164c3f78653266a080c10290a71c9a02fc9f283eb07e20fcc3ea87990a0a12fc26084b512e6575404a82390fae149410381448c271fbc61893e307d64cea2c7d0e7274913261f884c8840f0dbc71582f282fb081c0e3817c87232df41c88d648b17339467a8cfd19f6184c64a454982fe548426444d5807657d471344c98a4614943d244c78ed21fc41f887a688db2b9c6538087182511166588b3b195e329c64684af15cd0f669108dc487070f840eb437d83da02020b8c3d90101026e0238171013506ae2b1855f1a2d05c60d58170841b1fb42ef87950cee1ac436e8d72831704c402492fa82d31af4543411d8d420bca06ecda5098d020e03e82f68103020c5888525178e020c588807d15a209340408bcd129623fc41780dd01062c4403e816915a1037608e8bc901ba0b9c5dd41698c722e7a040c11d1792020c588807d15a2093404089b70fda2e7c0c580dd1776096c20d82e7176603cc0b48bcb1b8623fc417861682d31fb44d3879702d103765cf839d01ba2f2a0c5cb9f01062c445db818b1bf60e0c5dd418b976e2e7c1be8bb4823b04743bc80dd1796020c588807d15a2093479788ff125e26e44da8b9f073a152430e8bbb1aaa251c3248dfb0d121a2c2e893b10dda2ed208ecbcd01ba2f2c0418b1100fa2b441268f2f11fe24bc5cf85490cd22efa06ec11d01072e7c041839b1775020e0418bc9041a2f1c08d8bcd01ba162c5df40dd85ca2ecc0418bc902362f341068bc704921a3c06e4083841a025c5688bc702362f343ee82490b1e23fc4178b9f01060e6c5dd82e70315046e5cf811b07422f2a0b4ca650c5e29ca08dc11b173e02044db839507122ed45db8a670c5e299208dcb9f177a02241068bc70ef2092404089b9136a2f2429981690c3e3cbc5d988fd11fe22c446e882f125e0e24236839b176e2eec2648bcb0e660b94501851915a22f145e1914d023635540c484450ba6128434484d5276112be079868f0c590e0646395b2841b148c2648bca83174d045d94081977a062c5e583811792025c34d8ad1178208345888081010a09149e5882d11ba3d1428b8bc2841b0e045e4869d17661a6c5e0809715a2062c5e58bbd0cfa2f1c28f8bc30e3e110cad988c5119623744198509041a12bc9e5467d87022f2434d8bc1012e2b440c58bcb177a1f8c257893a8703062c5e58bbd0d0e407c49989010cfa2b443548b11070224b45e1851f26d62f1a354c67d15a2062c5e58687177a407c4998831010a091431693cb01e61aa233ec18b179601f458884c987422e7a257c087173d062e0c58523178d102607a93cb095e20aa0c5c583010204762938b1081032f1c204818b179204740408ad083172f1c04b869b031510265e3840917921a6c33e8bc088130924343902117790e065e086a1176603cc588838109922f1a1c0c6a11766102434d8bc90fc21a1c3e7851f177a2f0c30d88710aee1c7c9b4828929b22edc1c3838117762ed44ef8dfb17721d7c5e644c997821a845d9869b17921f841268dc32a022e7a0c5c583099104765cf809717921f943438bbd1d76187c41c40dd90ee2efa040c2490fca1a1c4dc89b526d6400447c88ff120a4fbc460882f125e1ab42e486ab023a2ecc3508bc1127655845c995350102126c05689311042037208ec5c9049215cc20480f312ba505408e811f00be17ec3218031015602143148913269a1ffc0e095630316) (q (ReplayFast.packedGroup 6 0x3cfc93642bf80a6483413a92930086035495485d50362216c48f885f104e215c9b282bf2276260c5ee929d06ae430c1d5929908c64a9c247c6c912f652a21d5c1b110ae4d9415f913b00a6483413a92930086217c413885b123e035495485d517ba4a746f08f3f096249b426586a327450d5e2348465254e4a643648cc6857f014c90682752526010c06a92a90362217c44f82bf0022011486183571e264a721abc053241a09d4949804301aa4aa42ea81b110be227c21c846908ca4a9c2479298857f09d49498053241a035495485d50362216c48f885726ca395c9369447253a124cab882bf230509e625284ca84eb014c90680d5255217540d8885b123e09e494c8e1b253a190413a86a306ae19ba13ac2792532386c94e81b110ae09d489d812f00a2395c93680d525524d9426584a523060d5e24b92a4857f12949c6427984f213d48d54279836209d489d948b254e217c40d827913a2430a13cc07724a606c442b934d1fda108413a913b29164a9c2fd812f00a6483406a92a90baa216c48f936504c63e3c7c58e1d290a4a74320849726e64eac429877f0fb61a8c35287251216132c36d84a5104909d6029920d01aa4aa42ea81b110b6247c42f882710ae4d949a6807724a600ec6f08bdd253a386c94c83ab059a13d48d58e1d03d2574c32f926c81ab06c442f882710ae014c90686c304ea179c50f8d23218649b401a8279022204bc89d80ab1986035434391aa84f3287c86186c30bce348c936936511aa44ec2658cc3094a46ac13c92991c364a748c18499254909e603b925300be014c906803508420d4c09d864884eb1b0c13a913b025e2f6c340861709a109de65e801b091d09d694981b110be227c029920d0bb62c5c95241b180a648340d892a70d9209dc89d8f692552177415f8053241a09dc89d8f69255200ec13c929304ea330c19991aa857f348c936427783624a9c029920d29160ea494941b180a648342e7807724a63e3466982770b4a389c41b90c3062e00bc89d91ab025606c430995ee850701ec247421d80c211949e44113a276014c906929d198a27da03bc283254e181403b82d724da0b7c1668f8d022644ec10e90c3057e4aa435f9465129a19d215fc053241a0acc1ab80350baa190c996885726b60afc05395270a0d087608988012275044e03b82d724da0b3408990c300de144c10e92a88a270a0c95394a30262181435f946505ee25340cd411385064a9c03b82df1f1a3ccc33a811325521afc4a6411385064a9c6f081128507014c906867721860adc2e7807705ae49b416683570506190c669885726b6253c28982bf253a44ec00386b118760bfc8d5428380ee0b5c9368053241a19dc86182b706ae173c1668f8f1f16334c42b885926b6200c4a7929d0d6218a4609835b279e44ec14186aa8c5319dc861807705ae49b41668053241a334c42b935b129e4a74358885910060adc2e78f8f1f160ccc8d593cf22760a0c15f859d0c96191c31486a90c4d0d5e02983572516304a36ac0bf19791ac623484672526386c94c421d843a4e4233bc06f00a6483415a867727211aae15f859d0c96191c3138af90d531f843a2863c8cef014c90680470a0f46ac1ad88aa843b014c9068045008e44ec8d58333281d02a6470821d0152141a2c2c5cf056e334c233898e80ef161413680772186535cacf85a90b662a322c2c0772952430a03bc077254e014c9068ed52532334c5c488590222200c03b92a700a6483415b85cf1daa161231cc4672bfd161694c82f108ce28a22bdc733140901de03b913b0d9215ea03bd4d500ee26448618605053e044c6f092a903ca5192089c60502260a7ca6a807703ca3cca089c053241a044c954803505ae144c936886d26b602ac413889f10ae03647b486c9010e37cc30e92928a270b3416b86aa850702b405586b12539044e30286bf20d5014e029811304fe44ea089c05326ea144c029828525264a9c2e6863921860ae423482830b0a1c848d588a1034e2074214811300b24a64a66860f267e3b544cf93930b6918e602993be8a27014c14285132525161602982852526494c11a8513893e4a92141c0531c5105ce024939080a718e494c86a90506430c28992a902e644ec6f08053254e172415c84670bf2508c94987210852161436681a1034e30fc3a088e927263a6ca0c852a80a719dc2f18639253205cc89d82832186144c9548de10ba611944a988a1103a1b5402991aa8dab119408982ad1d6a494a31cc2832186144c95481732276378431c925328464a4c00c8235254e1b4e2f192ae8d63276493646a98506430c030805f2532494c31cd33f27260782141c13101460a0c1a689ee85070a0c70092a68507144c954804902e644ec6f0942305064a4c2d48639112e4d6c354925329ae0f5c16686ab9bda49b2354c2af02624bec60d84632531192627492a082e704bc07586a9009e144c9548f8d05ee0fb412a835902e607d44de86488d531aa41ac804f0a264aa47c680e901d625cc52e92a5017e02e46a383ed253a125c9eb93550b520bb434e82e305463f341b78a2116551aa60bf834d0a264aa43548dc727ee192632490c28d53144c9548d5324da537405f929d0d46508c9498e8315fd144e289948d22751a2e0f4815e8d1307a404045138d8617a43938477218646ac1ac81a70d12) (ReplayFast.packedGroup 6 0x467c24c91828cbf18948f780f90cbe0eac8ed465f87523394355911680af18948f78057287518968f683a9222e1bb42e4803101f2334c42b885f10b64d94413891f0dae474423395090e8234421d4d1ed2c26463c02880f9025e511c51391db233e334c42b935b286e253a134d093232d03e6312919f01f209a488b40f98d8647bc07c907f0cde471c351876f08d21c92134c269231e1b0c8f7866f238e03e483f80370cbe025c35193d9009e47b436d846900c640cc2fc919723a21ac476a42698d8647bc312919f0c8619bc8e385d30cbe03e483f86a32aea0ea425088590d92445c40191ed1ee209a4005462581f241fc35186c923da189439a918e8c4b19bc8e380f920fe1b248f684690d8647bc2e980370cbe1a8c1eb919710c640cc16684a10c4a445a337c7250cde467ca11918f01f241fc351873580161614a6691d08cdf03e483f86a30d9247b433791172c26463c005858504d347441348ed48cdf1b0c8f786c923da190c32f866f0ddb508c8c7466f8d8647bc07c907f0d4655d42c2849b0cde4742354c3d7233d197e39280f9057241fa07cc73500e247443768a1f0d521b748c7848f23da1cd40379197055601c48e885f900b2173c35191ef0e7e445c01d80f91e06190c32082cd0cbd1cfe39a809712e51cd639a91d113d61bb232fd19f0cbe476a39ac0970e6a445c39dc04525f51cd639586dd231e1a8c3548735238e386c50f91db13ea47ba39ac72b0dba2cc48c746a9812e1cd48e386ed23a24bec38c86a88e6b287c8f78735222e128c8f44735812e25cc04b85ae8ddb1b748c791c7091e47b42e786a308c61cac3768f708e57123c8f686dd056a463a38cc49f23d119be70d91da84d31c9404b897301d60b9c4be826905ba3b1c6a381fd03f241fc16b82b704e61a74351858523a24cfc4d0866f06b6304a134d07f04e609a48f682b706be0cb46094269859a09a49cc835f15d20e3a358c0971ec61a743588719159a463a38cc6b1012e25f483f800b0e491ac6358918f012e25f483f87190e4b1b248f646b185ae467c04b897d20fe1a8ca1193d727b252348e385c723da47bc23480370d611c6615b8c1c8e2f01bc9c846ed9236227cabd46dda846471c24791ed009204c497d93bd23a2465c23182af18351b6e2508493222e511c8ed46b18c8629e2354c045222d0a5e09885270145081e0229446830f04bc9de40f7817e013c9e0400ba32e0ac402f85fb006a173c2d28f0310ae4d349b282970d621aa488b86db238e386c46a91db23de108c320818709d247a48f18497104a14bc07b800a830f445c36d91c700a20ac42fd805f006a169442b934d052e217c40d85cf1e063b2404782070222061c4738e570382467a354d1970d6200d415885a510b6247c42f882710ae4d942e786a923de1b5c6e491c68daf386c5ee91da8d630ac42fd805f006a169442b934d052e217c40d91d108ce1b5ca8446a9a32e1b6c8e386c30d621aa236dc2b10bf6017c01a85a510ae4d3414b88591006173c2348dbb071a081a358c3ab23b61aae24c91e88d53465c1588c1c8d0f1b0c340812f17b619de04a84d08cdf0da42dac31b00a5089e1dd931308ce4baa077c081194a089c07742238456088c101407583c22b1403a85b48c974b7c87e846525e91926075817f04fd141e55082f6880707ac0208163284a4e92106c5e5041a26ba116c229045a28f217fc06105fd0eae3298a1c86af0d049df427b8e6a030206acdc705e1024e3288a328117032c69e837680cb141c04980d523fa0eac8cd8065249e044404588191076069c18b827b025e44d45c1926e84f7019492780d523fa0444049834f06820d34942926923360d8c045887f1399024e06a91fd01264dd4940409380ca493c02f80d523fa0444158828504fe49d489a85cd08d239e4a6884a12505019606a91fd012e192c032926f01aa47f404985352335024e13d927502220ae42e68469006e10e4450881d034e024a032c649226a09ec93a80d523fa025c032919b03ce0cbc1ab84030c974a0423bc5e30f95100e8cd81a70f850d5e2348357250101961e593ff00ca11dc714928525024a0c3c482b90e9230ac61484030955192613d927501aa47f4a469283009e4d549a795e325020c5c942895f0f12227449386178e921bd213dc0d5284647f206ac0d5250209ec927861724ea025c30e40d58c92466c30b927504f6493c088864b2156035427992848c9701bc4f540d58e92173c19980251012035493c46498c2e13d493a46178a0e04bc89a82b30c2e2cc2314c2b306662a0230bc49f24fd09ee0988289215600d4154827b250a13cc93a8617103a22840979135041e49fa30bc05f012e0444047846508d249e494086030c27177caef451383ce0202283c13121550eaea1193ff1c52019429a847724ea4a14940926f25061d2423482b90f1231945178c6686af01fc21785e300ca4d5415f919b00221d043a981a7250a175c404927d06ae49e4232852716810d5e28595b4857f18eca2e801884f7044413a885f1036493c045919b113e13d493a812f226a538493f42758bb200d419a82b304f506c6019833f02270adc54d40d58e2e49f203bc2a7106d014e03b925300a6483415382752526014c90680d5255217540d8885f104e206c15f8111026204bc861913b043a378494c81131dc6)))) (q (q (ReplayFast.packedGroup 6 0x21c4144838d1e16305212ec097039a09740de81590ff604bc0988f3302360b9403e809707020a94ae690450d024c7c880917703d247ac29a84f5248e0ed42ed438199ca108c2378cef19ce306c64984ef1635097604081590ff601f497482a4837b025c67680971a3201f404b8b4d05ca05640de811b012e0e8463b825d0a2e31f2183c56322e509761c08f44837b025c64d415981ba046e1728097098210c40ac825d287a1304218811b05ca025c0acc9bf00fa025c6758b4119da2ddc649411b879610c418384c105ca01f404b858107de0f946758cc91682329c676811b037a0564137c7e50abe09ba218c4c100fa14dc2188d15184a0e845a544318a6e0b9404b81110a660dec6088c27086230a2299c0970a6e07347998307098204c417285330c3e022487d453385ca01f404b855d0abe0204a9085330aa1187e03e8097169a2ce479694ad154d14de26083070d521fd417280970a7a0f2c30f83950a6e411497483e1010208f40d586ab0b1223e444083890d6214ce64f85331a351ac69d78cd119821e4470686eb05f24a7a355d5771a2e344c667875f0fb61e4c495914c8c3f0b9403e809716962d3459c8aa70c3e1a3c499893d1202020479683f115391aa6172809702220dec6128c270d521f9475d8b5511f641149f585370a7a54841e583e50102305c0ac855f10f51aa604b811106f630946088b77184d0c1e26082e5060d16ee29180dc860f16ec60e41f383e60c1c32787a88cef17fc25184231c364bca2ffc5ff2846449a32fc5d52bee235a2ffc5ff09ea444a2ffc4f322f225242ff84e922d517fe42e8927067e1b3c5b6917088eb0d145cb444b807e2214ae08cb910bd108e32f85d504c617fc24d8493092e190421192dd22e2014427a84e909e63c448f29313264200fc4a485b90d9e215c23a8853119a1ffc26e805909fa112c18292f28cdf32d40af465f8bfe124c24b92dd284649022ffc5ff22c6128c98346378d7613422ffcee90bfe13d48eb45ff8bfe508c91945ff97b64c1c0ec85ff09e64c3a2ffc787109e13a498045b9a6fe235c430894883a317540e8422d845608b22bdc5d32ae115162e68f7081fb096c07e406d85de01b2282c7ef0855121621785448823041c24243cf8846302a13dc09704f5093e1278583097601f456943a7874e2a921d6c5b914b50dee590807d15ad0ac60408c4315ad09ee158827b05ca0a4603e872e84f71a0415882d705ca0a4432a8a8706f609ea1c1c07d01c90dee03e8a2b17f60fa41d7837a84f70a443408655150e15ec3f587310562104403e8505026609ea158c681052253f44e482ec85231794691426b87da0e0a134c04b013908d61288910838312442be414b8522487a07cd42306b5024e12883ce80c7002c8e3809323de018c24e91e880c717fc8c7806301f20f5c8cb40f98bfe463c1d6907f012647bc00591c7011e47b42f180f904d2306a07cc5ff231e002c8e3809323de0eb483f808f23da178c07c84650cbd018e2ff918f075a41fc00591c7012647bc07c919f00c6465c04791ed0bc609a431b860323a2119460d408f80be174c3908469056217ec44b84290d9a4d341c68ac880c717fc8c783ad20fe002c8e380f908ee47b43908469112e228c9b2808f0296474403085f916c6018cae2414b9eae424caaf91da811f0eb483f80f90bfe463c23b826a80c7024c8f7800b238e174c4a9889b123e228440e8897006e107c7648ec500c61b3404784290d4e1a9438f80f5048a062411a91970cde190414786a9029607043ad94048cdf024c8f7800b238e107c76291db171e27648cf8643038117fe00591c7075a41fc1598b308bb70acc62d43ad8e561b748c7800b1662471a1d4c4b11c95024e1d48093291a445a049c3a90dba41fc2f4809304d209ae15c91ec84d303e43e582ad232d024e1d683a90dba41fc2f4826b0016471c07c8ec71aa238247c2867f233e024c329899923b647b42e684690e42225c4509365103a460c25282690222132a134c00b238e39e410e805f04d247421d6c3a90bd2002c8e380f9092a19fc32991da8753463c1d4812f222e002c8e3813120fe0f348f68469056e316c0058719238d0ea61d48687222d0ea61d6907f231e0acc00591c70bb6010c07c85ff0bba348c8cf932d10ae228c9b2800b238e03e426587cb094a0ea48cb91d108ca379a2ffc3ad20fe47b400591c708d203e40a2c681099613440a28772875b03e42ff9117075a474426880f91c12145c78d45ff97b619dc34043ad8016471c24791ed08c6123c8f6918f0016471c15a871920250ea600591c7094a12c48ed84952305002e1d4800b2916445c3379423231e1aac2f088bd002603e427491e909a2037435885b30bfe180cadb848d2b1a34cc31d85ff01f23b1c33a87691c2e47bc4fc84a31dc60eb2358c00b0bc203e431b46ab8016123c83f85e101f20aa43e591968cdf03e408884d08cbf4abc8e843a9801603e41e3400b801641fc1d491170256383c005907f0752445c07c812b0a4a1342312cd891aee19a46c543a9801641fc8f68a1f23de47a4251813101f21344291898483a3126c0568f6913e6190424d84d50ab6074202bc5cf117e4d94430891d0b4a187c9d5400ba3da03e41d491170c4a47bc02b918f0016334c42b93650cbe119c8e890931c3635b48f484a523b6) (ReplayFast.packedGroup 6 0xbbc50442eb85de0baa39fc2ef1a951c6e177884c8dcf0bbc69746d385de34a235cc2ef18e50536177814c82530bbc09446b585de351a32bc2ef0cad1ab61778c708d1f0bbc51d457f85de15fa288c2ef0a2119fe1778b688ceb0bbc53840ed85de03b2327c2ef1421170e17785c28c3b0bbc530460f85de29ba300c2ef13a91716177871a8b4b0bbc4f0412385de048a02ec2ef00b9168e17786b48af70bbc4dd453b85de193a281c2ef100912a617789b288ff0bbc4d8443d85de26b221ac2ef135110ce1778600885f0bbc35c441f85de1b9a0a7c2ef029d100617785c487ff0bbc4ce43d785de1f5a1d4c2ef14bd0e2e1738ed486ff38a41a6841a863730846138c1f125a30a2181c31b0666469c8d0846323450b5e19a806285ab0914a7942ad85360bb2147c2ef0ce90a36177825110e5097646f8d6e843b12c414641f181ba18dc25e413f8096097208ac2ef00fa06dc4d440b5816a46b409f91b7291604fc8db80b5235a442408a935920dd045609f91b7022a45fc05a91ad015246e403f81f1043a3da20f8c07f027e46dc08a80b5235a07c410ec3ff0d9218720f8d1b510b6247c42f88f3015246e408a917f05ae128c0e891b103e21a8c2688583043a018c3c3961f0aca3c348cc421d816a13cc8d641f190b6247c05491b9016a46b40c884f300c504fe08a917f016a46b416b80a92372184409f906f1cce46d410e91091ed2074442b91b11146386c0f891af0d4609e45b1421da36a04548bf813f20de00d43088e67015246e42ea80b5235a169442b885b1146247ca4795950b56018c3c393732362386c9f28dd5235d07c609f906f022a45fc05a91ad1c3616148d741bd80a2511a09fc0b5235a57ac2f58063015246e48da87ab0f0e04fc88484a319fd04fe08a917f04c602a48dc80b5235a57ac2f58063027e46bc2fc804b236a13a48d985a323620b5ca23413f816a46b416b88d8822b06f405ac0b520de0b5c08a93bd027e46dc8bf81f1235e118c21a82b5202507c605a906f022a02a48dc860f1daa0ea484994cd059a46c425291990926401209fc0b520de1b2421e4115816a41bc08a8e01016a41bc08a804905ae46dc09f846325f646ba09fd191236e17ec09f80b520de045422480630e920abc219413f822a02a48dc849309420e2a08ad19122fe045409f91b7055610020dfc89712c1045608a91b7027f45fc8c8842f086a3ccc3a982a7043904568bf91910556118c8d784a9166102d6217807f06fe45fc05a8469236e03d400c841e81eb1b2423b40b5815246e42e9867f221212844a9889b123e2284414889726ca228c01b8e931d2e02d48d88641015a21f45e8857b051e11fc09f80f50d1a04543ed855b037e1d740f88845109223044728813121224bc5c9853b0a06571435640b5815246e42e9867f221212844a9889b123e2284414889711464d6c1bf917f006e11bc156919107ae46646f693a3060602d416680f30d1e28543ed8ed505aa46bc9f78b631ab90ab61568c1a8cff0dfc8bf93d9236e10a615c8c1a87170e2c884437f86fe46dc234827300fe399c05491b919a6404c6e784a9235d0dfe21a8273015246e42e9842f0d920acc10e85df0ea61f2c31991910c06017c8d784651be63114214889706fe56622a2c5e1255d0b5e05491b905ae04bc88484a3236912a605491b9086a46b470d91b1092e46d221ac0a9237212748da441f88d211948db86d3235d0b5e098906f00fa06365a18ce501123072054c687031a02a48378a1f235a442424f91b4843b46b421a917e831b0f348db80a920de1c9c8bf82b5183902a60548687221102a61e691b70e7e46b423485cd083e19fc8bf85e9006203343318e931d2e1b0c27791b1148602b421b889711422264451934d26ca20744018735059a1a4415c919105ae46641339183094a424c8d780610a8a0874ae29619126212a43ff871f031a02a239fc67f284645fa33fc3cd236e0adc39f85e70d8613bc33f8d6d236218fc8cc80ad0e4a215c9b291b50932405423e811104f11cfe1e691b7235a11a415b8cda887b04c4a54863b1b960bda21ac32d086902a612287e1112e228cae28b63087a55e40548932876f04e471d422d85de0b5c1db82ed082e106411682ea8e6b0bb407d82f08e570b4c42e892706661d243c386f48897176419f844a8d17069c34547258b9e389a38cd6032b851bb61a18ec28d631d2415c8930876b1ac48dc83b522291bae0f490fc8dbb39140ae4403893a100a36dc5e316ad1b5e0d281a328091b3625893e4815f016c05787fe8d631ac40f581e722e51ac68a381e925891aae96193210f124c7a354cc8b18cd19b633681eb03d24512336ccbf258505de09d81768c3f00e430f44f189e21bd230fc033008241622edc1eb03ce45d22ddc1390072079cae8954f02c514de1049455010114ce2f484ef8ca6347a218c78b23cd0ed60f691e6871703dc8d843818ba219b437c425d80e24e420ded423235905666828a15193d046e2af808081f703ec08d85ba81f709740de815902360b9407d8c9d192e24b428b8c9881f703ec08d807d0702340c1d08b44870303ec1c5825d037a056403e8381118a2304458892916362d3c04494b507690e06ad98381076b145c6854381ab660e8428b8b4681f709740de811b05ca0444614837b183e304449680fb1842)) (q (ReplayFast.packedGroup 6 0xacc70f4057825e015a063c5750ae612442b240578d86015c066866317b6023634087b90aea084410d87b30ae6025490d8dbd28062c3202bc6c31e3e1a0407584c705ed00ae231844c80030004824802b0d0e39ea015c02b1e1e015c80880010a664122015c057202200ac71680012092031c2ee85e70526410c338808d1ff5031e02b9011000213bc824405780ae126481b405780ae3f7400090491986018c2f3802b1c5a00c4a0688bf0d86348c4148f652ba607a481b4057805638b40009049092a503445b93650d86229444b83c90e423fec4f29042805700ac73d813100ae06fc0f080012092279c82180c72022287c7ee84950d86028c2908984837f000482480c72022287c7ee85770ae63d040df802b1cf6125409880a318d6147c637402b8002412402b8071025600ac09585251fb506fe0df8f0f00ae000482482ab13ce410a063c05700024124061ccbd0962030c063851101b906fe00087272091015e000904900ae1c9c7874057800241240df904302621af402b41bf9ff600048248a1f1fba118c226818b9146225cabd4155801622fa046c5390899002e4308cd28003000404690111c363f740058f0f01ee39ec25084b10af233ca046c08d00163c3c0aa8fdd0ba612b424983471cf622e444d9039025e192403141558016508c787408d8002002c78786db2086002c787808d1c5a11a40aa408d8002002c0c58f0e8003002c7878ffb00020234821846308ce3f742f78e2c811b002c78782c11ff600040058f0f011a38b42328154811b3fec0058f0f0af215dc024935902624e447ee93bd00b23d042fe8455114606fa000c00b1e1e0a0c71682a91146225c00093591fba0a6473d803d011900062068f4120860abc0058f0f050638b415488a3122610347a085fd2086172400088ad10220a5431382cd0d461cd2206c00b1e1e0a0c716832180921c5a000c00b1e1e0a0c71682a91146225c000805913d63f7414c808d1cf50aa602485790aee113c02c939085330a0c716800b1e1e15e42bb812b0c92018c14c88971146113c02c8902853301042e984388507002c78785790aee018422788a711720a0c73d8299068e03dc808429980163c3c1418e7b2c263f72141c5790aee018422788a3112e002c7878031011a0556a118fdc811b174c190400b801605547ee82991cf612840468ffb08ca3fcc1e4408d853239ec0aa8fdd001617540468983095a0aa415b90111e820a0c821408d853239ec00580350af20234808887d26f222fc04394d2811b002c0aa8fdd1eae3d0481b82a901190a660aa8fdd00160a6442b88a326ca0d1c808812f07923fec36684b10cb61034234821d0996410c287842e881b05547ee90d105310f262bc857700c2119422743478926509a14cc00b006a1754159932c82ab002c01a85d502aa39eca459043056e0a6442b932c8533522c821857911464d945b18ffb1c364044a138497206d05560aa90430bc237bc031829910ae23349fc84e920510a660058f6905523ad47a041df8d9215120aac00b0af2334c42b88a326ca2d8c43e8ffb1c364042005ce2d026238b400581552085015ea548f330a521342005ce2d001639ec02b8fdd0942077c140c2b51ed1077e42b885f26ca227ca068df32022118c7fd8c0700cf030c2c54057801639ec01d85d526b2410c02b90111c363fec0338dd71e81019e2fc85790aee0aac033932d03be115202bd3592086002c73d857910fa22fc4308dd71ed20aac7a0400b85023f74a45806d2086002c01f9485202240dc24b942700ae3392140c281290a4042140c045025615e42ba85770c82124c23c88b7114a4bec4818ffb00b201bc22a85fd1e8106a604282d529de06a2100c5771ad615cc28b8d6e83cb0ebca2c4155a952149471f40f1826203c403e80fb01c903c607d80f080cb02ac056806481e3055407882ed05360a6422f807d0a321cba0aac07d02aa148c397415585da01f406e87ad071e025c097807d02fe3f8c0aa8d3307e6079499a8bf31ad215441cd840d19b907966e894232a922a64286834103c903c6097807d012e03c4840872f0a02566c1a3820110d60d04445828114fa1bea078c12f1e661404acd822901e204bc03e838f068637420c9c6bd0262177432995ed0996134425a84b30fde162c1e485710ed210ca0b3c25100fa059c0c943e383920f8c102415382a600623d4c64f00310c063a4830107a91e9e4aa84b900e20a32177c2ef02951876300861c841b1e8400f820c8a23164c288479985be0bca1efc93f07bd1e4e91c81e9230d1bae83e86eb20c91e4658e80351bf91dfe3c887270d0e287c1ec814b093e1dfa3c8c7910bde25fc02481312952045411781b50f2616ac2f689630f6e12323c9c4a70f231e4c3c7814b07b2128c3bf804b026252a445e89eb11b2149408a85ab00d618dc06e84bd266a0b3a0a5cabf02951e3e3c8878e8f2725fc1774791854e0ad4932477f8efe0a9c15a913085df0bbc3bf84a10f1f491c15791f88eff449c157911885df0a9c15a9131094249920f9c2ef03e51dbe17788168ec70bbc7a4420d85de08322a4c2ef0a91162e177858a81830bbc060462d85de18b211cc2ef04710f2617783c8839f0bbc0e740c585de03123afc2ef18811bf617786fc86630bbc198460985de18223adc2ef1b551d5617789708e8b) (q (ReplayFast.packedGroup 6 0x1dc75986491df6010c0a79003017e18640fa81fb02da100203bc00320620704020814f040e400a036c269000600040368041035238940018001008206a40e0809d207a200479d81570bae0a647fa83d5115a218403b8e011e110a664c984fa813b011400080410352255400182991fea01c404e81a1035e06dc21e802d066e0b0409a902306ba017422d406d84d20704001800100da10fc2568043090219247608de3093a11349de8d1d11d623b47438749055e3ab49b288032b720d1c750805d1d4d12b6001800103520a647608e251cb23fd221fc003000240f421f8043035101b60e0826900da4f64240c00300023c247408deb089a2c8ca1c88eb00e23b3c45183d51dcd01b60018001008606a4760806d1c49116e248900a887f3ae43248f0084d3000402b80031cea39a424e8d1d04320104a1f41c184d204bc02b81c084d3015c134843e889f520477041a98bae06a2134c03704d1113624e942a887f04bc727432988ca0f249d989ce84d304bc10cc0010bae015c0018e751cd206a624e858f285502f670c849d1c4900a605f80bd0051053e1a388b51e25019e0f48949067e27f202bc00100ce17440a7803d094250a49d2889d11e2015c80b814f0002019c01e85d109424e9444e88f100ae2284430889711464d6c20690030352524417d831706523e9c7bf93a713c60e8cae78f54835301747f48efb07920f5470c83211e61053e21f84e9029e019c00081a91ffe50d446888ef00ae400a0d4c43f00ce00042ba85770ae6386ca11844f089a06a410c8d9d0946405c77d85b9290d086606e854f28460864a1a88d711a22184477805709ea3bec4a48eb28433146c28c8fe507aa3cac1368219203a178430287d30eda18cc35b854a843315e42bb85f92b8a11547088059026209a20d4c51700061414a118067000215e42ba82110432086c2bb845b1b2a36cc6bf84a30cd236c480b8efb012e14942dc8b0703522e3222dd4231c3603342bb854f097e1304312845b09022c0c5858669161112063dc821104361ecc2bb84811b42367c3c394a1202e3beca168f688903034460186691801116e99a8257211511362ba85771a0e386c28b844c889f22a446988f1286a015c80b444d857615d42b98d5b0a3236fc28d838d172110fe0338001087e3f14a1a88d111de015c7e5443f829e3efc0338003000215dc7e58787094650ac47889212c3e3d1c2178c310a0a13846d0414f8002019c24d857910fa22ec478942b029e3f2a217c5750aee15cca748d9c829f126c2bc887d117623c4a1588d3286a053a1eac5790aee3c5215ec49b09423efa107c8a31c3657147f24169815a15e42ba820e80cf000c0338fd709ea3b0401c903103d205a2107c49927da0a4a0b4c00309ea3b04000942309d23c24811833f020b358ca1a405d8a1612c422d8c05020a164c02e40678002000c0339023286a234c44e94e12061019e0019031000600042ba857329c2127c44e88f10ace07a42768ec080af128ca1540299e8e52ac7df400380ce000c000802900ae393c0b48e9d1f961264a0688bb11a613b4a3b4003805200042eb840d005205a402b80011c66000c73441c18262376a001c003112e2334a1a84ed1cc1000e24885d70af215d438a93a51c72000c38e847b1c9222ec3c588f1018d00a6014800100ae396c0338fbf02d23a9c80194e1112e2334a1a84ed1ffd05a6033802900ae00042ba8573038205a47df900329c2127c10741698002015c014806702d2172c0e0840d057a22eca0684991f950af60e081690b9610344788fcb052715d42b9849927f507060b48e4f1cb60a4c44e81c11cd10a4e36188f10d021de40638e6882d305a41e68e6e82d305a41e69006841f0a4c44e4169841e02b40b48fd0852707a4a6141698d7a15e42ba95e902d21de431f82bd09021d0445d8927066e1bd2107c5d70819019e00080670052083c359942305263c0435e8169057a19441474293867e2524361885d124e215c9b285e7143a1a0469187790dea1d0415e900729563d6a107c5e7087e0f3475c40678052015c661942300ce3a9c7408e33041e1264759420f8bce57ac6f182b7281a22fc430872480cf000402b8029273a005c00980112846179caf586b30aea15cc03383d5041e3bb41498efa87ab15d42b98e0b1c320a4e24c94c4841f15d4a228857119a4dfc10784e91ffd083e2ba8857119a4dfc9b2940d0932053e274901680cf15e472d8e391bb6511442b88a326ca2d8ca558e551c82195469182c90d061dac2e140298ca6015c000816909de179c36186810ef200a47378fd1205a15d42b994e1093e47da014c00100ae13bc2f485e705261b0c3408577041e393c7708fb9005237fc098806709a215c40a789a4805300ec15b8467005204440a2414f8002015c27785e90526179c10786c31f96393c77083d51f8a1a042bb813100ce134426585710b26025425984b50a8213b4347814f1d12193c74e85171f4a0cfc0f4836d06b62f5a1eac03b286a235c43083d4841f11341078e55085e38e2107c03d05323b9c7f2943511a622741078fe8889b1b0c34087790aea13b424282991caa3fa4750849f0f6110be0218298881b1254ac9940c858350d436788cd127238ba154c50b04390a662318e3c852b4ecc2264283867e27fa0dfc1bf1bd60ae478041bf856a) (ReplayFast.packedGroup 6 0x3fe2ba857301fe363406d80771b46127c09485750ae615e407f8db50962036c2ba85730aee36e47f484651c32146ca5441298aea15cc0fa80ff81fe01dc10080970ae6084207fc5790ae605a46cc857302d2369c1008bf7000203fc21785471a4a04a4a00820e81ff15cc0b4820117ee000424184b10c0e083cabb85770ae6367454a8001085e1c3c9bb822901fd05a6000816d0c0e05a2108caf119f1083e06380771d8207a4818420181ba031c2ba821104361ecc2b982091ba20f2c10781691b46072c710876304062e1c582825504021054448883105aa35ea107c0c7041200042ba85730bca1e843418a910ca6533c0fa41fb8d960f5a0facda302db036c03b8495093e400a0b4c0db00ee128424f9030828b15d42b990031d4e501c7ff40db800213cc06d40f59d82402c0b4903081b703d403b80011f9607d47e885df0d921f2c79080db1f7e12640b688bb116e23c445283d51f72180c7c486331dc21d443a681451fae07ec29d951a81b71b247e5800101b6083c2a68fd6841f3f2c06d81050d9200042ef87cb1e42180c7dc83d5115a2184000886b1dc20a9c7b441058d92184c00040db8d9200042ef87cb1e421ee4108821b0f66007c7ca81ed041e3f5c25181050f1a23ac47a88f1114620a4430892107aa036c2cb8fb92942180c7b48f891dc1083e2ef8653011257b43a883550f2a10ca0facfcb00ee00040fa8fd70bca083c45d816d09de3efa107c8d3000213dc27594f91d3907d67e58077000215d42b984a303ea23c42b381e9040f13dc74e41f580ee21740fa82811dc107d603b8579117621f47df80f50002081c5cc81f51bfd081e03b8fcb00023e540f693ff0cf907d6432885d0002119c6698fb91dc212c47ab834f1e422b241b08a6d03e907ee00085750ae61de43d0856b03da3e520fac3631edd05167df82bd0af221f49b2891d117e218441487b90422086c3d985d51ed227dca5093aa81eb051403b85790aea15dc2b980f51b0a361c6bf84c11aee2c040688be90383072c3a540f5828a01b474e8077000215e42ba85770ae607047e581e917ce2fb45f589c117ca130425f849909463efc7eb84830bca57b43cd876901e9070603680770af215cc7e581c103ea360c2588fbf093235ea0fac06d1f96051403b85790aea095c10181cb1b0212c46bc84991f7d07060368fcb028a01dc00085790aea070404a8257040608ac0e58d81097e35e41d384a31fad07060368fb9028a374403b80010af215d42b98d8d1b062a2436f81cb1c42080c5bf82551ace0e6c0e085e50bbe17b47eb8fd11dc251347b441c18dc216cc27580fe83530ce45ff416d893250320a2c00100ee13e47e581451fae128c67241458af215cc6758ce7098212fc0a241058aea15cc0f6878d0ad503d626884cb012a12cc2bf8be8818f13dc000409da7fe000203bc00100ee13dc7194077800201dc44b88cd27f213ac730407780da393c0208e69063239d403b8e5b0002179427740898ca60834a8d40779cd200040368e4f0082053c73a85e50d86348c72094ab117623c429880c680db13cc00040578aea15cc02085d3093a481a001c463052a1992000c057000601b400084e91cc1000602b8003011238cc000807701ea38e203bd42300d9000e036948b000600042bb942309d20274082816d203a408c80b8ef300ee51147ff820f10ad05b6000943511ae21840d4816d297240b20d4c00300023c24a22903c82db0004367806d0aea15dc07a80771e023bb46a68e1b1dcd041604e806d09d20224a458003000215d42bb8ec11d723ab475986cf00ee35347538e1b1d41027603684e90112000c00085750ae602746f18ec11d5a3acc09594350f0e01dc468816d1d4d02760369423013a04ac082806d09d2508c00180010aea15cc7798f091df650d43c3807711a23bb40b6c8ef059e07642b44105825601b4274800300020414811816d202d041619f803f0aea04140bb81d903424fda0b6c12b00da13a4028800100ee03d4a238ffe81eb15d42dc409d80da00042ba94970b7237aa044c4f500db01b40e08003000202742eb80370432022432481f501ea06a4a25900b09224e94450886104e903d604e806d006e08640e08089009a000c818814f288e400a044c09d00da00dc000816d01120ca49b288cd03f650d410c8003000215e42ba80f50352408c154850b20161244a55847909923d7c31f949c81eb000c8189017029e0aa48014089813a01b401b82190002175c03f81c1000620d442b889712be4e9421c8465011207d40fd8269206240b40a780f5040e400a134c06d013a00dc03f81c1000600040d48491207a402c07a82078032331a0fdc00300023fa40d48ff483eb000c0008efb03523c22044c33f110a0224337416d8006000475981a91d8102760e08057000600042ba85731c9e3f5c7e58787013a23ac0b6409d80ae393c00080031fae3f2c3c381c10aea15cc04e816d996a15a204ec00100063f5c7e580771f7e015c727806d038223d4479886112820274324861903fe113a04ec001119a50d47e288a300063f5c7e580771f7e01b474e809d05523ee204ec5790aee01845b184551fa217cc2cf8b6d0de20cfc3a0952f1dc101b60e08057000600040368e4f1fae3f2c6ff8077040e3efa03bc49727a101b613481c112aa000c03690311c32))))) (q (q (q (ReplayFast.packedGroup 6 0x17e4871418b812e25cc28c81e1012e1cec22f85a9291e00620b6c7cf150603720b4c06b0979059698584b101b9053e2799322825300fc094414d8c8a207c78b4145a25244548bd9327025245b2095d23523b204a6442885f0d8e215c466833f15364dfc2ad9384823b0ccc16b40f799d60204664950719e102f65738cad191a09346c78dc2804702f423f802301ee0532087c10d05e1041604b873481972aec295401d803a04a437183451d861e743d0879704e203ec098811d025e04cc0938b970e463a241b684eb00d2067403e809707a6169406590bf0a55032e1d1807d0222130422c84f312c6032c01783790721022e11c84ca803b007409584f30252022c034836b09120bda045c6bb05ed00763718f51003a008c00a834507ca42cc3d08105025209c420b814d1e9a03dc045836b05ba043c034408b8f42022a095c1290dc60d14761812b07ca3d4412d834b002a0454433408b8e1e022a095c7a101b60d145a4870f0f4213cc09486e3068a3b0c3ce879704e2149406e863709a201a4535866106d612d43d441298e0a0d14aeb83e51401047609981270299041606d80ea81ff266c15040db8dc6031c1f983eb06263d8c06d40f785b20b0a06dc0c707d60d2c37183f30626005400e8271046a0c3c0cc83f10e1e036c1b582f716d613cc00c40db8dc609c403483770b7e1e62063c70f01b61fb408e80c70c62575a063c0db0fda04741a593d50dc609c4a9181f3018e03d6156837681b70bdc063c2552879030e34387a109ee082205ec2db0cb1026e04d82ec8003000436b409d8002239a048c0010c79023e000890a811b0004409407780022052036c001121901a63ce879707ad017617082ea80af0e3c2938392809b28044338abc805328ac5fd400b94561ab2004c7c7012e3d8c07585a913962a44034937d13ba0b8c0268a2c800f4c2c97f960523a900160fc8548800733c457b808516a1000600080050c060412000c001000a000c003948b1f7201747fa80091dce2dd404e8f991d42015c7f4400980063fa4001800101ea000c002805d1fea001ca458fb9093a000438a8897119a4fe407f40058006001c0008005001256547dc4009800600147f7802908d2031c0058ee6800b00140368029000201dc004901d0c5213dc75c400980ee001403680290af211a415b808f056e11a401b85750aee02344af8987112e228444c88cd103a200c26d84d90012167c0488399229d023e2588c5c811b3ffc047808c80ef00140368029018e00047808ef300ee13dc740406d800201b405e84eb1f8902f60368fd10052031c77082b70b9e0224000806d040d022619981a702c900a601480db0b9a031c0618deb037e022442f889f0e2a000c7028e19000e02f424886d51c15022600088370111030e0018001018603dc07fc4f71d4103de06d80c70006030c773800105a6215c46693f901eb13ac7f240c38186001a06dc003000e3fbc0618e1e8053031c00180070002036c2798fb91dc201c40148c2f117e3a7443082d31fa1036e00084f31bfd015e3c68056818f0004165800680ef502c4af4029800e04ac4aa8077008a00a4120949f0a4a1e9c06e40c382561cea047ceab116a0d1a03bc0711fb5002e2e680370872002c4504003800213ac03b806d0006001c00085750ae63f142318465203a384402e8de50256408c79583d51152229c47888b9068e3ffc43481d9202e12742b34077800601b40028fc5000e000403b8fff011a023c1658ef2811b001c09780cd20462f6c361808c811f124c1a388b51be501de0018005000e02fc03b93a91c2101de001806d000a3f1400380f71de6062c1e4402b8ea63cca002c4eb0001000e03680030002081c00180070af24fe446b88cf107e22941ea8f21005600147e8812b16c637fa002c3d51e4215e42bb802b1fa200145b185f9034237fc22a93bd11660ccc770402b9bca0002002c3d51e42001c2bc8fd116c6203c6ff40038006225c45188cd27f200aa001c5750aee000c9fc84db09b200142cc843908c601da044c4f71bc501de0638eb900ba3b0418c8eb28007233c4528003005700ac1ea800100ee02246f284f71d0d02260038eb912da3cda03bc3c9018e378a001c8cf114a0f541e48001000601dc70f8de51be101de0208003119e22941ea800700ee200479b407787aa001c400805d1e760c640a7405d82d20002003c0f500ee036c00085750ae605b424f8007011e07a42b388eb11e2233444e93f912c215f402e80c31fde1d4c044405d81ea3fd402e9022811f03fc07a80c701b63a842588f57018607d47438ec11bc6023c75c851703a5001e03b80db093e03d406380010252001c75c875301123b044b08145112d001e03b80db093e15e42ba85770ae607a42b388eb11ea23c44518829113a2c5c2ca8455000e542a0b6c0f5018e036c03b8eb302da07d47f48003205a053c4aa88a30326225c4b0903083eb03fc07a84b10a2e1a4a0b6c0c71d6603d406d807700023864275901727f2233c46988a5113a0f244af89611fd240b413b9030829f00041ea8de51e61051645183d51bca3a1a094c0db0b9a01dc01e8463052a10da07ac16d018e01dc00080f509d6051207ac16d018e01dc06d803d0002503445d88f1029e03d409481698ea61af4106823a8253036c03b840d0b9a031c81682931d71) (ReplayFast.packedGroup 6 0x2dc0ee86a70d4a02bc3ff88530d8e102c45985f70001019e70d8007291e16a47658051016213a40038059011e523c2e384f5284611040c884a500ce42348c28a19241d02c675285c50246117407480eb020e1ad2047d48f0b8e0144a1184f3247e48e43c38e1b032248bc2528497025e395c8ff918326ca24749b94059800e523c2d4805100b23a940364067892e019a036cecb000a048c075405989e6198c3d584e909ea077c0038191094a386ca11832d06be016403680c90f0e350c24b84230e56474a036c6630f564c4c8ee931721e64af43c481a70b4e149c5b040598cc61eac70d948f0b8e508c2208059011e018c87f9321027633da02cd42306be0cb470d948f0b8e016436787870df2350c4a184970846218458e9075219200fc08440599c36523c2e380630276016498790f125760adc19c872880b300fc09d826300a2190429788251176234c26d84fd060a01645e780b700da0e94938405b80b602c4444408f884a098c367813d016a432c95b8ac325863e8c09d94450c8206c442b885d10a61e043bd88cd124e17d42fb84dd011e237472395c11e721eba09ec96712862184a09894920f103260319305258201b601f83391d09019606487711861001e0328165284613d499381df09d213cc70d8191094a001c036813d00c604ec0f4814d03d2198c987923721e2343466982b71dca217c120808519c904f622085d10d9e1e1c033813d2036475c83a8cd3056e217442a892703e61bc209ed08d230a182c919406d8cc6508c2208a0700da4484033912a80db508c036916720ce45e40aa882480db198c503844100ce458c14a829880cf1e1c36786410a5e209445d9365124e234c478891d0de2137c26c85650ada19ac38f813d04864f12003c425264e198c2208007140e41848b8911122ea3994607912522c251140d8813b067e1b3c131864110ae21843c0877b2b82214446681a30bea17dc26e850911c201b2003c4250cc6001c73e924123124244922923102761b3c32080ad10fa22ec46984dd09fa07848fa82652aa1001e00390ff26164c840aa887c800f001c6b48f68800f1b3c220885710be4d9446686c710fa001c98390eb23aa0aa40d8883d115e4e1434a94cb0e123ce2032c4f509d2508c279806522d2477498b92391292386c0c8885725fe12943b04065888213cca1184e909ea077c0338165055a019470d922f21d24c148e9828319a5019627984e909ea0594220942303be019c15680ad0c82198c686932700ca48fc3c987870322129423e88bf11764d9441488f1123a035c2b781110b061344351866a83230a7406e406583a20aac15b909d21f2064483b94cd12921a8c03290ac855b508c891916f0e56443a0b2c4e902ca0ab424b84a31c36457a156d1690936386c97f41658cc613cca11844103be19dc68684f5055a059428b81e1213e0af424d829f1ed2218416085fb1c36098c21291d521d64c2c0d886cf0cce2142160ce1b24b90af6212932720c244448ba9125225e386ca22813b04c616e402f8fe722c10ab62208677092e128c14c82ad052a386c8904295852a04a2156ce1b22cd0a6670d910c852b225415b9093096241720b2c66309e6508c22081df0cee343427a9327052a126c0b2829f05520a6470d90ea85331b3c34a874104c6126c21284f509d20adc6698857119a0a6427e81e11536199c429852b0bf618540d0844b23250aa614f833f1c36475214fce1b24610a6670d8006852b198c6869327222245d4607912502761b3c19f95c10cbe08d69d681a104690a4eaf585a91e350a06889812922f106460c88925027e21844a4907680cf48ec33b916b23be4c4c033931a84f34c9409491ea84ef43dc83e9105025243f2138c3350b6909a690a8129257d091605a87890861090641386c703d2128c36e423b8da60a8a11cc60f03961822052c0a5274508d65ae84dc8437126426a406590be209c42b936508de12648c1806504f102fe05f8051278107ce30d8ce4808709541f1403d853e183c9478b70806f00f401b8043209d05f6368832b207d03d608e8ddd20d1031e5bd80c3966e0e7c62c400980521b2400487050052025c4aa95210cf2030a014d52100520fcc02b4029801200a40048705181a1eaa014c7050051030e3f587a313ae255431782f68013548411a823902fa255410d952101860bb417b87ed0d3a0f5c3b280092652031c3888373053607ca004c0c30fda1a741eb9521081e03d414d8009266d030ea9180c3084d05f60be8367047354843d2417daa42086c061817d046b0fcc3d2417daa42109c0be80110036365c1e1417d84a6549400f82e902fa082210dd5210dfe2d7a10cc189048a0214204421188863a7a107c3ef2831083651589a681b303ac83140658222019406c42079f9a06e2100c09712f907d62618dc283a70144a2380e90a4602e40f8400b812e062c3f986c90016014427980e90a4605b43ab400b812e25f44b980191762025c4be87f30d92074c13f8f6301d6062c066800b0e0a07d41768823058e149c0ff84750a46025c1008f2306062cec6598cad1c862b9a100cca71a5a306a0fac2e703a6015a005c09712e61fcc005897d0031074e364870d03161fcc04b89550d2e148c06e85271506028c4b980e90016014400c41bf8f1213c49e141998eae28ac3998b708327)) (q (ReplayFast.packedGroup 6 0x4923931f056609e2000d48b284613d446a84e9000a001c15c842509ea4f540ec948f0b56171c46a84f32846000c007831707ce2e2c012918d24863c14925922b240604ec01987030d9e4e142fc806104ce1e0c3be8719106a060449184ff015e214c05986470001009601a8b1d10ae217442c88a3124e200c7b080631d7a479c8e786cf15361bdc2fc806108a257fc3c1877d0e861a34048400f89ea523c2e388d509e6508c007924b0112018a007c4f509d2235427994230006003c305918c801f0764a4785c711aa28948f391cf023a009469a8d3b0222155c0de84611a6d001e91e91e126322f6487b4005a91e171c27488d509ea13cca11948b00a2000c00381d9001a0164977931921ee119c3d58004801b19fc0fe8744800b001402c9315263a48f498c90f70f160adc633400780a200ec0754005800a4b2a001c4f32846001c27484f503be003402888d5291e16a42e385b11d96000c00780b1027e01640ec802d059e13cca11800709d213d40ef800d00a22354a4785c7000604fc2d48ecb016201640ec803b825a03b2016c03b2646018c96581eb005900ee002803b00be016c8c681eb2485017e83e81eb21f9016e002833b0d9e1eac01a805b07be2a6c42b8245119a04ec11a80a080b7321c15b807b263e2c4c3064059805a00ec002d2152592433c15b8004807700ec19d833d231900ee01d91eb231a41f41228035022500ee01d92431432425201dc13b007e2034084931f056e43f2016d10524964c9403192cb056e04ec222400f801a523c2d48517053a117c2608972800b4b1413480b48007003446a84e9000e000c28b81e124be077c98c829321ee508c91e84f3263a13d48f08c87110a215c9a68ac906c20a74a4785a908be042c2918ecb0b5a386c25b85910982164c39f8eb7000a1eac23089a32839000e0068c3d001a2354003942309d248f40ef9319012e236487b82b7032213cc98e84f523c2511442f86c7067e4c54a4785b10b8e16a4028818b001e006c05d830500da146c95f87ab0f16000a007c0e703b220340af81350342115c016400d801a179c45e8011002e003c548803b0d82089201dc1cf0a1e168c405875e801f003c00685e7117a004ca1184f5143e4c9c0ef84e9000e13cc01d805900b6017c2ec833b29ca1e2c08489431536218417d904d056e444a02fc0630bb604ec19c81631076217402f8067024206a4296857125a9019e83382b722f1017e19c959680b713cca1184f503be003450f800f000e13a401d8059041202a402d86892291016e0ef94230eb204a202cc20900b230cc040405980b20df4883405983d6020201dc2090bce22f40099423077600ec89292110a26462201dc03b1c8e0ce419d806280774c9c220803b01522b0c96392c30276221454d86cf0bb2215c42e95c1119a249c9bf84dd0f5e1d7479c87472926236a01dc03b00c64c848ba813b10e900ee99384410bb2016409d803b172a20ec8b8885d1639016636788c323c900ee367842502764e14693901902c219b40f18e65181e068c58e8857119a4eb49bf84dd0a5a3ce42b888e322c2016c03b400f801a179c45e8a1f03be13d4274942309e6003c98b923926260eec8ee833f288a217c363803b257a45a40f381a702bd003e02c84e909e6508c0068a1f03be13d4007916f2246417c8b5910f288a2174493833f22821e2c30b405989ea003402c808103d207b400780b480b313d4104803b801a003e0c884b90d8639dc50e86810a1e1e7c29d400d83be13d4274800709e600ec006931d2632003c09f90f6801f508c91e82b7284648f42ec916d23c207a470d821b2605003601d84e9000e508c27984f503be019c0f08293190e4c9c0a2800d231a425492591f90d9e099402f808f027610940568807050d003627a9423000e13cc01d8067052613a40ef81e1190e05149938277019209e46868191094a386c083852f001a02042308c6c801b07640f48059232a017c2fd86cf084a02b4297800d028611ec32691a9117e467402f8263102221840078ac90d220bec09a8361059a293c8dc40c983be13d4003942309e6126470d810680cf077c27a803b09d2001ca1184f309fa04fc03380c922ee419415b8144819313cca11800709d200ec27a81df09fa04fc03393270a36145c0648e1b020e02b424c852f0246018c02c813b03d211843228d79170a207c04280d6824714bc24c80ad0d9e136446888b908f6129406e4107a61a4c4415b812a819341f4882833f02761b3c0a389d280cf4c9c73e9129248e463484a924b03d204ec36784dd11ae233c468883f1052200c45c88ef13a605740d28067011f386c91a4067815a1264297818f01ae11ec2b685670b3a02143778ab30c4501668bd868900c500ee2748007284613cc8b9924326464c5436784f503be479c98f813b007613f426e88d710c20b4a01dc13b084a508c921803b04c607841499263213e43f402f888510ae23341a987ff26fe4a24056852d18624c22003c13f284613cc27484f5000e0144a4785a91d960164047806700c6491470d8191246e129424b852f104a22ec47880b1164a485a033c4e9000e01640478425291e16a476585c700a2077c27a94230d9e019c92091891dee424414f8191027600cc32084a5016204bc9088e57067a1e2437992010e060e0449c894104ce) (q (ReplayFast.packedGroup 6 0x6434e82c5062e1a8c09b87490276419482b9053027b190c0df413b8e92184407180190d460ae461487f31456269c99f87390c56246c48b889f123e257c8a991330b363d3a09bd15520ce11a421440418d3a0c5c308834d10d60d04071804102164554029806308d2069ca3c413593a229ecaff410b8572006430886a30e9230a43f98a2b134e4cfc39c862b1236246444f892708a6257c89c4041862e4164832904d20ce415402086d108764182074c555228502e631a915a809f09fc04b804f01d202e457183251cae141c0c3897327ae16a415182ed0216002c397412d991e327c1e88c9080c301841df412b8bc6508c15f41278b961ac2089c7c70225049632b8124815f0fac0574039890a00e2014c0970051031611580c482470d341a7806280a30144113412180960eea08ac0251e21044e3df862c82231fac4eb40d3832e07da00fc01f01a5042e1368ae8818b087c062410986220dac0024107863e0cdc8be40e78a4a039a076c063063a014a073c07d09a10386142878504b60b9c29a93bf02a5037e483803c81b745dc2ff83f481670ac42928b210342028c07580df016612fc07380e1183603b4364851720c2036c3c3906709e6071439c40ed83422b1a073c0df0d8602ca070c4bf0342028c8328e030466145c8b9856301b6319a059c0a30d022d54059906481bf028c351863b0d022d5483291771c061aa418381ac81b72b9463c821918fd035e49b888681ab1da44a240c985b60b243b383d6817f186c61440bb96662cd430d8b28816f24d45c040b396662b840428c6281630ffcaf740afa17a025c06d83fa815b38c406f40a7843231aa049c0930152149456540938d76025c0548015015e029ca11809326b2012c45e80a32722375c2d581b707b210d406e86cb00ce02b499a8bf9073a0972049c0af01522cac05780a72846009427984f50002005404987370f560d7c1ee8758814f13cc27a8aa90796508c05340af89ea13a400180a9015e30741739423004a42042d082bb1f5214aa057c7f909d21aec04b86a3002a012caf580a3272203741178115015a16ac6e38067266a1234ac68ecd062e36b2056d5eb13d6037411785ab0bd629d403340a583d20292054c025052e13cc2918001284613d4001801509d202b43a08a2b26ce02a4672873706b628ac44587f514e64dec20f83650102152c34f8d69061603ec15840ad802a1d04a118001000613d4279852314564d9c05483cb015a03ec1a840ad89ea13cca1180150002000c291852714564d9c3a080a9079602b470180f4815b34fc5ac94c11a6229cc6958389186d02a6196835f041214dc6a18d350102158452082590d560ed41858d0d1d16170200bc46717b1005636185e7117a005c0098011000635b405484d10996164400a8ac50f5a1a84329848d2a221da41d440158bce02a426885250a4622f400a84f3284613d40018025143e02b41ad835f10161a047a882f2815b0bcca0c8ce50d02202c7a8832715f632c46a08b59095e3482054c0fb00fa02a42918b2a815303ec03e8b2b01ba049c28c8e76814f0cb41af8c3681431c4c0bf83f306b1027635c8962806f1f1c534837506861d52018c03703de4224018911c80732eb488e8039230102666378b87073635ba048c7f905ce0b1c273408f811e0e540488099020a2b5a04cc2e515ad02461ca808f0fba0214ac18e35030623e447f80cd0102220441782d5042a085c5248157063a0cbc4e19589182d023e18b80568117337c04b8aea80f713d4104407780fa0352036c6c305dd019e038816880bf0cd43a48f1c80b7180c7654059849e111c5f0403f84e2482201dcce50c4233f2019c6c3075500b66e89440804b3ccc36485e10f96077c45e801324322fcc39a828f004a123429f87711c55009629195ba801f413c82f906702524132006c0e105a21ad2003c423263d0006097897d000100161eb83b308fd00065ed800109d202fc2304001800613cc27a84e917b6001c0ec8001291e16ac2e394232916014406693df001e00940068185025e289c07480a71ad20014131802d00c64bdc87f9317264204ec01f842100c2571c669402d805a4bac98990f323ba4a1c97f806108ce0cfc406844b099a39fc09b809c800b42440029188805b289483c91cb23ca119c2458584804b13d40128bda801f13d45ed800f004b4f540288003025e074c3a280e904ae09440b68f5c801f523c2d593df000613cc27a84e917b6001c2d69423291601440fe800d046200b4007812f144e009402180f50e3636dc1938428804b0fdc01283b3064e36ba016c00d27be0f9c1f68b8b0eee0096118812f03e204bc28b85250b221bf401283d70d76022c179402584620dbc283400f995632a42ab8cb2800f523c2d588d500a22d6c3d58df9012a00349ef8231001d00160199239248a4904918920126ba489c212813b0d9e17e405b826711ed00065ed80050462523c2d584e911aa13cc001800700022d6c6fc809527be003e25e80dc800f13d400281d9291e171c2d484e911aa13cca11948b000604bc0e981bd12e6001c74782771bea003c51292ef08ce4c62007d32508ce4bf2003d423190e3b6c15083690f5a03e404c400189ea0764a4785c709d2235427994232916001c000907d220a440484a82b514490006a45942309e613d446a84e9000e) (ReplayFast.packedGroup 6 0x492a029c08d00a627aa046c27302f24b94046917b295206840da8063023a028441b92d110be4c7444f80b9091e4c9423192fd0a161a4c25880b281730bf497240a1856a0282059cb19262102364818053a95202340a0806f24ce01c497e806b0342193c0008052811b0504031806f24ce01c497e806b22f652a40d0864f054e0474029814f26b207a4046815b0165014e08e82a700c609cc0bc92e5106e4b4442b931d269a3fb41b0836300a61ba41b2820a816713a498e40a1891e4c92046c5d52141021e1b7861c810b03ec148408396de0ad41599062808717fc8bb402781ce2d34059802700862bcc0738b4d047a33ec6768085197620bc47f85230db2344a021c0e7169a02cc67d8027010e344c2af80e7169a08f42c488f91102076402187f50a7a0b940668c27195e0e2438683ef1982346c041929e810f02842918d18804f02040438cdf004e548468d40278102009c68c808719be4dec6578523018e344a043c0e717e9009e0738b4d004e0e7c66f40278102009c68987fb01ce2d341cc8086804f039c01380091a35009e0738b4d004e0e34660402781ce2d3467d83f9073e337c05c8d0911fa0e6465788dd1e72110447c88e50aba09240c483c525d233443e0840501a2343c38594db0386340423780270119034605c8d0901ce2d3467d83f911fa0e64657839f19be4ba43de88dd2b02134c6ef40a181ce02845a640cd81ce2d341ca8c26818f039c5a6808f19d9010e66f804328c5030ea998cba817302e428d8b4c81731464059cd1901430e846134087a5d232ba041c2f906123834668404399be05c46578f9b046e337c021822901062d341cf83851a324a8c660404399be076c6608385070e34642938b4c807703b419a810680231494059941901420b9c021834107da508c027886b012e1fec05180190716131494f9393025612fc361803b07ea121c4218010807700ec0438ce48167025c29280a328320b9c050804307da0fbc1a0942310d6025c3fd8019098a4a7c05940a1814202d604b951e8143028429287fb058e0c9413082e7097e1b2435d81c5016a13d427980010406357c08090810332292a05ad419014212fc0e286c30d9214941928019045a02d40058a4a816b025c35180b5015b306c2438c1c8143506404b86a30a4a03ac25f86c90d8607140508019045a02b405ac0311ad22b1c5268b4319ca3c8c2358a35072a09f2056c09701d60ac439c8c1a814312fc0e286c30d92025c075852505ce024c27a80a1015a0ac405c8a0722b24444830912506160bfa056d0811ad20a240408ac70ac61bac24b8158814313cca0c86c30d9214941f781111495007e1588c290172007a043cc9515de33cc67a80870421010e14293bf12f20062006c0b9001a548405c800d008601f401440438172003400480b9001a0bb417b869d0fda05d412881670b6e015c05083f311923f8c20f8315038e4ea45f1400d801a02e46158557018e030c3fd92e9019a010c29280a30a2e148c614825501a2138c0e581c1000209fc0568c1301aa2cfca448675016a0a9206ac6ef01d9034659783991871033628b852302fe13b427b84f50a4a028c61485251e66304c3778c29054a0e643388b2f043a1182063c0c70187030c61540c7801a0bdc2918c290a4a003428b84bf1836101c58f8525018e2c9c10c8c4e818f14941cf8b20801b02e4006855303960334642807d166e092404b8c89018e2d5465b82e51859031e0638aaa819b0034061c55d1849003607d807d0a4630a406180b90aae148c61480fb00fa0034597839f18a100362918c2901f6094c03e81cb019a0e7c4c694570f4a05fc10195050d0a08fc00640cd812e18ec614825300fa312462a87a502fe080c34080cd01a9031e12983cb040a05fc1ed40b9817225dc06c807d01f6031c2b18b0f01a22e92063c0b912ee036407d807d0a46031c61440d9817225dc29180b28173046c61280b90982025c60d85170a460c6a06ac61b025e036a05fc525149502e606c80b90ab202fc29280d50a46292a06cc2f701b22b646248b3d0a4a145c5938c4f023212fc62640d981a2149459040d18a46403a05fcadd01a22b7462f8525165e021405180e9097e320429180bf0c760362074cadd18be14945978c750232145c63d40b982362eac05c8c290a4a2c3c074839928320fbc5d040e998521494587839f174902e608d8523175502d61818f2280ef29348308adf21f90106aae94d8803f28c406d401180221c4c008942300320b1418b8611009e1a8c00f8a2f016a010415c8c2914b211a460d4041a0ca419c82987490279007e00886112846013c1a6834107de0bb434e801f20b2419c82a904d008221e439c89970365007e1a0861101c60c5c085915502460edc0294011a8460064308804f0d46007c3fc82e707161ce4008834d10d60d04071819900820ae46148749017204d40914041a0b2419c82a904d0e9205f2008c01f2846006417384c5078a013c308838b0e720c943fc841b283201dc11080110332010205ac6111416415c15c8c2880833d4c0ca80e880231314af1834900220dd43e380fe803f508c00c82c5062e013c1768041026e17b41a493ff02720ae400f80b5227a0edc89b401f9cda007c1e0829b18ae039209cd05920ca415c82a904d0b9a04e42019060826f013ca1182ed0082)))) (q (q (ReplayFast.packedGroup 6 0x1fb404b86c31ae203ac0278f63015e002c04a858103fa07e41f983f100021a7400c847f05ba1ad4034803b009a2f7a034c797010e01a202fc08f25224a3423390b680531b0c35180e314ae016c51a846b0e72187c0524009801200440458cd48013003c004809b0a4e017c60d8cef072e329c6fd83c5005100260458cd5001e02e400480b081731a8c00780b918362bb40408ceb1682284c50783950b1a329c1e28cc88173306c5a083950742329c6788cef0d92299a058c2e7158e0342054c197045a07942814099801e2b1a045c4130116026204ec52700bd026e0cb80411735026602f84130fe61ccc36286c91229022e293841300bd005600480152891018600782f68093003c26840459eae045a020c07104a205d40248097013e022c0228041061901160e48061008a10d2020c07102ea065c04b809f011601245cb93a70082375c27d408b80e2149c0388049146e015c17380d280c3270c02b404980fa0c9405a804900e2025c03e806115ea1a8c192808b03420e741bd406180fa0c945bc807d064a01c404c86c300fe53642de8061013610b4a6087e9079624eca918ab5021a04b204dc24d19c21f8c6e1893b11fe3364417810d023e03cc648409980e2149c038809712aa01bc19282ed05ba06bc146804b008a026c05a805f04120f2c04c80498092309204cc6c307720d44a608f3307ea188467040499a2a0e7466e401b80e206d40db83210092025c03e8449094e4efca11822f013e4e4421a85a90b5616b4035809928b20d5c6e3801a8133025c04c85071b8e09ac3fc86bb0fbe150c27d4099818a2a2c1ac4023875e008a00dc173094e4efc00d806b0b562234164850681130754618401f816a025c00095eb09ea000c2d580dd0c6e007c11180b90c9e01c200fc0b5012e18dc06e801f00ce16ba00fc0b501ba57ac2d584f30002012c049807d012e255436184b500e2193c57e806f0efe007a042c3d9183901f62938071812e028a031ccd7073a33f2030c3e71119017e9b08c1a805b05d4016405b84be3f0c23492ce80ab173c5674051a7262a3429540298d460c5c5098a0f01ee2bb2013c04b0161005e5318bfd0139003e00780fb00ad003e00b800f208a0a4200bc097004e014401480fb002e135c03e84bb012e55dc04c8cdd0fce1054447892f19d64534642872d01ad01460288c2b00aa03ec671405580fa0e6c5a840518052020460489051126381c07d8c1919ae020460488ff125e025c01393af0cd245343ba402980a201f401480f1012e2d52028c05100be0924097807d005203c4129805500b5017e028812f00fa00a4078825300aa03ec00b807d012e009c7368c53190a091c06b800d0131016e07d8017012e009c736900129822aac3da858718950146078805080ab0f9c0e4956e80a301f4590400fa08a2e8c00780510e0e025c37d827b022101463f5904517460a3c3b5874f001e04cc5d18017012e1bec39a933b0192030402d95ba801f01443838ba3001e4114147801709ca0ee41e587aa80a309b482287eb17461c1c00b807d012e299c028947509561cc406e84271016078408184bd07960fcc1f48653144617a409983310ede1044523816f02ae18040dd801700fa025c0138351010209bc34c405182661fac28a8a670fd61c1ca3a8a2f00a20fa411d400fa08a003c5338382801f2e8c147876b026614648228017012e003c37d933b00e21b9cadd400f974614641478769208a025c0f0894d08ee18c41e583f300fa005c097800f0262017c5d78077056603bc92180552249017e1a880ef00ee192c159903b00ab128490e405187e628ba01ad45102223d72019c16b23d5003e00b803300fa003c01284f30a5628ac06580a9284604c427a80351ad206ac0788080806b13a404b800d16aa053c8f3931f21fa182c98a4033820a0b9400b807d0a3203344ad400f89e6003a00bc523010900560ba8008802748c4921849b2249003e0098a1f09ea00040129423273a13a4090800f0106015487a82b5211d003e9ce80150bce13bc007849900aa43a2009d423004a005c50f84f5002a000c00085e709d24e74009932700a200cc9229249006a44aa028d1072316462401ac49909de036a019c1a7066e00cc891923b244a1e4c15c846700c100ce19b81a70c1605dc920852d0a5e15c49194017856613a400b84f5002a000401a83cd006603a201ac01700a200d4012932080a3009498940358d9e176400b84f5023a259413a877910ba249c37b8741006a479408a81a72b8100d62f386bf099d005e01a8a1f09ea000c30882b700be13a400b80512739017e27a8003000213a42e7805f023a09d43a4885f10ba2164363892710061ebc09391c90d16455a02fc0630b9e0adc08e8089034e4bc42338790802f4bdc00b806280a3014430591cb08ce017a028c05100be4baa074c0e909320a048b540e9a61e475c094930081b748dc917860b2309036604f8435045e075a06ac3230b7503466498ceb16822bb467880f3049252544a540cd8a56000c74c40c78a4602fa05ec74908ce419a05cc22b2a1902ce658846d01790286268863703f5023e0478d932181023e2328469252d02366128b21182630ac0478c1a80f7000403d40718cba0ef2029c05324960c84933848f264a0abc024939100e24bf40468ed908c6306a046c053094e) (ReplayFast.packedGroup 6 0x7e2588014801f0054005801f0042003c00c83cb097e0d443fc801705ce001420b8b71007a2ac46ec4021803e005400580010d8612c4056401f8796005425f800b00021b0c00d801f096200b427a84f31ba200d41dc83250119007e00d80152846002c84084bf0d36000401686cb003e168417380e4803f13cc10680cc8037024ca11800b00021b0c00d808309ea007a00dc01501260034258801a803f35a425186890065006e00580011836028c185401581ba148c06e852501ba0044397400f80021b0c03b83f48017003c05a80dd0d3601f4020800b0096011c00d8095295201fc000801505ce1fe46e38005146e567c1f084a906b600ac0368020802b003c05a807d0082005466e807f19c2013404381f4802b01fc02080b500fa003c00a801f073a008200fc7e9016a00bc03f80810076157c061401580fa02d468a839d1849003e03e80b50082002c023801b1bb2001466b8aa3002a53040074015879611cc812400f9b520e74637400b8d924e44037801b295201fc00086a3003e02d406e869b00161b2c03e801505ce005c6e3825b000a01a4040800f07c200840368a1b004d008661480a300a207d4612400f803639ac04a8ecd001e0c44246860d05ea00fa00ad391016a0374005806b29520054044864e802b4e44035806f012d002e34d8066800308040058bdb000200440104001800200643658bdb002a008c17392e914fe0b1c12a838b03fe08e45ce88670a55008e5ed80218e5e026c5bc401da09e126c8464005803a01240118021003a02cc35180170ff20374173869b0052096c0cb809b0372371c0548bdb0036025400f8b7301a6020420f851b000a0dac01883e101fa12d435789630c1a0212018c09b07fa11d42f8808f2ab5001601c825b032e06e406980b329b20f5c00294d714d20d142f9941f21460f3c0138eeb083a01c4731402799f233fc0138a170b1a332a014c01d0ff2008c00480b3006e00a43998757001652a428c870d018a311a014c01d00461fe401b82e7295200c476a800901ba1a6c00b852b1ea61cf402d83d70c1a00a4048403789e629cc06640319e16006429584f31389008e3648049003b00441e38023078a00c40088037014a007201bc0212832008c02c83ed078a083c0188f0b002201d499d8d6106822f6c067800312c6020429294a9031a42045aa86ea804700c4a0c8011008608c41b882610ff61cd40118036808700c407e94a904c2506400887fb00421cd4291863b006e008c1b9837100f200743d680a500ca0b1c1f284e917b602ec045805c806f2b1400e4031818e145c0f094190022008410783ed00b20a6c018819706d252a401b80a10116010c31d8bf308ee027a050d41907da0044291805da9522f6c067863b008626fc88a917720ca069c05b4031a8320fb4107851703c20084018836b0e6600dc008863b17b6033c02e80a1137e07348bb40a1833e1ce202ec0110c76022c0cf804397b602ea01bc4f301f100c602c82dd04c23a2416f851703c200443fd81250f5a0072010c0210e7a06749c98f0b029200c43fd8261283200dc1a1805d01720ec42734031804214640108f0b00620a2c1c5804880630124010819d0e7a371c01b80a0804300c400887f905ce0084295825b00860dfc27a81b509ee05ec36480090cf6003a010c0310e6613dc01040318092506429a85230092149427b84ed0c7613d4a0c8c3b295200c405f8317041e0d0c06780c9039a0fd2064c63b295206344c290fb22064404238843b21b102fe05f80488087078412d94d928b21efc08986e50dda106a014c519019a0c945ed94a9078a3c2c1738ed51572010c6a2828b005101de15c8076808702cc28c80cd090d001e2118043000e126498640c5890e08744b140c18126006205dca570e7202040f4805a816f02dc05d4071856a01c201bc7bd006d014e029910480e3172c18040378f9200da02cc0110e6900be038824f005e0162002c419000902e620c82df021102ce36180488163064c87d402f849600ba007c00f016502be00780d08143003c0504059801e0162052c00f021d028e00782b0813f25545234097801e141a04ac00f013d023e4aa82128117003c3b94087801e2d4a038c00f088d01a6007843480a3003c56b404f801e2b6a026c00f15d500ee0078af4805f003c56a4027801e2bba00dd4a90036039a00ec00f0995005e00b8705002e1c4c00e8969149500761738017003a009c01780d3295100be00b801d004e0fbc3cb819b082e1fb42798019133613dc1038a4a804f005c38283ef146d005e36480170a4e005ca908dfb1b8e0384008825b05ce1b0c54987ed12aa009c06f819708561d6c36985a90b660eb402881b913d63562013c0810ef21b0c04b86a3004e00ec840878f0efe0364017804b138e052a01dcc171852308c61286731825009e3f686c30855005e00b86c30099005e17380170022009c29587ed03321222013c2e7004e0fc420b80170d862a4c3f6809709ce241c0518018804f1b0c3d540178d861eac36187ed0856508c00b82e71526025c20b83f10022009c5ad81110a56139c06f857b210200ec609402796d63a8c0eb8026802f13d43618017009b0fbc3d5401780e21b0c71487ed085651443d583f10022005c0778d69183900560268ae300820052026c097009a0104075404d8796)) (q (ReplayFast.packedGroup 3 0x126c2c292e6802b002c00080150bf2456200ac93f10b2200c00086a300e2015431380bd22b9003e005800900021b0c35181b3004a3c64a11800f12de173c00684f309ea03d4993893f10ae217c42d9365104e247c00a807120ce014c5ee90f0802b00243618001001606cc00180250161003e00086c3003a4252004c6c90012003c03d801b0013003c004800b0032007c02280150d8628d4000873900321a8c17689d900ae0b3423583170c8602ac6f4940f26b63c8c48e93c30ce24ffc1a48a5701aa017a00ac00b003e000439c8a7f010207b402d4009802a003c25f8009002e0b9c6e38099015d0026004809d16cd) (q (ReplayFast.packedGroup 2 0x335c5a18baf16560e6c28e8c69014e013a000c00100121b0c4b180250012000436180072846003c00480010d860ae40068013001e0ae400686c309e6508c686800b000213d499380030d46047449f88591006005431c92f4802b000c279800b2846000427a9327001e0ae43618d0d001a047400a80090d46) (ReplayFast.packedGroup 1 0x10a4600042928003000a0542000c0010091000e03080018012002c00080c1000603740398005183a018c29387008007000425f80110a4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34742 : (runProg 6 (evenMask 217) (s34742,get4 s34742 0) p34742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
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
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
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
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6217 := (m.poolC false [17, 45] [30] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h84 h86 h88 h100 h102 h104 h106 h108 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34742 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3318,Z6608,(R u1 Z3 1)⟩,⟨Z718,(R (R Z4258 u22 22) u86 86),(R Z7198 u110 110),Z718⟩,⟨Z1553,Z5180,Z1553,Z1553⟩,⟨(R u113 Z2622 113),Z5992,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z152,Z3589,Z6748,Z152⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z4556 u100 100) u102 102),Z7465,(R (R Z912 u84 84) u86 86)⟩,⟨Z1897,(R Z5304 u84 84),Z1897,Z1897⟩,⟨(R (R Z2803 u86 86) u102 102),Z6103,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3762,Z6881,(R u79 Z334 79)⟩,⟨Z1251,(R Z4862 u100 100),Z7805,Z1251⟩,⟨Z2204,(R (R Z5394 u22 22) u86 86),Z2204,Z2204⟩,⟨Z2995,Z6223,Z2995,Z2995⟩⟩,⟨⟨(R u106 Z505 106),Z4032,Z7043,(R u106 Z505 106)⟩,⟨(R u28 Z1398 28),(R Z5018 u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5763 u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3188,(R Z6436 u110 110),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3373,Z6666,(R u65 Z27 65)⟩,⟨(R u79 Z743 79),(R (R Z4284 u22 22) u86 86),Z7255,(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5202 u22 22) u84 84) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2667,Z6020,Z2667,Z2667⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3641,Z6776,(R (R Z191 u84 84) u100 100)⟩,⟨(R Z966 u84 84),Z4632,Z7622,(R Z966 u84 84)⟩,⟨Z1943,(R (R Z5327 u22 22) u86 86),Z1943,Z1943⟩,⟨(R u127 Z2852 127),Z6135,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3814,Z6909,(R (R Z379 u24 24) u40 40)⟩,⟨Z1293,(R (R (R Z4921 u22 22) u84 84) u86 86),(R Z7850 u110 110),Z1293⟩,⟨(R u108 Z2278 108),(R Z5422 u102 102),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3025 63),Z6255,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z565,(R Z4088 u102 102),Z7097,Z565⟩,⟨(R u28 Z1414 28),(R Z5059 u84 84),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u49 Z2517 49),(R Z5806 u102 102),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3221,Z6512,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3432,Z6706,(R u1 Z44 1)⟩,⟨(R u15 Z761 15),(R Z4332 u100 100),(R Z7287 u110 110),(R u15 Z761 15)⟩,⟨Z1765,(R (R Z5238 u84 84) u102 102),Z1765,Z1765⟩,⟨(R u49 Z2706 49),Z6043,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3680,Z6815,(R u65 Z232 65)⟩,⟨(R Z1048 u22 22),Z4728,Z7722,(R Z1048 u22 22)⟩,⟨(R u104 Z2065 104),(R (R Z5349 u22 22) u86 86),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u88 Z2900 88),Z6163,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u1 Z424 1),Z3848,Z6986,(R u1 Z424 1)⟩,⟨Z1319,(R (R (R Z4942 u22 22) u86 86) u100 100),Z1319,Z1319⟩,⟨Z2339,(R Z5556 u102 102),Z2339,Z2339⟩,⟨Z3071,Z6291,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z630 15),(R Z4150 u100 100),(R Z7133 u110 110),(R u15 Z630 15)⟩,⟨Z1494,(R (R Z5080 u22 22) u86 86),Z1494,Z1494⟩,⟨(R u113 Z2537 113),Z5865,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3250 127),Z6540,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3496,(R Z6727 u110 110),(R u1 Z92 1)⟩,⟨(R u79 Z794 79),(R Z4432 u100 100),(R Z7392 u110 110),(R u79 Z794 79)⟩,⟨Z1817,(R (R Z5273 u84 84) u100 100),Z1817,Z1817⟩,⟨Z2750,Z6079,Z2750,Z2750⟩⟩,⟨⟨Z275,Z3722,Z6850,Z275⟩,⟨Z1174,(R Z4781 u84 84),Z7766,Z1174⟩,⟨(R u106 Z2110 106),(R (R Z5371 u22 22) u86 86),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2946 113),Z6195,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z483 u42 42),Z3883,(R Z7012 u110 110),(R Z483 u42 42)⟩,⟨Z1341,Z4978,Z1341,Z1341⟩,⟨Z2364,Z5701,Z2364,Z2364⟩,⟨(R u63 Z3138 63),Z6344,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z682,(R Z4200 u84 84),Z7161,Z682⟩,⟨Z1527,Z5144,Z1527,Z1527⟩,⟨(R u113 Z2570 113),Z5958,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3269 63),Z6572,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3324,Z6620,(R u1 Z9 1)⟩,⟨(R Z722 u110 110),(R (R Z4268 u22 22) u86 86),(R Z7223 u110 110),(R Z722 u110 110)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5188,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),Z5998,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z161,Z3613,Z6754,Z161⟩,⟨Z917,(R Z4574 u100 100),(R Z7484 u110 110),Z917⟩,⟨(R Z1919 u102 102),(R Z5311 u84 84),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2808 63),Z6108,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3767,Z6890,(R u79 Z343 79)⟩,⟨Z1262,Z4891,(R Z7813 u110 110),Z1262⟩,⟨(R Z2214 u44 44),(R (R Z5405 u22 22) u86 86),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u106 Z3005 106),Z6227,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z519 15),Z4048,(R Z7049 u110 110),(R u15 Z519 15)⟩,⟨(R u28 Z1402 28),(R Z5027 u102 102),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5776 u100 100),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3195,Z6444,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3380,Z6671,(R u65 Z31 65)⟩,⟨(R u79 Z747 79),(R (R Z4296 u22 22) u86 86),Z7262,(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5206 u22 22) u84 84) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2671,Z6025,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z199 1),Z3647,Z6784,(R u1 Z199 1)⟩,⟨Z973,Z4648,Z7632,Z973⟩,⟨Z1990,(R (R (R Z5331 u22 22) u86 86) u102 102),Z1990,Z1990⟩,⟨(R (R Z2882 u24 24) u40 40),Z6140,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z391 88),Z3826,Z6915,(R u88 Z391 88)⟩,⟨Z1297,(R (R Z4927 u84 84) u100 100),Z1297,Z1297⟩,⟨(R u108 Z2287 108),Z5510,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3036 63),Z6270,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4104,Z7105,(R Z587 u44 44)⟩,⟨Z1465,(R (R Z5064 u84 84) u102 102),Z1465,Z1465⟩,⟨(R u113 Z2525 113),(R Z5812 u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3227 u110 110),(R Z6520 u110 110),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3455,Z6711,(R u65 Z64 65)⟩,⟨(R u15 Z765 15),Z4360,Z7291,(R u15 Z765 15)⟩,⟨Z1783,(R (R Z5258 u84 84) u100 100),Z1783,Z1783⟩,⟨(R u49 Z2717 49),Z6059,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3686,Z6831,(R u65 Z239 65)⟩,⟨(R Z1074 u86 86),Z4738,Z7730,(R Z1074 u86 86)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R (R (R Z5353 u22 22) u86 86) u100 100),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6167,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u65 Z440 65),Z3861,Z6991,(R u65 Z440 65)⟩,⟨Z1323,(R (R Z4947 u22 22) u86 86),Z1323,Z1323⟩,⟨(R Z2343 u110 110),Z5583,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u28 Z3086 28),Z6312,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R u79 Z647 79),Z4168,Z7139,(R u79 Z647 79)⟩,⟨Z1499,(R (R Z5085 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u49 Z2542 49),Z5886,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3254 127),(R Z6554 u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z113,Z3517,Z6731,Z113⟩,⟨(R u49 (R u1 Z831 1) 49),Z4454,Z7415,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1834,(R (R Z5277 u84 84) u102 102),Z1834,Z1834⟩,⟨Z2767,(R Z6087 u110 110),Z2767,Z2767⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3739,Z6857,(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 Z1218 88),(R (R Z4786 u22 22) u86 86),Z7773,(R u88 Z1218 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R (R Z5377 u22 22) u86 86) u100 100),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u113 Z2958 113),Z6200,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z488,(R Z3934 u100 100),(R Z7023 u110 110),Z488⟩,⟨Z1381,Z4986,Z1381,Z1381⟩,⟨(R Z2371 u42 42),(R Z5715 u100 100),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3153 127),Z6406,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z689,(R (R Z4218 u84 84) u102 102),(R Z7169 u110 110),Z689⟩,⟨Z1533,(R Z5151 u100 100),Z1533,Z1533⟩,⟨(R u113 Z2574 113),Z5962,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3274 63),(R Z6587 u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,Z6627,(R u65 Z19 65)⟩,⟨(R u15 Z730 15),(R (R (R Z4274 u22 22) u86 86) u100 100),(R Z7244 u110 110),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5193 u22 22) u84 84) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2647,Z6007,Z2647,Z2647⟩⟩,⟨⟨Z165,Z3618,(R Z6760 u110 110),Z165⟩,⟨Z936,(R Z4592 u102 102),Z7594,Z936⟩,⟨Z1929,(R (R Z5316 u22 22) u86 86),Z1929,Z1929⟩,⟨(R u63 Z2820 63),Z6120,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z353,Z3774,(R Z6897 u110 110),Z353⟩,⟨Z1285,(R (R Z4905 u22 22) u86 86),Z7817,Z1285⟩,⟨(R u108 Z2224 108),(R (R Z5411 u22 22) u86 86),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3009,Z6232,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4058 u22 22) u86 86),Z7057,(R u15 Z531 15)⟩,⟨(R u28 Z1406 28),Z5047,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z5783 u100 100),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3200,Z6448,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3397,(R Z6695 u110 110),(R u1 Z36 1)⟩,⟨(R u79 Z751 79),(R (R Z4304 u22 22) u86 86),(R Z7268 u110 110),(R u79 Z751 79)⟩,⟨Z1724,(R Z5223 u84 84),Z1724,Z1724⟩,⟨Z2684,Z6030,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z207 1),Z3654,Z6790,(R u1 Z207 1)⟩,⟨Z980,Z4692,Z7694,Z980⟩,⟨(R u104 Z2004 104),(R (R Z5338 u22 22) u86 86),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2886,(R Z6154 u110 110),Z2886,Z2886⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3830,Z6929,(R u104 (R u88 Z398 88) 104)⟩,⟨(R u28 Z1301 28),(R Z4933 u84 84),(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨Z2302,(R Z5533 u102 102),Z2302,Z2302⟩,⟨(R u127 Z3050 127),(R Z6279 u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z602,Z4120,Z7120,Z602⟩,⟨Z1479,(R Z5072 u84 84),Z1479,Z1479⟩,⟨(R u113 Z2529 113),Z5825,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3234 63),Z6528,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3464,Z6715,(R u65 Z68 65)⟩,⟨(R u79 Z785 79),Z4376,Z7321,(R u79 Z785 79)⟩,⟨Z1788,(R Z5263 u84 84),Z1788,Z1788⟩,⟨(R u113 Z2731 113),Z6064,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z262,Z3701,Z6838,Z262⟩,⟨Z1142,(R (R Z4752 u22 22) u86 86),Z7739,Z1142⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R (R Z5360 u22 22) u86 86),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u49 Z2921 49),Z6172,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3868,Z6998,(R u65 Z449 65)⟩,⟨Z1333,(R (R Z4951 u22 22) u86 86),Z1333,Z1333⟩,⟨Z2350,(R Z5599 u102 102),Z2350,Z2350⟩,⟨Z3108,Z6328,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z658 79),Z4180,Z7144,(R u79 Z658 79)⟩,⟨Z1504,Z5104,Z1504,Z1504⟩,⟨(R u49 Z2546 49),Z5922,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3258 127),Z6559,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3536,Z6738,(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4468,Z7443,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1873,(R (R Z5283 u84 84) u102 102),Z1873,Z1873⟩,⟨(R Z2777 u22 22),Z6092,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z300,Z3746,Z6862,Z300⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z4795 u22 22) u86 86),Z7786,(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2172 106),(R (R (R Z5381 u22 22) u86 86) u100 100),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z2986 u42 42),Z6210,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z496,(R (R Z3986 u22 22) u86 86),(R Z7031 u110 110),Z496⟩,⟨(R Z1388 u92 92),(R Z5002 u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2401,(R Z5723 u102 102),Z2401,Z2401⟩,⟨(R u127 Z3164 127),Z6412,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z694,(R Z4236 u84 84),Z7177,Z694⟩,⟨Z1542,(R Z5155 u100 100),Z1542,Z1542⟩,⟨Z2593,Z5967,Z2593,Z2593⟩,⟨(R u127 Z3294 127),Z6592,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3355,(R Z6660 u110 110),(R u65 Z23 65)⟩,⟨(R u15 Z737 15),(R (R (R Z4278 u22 22) u86 86) u102 102),Z7248,(R u15 Z737 15)⟩,⟨(R u88 Z1647 88),(R (R (R Z5197 u22 22) u84 84) u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2658,(R Z6015 u110 110),Z2658,Z2658⟩⟩,⟨⟨Z178,Z3633,Z6768,Z178⟩,⟨Z960,(R Z4616 u102 102),Z7604,Z960⟩,⟨Z1933,(R (R Z5321 u22 22) u86 86),Z1933,Z1933⟩,⟨(R u127 Z2837 127),Z6128,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z375 u40 40),Z3797,Z6901,(R Z375 u40 40)⟩,⟨(R u28 Z1289 28),Z4916,Z7840,(R u28 Z1289 28)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z5415 u22 22) u86 86),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3018,Z6244,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z550 79),Z4076,Z7071,(R u79 Z550 79)⟩,⟨(R u28 Z1410 28),Z5053,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u49 Z2511 49),(R Z5792 u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3212,Z6499,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3415,(R Z6700 u110 110),(R u1 Z40 1)⟩,⟨(R u79 Z757 79),(R (R Z4312 u22 22) u86 86),(R Z7279 u110 110),(R u79 Z757 79)⟩,⟨(R Z1736 u42 42),(R Z5230 u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6035,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3665,Z6809,(R u65 Z221 65)⟩,⟨(R u28 Z990 28),Z4708,Z7710,(R u28 Z990 28)⟩,⟨(R u104 Z2010 104),(R (R (R Z5342 u22 22) u86 86) u100 100),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u88 Z2892 88),Z6159,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z414 1),Z3842,Z6961,(R u1 Z414 1)⟩,⟨Z1305,(R (R Z4937 u22 22) u86 86),Z1305,Z1305⟩,⟨Z2313,(R Z5547 u100 100),Z2313,Z2313⟩,⟨(R u127 Z3061 127),Z6286,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4127 u22 22) u86 86),Z7126,(R Z612 u92 92)⟩,⟨Z1483,(R (R Z5076 u22 22) u86 86),Z1483,Z1483⟩,⟨(R u113 Z2533 113),Z5853,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3244 63),Z6535,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨Z88,Z3489,Z6721,Z88⟩,⟨(R u79 Z789 79),Z4392,Z7351,(R u79 Z789 79)⟩,⟨(R Z1812 u100 100),(R Z5267 u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2739 113),Z6070,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3716,Z6845,(R Z270 u22 22)⟩,⟨(R u88 Z1158 88),(R Z4773 u84 84),Z7746,(R u88 Z1158 88)⟩,⟨(R Z2104 u42 42),(R (R Z5365 u22 22) u86 86),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2932 49),Z6184,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z471,Z3878,(R Z7005 u110 110),Z471⟩,⟨(R Z1337 u92 92),(R Z4970 u102 102),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2357,Z5627,Z2357,Z2357⟩,⟨Z3124,Z6338,Z3124,Z3124⟩⟩,⟨⟨Z671,(R (R (R Z4190 u22 22) u84 84) u86 86),Z7150,Z671⟩,⟨Z1512,Z5114,Z1512,Z1512⟩,⟨(R u49 Z2550 49),Z5954,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3265 63),Z6564,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3553,(R Z6744 u110 110),(R u65 Z129 65)⟩,⟨(R Z887 u22 22),Z4508,Z7453,(R Z887 u22 22)⟩,⟨Z1892,(R Z5291 u84 84),Z1892,Z1892⟩,⟨Z2790,Z6098,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z318 15),Z3758,Z6873,(R u15 Z318 15)⟩,⟨Z1235,Z4813,Z7794,Z1235⟩,⟨(R u106 Z2182 106),(R (R (R Z5386 u22 22) u86 86) u102 102),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z2990 u42 42),(R Z6218 u110 110),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4012 u100 100),Z7035,(R u106 Z500 106)⟩,⟨Z1393,Z5010,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5756 u100 100) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3177,Z6426,Z3177,Z3177⟩⟩,⟨⟨Z705,(R Z4248 u84 84),Z7186,Z705⟩,⟨Z1549,(R Z5163 u102 102),Z1549,Z1549⟩,⟨(R u49 Z2597 49),Z5980,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3299 127),Z6598,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3320,(R Z6615 u110 110),(R u1 Z4 1)⟩,⟨(R Z719 u110 110),(R (R Z4260 u22 22) u86 86),Z7200,(R Z719 u110 110)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5182,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2623 113),Z5994,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z158,Z3591,Z6749,Z158⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4560 u100 100),Z7466,(R (R Z913 u84 84) u86 86)⟩,⟨Z1911,(R Z5307 u84 84),Z1911,Z1911⟩,⟨(R (R Z2804 u86 86) u102 102),Z6104,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z335 79),Z3763,Z6882,(R u79 Z335 79)⟩,⟨Z1254,(R Z4870 u102 102),Z7806,Z1254⟩,⟨Z2205,(R (R Z5395 u22 22) u86 86),Z2205,Z2205⟩,⟨(R u106 Z2997 106),Z6224,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z506,Z4036,Z7044,Z506⟩,⟨(R u28 Z1399 28),(R Z5019 u100 100),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2454,(R Z5764 u100 100),Z2454,Z2454⟩,⟨Z3189,Z6438,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3375,Z6667,(R u65 Z28 65)⟩,⟨(R u79 Z744 79),(R (R Z4290 u22 22) u86 86),Z7256,(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5203 u22 22) u84 84) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2668,Z6022,Z2668,Z2668⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3642,Z6777,(R (R Z192 u84 84) u100 100)⟩,⟨(R Z967 u84 84),Z4636,(R Z7627 u110 110),(R Z967 u84 84)⟩,⟨Z1944,(R (R Z5328 u22 22) u86 86),Z1944,Z1944⟩,⟨Z2859,Z6136,Z2859,Z2859⟩⟩,⟨⟨(R u88 Z382 88),Z3816,Z6911,(R u88 Z382 88)⟩,⟨Z1294,(R Z4923 u84 84),(R Z7851 u110 110),Z1294⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5442,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u63 Z3030 63),Z6256,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z567,Z4092,Z7098,Z567⟩,⟨Z1447,(R Z5060 u84 84),Z1447,Z1447⟩,⟨(R u49 Z2518 49),(R Z5807 u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3224 u110 110),(R Z6517 u110 110),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3434,Z6707,(R u1 Z45 1)⟩,⟨(R u15 Z762 15),(R Z4336 u102 102),(R Z7288 u110 110),(R u15 Z762 15)⟩,⟨Z1770,(R Z5244 u84 84),Z1770,Z1770⟩,⟨(R u49 Z2707 49),Z6050,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3682,Z6817,(R u65 Z233 65)⟩,⟨(R Z1070 u86 86),Z4732,(R Z7727 u110 110),(R Z1070 u86 86)⟩,⟨(R u104 Z2066 104),(R (R Z5350 u22 22) u86 86),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6164,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u1 Z426 1),Z3849,(R Z6988 u110 110),(R u1 Z426 1)⟩,⟨Z1320,(R (R (R Z4943 u22 22) u86 86) u102 102),Z1320,Z1320⟩,⟨Z2340,(R Z5558 u102 102),Z2340,Z2340⟩,⟨Z3073,Z6292,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z634 15),(R Z4152 u100 100),Z7134,(R u15 Z634 15)⟩,⟨Z1495,(R (R Z5082 u22 22) u86 86),Z1495,Z1495⟩,⟨(R u113 Z2538 113),Z5868,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3251 127),Z6546,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3498,Z6728,(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4436 u102 102),(R Z7393 u110 110),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1821,(R (R Z5274 u84 84) u100 100),Z1821,Z1821⟩,⟨Z2753,Z6080,Z2753,Z2753⟩⟩,⟨⟨Z284,Z3724,(R Z6852 u110 110),Z284⟩,⟨Z1181,(R Z4782 u84 84),Z7767,Z1181⟩,⟨(R u106 Z2115 106),(R (R Z5372 u22 22) u86 86),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2947 113),Z6196,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z484 u42 42),Z3884,Z7013,(R Z484 u42 42)⟩,⟨(R u28 Z1343 28),Z4979,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2368,Z5704,Z2368,Z2368⟩,⟨(R u63 Z3140 63),Z6346,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z683,(R Z4204 u84 84),Z7162,Z683⟩,⟨Z1529,Z5147,Z1529,Z1529⟩,⟨(R u113 Z2571 113),Z5959,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3270 63),Z6578,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3325,Z6623,(R u1 Z12 1)⟩,⟨(R Z723 u110 110),(R (R Z4270 u22 22) u86 86),Z7224,(R Z723 u110 110)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5189,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2634 113),Z5999,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z162,Z3614,Z6755,Z162⟩,⟨Z922,(R Z4580 u100 100),Z7587,Z922⟩,⟨(R Z1920 u102 102),(R Z5312 u84 84),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2811 63),Z6110,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3769,Z6891,(R u79 Z344 79)⟩,⟨Z1268,Z4893,(R Z7814 u110 110),Z1268⟩,⟨(R u108 Z2217 108),(R (R Z5406 u22 22) u86 86),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3006,Z6228,Z3006,Z3006⟩⟩,⟨⟨(R u15 Z524 15),Z4052,Z7050,(R u15 Z524 15)⟩,⟨(R u28 Z1403 28),(R Z5028 u102 102),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2477 u44 44),(R Z5778 u100 100),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3196,Z6445,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3392,Z6672,(R u65 Z32 65)⟩,⟨(R u79 Z748 79),(R (R Z4298 u22 22) u86 86),Z7263,(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2672,Z6026,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z200 1),Z3649,Z6785,(R u1 Z200 1)⟩,⟨Z974,Z4676,Z7688,Z974⟩,⟨(R Z1999 u40 40),(R (R Z5335 u22 22) u86 86),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6146,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u104 Z392 104),Z3827,Z6916,(R u104 Z392 104)⟩,⟨Z1298,(R (R Z4928 u84 84) u102 102),Z1298,Z1298⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z5512 u102 102),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u63 Z3037 63),Z6271,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z593,Z4106,Z7106,Z593⟩,⟨Z1470,(R Z5069 u84 84),Z1470,Z1470⟩,⟨(R u113 Z2526 113),(R Z5813 u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3228 u110 110),Z6522,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3456,Z6712,(R u65 Z65 65)⟩,⟨(R u15 Z766 15),Z4364,Z7292,(R u15 Z766 15)⟩,⟨Z1785,(R (R Z5259 u84 84) u102 102),Z1785,Z1785⟩,⟨(R u49 Z2718 49),Z6060,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z244,Z3688,(R Z6835 u110 110),Z244⟩,⟨Z1075,Z4740,Z7732,Z1075⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6168,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z441 65),Z3862,Z6992,(R u65 Z441 65)⟩,⟨Z1324,(R (R Z4948 u22 22) u86 86),Z1324,Z1324⟩,⟨(R Z2344 u110 110),(R Z5589 u102 102),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3092 u44 44),Z6314,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z648 79),Z4169,(R Z7141 u110 110),(R u79 Z648 79)⟩,⟨Z1500,(R (R Z5086 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u49 Z2543 49),Z5887,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3255 127),(R Z6555 u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3521,Z6733,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4456,(R Z7419 u110 110),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5279 u84 84) u102 102),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2774,(R Z6088 u110 110),Z2774,Z2774⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3742,(R Z6859 u110 110),(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 Z1228 88),(R (R Z4788 u22 22) u86 86),(R Z7783 u110 110),(R u88 Z1228 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R (R Z5378 u22 22) u86 86) u100 100),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z2965,Z6202,Z2965,Z2965⟩⟩,⟨⟨(R u106 Z489 106),Z3942,Z7024,(R u106 Z489 106)⟩,⟨Z1382,Z4987,Z1382,Z1382⟩,⟨Z2372,(R Z5719 u102 102),Z2372,Z2372⟩,⟨(R u127 Z3154 127),Z6408,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z690,(R (R Z4220 u84 84) u102 102),Z7170,Z690⟩,⟨Z1536,(R Z5152 u100 100),Z1536,Z1536⟩,⟨(R u113 Z2575 113),Z5963,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3291 127),(R Z6588 u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3342,Z6628,(R u65 Z20 65)⟩,⟨(R u15 Z731 15),(R (R (R Z4275 u22 22) u86 86) u100 100),Z7245,(R u15 Z731 15)⟩,⟨Z1606,(R (R (R Z5194 u22 22) u84 84) u86 86),Z1606,Z1606⟩,⟨Z2652,Z6008,Z2652,Z2652⟩⟩,⟨⟨Z166,Z3619,Z6761,Z166⟩,⟨Z938,(R Z4600 u102 102),Z7596,Z938⟩,⟨Z1930,(R (R (R Z5317 u22 22) u86 86) u100 100),Z1930,Z1930⟩,⟨(R u63 Z2824 63),Z6125,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z354,Z3793,Z6898,Z354⟩,⟨Z1286,Z4908,(R Z7837 u110 110),Z1286⟩,⟨Z2235,(R (R Z5412 u22 22) u86 86),Z2235,Z2235⟩,⟨(R u106 Z3010 106),Z6234,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4060 u22 22) u86 86),(R Z7064 u110 110),(R u79 Z539 79)⟩,⟨(R u28 Z1407 28),Z5049,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z5785 u100 100),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3201,Z6494,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3399,(R Z6696 u110 110),(R u1 Z37 1)⟩,⟨(R u79 Z752 79),(R (R Z4306 u22 22) u86 86),Z7269,(R u79 Z752 79)⟩,⟨(R Z1733 u42 42),(R Z5224 u84 84),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2694 u100 100),Z6031,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u1 Z211 1),Z3656,Z6791,(R u1 Z211 1)⟩,⟨(R u28 Z984 28),Z4696,Z7695,(R u28 Z984 28)⟩,⟨(R u104 Z2006 104),(R (R Z5339 u22 22) u86 86),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 Z2888 104),(R Z6155 u110 110),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3831,Z6936,(R u104 (R u88 Z399 88) 104)⟩,⟨(R u28 Z1302 28),(R Z4934 u84 84),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2303,Z5540,Z2303,Z2303⟩,⟨(R u127 Z3051 127),(R Z6280 u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4124 u84 84),Z7122,(R u108 Z604 108)⟩,⟨Z1480,(R (R Z5073 u22 22) u86 86),Z1480,Z1480⟩,⟨(R u113 Z2530 113),Z5827,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3235 63),Z6530,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3465,Z6716,(R u65 Z69 65)⟩,⟨(R u79 Z786 79),Z4380,Z7331,(R u79 Z786 79)⟩,⟨Z1789,(R Z5264 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2732 113),Z6066,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z265,Z3703,Z6839,Z265⟩,⟨(R Z1153 u24 24),Z4757,Z7740,(R Z1153 u24 24)⟩,⟨Z2083,(R (R Z5361 u22 22) u86 86),Z2083,Z2083⟩,⟨(R u49 Z2927 49),Z6174,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3874,Z6999,(R u65 Z450 65)⟩,⟨Z1334,Z4966,Z1334,Z1334⟩,⟨Z2351,Z5606,Z2351,Z2351⟩,⟨(R u108 Z3111 108),(R Z6334 u110 110),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4184,Z7146,(R u79 Z659 79)⟩,⟨Z1506,(R Z5105 u100 100),Z1506,Z1506⟩,⟨(R u49 Z2547 49),Z5930,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3259 127),Z6560,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3540,Z6739,(R u65 Z126 65)⟩,⟨Z864,(R Z4476 u100 100),Z7444,Z864⟩,⟨Z1879,(R (R Z5284 u84 84) u102 102),Z1879,Z1879⟩,⟨(R Z2778 u22 22),Z6094,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u15 Z308 15),Z3747,(R Z6870 u110 110),(R u15 Z308 15)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z4796 u22 22) u86 86),(R Z7791 u110 110),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z2987,Z6211,Z2987,Z2987⟩⟩,⟨⟨Z497,(R (R Z3988 u22 22) u86 86),(R Z7032 u110 110),Z497⟩,⟨(R Z1389 u92 92),(R Z5003 u102 102),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5724 u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3165 127),Z6414,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z695,(R Z4238 u84 84),Z7178,Z695⟩,⟨Z1545,(R Z5156 u100 100),Z1545,Z1545⟩,⟨Z2594,Z5968,Z2594,Z2594⟩,⟨(R u127 Z3295 127),Z6594,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,Z6662,(R u65 Z24 65)⟩,⟨(R u15 Z739 15),(R (R (R Z4279 u22 22) u86 86) u102 102),Z7249,(R u15 Z739 15)⟩,⟨(R Z1655 u92 92),(R (R (R (R Z5198 u22 22) u84 84) u86 86) u100 100),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2664,(R Z6016 u110 110),Z2664,Z2664⟩⟩,⟨⟨(R Z188 u84 84),Z3635,Z6769,(R Z188 u84 84)⟩,⟨Z961,(R Z4617 u102 102),(R Z7608 u110 110),Z961⟩,⟨Z1934,(R (R Z5324 u22 22) u86 86),Z1934,Z1934⟩,⟨(R u127 Z2840 127),Z6130,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3799,Z6906,(R (R Z376 u24 24) u40 40)⟩,⟨(R u28 Z1290 28),Z4917,Z7841,(R u28 Z1290 28)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z5416 u22 22) u86 86),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u63 Z3019 63),Z6250,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4080,Z7074,(R u79 Z555 79)⟩,⟨(R u28 Z1411 28),Z5054,(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R u49 Z2512 49),(R Z5802 u102 102),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3214,Z6500,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3417,Z6702,(R u1 Z41 1)⟩,⟨Z758,Z4316,Z7280,Z758⟩,⟨(R Z1737 u42 42),(R Z5231 u84 84),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6036,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z225 65),Z3666,Z6810,(R u65 Z225 65)⟩,⟨Z1023,Z4716,Z7711,Z1023⟩,⟨(R u104 Z2013 104),(R (R (R Z5343 u22 22) u86 86) u102 102),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6160,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u1 Z415 1),Z3843,Z6970,(R u1 Z415 1)⟩,⟨Z1306,(R (R Z4938 u22 22) u86 86),Z1306,Z1306⟩,⟨Z2318,(R Z5550 u100 100),Z2318,Z2318⟩,⟨(R u127 Z3062 127),Z6287,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z618,(R (R Z4128 u22 22) u86 86),Z7127,Z618⟩,⟨Z1490,(R (R Z5077 u22 22) u86 86),Z1490,Z1490⟩,⟨(R u113 Z2534 113),Z5855,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3247 63),Z6536,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3491,Z6722,(R u1 Z89 1)⟩,⟨(R u79 Z790 79),Z4404,Z7359,(R u79 Z790 79)⟩,⟨(R Z1813 u100 100),(R (R (R Z5268 u84 84) u100 100) u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2743 113),Z6071,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3718,Z6846,(R Z271 u22 22)⟩,⟨(R u88 Z1159 88),(R (R Z4775 u84 84) u102 102),Z7747,(R u88 Z1159 88)⟩,⟨(R Z2105 u42 42),(R (R Z5367 u22 22) u86 86),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2935,Z6190,Z2935,Z2935⟩⟩,⟨⟨Z480,Z3880,Z7006,Z480⟩,⟨(R Z1338 u92 92),Z4974,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2358,Z5643,Z2358,Z2358⟩,⟨(R u63 Z3125 63),Z6339,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z676,(R (R (R Z4191 u22 22) u84 84) u86 86),Z7151,Z676⟩,⟨Z1513,Z5116,Z1513,Z1513⟩,⟨(R u49 Z2551 49),Z5955,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3266 63),Z6566,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3557,Z6745,(R u65 Z130 65)⟩,⟨Z888,Z4524,Z7458,Z888⟩,⟨Z1893,(R Z5298 u84 84),Z1893,Z1893⟩,⟨(R Z2800 u102 102),Z6099,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3759,(R Z6878 u110 110),(R u15 Z320 15)⟩,⟨Z1236,(R Z4817 u102 102),Z7795,Z1236⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R (R Z5387 u22 22) u86 86) u102 102),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z2991 u42 42),(R Z6219 u110 110),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4016 u102 102),Z7036,(R u106 Z501 106)⟩,⟨(R u28 Z1395 28),Z5011,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5757 u100 100) u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3182,Z6428,Z3182,Z3182⟩⟩,⟨⟨Z708,(R Z4252 u84 84),Z7191,Z708⟩,⟨(R Z1550 u86 86),(R Z5164 u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2598 49),Z5988,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3300 127),Z6599,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3321,(R Z6616 u110 110),(R u1 Z5 1)⟩,⟨(R Z720 u110 110),(R (R Z4262 u22 22) u86 86),Z7216,(R Z720 u110 110)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5183,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),Z5995,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z159,Z3595,Z6751,Z159⟩,⟨(R Z914 u84 84),(R Z4568 u100 100),Z7467,(R Z914 u84 84)⟩,⟨Z1912,(R Z5309 u84 84),Z1912,Z1912⟩,⟨(R (R Z2805 u86 86) u102 102),Z6106,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3764,Z6883,(R u79 Z340 79)⟩,⟨Z1259,(R Z4872 u102 102),Z7807,Z1259⟩,⟨(R Z2210 u44 44),(R (R Z5396 u22 22) u86 86),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u106 Z3003 106),Z6225,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z512,Z4040,Z7045,Z512⟩,⟨(R u28 Z1400 28),(R Z5024 u102 102),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2470,(R Z5774 u100 100),Z2470,Z2470⟩,⟨Z3191,Z6440,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3376,Z6668,(R u65 Z29 65)⟩,⟨(R u79 Z745 79),(R (R Z4292 u22 22) u86 86),Z7259,(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5204 u22 22) u84 84) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2669,Z6023,Z2669,Z2669⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3644,Z6778,(R (R Z193 u84 84) u100 100)⟩,⟨Z969,Z4640,(R Z7629 u110 110),Z969⟩,⟨Z1977,(R (R Z5329 u22 22) u86 86),Z1977,Z1977⟩,⟨Z2860,Z6138,Z2860,Z2860⟩⟩,⟨⟨(R u88 Z385 88),Z3817,(R Z6913 u110 110),(R u88 Z385 88)⟩,⟨Z1295,(R Z4924 u84 84),Z7852,Z1295⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5463,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u63 Z3031 63),Z6260,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z576,Z4098,(R Z7103 u110 110),Z576⟩,⟨Z1452,(R Z5062 u84 84),Z1452,Z1452⟩,⟨(R u49 Z2520 49),(R Z5810 u102 102),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3225,(R Z6518 u110 110),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3451,Z6708,(R u65 Z62 65)⟩,⟨(R u15 Z763 15),Z4340,(R Z7289 u110 110),(R u15 Z763 15)⟩,⟨Z1773,(R Z5245 u84 84),Z1773,Z1773⟩,⟨(R u49 Z2712 49),Z6052,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3683,Z6829,(R u65 Z237 65)⟩,⟨(R Z1071 u86 86),(R Z4734 u84 84),(R Z7728 u110 110),(R Z1071 u86 86)⟩,⟨(R u104 Z2076 104),(R (R Z5351 u22 22) u86 86),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 Z2902 104),Z6165,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z434 65),Z3854,Z6989,(R u65 Z434 65)⟩,⟨Z1321,(R (R Z4944 u22 22) u86 86),Z1321,Z1321⟩,⟨Z2341,Z5561,Z2341,Z2341⟩,⟨(R u28 Z3080 28),Z6310,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4156 u102 102),Z7135,(R u79 Z645 79)⟩,⟨Z1496,(R (R Z5083 u22 22) u86 86),Z1496,Z1496⟩,⟨(R u113 Z2540 113),Z5871,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3252 127),Z6547,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3503,Z6729,(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4448,Z7395,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1822,(R (R Z5275 u84 84) u100 100),Z1822,Z1822⟩,⟨Z2756,(R Z6085 u110 110),Z2756,Z2756⟩⟩,⟨⟨(R Z294 u86 86),Z3733,Z6854,(R Z294 u86 86)⟩,⟨(R u88 Z1216 88),(R Z4783 u84 84),Z7768,(R u88 Z1216 88)⟩,⟨(R u106 Z2116 106),(R (R (R (R Z5373 u22 22) u86 86) u100 100) u102 102),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2953 113),Z6198,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z485 u42 42),Z3885,Z7014,(R Z485 u42 42)⟩,⟨Z1355,Z4980,Z1355,Z1355⟩,⟨(R Z2369 u42 42),(R (R Z5708 u100 100) u102 102),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3151 127),Z6347,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z686,(R Z4208 u84 84),(R Z7167 u110 110),Z686⟩,⟨Z1530,(R (R Z5148 u100 100) u102 102),Z1530,Z1530⟩,⟨(R u113 Z2572 113),Z5960,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3272 63),Z6579,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3326,Z6624,(R u1 Z15 1)⟩,⟨(R u15 Z727 15),(R (R Z4272 u22 22) u86 86),Z7226,(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5190,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),Z6000,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z163,Z3615,Z6756,Z163⟩,⟨Z934,(R Z4584 u100 100),Z7588,Z934⟩,⟨(R Z1922 u102 102),(R (R Z5313 u22 22) u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2814 63),Z6112,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3771,Z6893,(R u79 Z346 79)⟩,⟨Z1282,Z4894,Z7815,Z1282⟩,⟨(R u108 Z2218 108),(R (R Z5408 u22 22) u86 86),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u106 Z3007 106),Z6230,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4054 u84 84),Z7051,(R u15 Z525 15)⟩,⟨(R u28 Z1404 28),Z5030,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2478 u40 40),(R Z5779 u100 100),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3197,Z6446,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3394,(R Z6691 u110 110),(R u65 Z34 65)⟩,⟨(R u79 Z749 79),(R (R Z4300 u22 22) u86 86),Z7264,(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5221 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2673,Z6027,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z201 1),Z3651,Z6787,(R u1 Z201 1)⟩,⟨(R u28 Z978 28),Z4684,Z7689,(R u28 Z978 28)⟩,⟨(R Z2001 u40 40),(R (R Z5336 u22 22) u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6147,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z393 88),Z3828,Z6921,(R u88 Z393 88)⟩,⟨(R u28 Z1299 28),(R Z4929 u84 84),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2295,Z5519,Z2295,Z2295⟩,⟨(R u127 Z3045 127),Z6272,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4112,Z7118,(R u108 Z595 108)⟩,⟨Z1471,(R Z5070 u84 84),Z1471,Z1471⟩,⟨(R u113 Z2527 113),(R Z5816 u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3229 u110 110),Z6524,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3458,Z6713,(R u65 Z66 65)⟩,⟨(R u15 Z767 15),Z4368,Z7296,(R u15 Z767 15)⟩,⟨Z1786,(R Z5260 u84 84),Z1786,Z1786⟩,⟨(R u49 Z2719 49),Z6062,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z247,Z3697,Z6836,Z247⟩,⟨Z1129,Z4749,Z7733,Z1129⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5355 u22 22) u86 86),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2912,Z6170,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z446 65),Z3863,Z6993,(R u65 Z446 65)⟩,⟨Z1331,(R (R Z4949 u22 22) u86 86),Z1331,Z1331⟩,⟨(R Z2345 u110 110),Z5596,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3099,Z6316,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z656 79),Z4172,Z7142,(R u79 Z656 79)⟩,⟨Z1501,(R (R Z5087 u22 22) u86 86),Z1501,Z1501⟩,⟨(R u49 Z2544 49),Z5914,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3256 127),(R Z6556 u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3524,Z6735,(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4460,Z7422,(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5280 u84 84) u102 102),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R Z2775 u22 22),Z6090,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3743,Z6860,(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R (R Z4789 u22 22) u86 86) u100 100),Z7784,(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R (R Z5379 u22 22) u86 86) u100 100),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z2969,Z6203,Z2969,Z2969⟩⟩,⟨⟨(R u106 Z492 106),Z3980,Z7025,(R u106 Z492 106)⟩,⟨Z1383,Z4989,Z1383,Z1383⟩,⟨(R Z2373 u42 42),(R Z5720 u102 102),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3162 127),Z6410,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z691,(R Z4224 u84 84),Z7171,Z691⟩,⟨Z1538,(R Z5153 u100 100),Z1538,Z1538⟩,⟨(R u113 Z2576 113),Z5964,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3292 127),Z6590,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3345,(R Z6658 u110 110),(R u65 Z21 65)⟩,⟨(R u15 Z732 15),(R (R (R Z4276 u22 22) u86 86) u100 100),Z7246,(R u15 Z732 15)⟩,⟨(R Z1630 u24 24),(R (R (R Z5195 u22 22) u84 84) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2655,(R Z6013 u110 110),Z2655,Z2655⟩⟩,⟨⟨Z167,Z3620,Z6762,Z167⟩,⟨Z940,(R Z4606 u102 102),(R Z7601 u110 110),Z940⟩,⟨Z1931,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1931,Z1931⟩,⟨(R u63 Z2826 63),Z6126,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z364,Z3794,Z6899,Z364⟩,⟨Z1287,Z4910,(R Z7838 u110 110),Z1287⟩,⟨Z2241,(R (R Z5413 u22 22) u86 86),Z2241,Z2241⟩,⟨(R u106 Z3011 106),Z6236,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z543 79),Z4068,Z7066,(R u79 Z543 79)⟩,⟨(R u28 Z1408 28),Z5050,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u49 Z2509 49),(R Z5790 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3208,Z6495,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3412,(R Z6698 u110 110),(R u1 Z38 1)⟩,⟨(R u79 Z753 79),(R (R Z4308 u22 22) u86 86),Z7270,(R u79 Z753 79)⟩,⟨(R Z1734 u42 42),(R (R Z5225 u84 84) u100 100),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2695 u84 84),Z6032,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u1 Z212 1),Z3661,Z6792,(R u1 Z212 1)⟩,⟨(R u28 Z985 28),Z4700,Z7702,(R u28 Z985 28)⟩,⟨(R u104 Z2007 104),(R (R Z5340 u22 22) u86 86),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u88 Z2889 88),(R Z6156 u110 110),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z406,Z3832,Z6938,Z406⟩,⟨(R u28 Z1303 28),(R Z4935 u84 84),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨Z2304,(R (R Z5542 u100 100) u102 102),Z2304,Z2304⟩,⟨(R u127 Z3056 127),Z6282,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4125 u22 22) u86 86),(R Z7124 u110 110),(R u108 Z606 108)⟩,⟨Z1481,(R (R Z5074 u22 22) u86 86),Z1481,Z1481⟩,⟨(R u113 Z2531 113),Z5828,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3238 63),Z6532,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3467,Z6718,(R u65 Z70 65)⟩,⟨(R u79 Z787 79),(R Z4384 u100 100),(R Z7349 u110 110),(R u79 Z787 79)⟩,⟨Z1791,(R Z5265 u84 84),Z1791,Z1791⟩,⟨(R u113 Z2733 113),Z6067,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3704,Z6840,(R Z268 u22 22)⟩,⟨(R Z1154 u24 24),Z4764,(R Z7744 u110 110),(R Z1154 u24 24)⟩,⟨Z2095,(R (R (R Z5363 u22 22) u86 86) u100 100),Z2095,Z2095⟩,⟨(R u49 Z2929 49),Z6176,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3875,Z7000,(R u65 Z452 65)⟩,⟨(R Z1335 u92 92),Z4968,(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2352,(R Z5615 u100 100),Z2352,Z2352⟩,⟨(R u108 Z3114 108),(R Z6335 u110 110),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z660 79),Z4188,(R Z7148 u110 110),(R u79 Z660 79)⟩,⟨Z1507,(R Z5106 u102 102),Z1507,Z1507⟩,⟨(R u49 Z2548 49),(R Z5938 u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3261 127),Z6562,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3542,Z6740,(R u65 Z127 65)⟩,⟨(R Z885 u22 22),Z4496,Z7445,(R Z885 u22 22)⟩,⟨Z1880,(R Z5287 u84 84),Z1880,Z1880⟩,⟨(R Z2779 u22 22),Z6095,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u15 Z309 15),Z3749,Z6871,(R u15 Z309 15)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z4797 u22 22) u86 86),(R Z7792 u110 110),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R (R Z5384 u22 22) u86 86) u102 102),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z2988 u42 42),Z6212,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u106 Z498 106),Z3996,(R Z7033 u110 110),(R u106 Z498 106)⟩,⟨(R Z1390 u92 92),Z5007,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5746,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3166 127),Z6416,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z702,(R Z4240 u84 84),(R Z7184 u110 110),Z702⟩,⟨(R Z1547 u86 86),(R Z5160 u102 102),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u49 Z2595 49),Z5970,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3297 127),Z6595,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,Z6663,(R u65 Z25 65)⟩,⟨(R u15 Z741 15),(R (R (R Z4280 u22 22) u86 86) u102 102),(R Z7253 u110 110),(R u15 Z741 15)⟩,⟨Z1659,(R (R (R (R Z5199 u22 22) u84 84) u86 86) u102 102),Z1659,Z1659⟩,⟨Z2665,Z6018,Z2665,Z2665⟩⟩,⟨⟨(R Z189 u100 100),Z3637,Z6773,(R Z189 u100 100)⟩,⟨(R Z964 u84 84),(R Z4620 u102 102),Z7611,(R Z964 u84 84)⟩,⟨Z1941,(R (R Z5325 u22 22) u86 86),Z1941,Z1941⟩,⟨(R u127 Z2841 127),Z6131,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3810,Z6907,(R (R Z377 u24 24) u40 40)⟩,⟨(R u28 Z1291 28),Z4919,Z7842,(R u28 Z1291 28)⟩,⟨(R u108 Z2274 108),(R (R Z5417 u22 22) u86 86),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3023 63),Z6252,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4084 u100 100),Z7080,(R u79 Z557 79)⟩,⟨(R u28 Z1412 28),Z5056,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u49 Z2514 49),(R Z5803 u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3216,Z6504,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3418,Z6703,(R u1 Z42 1)⟩,⟨(R u15 Z759 15),Z4320,Z7281,(R u15 Z759 15)⟩,⟨(R u106 Z1758 106),(R Z5236 u84 84),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6038,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z226 65),Z3668,Z6812,(R u65 Z226 65)⟩,⟨Z1038,Z4720,(R Z7719 u110 110),Z1038⟩,⟨Z2029,(R (R Z5347 u22 22) u86 86),Z2029,Z2029⟩,⟨(R u104 Z2897 104),Z6161,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u1 Z421 1),Z3845,Z6982,(R u1 Z421 1)⟩,⟨Z1307,(R (R Z4939 u22 22) u86 86),Z1307,Z1307⟩,⟨Z2319,(R Z5554 u102 102),Z2319,Z2319⟩,⟨(R u127 Z3063 127),Z6288,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4132,Z7128,(R u15 Z621 15)⟩,⟨Z1491,(R (R (R Z5078 u22 22) u86 86) u100 100),Z1491,Z1491⟩,⟨(R u113 Z2535 113),Z5863,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3248 127),Z6538,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3493,Z6723,(R u1 Z90 1)⟩,⟨(R u79 Z792 79),Z4408,(R Z7373 u110 110),(R u79 Z792 79)⟩,⟨(R Z1814 u100 100),(R (R Z5269 u84 84) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2744 113),Z6072,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3719,Z6847,(R Z272 u22 22)⟩,⟨(R u88 Z1161 88),(R Z4779 u84 84),(R Z7763 u110 110),(R u88 Z1161 88)⟩,⟨(R Z2107 u42 42),(R (R Z5369 u22 22) u86 86),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2940 113),Z6192,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z481 u42 42),Z3881,Z7008,(R Z481 u42 42)⟩,⟨Z1339,Z4975,Z1339,Z1339⟩,⟨Z2362,Z5661,Z2362,Z2362⟩,⟨(R u63 Z3127 63),Z6340,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z677,(R (R (R Z4192 u22 22) u84 84) u86 86),(R Z7159 u110 110),Z677⟩,⟨Z1516,Z5137,Z1516,Z1516⟩,⟨(R u113 Z2568 113),Z5956,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3267 63),Z6567,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z139,Z3559,Z6746,Z139⟩,⟨(R Z889 u22 22),Z4548,Z7462,(R Z889 u22 22)⟩,⟨Z1894,(R Z5300 u84 84),Z1894,Z1894⟩,⟨(R Z2801 u86 86),Z6100,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z328 79),Z3760,(R Z6879 u110 110),(R u79 Z328 79)⟩,⟨Z1239,Z4855,Z7796,Z1239⟩,⟨Z2189,(R (R (R Z5388 u22 22) u86 86) u102 102),Z2189,Z2189⟩,⟨Z2992,(R Z6220 u110 110),Z2992,Z2992⟩⟩,⟨⟨(R u106 Z503 106),Z4020,Z7040,(R u106 Z503 106)⟩,⟨(R u28 Z1396 28),(R (R Z5012 u100 100) u102 102),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5759 u100 100) u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3183,(R Z6434 u110 110),Z3183,Z3183⟩⟩,⟨⟨Z711,(R (R Z4254 u22 22) u86 86),Z7194,Z711⟩,⟨(R Z1551 u86 86),Z5166,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2610 49),Z5990,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3316,Z6600,Z3316,Z3316⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3323,Z6619,(R u1 Z8 1)⟩,⟨(R Z721 u110 110),(R (R Z4266 u22 22) u86 86),Z7218,(R Z721 u110 110)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5186,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),Z5996,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z160,Z3596,Z6753,Z160⟩,⟨(R Z915 u86 86),(R Z4572 u100 100),(R Z7475 u110 110),(R Z915 u86 86)⟩,⟨(R Z1918 u102 102),(R Z5310 u84 84),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2806,Z6107,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z341 79),Z3765,Z6884,(R u79 Z341 79)⟩,⟨Z1260,Z4877,(R Z7812 u110 110),Z1260⟩,⟨(R Z2212 u44 44),(R (R Z5403 u22 22) u86 86),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3004,Z6226,Z3004,Z3004⟩⟩,⟨⟨(R u15 Z518 15),Z4044,Z7047,(R u15 Z518 15)⟩,⟨(R u28 Z1401 28),(R Z5025 u102 102),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5775 u100 100),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3194,Z6442,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3378,Z6670,(R u65 Z30 65)⟩,⟨(R u79 Z746 79),(R (R Z4294 u22 22) u86 86),(R Z7261 u110 110),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5205 u22 22) u84 84) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2670,Z6024,Z2670,Z2670⟩⟩,⟨⟨Z194,Z3645,Z6783,Z194⟩,⟨(R u28 Z972 28),Z4644,Z7631,(R u28 Z972 28)⟩,⟨Z1989,(R (R (R Z5330 u22 22) u86 86) u100 100),Z1989,Z1989⟩,⟨Z2870,Z6139,Z2870,Z2870⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3823,Z6914,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1296,(R Z4926 u84 84),Z1296,Z1296⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5509,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3035 63),Z6264,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u28 Z579 28),Z4100,Z7104,(R u28 Z579 28)⟩,⟨Z1464,(R (R Z5063 u84 84) u100 100),Z1464,Z1464⟩,⟨(R u49 Z2524 49),(R Z5811 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3226 u110 110),(R Z6519 u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3452,Z6710,(R u65 Z63 65)⟩,⟨(R u15 Z764 15),Z4356,Z7290,(R u15 Z764 15)⟩,⟨Z1774,(R (R Z5249 u84 84) u102 102),Z1774,Z1774⟩,⟨(R u49 Z2713 49),Z6058,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3684,Z6830,(R u65 Z238 65)⟩,⟨(R Z1072 u86 86),(R (R Z4735 u22 22) u86 86),(R Z7729 u110 110),(R Z1072 u86 86)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R (R Z5352 u22 22) u86 86),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u88 Z2903 88),Z6166,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z437 65),Z3860,Z6990,(R u65 Z437 65)⟩,⟨Z1322,(R (R Z4946 u22 22) u86 86),Z1322,Z1322⟩,⟨(R Z2342 u110 110),Z5577,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3082,Z6311,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z646 79),Z4160,Z7136,(R u79 Z646 79)⟩,⟨Z1497,(R (R Z5084 u22 22) u86 86),Z1497,Z1497⟩,⟨Z2541,Z5882,Z2541,Z2541⟩,⟨(R u127 Z3253 127),Z6548,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3506,Z6730,(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4452,Z7397,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1828,(R (R Z5276 u84 84) u100 100),Z1828,Z1828⟩,⟨Z2761,(R Z6086 u110 110),Z2761,Z2761⟩⟩,⟨⟨(R Z295 u102 102),Z3735,Z6855,(R Z295 u102 102)⟩,⟨(R u88 Z1217 88),(R (R Z4785 u22 22) u86 86),(R Z7772 u110 110),(R u88 Z1217 88)⟩,⟨Z2135,(R (R (R Z5374 u22 22) u86 86) u100 100),Z2135,Z2135⟩,⟨(R u113 Z2956 113),Z6199,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z486,Z3886,Z7015,Z486⟩,⟨Z1356,(R Z4981 u100 100),Z1356,Z1356⟩,⟨(R Z2370 u42 42),(R Z5713 u100 100),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3152 127),Z6348,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z688,(R (R Z4216 u84 84) u100 100),(R Z7168 u110 110),Z688⟩,⟨Z1532,(R Z5149 u100 100),Z1532,Z1532⟩,⟨(R u113 Z2573 113),Z5961,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3273 63),Z6580,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3327,Z6626,(R u1 Z18 1)⟩,⟨(R u15 Z728 15),(R (R (R Z4273 u22 22) u86 86) u100 100),Z7240,(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5192,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),Z6006,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z164,Z3617,Z6758,Z164⟩,⟨Z935,(R Z4588 u100 100),(R Z7593 u110 110),Z935⟩,⟨Z1923,(R (R Z5315 u22 22) u86 86),Z1923,Z1923⟩,⟨(R u63 Z2815 63),Z6118,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z349,Z3773,Z6895,Z349⟩,⟨Z1283,(R Z4904 u84 84),Z7816,Z1283⟩,⟨(R u108 Z2223 108),(R (R Z5409 u22 22) u86 86),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u106 Z3008 106),Z6231,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4056 u84 84),Z7052,(R u15 Z530 15)⟩,⟨(R u28 Z1405 28),Z5031,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5782 u100 100),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3198,Z6447,Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z35,Z3395,(R Z6692 u110 110),Z35⟩,⟨(R u79 Z750 79),(R (R Z4302 u22 22) u86 86),Z7266,(R u79 Z750 79)⟩,⟨Z1712,(R Z5222 u84 84),Z1712,Z1712⟩,⟨Z2678,Z6028,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z206 1),Z3652,(R Z6789 u110 110),(R u1 Z206 1)⟩,⟨(R u28 Z979 28),Z4688,(R Z7693 u110 110),(R u28 Z979 28)⟩,⟨(R Z2002 u40 40),(R (R Z5337 u22 22) u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6148,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3829,(R Z6928 u110 110),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u28 Z1300 28),(R Z4932 u84 84),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2300,(R Z5532 u100 100),Z2300,Z2300⟩,⟨(R u127 Z3049 127),(R Z6278 u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4116,Z7119,(R u108 Z600 108)⟩,⟨Z1478,(R Z5071 u84 84),Z1478,Z1478⟩,⟨(R u113 Z2528 113),Z5824,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3233 63),Z6526,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3460,Z6714,(R u65 Z67 65)⟩,⟨(R u15 Z768 15),Z4372,Z7299,(R u15 Z768 15)⟩,⟨Z1787,(R Z5262 u84 84),Z1787,Z1787⟩,⟨(R u113 Z2727 113),Z6063,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z256,Z3699,Z6837,Z256⟩,⟨Z1141,(R Z4751 u84 84),(R Z7737 u110 110),Z1141⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R Z5359 u22 22) u86 86),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u49 Z2920 49),Z6171,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3866,(R Z6997 u110 110),(R u65 Z447 65)⟩,⟨Z1332,(R (R Z4950 u22 22) u86 86),Z1332,Z1332⟩,⟨Z2347,(R Z5598 u100 100),Z2347,Z2347⟩,⟨(R u108 Z3105 108),Z6326,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4176,Z7143,(R u79 Z657 79)⟩,⟨Z1503,Z5102,Z1503,Z1503⟩,⟨(R u49 Z2545 49),Z5915,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3257 127),Z6558,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3525,Z6737,(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4464,Z7436,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,(R (R Z5281 u84 84) u102 102),Z1871,Z1871⟩,⟨(R Z2776 u22 22),Z6091,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3745,Z6861,(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R (R Z4790 u22 22) u86 86) u102 102),Z7785,(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u106 Z2170 106),(R (R (R Z5380 u22 22) u86 86) u100 100),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2978,Z6204,Z2978,Z2978⟩⟩,⟨⟨(R u106 Z495 106),(R Z3984 u84 84),Z7026,(R u106 Z495 106)⟩,⟨Z1387,Z4990,Z1387,Z1387⟩,⟨(R Z2374 u42 42),(R Z5721 u102 102),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u127 Z3163 127),Z6411,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z692,(R Z4232 u84 84),Z7172,Z692⟩,⟨Z1539,(R Z5154 u100 100),Z1539,Z1539⟩,⟨(R u113 Z2577 113),Z5966,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3293 127),Z6591,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,(R Z6659 u110 110),(R u65 Z22 65)⟩,⟨(R u15 Z735 15),(R (R (R Z4277 u22 22) u86 86) u102 102),Z7247,(R u15 Z735 15)⟩,⟨(R u88 Z1646 88),(R (R (R Z5196 u22 22) u84 84) u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2657,(R Z6014 u110 110),Z2657,Z2657⟩⟩,⟨⟨Z172,Z3632,Z6763,Z172⟩,⟨Z941,(R Z4608 u102 102),Z7602,Z941⟩,⟨Z1932,(R (R Z5319 u22 22) u86 86),Z1932,Z1932⟩,⟨(R u127 Z2834 127),Z6127,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3795,Z6900,(R Z374 u24 24)⟩,⟨Z1288,(R Z4912 u102 102),(R Z7839 u110 110),Z1288⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R Z5414 u22 22) u86 86),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3013,Z6242,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z544 79),Z4072,Z7067,(R u79 Z544 79)⟩,⟨(R u28 Z1409 28),Z5052,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u49 Z2510 49),(R Z5791 u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3210,Z6496,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3413,(R Z6699 u110 110),(R u1 Z39 1)⟩,⟨(R u79 Z754 79),(R (R Z4310 u22 22) u86 86),Z7271,(R u79 Z754 79)⟩,⟨Z1735,(R (R Z5226 u84 84) u102 102),Z1735,Z1735⟩,⟨(R (R Z2696 u84 84) u100 100),Z6034,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3663,Z6808,(R u1 Z213 1)⟩,⟨Z986,Z4704,(R Z7708 u110 110),Z986⟩,⟨(R u104 Z2009 104),(R (R Z5341 u22 22) u86 86),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 Z2891 104),Z6158,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u1 Z411 1),Z3837,Z6960,(R u1 Z411 1)⟩,⟨(R u28 Z1304 28),(R Z4936 u84 84),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2312,(R Z5546 u100 100),Z2312,Z2312⟩,⟨(R u127 Z3057 127),Z6283,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4126 u22 22) u86 86),Z7125,(R u108 Z609 108)⟩,⟨Z1482,(R (R Z5075 u22 22) u86 86),Z1482,Z1482⟩,⟨(R u113 Z2532 113),Z5830,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3241 63),Z6534,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,Z6720,(R u65 Z71 65)⟩,⟨(R u79 Z788 79),(R Z4388 u102 102),Z7350,(R u79 Z788 79)⟩,⟨Z1809,(R Z5266 u84 84),Z1809,Z1809⟩,⟨(R u113 Z2738 113),Z6068,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z269,Z3706,(R Z6844 u110 110),Z269⟩,⟨(R u88 Z1156 88),(R (R (R Z4768 u22 22) u84 84) u86 86),Z7745,(R u88 Z1156 88)⟩,⟨Z2096,(R (R (R Z5364 u22 22) u86 86) u102 102),Z2096,Z2096⟩,⟨(R u49 Z2930 49),Z6182,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z459,Z3876,Z7003,Z459⟩,⟨(R Z1336 u92 92),(R Z4969 u100 100),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2356,(R Z5623 u102 102),Z2356,Z2356⟩,⟨(R Z3119 u92 92),(R Z6336 u110 110),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z669,(R (R (R Z4189 u22 22) u84 84) u86 86),Z7149,Z669⟩,⟨Z1510,Z5109,Z1510,Z1510⟩,⟨(R u49 Z2549 49),Z5946,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3263 127),Z6563,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3543,Z6742,(R u65 Z128 65)⟩,⟨(R Z886 u22 22),Z4504,Z7450,(R Z886 u22 22)⟩,⟨Z1885,(R Z5289 u84 84),Z1885,Z1885⟩,⟨Z2781,Z6096,Z2781,Z2781⟩⟩,⟨⟨(R u15 Z317 15),Z3756,Z6872,(R u15 Z317 15)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z4798 u22 22) u86 86),(R Z7793 u110 110),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R Z2989 u42 42),(R Z6217 u110 110),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z499,Z4000,Z7034,Z499⟩,⟨(R Z1392 u92 92),Z5008,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5755 u100 100) u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3175,Z6420,Z3175,Z3175⟩⟩,⟨⟨Z703,(R Z4244 u84 84),Z7185,Z703⟩,⟨(R Z1548 u86 86),(R Z5161 u102 102),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u49 Z2596 49),Z5978,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3298 127),Z6596,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,Z6664,(R u65 Z26 65)⟩,⟨(R u79 Z742 79),(R (R Z4282 u22 22) u86 86),Z7254,(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5200 u22 22) u84 84) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2666,Z6019,Z2666,Z2666⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3639,(R Z6775 u110 110),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z965 u84 84),Z4628,(R Z7619 u110 110),(R Z965 u84 84)⟩,⟨Z1942,(R (R Z5326 u22 22) u86 86),Z1942,Z1942⟩,⟨(R u127 Z2846 127),Z6132,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3813,Z6908,(R (R Z378 u24 24) u40 40)⟩,⟨(R u28 Z1292 28),Z4920,(R Z7849 u110 110),(R u28 Z1292 28)⟩,⟨(R u108 Z2275 108),Z5419,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3024 63),Z6254,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z562,(R Z4086 u102 102),Z7081,Z562⟩,⟨(R u28 Z1413 28),(R (R (R Z5057 u22 22) u84 84) u86 86),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u49 Z2515 49),(R Z5804 u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3218,Z6510,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3420,Z6704,(R u1 Z43 1)⟩,⟨(R u15 Z760 15),Z4324,Z7282,(R u15 Z760 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5237 u84 84) u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2700,Z6040,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z227 65),Z3670,(R Z6814 u110 110),(R u65 Z227 65)⟩,⟨(R Z1046 u22 22),Z4724,Z7721,(R Z1046 u22 22)⟩,⟨(R u104 Z2064 104),(R (R Z5348 u22 22) u86 86),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u88 Z2898 88),Z6162,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u1 Z423 1),Z3847,Z6984,(R u1 Z423 1)⟩,⟨Z1308,(R (R Z4941 u22 22) u86 86),Z1308,Z1308⟩,⟨Z2338,(R Z5555 u102 102),Z2338,Z2338⟩,⟨Z3068,Z6290,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z622 15),Z4136,Z7129,(R u15 Z622 15)⟩,⟨Z1493,(R (R (R Z5079 u22 22) u86 86) u102 102),Z1493,Z1493⟩,⟨(R u113 Z2536 113),Z5864,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3249 127),Z6539,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3495,Z6725,(R u1 Z91 1)⟩,⟨(R u79 Z793 79),Z4412,Z7386,(R u79 Z793 79)⟩,⟨(R Z1815 u100 100),(R (R Z5272 u84 84) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2745 113),Z6078,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3721,Z6848,(R Z273 u22 22)⟩,⟨(R u88 Z1162 88),(R Z4780 u84 84),(R Z7764 u110 110),(R u88 Z1162 88)⟩,⟨(R Z2108 u42 42),(R (R Z5370 u22 22) u86 86),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2943 113),Z6194,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z482 u42 42),Z3882,Z7010,(R Z482 u42 42)⟩,⟨(R Z1340 u92 92),Z4977,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2363,(R (R Z5663 u100 100) u102 102),Z2363,Z2363⟩,⟨(R u63 Z3128 63),Z6343,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z680,(R Z4196 u84 84),Z7160,Z680⟩,⟨Z1519,(R Z5139 u102 102),Z1519,Z1519⟩,⟨(R u113 Z2569 113),Z5957,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3268 63),Z6568,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z141,Z3560,Z6747,Z141⟩,⟨(R (R Z911 u84 84) u86 86),(R (R Z4553 u100 100) u102 102),(R Z7464 u110 110),(R (R Z911 u84 84) u86 86)⟩,⟨Z1896,(R Z5302 u84 84),Z1896,Z1896⟩,⟨(R (R Z2802 u86 86) u102 102),Z6102,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3761,(R Z6880 u110 110),(R u79 Z331 79)⟩,⟨Z1242,Z4857,(R Z7804 u110 110),Z1242⟩,⟨Z2203,(R (R (R Z5389 u22 22) u86 86) u102 102),Z2203,Z2203⟩,⟨(R u106 Z2994 106),Z6222,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u106 Z504 106),Z4028,Z7042,(R u106 Z504 106)⟩,⟨(R u28 Z1397 28),(R Z5017 u100 100),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5762 u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3185,(R Z6435 u110 110),Z3185,Z3185⟩⟩,⟨⟨Z714,(R (R Z4256 u22 22) u86 86),Z7196,Z714⟩,⟨(R Z1552 u86 86),Z5167,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u113 Z2621 113),Z5991,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3317,Z6607,Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34742 ok34742)
