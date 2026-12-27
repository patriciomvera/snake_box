import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s37151 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 882786895388786708) (lf 57349)) (node (lf 1315106070263537698) (lf 117660831318102) (lf 8117450201319434911804) (lf 1315106070263537698)) (node (lf 15906611397) (lf 963870381587300406) (lf 15906611397) (lf 15906611397)) (node (lf 16980484325) (lf 891817740988891178) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624254603) (lf 3244397) (lf 103358119854116) (lf 13624254603)) (node (lf 64325255864371) (lf 1116992771199516688) (lf 9003002010946742485066) (lf 64325255864371)) (node (lf 7852499033) (lf 981894677446475848) (lf 7852499033) (lf 7852499033)) (node (lf 16712130803) (lf 891817742196850748) (lf 16712130803) (lf 16712130803))) (node (node (lf 6641530511650192507012) (lf 10939662352) (lf 990910671452045348) (lf 6641530511650192507012)) (node (lf 67623924883483) (lf 927825091357048856) (lf 67623924883483) (lf 67623924883483)) (node (lf 1794139) (lf 945832893937762316) (lf 1794139) (lf 1794139)) (node (lf 141304224719085) (lf 111057654505546) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663781805736280084) (lf 98963563241524) (lf 1062947375842525234) (lf 85837127663781805736280084)) (node (lf 15369543813) (lf 85769423945756) (lf 15369543813) (lf 15369543813)) (node (lf 1990851) (lf 103360468844580) (lf 1990851) (lf 1990851)) (node (lf 3326221) (lf 76968364376076) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204359) (lf 3178833) (lf 9002812830075578630164) (lf 1204359)) (node (lf 12550758539) (lf 138551552344160) (lf 990895279094595644) (lf 12550758539)) (node (lf 131405532717199) (lf 1116992771199860790) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577380161132323242088) (lf 122607492333618) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10537246859) (lf 3375485) (lf 846774590507466788) (lf 10537246859)) (node (lf 64324987297813) (lf 963883575726948368) (lf 9003074078436385194076) (lf 64324987297813)) (node (lf 48934106488855) (lf 1117005965339525198) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926621024313) (lf 1004411581708681284) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12282159251) (lf 107212585041944) (lf 120952453529638) (lf 12282159251)) (node (lf 68723839311931) (lf 963853889584152600) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956382669815962) (lf 1099000914021089292) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007735) (lf 1062964968028889170) (lf 1007735) (lf 1007735))) (node (node (lf 8117414157133615939724) (lf 107214598438966) (lf 1098976173398753330) (lf 8117414157133615939724)) (node (lf 113812943986823) (lf 136347495694382) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443547845) (lf 118753631862820) (lf 16443547845) (lf 16443547845)) (node (lf 3490079) (lf 7231889365801174908940) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1155205) (lf 3408215) (lf 8117414150532183326740) (lf 1155205)) (node (lf 61026049810471) (lf 83569326358544) (lf 8707773037675025088580) (lf 61026049810471)) (node (lf 7584096273) (lf 981886980865081402) (lf 7584096273) (lf 7584096273)) (node (lf 9224480056519836713138) (lf 1062954527366152242) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2214731789) (lf 100066497421366) (lf 6979780644) (lf 2214731789)) (node (lf 65424767508519) (lf 138546787516432) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777753) (lf 12818571302) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 122608700686404) (lf 2056315) (lf 2056315))) (node (node (lf 10268893333) (lf 927831143905607708) (lf 990900775847247910) (lf 10268893333)) (node (lf 139100906021021) (lf 810733701276532764) (lf 139100906021021) (lf 139100906021021)) (node (lf 16980353181) (lf 882786897200971796) (lf 16980353181) (lf 16980353181)) (node (lf 2023663) (lf 1098997064119607384) (lf 2023663) (lf 2023663))) (node (node (lf 1319055) (lf 1135014320964337722) (lf 1062957271447273528) (lf 1319055)) (node (lf 7047028807) (lf 963869282075672628) (lf 7047028807) (lf 7047028807)) (node (lf 13282196226605860044872) (lf 105015306240038) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3359023) (lf 8707709956493916209164) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1646727) (lf 3490145) (lf 7748542319452104507412) (lf 1646727)) (node (lf 100617462112403) (lf 837768490630152208) (lf 7748542346939895201862) (lf 100617462112403)) (node (lf 1089990970954113218) (lf 119853210615872) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905641205941) (lf 115461539381304) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14161436819) (lf 100066497314832) (lf 990899676335603748) (lf 14161436819)) (node (lf 66524279136281) (lf 810731502253277208) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901657) (lf 765688908842614796) (lf 8120901657) (lf 8120901657)) (node (lf 2072701) (lf 108864469794886) (lf 2072701) (lf 2072701))) (node (node (lf 14698127515) (lf 13087014958) (lf 1098971775351849002) (lf 14698127515)) (node (lf 96718788228421268288241696) (lf 963856087936139292) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942183) (lf 81370840555540) (lf 942183) (lf 942183)) (node (lf 8657838145) (lf 134155384815720) (lf 8657838145) (lf 8657838145))) (node (node (lf 2214797329) (lf 109964249923656) (lf 1062964968028782648) (lf 2214797329)) (node (lf 99740291233317385788735498) (lf 981883681256456244) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250187) (lf 122610042732582) (lf 16846250187) (lf 16846250187)) (node (lf 3359035) (lf 1098955282677825548) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 90119) (lf 3162439) (lf 1098959680723795988) (lf 90119)) (node (lf 30239724199943) (lf 119857706958938) (lf 7969885255928744820796) (lf 30239724199943)) (node (lf 129757137682628) (lf 1116992771199598646) (lf 129757137682628) (lf 129757137682628)) (node (lf 7584210991) (lf 972882534281707562) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624369291) (lf 3482023) (lf 118753161691172) (lf 13624369291)) (node (lf 29140480991253) (lf 1135009369000722448) (lf 972892975212986450) (lf 29140480991253)) (node (lf 7852466197) (lf 1117002666804641864) (lf 7852466197) (lf 7852466197)) (node (lf 16577880279) (lf 945860937725395004) (lf 16577880279) (lf 16577880279))) (node (node (lf 810733704834072708) (lf 138549404860432) (lf 120953259130916) (lf 810733704834072708)) (node (lf 94905178124557991190806554) (lf 83570400428056) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104575551798932480008470554) (lf 1004421473555382284) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139104664527069) (lf 1098989372571549770) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 86322065875085) (lf 837769597188259894) (lf 7969840214434912895026) (lf 86322065875085)) (node (lf 56630151028807) (lf 9298275991627431346204) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315726437) (lf 107758515421220) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 846753699786424332) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335435) (lf 3293521) (lf 909808493555810324) (lf 1335435)) (node (lf 1053944578863022218) (lf 138551552344176) (lf 9003074060844199149628) (lf 1053944578863022218)) (node (lf 1071978770998050958) (lf 963872580610555962) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986896947) (lf 882810542271004722) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537246853) (lf 3506557) (lf 972875381952888868) (lf 10537246853)) (node (lf 134702859460787) (lf 1117005965339246608) (lf 134702859460787) (lf 134702859460787)) (node (lf 103367511432038939215052822) (lf 117655261151318) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445950812216) (lf 945863686705791044) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429905047) (lf 1116999920173121560) (lf 891816085010481190) (lf 14429905047)) (node (lf 35738221977629) (lf 981868289167409176) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555816989) (lf 105013292875796) (lf 53332555816989) (lf 53332555816989)) (node (lf 974943) (lf 1098993765584724050) (lf 974943) (lf 974943))) (node (node (lf 270359) (lf 102265520652346) (lf 909830483788398648) (lf 270359)) (node (lf 118211393151111) (lf 7896026217641687826484) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274535) (lf 122610311200804) (lf 7047274535) (lf 7047274535)) (node (lf 3227941) (lf 882782497342423052) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 7305793440084505690132) (lf 13221601413)) (node (lf 11142328850567594819598) (lf 810733698323546128) (lf 945863680867319876) (lf 11142328850567594819598)) (node (lf 6107619411) (lf 1135009369001164858) (lf 6107619411) (lf 6107619411)) (node (lf 8389599349) (lf 1098983324385181746) (lf 8389599349) (lf 8389599349))) (node (node (lf 5570207763) (lf 10939662403) (lf 891816085010481188) (lf 5570207763)) (node (lf 65424633159703) (lf 702645109048705048) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401625) (lf 120959097626716) (lf 5973401625) (lf 5973401625)) (node (lf 8255332411) (lf 1098986069003108415) (lf 8255332411) (lf 8255332411))) (node (node (lf 14563877013) (lf 981891931620196380) (lf 1098997064119549990) (lf 14563877013)) (node (lf 16980091037) (lf 819740898383806492) (lf 16980091037) (lf 16980091037)) (node (lf 778331) (lf 909808494965243924) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 122610311299164) (lf 1958079) (lf 1958079))) (node (node (lf 1269903) (lf 119857706909760) (lf 108858631045176) (lf 1269903)) (node (lf 57730333745221) (lf 1116991671687970868) (lf 57730333745221) (lf 57730333745221)) (node (lf 8255283307) (lf 105015977410598) (lf 8255283307) (lf 8255283307)) (node (lf 3506479) (lf 7969876222341210996748) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1646745) (lf 3195235) (lf 945837292588253204) (lf 1646745)) (node (lf 102816619585683) (lf 963869282075574288) (lf 9002956972751445442630) (lf 102816619585683)) (node (lf 8929206034056095482002) (lf 136347495825472) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863540) (lf 122610042732600) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1946361877) (lf 10939269136) (lf 945864778902454308) (lf 1946361877)) (node (lf 66524816023577) (lf 819738699360550936) (lf 66524816023577) (lf 66524816023577)) (node (lf 66526426767385) (lf 122604942196748) (lf 66526426767385) (lf 66526426767385)) (node (lf 68727329366109) (lf 1062972120894373958) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698111115) (lf 819754099167117364) (lf 7453367404769078444074) (lf 14698111115)) (node (lf 565315) (lf 1134992876326354972) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 1098983322371915796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 666609713080860684) (lf 3187075) (lf 3187075))) (node (node (lf 6509830161) (lf 981897981551394894) (lf 1062968266563715128) (lf 6509830161)) (node (lf 15772377291) (lf 1116991671688233012) (lf 15772377291) (lf 15772377291)) (node (lf 68727060930667) (lf 129755190755366) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506491) (lf 846758097832935444) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548883) (lf 3293511) (lf 7748398204264028389396) (lf 548883)) (node (lf 10847144907794593103878) (lf 1117012565295038554) (lf 8117477222917199183932) (lf 10847144907794593103878)) (node (lf 1062970471896088716) (lf 9150485880549023481910) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040911055) (lf 105014769811498) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944059559947) (lf 3375481) (lf 846770192460890148) (lf 15944059559947)) (node (lf 33538930286613) (lf 7516717072) (lf 1098993765584797778) (lf 33538930286613)) (node (lf 7852302357) (lf 963883577471844430) (lf 7852302357) (lf 7852302357)) (node (lf 16577650871) (lf 105015977771068) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838675991) (lf 837759151089598488) (lf 134148204068900) (lf 5838675991)) (node (lf 7010609527555859234970) (lf 900803494800850968) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003542139091) (lf 105012756545548) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513900345131196) (lf 972892974609006674) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 103914654638229) (lf 927848737836482614) (lf 9002857882564526833714) (lf 103914654638229)) (node (lf 56630687883271) (lf 1135006070465789998) (lf 56630687883271) (lf 56630687883271)) (node (lf 7852630117) (lf 122608834625572) (lf 7852630117) (lf 7852630117)) (node (lf 3490073) (lf 972854491231846412) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7158066364012550996100) (lf 3277139) (lf 81370840236052) (lf 7158066364012550996100)) (node (lf 12684976269) (lf 810731499300257808) (lf 8117459212916736180292) (lf 12684976269)) (node (lf 7583948873) (lf 1135009369000771642) (lf 7583948873) (lf 7583948873)) (node (lf 16846332147) (lf 945860937054306354) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154255887) (lf 3408255) (lf 1098976173398310948) (lf 3154255887)) (node (lf 134153036538034) (lf 1135024762163740688) (lf 134153036538034) (lf 134153036538034)) (node (lf 119311441649815) (lf 1117012562409160794) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775554777) (lf 972885278027612228) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 31338296188949) (lf 810737553593761820) (lf 103361072824358) (lf 31338296188949)) (node (lf 11658630518499585720348) (lf 1116976278525575192) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 8389402717) (lf 1004400583371014164) (lf 8389402717) (lf 8389402717)) (node (lf 2105591) (lf 1004423677678944344) (lf 2105591) (lf 2105591))) (node (node (lf 221199) (lf 981886984287633466) (lf 1062952873400696888) (lf 221199)) (node (lf 8486430125394151096454) (lf 9297978767246163886132) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781959) (lf 14966128676) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 972854491232010252) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3490139) (lf 8117450179329202356244) (lf 4765048839)) (node (lf 32439150206995) (lf 927827290380009488) (lf 972885278631592004) (lf 32439150206995)) (node (lf 6107586579) (lf 1117002666804314176) (lf 6107586579) (lf 6107586579)) (node (lf 68727329300533) (lf 103360468844600) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10134659219) (lf 89620666875920) (lf 990895278289027108) (lf 10134659219)) (node (lf 135252682399922) (lf 9150287705672744402968) (lf 135252682399922) (lf 135252682399922)) (node (lf 66526426882121) (lf 666609717040283660) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980599019) (lf 909835982755938374) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959660571) (lf 107212853608476) (lf 9002812842170206535722) (lf 3959660571)) (node (lf 516155) (lf 837755296893321244) (lf 516155) (lf 516155)) (node (lf 1827031) (lf 1004418175557320724) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 1098999268176199772) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564823) (lf 13087146048) (lf 972888576092618808) (lf 1564823)) (node (lf 14564270279) (lf 900818889037381684) (lf 14564270279) (lf 14564270279)) (node (lf 8255266859) (lf 122608700391462) (lf 8255266859) (lf 8255266859)) (node (lf 3227955) (lf 9002893890470824935436) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1812045835) (lf 3178857) (lf 972858890352525332) (lf 1812045835)) (node (lf 8929061901273753084066) (lf 1116991671687872528) (lf 9003002008747719229510) (lf 8929061901273753084066)) (node (lf 5973368853) (lf 8043708267617806041160) (lf 5973368853) (lf 5973368853)) (node (lf 2023543) (lf 14966128696) (lf 2023543) (lf 2023543))) (node (node (lf 83417800140907063963435012) (lf 113260637044752) (lf 972888576092618788) (lf 83417800140907063963435012)) (node (lf 11511308769138242387992) (lf 8043600154838469885976) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 136903762043033) (lf 1004410478438940684) (lf 136903762043033) (lf 136903762043033)) (node (lf 114852675792889672658419772) (lf 945866978798223434) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 33537319477261) (lf 927848737702264884) (lf 8117540263416377835562) (lf 33537319477261)) (node (lf 1614019) (lf 900805694897848348) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 14965588004) (lf 1876163) (lf 1876163)) (node (lf 3285391) (lf 7231790286609372577804) (lf 3285391) (lf 3285391))) (node (node (lf 1335331) (lf 113260637323342) (lf 1098999263142838328) (lf 1335331)) (node (lf 129207314768011) (lf 837769590544482358) (lf 129207314768011) (lf 129207314768011)) (node (lf 1639371844329750628) (lf 134148203995174) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3375425) (lf 945837291111481364) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 7305712375291212873748) (lf 1204357)) (node (lf 58827831894059) (lf 13087146080) (lf 8117540273311982485564) (lf 58827831894059)) (node (lf 7449731147) (lf 9150512902146787754038) (lf 7449731147) (lf 7449731147)) (node (lf 7584211049) (lf 1098983323848310826) (lf 7584211049) (lf 7584211049))) (node (node (lf 1206973497100812292) (lf 3506553) (lf 93465468026916) (lf 1206973497100812292)) (node (lf 64325255864341) (lf 109957605818384) (lf 1062968266563846232) (lf 64325255864341)) (node (lf 12544308438262308438036) (lf 9298140911126400680014) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 66528440295481) (lf 1062952873400983612) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10268893331) (lf 963859940656201752) (lf 1098976173398310950) (lf 10268893331)) (node (lf 9224227823600260169882) (lf 8043708241229526974488) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675210) (lf 1062926485121916940) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872510601273245884) (lf 1004423677276291154) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 121508719730837) (lf 981891933365026870) (lf 9002920932959310135346) (lf 121508719730837)) (node (lf 98531217821732469624815622) (lf 136347495432238) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 115461539381284) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 1098955282677268492) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 7305757411287486660628) (lf 4630618117)) (node (lf 1941645) (lf 900803493189845008) (lf 7748542345840383574084) (lf 1941645)) (node (lf 7583948817) (lf 8043708259921224646714) (lf 7583948817) (lf 7583948817)) (node (lf 16577880243) (lf 1004423675128807474) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301985295) (lf 3539327) (lf 111055640920100) (lf 5301985295)) (node (lf 31339772796967) (lf 7516979216) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191327264458147414166) (lf 136347495825504) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315284696) (lf 1004423676336767044) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 84628054252200188107210772) (lf 837759151358033948) (lf 972885277557686310) (lf 84628054252200188107210772)) (node (lf 103916399665309) (lf 810733699129049116) (lf 103916399665309) (lf 103916399665309)) (node (lf 12839492374438441861148) (lf 860290892853379092) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056439) (lf 1062968272133914712) (lf 2056439) (lf 2056439))) (node (node (lf 778263) (lf 102265521045562) (lf 945863679390810168) (lf 778263)) (node (lf 4899528773) (lf 837768493180338228) (lf 4899528773) (lf 4899528773)) (node (lf 108807751488355205487820872) (lf 134153237332004) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326247) (lf 1098955282677432332) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 7969885233938512265236) (lf 13355835527)) (node (lf 92487031319406406334308386) (lf 1134992876326060048) (lf 9003002007648207601732) (lf 92487031319406406334308386)) (node (lf 133605361377491) (lf 1117005965339246656) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641320629) (lf 122608700391480) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12013723795) (lf 98959536447504) (lf 891820483057057828) (lf 12013723795)) (node (lf 31339772813337) (lf 6715425574329711493144) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120967257) (lf 122604942032908) (lf 8120967257) (lf 8120967257)) (node (lf 16846315707) (lf 972886377539240006) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107389979) (lf 107214463729710) (lf 972870983906426922) (lf 6107389979)) (node (lf 1564855) (lf 837755300114546716) (lf 1564855) (lf 1564855)) (node (lf 843877) (lf 990896931314827284) (lf 843877) (lf 843877)) (node (lf 8658034785) (lf 129749620686943) (lf 8658034785) (lf 8658034785))) (node (node (lf 2214830105) (lf 963880284506996808) (lf 1098989367538040888) (lf 2214830105)) (node (lf 12175328519692063694914) (lf 927840486801653812) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15906726091) (lf 122609103093798) (lf 15906726091) (lf 15906726091)) (node (lf 3424567) (lf 8117540246923703418892) (lf 3424567) (lf 3424567)))) (node (node (node (lf 5033517067) (lf 3309929) (lf 9003001981259928535060) (lf 5033517067)) (node (lf 1482805) (lf 900819985864507408) (lf 8117513259410799607882) (lf 1482805)) (node (lf 7852417093) (lf 963880277863219272) (lf 7852417093) (lf 7852417093)) (node (lf 8121147447) (lf 134148203995192) (lf 8121147447) (lf 8121147447))) (node (node (lf 86321931657349) (lf 119857706909712) (lf 990907372917112868) (lf 86321931657349)) (node (lf 33539064422427) (lf 837753097870065688) (lf 33539064422427) (lf 33539064422427)) (node (lf 136354006220952) (lf 909832137485139980) (lf 136354006220952) (lf 136354006220952)) (node (lf 114852675792886373586534460) (lf 1004421477716131914) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51131384569877) (lf 98966986031156) (lf 882803388063350834) (lf 51131384569877)) (node (lf 1613893) (lf 963856088607408156) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 122607492284452) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 7969660049559096819724) (lf 3350935) (lf 3350935))) (node (node (lf 417827) (lf 981902379597906006) (lf 7305793462074738245692) (lf 417827)) (node (lf 13624713357) (lf 9150422830154240180278) (lf 13624713357) (lf 13624713357)) (node (lf 16980484331) (lf 860290894329774122) (lf 16980484331) (lf 16980484331)) (node (lf 3522881) (lf 1062930883167944724) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90117) (lf 3260741) (lf 945837291111497748) (lf 90117)) (node (lf 1315106069256880132) (lf 1117010366271782998) (lf 882808888037507132) (lf 1315106069256880132)) (node (lf 14832672909) (lf 981884780365217846) (lf 14832672909) (lf 14832672909)) (node (lf 1941733) (lf 1004413778987139114) (lf 1941733) (lf 1941733))) (node (node (lf 11476787339) (lf 3342701) (lf 107756703236132) (lf 11476787339)) (node (lf 33538661834789) (lf 1135007169977434128) (lf 1098989367538286666) (lf 33538661834789)) (node (lf 6241853461) (lf 109958679756872) (lf 6241853461) (lf 6241853461)) (node (lf 16712130791) (lf 909832140706365500) (lf 16712130791) (lf 16712130791))) (node (node (lf 702645114753925252) (lf 13087146000) (lf 118754235842596) (lf 702645114753925252)) (node (lf 94905178124558541550665770) (lf 963853888912883736) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133398278219) (lf 1004418175020449804) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719069) (lf 122609103339594) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663781805736280076) (lf 1135006073083625524) (lf 1098976173398360114) (lf 85837127663781805736280076)) (node (lf 1026930679425286276) (lf 1116978477548699676) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990819) (lf 122608163455012) (lf 1990819) (lf 1990819)) (node (lf 3490065) (lf 765688905285795852) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335431) (lf 3211601) (lf 846758097833099284) (lf 1335431)) (node (lf 15772115115) (lf 136350381572208) (lf 9003002003250161090620) (lf 15772115115)) (node (lf 131405532684431) (lf 1135007169977778230) (lf 131405532684431) (lf 131405532684431)) (node (lf 1990771) (lf 860290894866645042) (lf 1990771) (lf 1990771))) (node (node (lf 10537246859) (lf 3391869) (lf 882803388063301668) (lf 10537246859)) (node (lf 93091568025198314593337364) (lf 981897974504865808) (lf 1099008059235991656) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151174) (lf 1135020364117442638) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66527500640313) (lf 909834889686761540) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429642899) (lf 89620399128600) (lf 6979780646) (lf 14429642899)) (node (lf 33539064504349) (lf 963853890657894424) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810525) (lf 105013292859412) (lf 1810525) (lf 1810525)) (node (lf 1007727) (lf 1062972121699680338) (lf 1007727) (lf 1007727))) (node (node (lf 8117414155484147122316) (lf 1116992774085738550) (lf 9003074055346641010738) (lf 8117414155484147122316)) (node (lf 127008023060679) (lf 6863008549512073887796) (lf 127008023060679) (lf 127008023060679)) (node (lf 134156258156740) (lf 122610042732580) (lf 134156258156740) (lf 134156258156740)) (node (lf 3522847) (lf 801717703244398604) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1220741) (lf 3424599) (lf 846758100785922068) (lf 1220741)) (node (lf 61026049810447) (lf 83570400100368) (lf 9002920942854914785348) (lf 61026049810447)) (node (lf 1513271053890732104) (lf 9150566947541339553850) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 2007157) (lf 1062947375842844722) (lf 2007157) (lf 2007157))) (node (node (lf 1224996691971784716) (lf 107214866432035) (lf 129749620293668) (lf 1224996691971784716)) (node (lf 30239992635415) (lf 6641530511643681980440) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288983) (lf 105015977697340) (lf 6510288983) (lf 6510288983)) (node (lf 8389615707) (lf 1062957277017636932) (lf 8389615707) (lf 8389615707))) (node (node (lf 14563877015) (lf 963859940924637212) (lf 1098987168514752550) (lf 14563877015)) (node (lf 12685058205) (lf 810733702350274588) (lf 12685058205) (lf 12685058205)) (node (lf 138553297944732) (lf 1004410478975811604) (lf 138553297944732) (lf 138553297944732)) (node (lf 2023647) (lf 1099000919121363032) (lf 2023647) (lf 2023647))) (node (node (lf 1564833) (lf 109962102112320) (lf 1098986069003108408) (lf 1564833)) (node (lf 57730333745223) (lf 981883680853590068) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282196226605860028488) (lf 122607492284454) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3408175) (lf 7305793435686459179020) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1253509) (lf 3514795) (lf 9002920916466635718676) (lf 1253509)) (node (lf 133602945179827) (lf 98960341893136) (lf 9002920943954426413126) (lf 133602945179827)) (node (lf 981902380672499858) (lf 7516979264) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104664461493) (lf 115455096930360) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7748434236364146507923) (lf 107214597963792) (lf 107759119400996) (lf 7748434236364146507923)) (node (lf 35737953542169) (lf 810731503327019032) (lf 35737953542169) (lf 35737953542169)) (node (lf 66526963769417) (lf 860285394758287372) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727732084845) (lf 108858631249990) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550627475) (lf 10939662382) (lf 7231970447087142141994) (lf 12550627475)) (node (lf 11806492703664705601568) (lf 85768349941788) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942187) (lf 122605479460884) (lf 942187) (lf 942187)) (node (lf 17249050873) (lf 1099008064269221996) (lf 17249050873) (lf 17249050873))) (node (node (lf 4362346521) (lf 1135017068199903304) (lf 1098993765584617528) (lf 4362346521)) (node (lf 14698537163) (lf 981883682330198068) (lf 14698537163) (lf 14698537163)) (node (lf 15772246187) (lf 120959097602086) (lf 15772246187) (lf 15772246187)) (node (lf 3391803) (lf 9003074034455920082956) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155655) (lf 3211591) (lf 765693304271880212) (lf 155655)) (node (lf 56628540203047) (lf 119859854442586) (lf 8117459208518689669180) (lf 56628540203047)) (node (lf 120959836651660) (lf 1135007169977516086) (lf 120959836651660) (lf 120959836651660)) (node (lf 7449927727) (lf 972870984376451114) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624500363) (lf 3539313) (lf 6979633188) (lf 13624500363)) (node (lf 64324987412517) (lf 109955995140112) (lf 8707836095766389784658) (lf 64324987412517)) (node (lf 7852499013) (lf 1135017065582559304) (lf 7852499013) (lf 7852499013)) (node (lf 16577880247) (lf 972882535489667132) (lf 16577880247) (lf 16577880247))) (node (node (lf 810733705035423876) (lf 138551552344080) (lf 1062970465587003428) (lf 810733705035423876)) (node (lf 103916399648939) (lf 1116976278525181976) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357961242) (lf 990896930777956364) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664527037) (lf 1098989367538212938) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914386186389) (lf 878304194132918326) (lf 8117414167024857743410) (lf 103914386186389)) (node (lf 43435608825863) (lf 819754091852234798) (lf 43435608825863) (lf 43435608825863)) (node (lf 7852597349) (lf 122608700391460) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 882782497342259212) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597579) (lf 3342673) (lf 945837291111645204) (lf 1597579)) (node (lf 1548459) (lf 1135043456478969976) (lf 7453376426261984362564) (lf 1548459)) (node (lf 1071978770998018190) (lf 102261024358458) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8255332403) (lf 882803389875388466) (lf 8255332403) (lf 8255332403))) (node (node (lf 1155205) (lf 3539325) (lf 990889780730806308) (lf 1155205)) (node (lf 134702322573461) (lf 1135020364117164048) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748167) (lf 1117010363385905238) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643491687329514818043960) (lf 945863680263340100) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 7896026202252887867526) (lf 1134996726496591896) (lf 909830483788398630) (lf 7896026202252887867526)) (node (lf 68723839311925) (lf 83570400690200) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389369947) (lf 122605478920212) (lf 8389369947) (lf 8389369947)) (node (lf 909407) (lf 1099000918718709842) (lf 909407) (lf 909407))) (node (node (lf 270351) (lf 927843788759089210) (lf 972880879511109688) (lf 270351)) (node (lf 127007486173319) (lf 819754094670823476) (lf 127007486173319) (lf 127007486173319)) (node (lf 7986798631) (lf 6979837988) (lf 7986798631) (lf 7986798631)) (node (lf 3260709) (lf 891789696731381772) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221666949) (lf 3391835) (lf 7453367392674450538516) (lf 13221666949)) (node (lf 91277957943849737030778894) (lf 837755296490422288) (lf 8707809066472044118084) (lf 91277957943849737030778894)) (node (lf 7718232147) (lf 9298276008120105762874) (lf 7718232147) (lf 7718232147)) (node (lf 68727597867061) (lf 1098976173398679602) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3422740499) (lf 136350381572163) (lf 909830483788398628) (lf 3422740499)) (node (lf 93696104730989123407855638) (lf 7379400274593406222360) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348809) (lf 12818645087) (lf 53332287348809) (lf 53332287348809)) (node (lf 8255266907) (lf 1098986074036666436) (lf 8255266907) (lf 8255266907))) (node (node (lf 14563942553) (lf 89620667432988) (lf 1099008059235991590) (lf 14563942553)) (node (lf 1135011022429913244) (lf 7896026204447548293148) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 778327) (lf 1004413777510744084) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 1062970471157170268) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564827) (lf 10939531328) (lf 1062958370958917688) (lf 1564827)) (node (lf 7047159881) (lf 1135006070465888308) (lf 7047159881) (lf 7047159881)) (node (lf 7315742795) (lf 103360468844582) (lf 7315742795) (lf 7315742795)) (node (lf 3522863) (lf 8117450174931155845132) (lf 3522863) (lf 3522863)))) (node (node (node (lf 109961364422788) (lf 3228003) (lf 8707809040083765051412) (lf 109961364422788)) (node (lf 133603213631667) (lf 981883680853491728) (lf 8117540278809540624454) (lf 133603213631667)) (node (lf 6241853523) (lf 138546787516480) (lf 6241853523) (lf 6241853523)) (node (lf 1117027414004498612) (lf 120959097602104) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 3556974613) (lf 13086752784) (lf 108858631045156) (lf 3556974613)) (node (lf 11511056563710617616408) (lf 7379517368183718068248) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 103972048137830297584074776) (lf 860290892316508172) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 68727329366077) (lf 1098987168514752575) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698373275) (lf 837768497676632116) (lf 7969876238833885413418) (lf 14698373275)) (node (lf 581699) (lf 7600959364060951412764) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 1098959680724262932) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 6567707499954620760076) (lf 3219847) (lf 3219847))) (node (node (lf 6510092321) (lf 113260637192270) (lf 1098997064119550008) (lf 6510092321)) (node (lf 14698504331) (lf 1135006070466150452) (lf 14698504331) (lf 14698504331)) (node (lf 68727060930661) (lf 129749620613158) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522875) (lf 882786895388770324) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 9002776801278559600660) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 1135026963804553306) (lf 8117513251714218213436) (lf 10847144912192639614982)) (node (lf 129757137633420) (lf 8043708257722201391158) (lf 129757137633420) (lf 129757137633420)) (node (lf 131407344877774) (lf 93465468461098) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 15944059559941) (lf 3424633) (lf 882798990016725028) (lf 15944059559941)) (node (lf 64325524332597) (lf 136347495432208) (lf 9003074072938827055186) (lf 64325524332597)) (node (lf 12544308438262711205956) (lf 9150548944137946316878) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 9150697582724241866934) (lf 103361073111100) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838659603) (lf 878304192119652376) (lf 1099008059235991588) (lf 5838659603)) (node (lf 9224227824150620029098) (lf 900803495874592792) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003542139083) (lf 76972794044428) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513900345000124) (lf 1004421478253002834) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506840682645) (lf 963870386754863158) (lf 7969876243231931924530) (lf 121506840682645)) (node (lf 98531217821735768226848834) (lf 100059853537326) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315693637) (lf 111063492804644) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 990868890009763852) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3293523) (lf 1062930883168108564) (lf 1089541)) (node (lf 15906201741) (lf 819738698689216528) (lf 891820485338775620) (lf 15906201741)) (node (lf 5302198289) (lf 900822186498523194) (lf 5302198289) (lf 5302198289)) (node (lf 16443662547) (lf 972882534818578482) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301739535) (lf 3441023) (lf 103358120001572) (lf 5301739535)) (node (lf 134152566751380) (lf 119853210615824) (lf 134152566751380) (lf 134152566751380)) (node (lf 135804116164807) (lf 1135026961187078234) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283609) (lf 1004421477313478724) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 48932092846101) (lf 878300893853155356) (lf 1062952873400696870) (lf 48932092846101)) (node (lf 11658900736126696767540) (lf 85768349794332) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 6510321693) (lf 105013293023252) (lf 6510321693) (lf 6510321693)) (node (lf 2105583) (lf 118760074444888) (lf 2105583) (lf 2105583))) (node (node (lf 516123) (lf 981891933633462330) (lf 1098981670956531768) (lf 516123)) (node (lf 8486466154191170060422) (lf 837768491032854580) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135255904018630) (lf 129755190755364) (lf 135255904018630) (lf 135255904018630)) (node (lf 3211559) (lf 990868890009927692) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1171591) (lf 3539291) (lf 882786897804951572) (lf 1171591)) (node (lf 63225878454323) (lf 981870486713761808) (lf 8707836088069808390212) (lf 63225878454323)) (node (lf 7718199315) (lf 1135017065582231616) (lf 7718199315) (lf 7718199315)) (node (lf 8389566517) (lf 122608163455032) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403094675) (lf 107212852920336) (lf 103361072824356) (lf 10403094675)) (node (lf 1107989974220161174) (lf 9297861658262689251352) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 48934106505241) (lf 1004384090159480844) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980599003) (lf 1004413780866187334) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107144219) (lf 1116982328255512604) (lf 846770192461004842) (lf 6107144219)) (node (lf 516151) (lf 7379535384781250838556) (lf 516151) (lf 516151)) (node (lf 1827023) (lf 972882532805312532) (lf 1827023) (lf 1827023)) (node (lf 8658067553) (lf 1098999263142862940) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826967) (lf 136350381572160) (lf 990902974870536248) (lf 1826967)) (node (lf 14564270277) (lf 9298059832039456702516) (lf 14564270277) (lf 14564270277)) (node (lf 7181262891) (lf 108864469516326) (lf 7181262891) (lf 7181262891)) (node (lf 3277107) (lf 7748542315054057996300) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2885787659) (lf 3211625) (lf 8707836061681529323540) (lf 2885787659)) (node (lf 8929043885775664726162) (lf 1135006070465789968) (lf 1098987168515031110) (lf 8929043885775664726162)) (node (lf 6241804357) (lf 927851480844189768) (lf 6241804357) (lf 6241804357)) (node (lf 8121147507) (lf 129749620613176) (lf 8121147507) (lf 8121147507))) (node (node (lf 86321931657363) (lf 113262784528400) (lf 111057654333476) (lf 86321931657363)) (node (lf 1531963) (lf 819738701508034584) (lf 1531963) (lf 1531963)) (node (lf 136903761928345) (lf 891817738975625228) (lf 136903761928345) (lf 136903761928345)) (node (lf 114852675792889672658288700) (lf 1004418179181199434) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129505521677) (lf 963869287243235380) (lf 972870984980430890) (lf 51129505521677)) (node (lf 1630403) (lf 9298059818845317169180) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 105014769303588) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 7305577262904345001996) (lf 3293443) (lf 3293443))) (node (node (lf 303139) (lf 113262784806990) (lf 129749620686904) (lf 303139)) (node (lf 8634058124478159274122) (lf 7379535399074901999670) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1639378441600868458) (lf 134155384815654) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3408193) (lf 972858889278357524) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3260747) (lf 7969795161945964691476) (lf 1335429)) (node (lf 10994520702000933650442) (lf 136350381572192) (lf 972880880585080892) (lf 10994520702000933650442)) (node (lf 7449731143) (lf 963870382258569270) (lf 7449731143) (lf 7449731143)) (node (lf 70926084186217) (lf 1099000916034355242) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1206980094371930122) (lf 3539321) (lf 1062942977795899428) (lf 1206980094371930122)) (node (lf 33538661720085) (lf 109958679560208) (lf 1098997064119681112) (lf 33538661720085)) (node (lf 12544308438262711091220) (lf 113257214640206) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 66528306077785) (lf 1098983325056270396) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10268893319) (lf 963877532842246168) (lf 103358120001574) (lf 10268893319)) (node (lf 1548349) (lf 927825092565123096) (lf 1548349) (lf 1548349)) (node (lf 8191345281055680184474) (lf 1062972117002059788) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056891) (lf 115461539561554) (lf 1056891) (lf 1056891))) (node (node (lf 6936696433977169445004) (lf 100066497658934) (lf 9002983983354093436978) (lf 6936696433977169445004)) (node (lf 98531217821735768159698950) (lf 109957605818414) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6778560549) (lf 115455096930340) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 846753699786440716) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 7453331363877431509012) (lf 2483200005)) (node (lf 15906349197) (lf 927825091356721168) (lf 7969903274725300846660) (lf 15906349197)) (node (lf 7584096329) (lf 927843784262795322) (lf 7584096329) (lf 7584096329)) (node (lf 16846315731) (lf 105015306682418) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706443) (lf 10939293712) (lf 115454224302116) (lf 13892706443)) (node (lf 31339772796951) (lf 136347495694352) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061571222) (lf 138546787516512) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905708437720) (lf 107759119401023) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10330573028832560988180) (lf 878304192388087836) (lf 107759119400998) (lf 10330573028832560988180)) (node (lf 139100906021045) (lf 7379508363183486566428) (lf 139100906021045) (lf 139100906021045)) (node (lf 16980353243) (lf 846758100181942292) (lf 16980353243) (lf 16980353243)) (node (lf 2056431) (lf 1062968266563772504) (lf 2056431) (lf 2056431))) (node (node (lf 86441664369572614215221262) (lf 107214866874426) (lf 972885277557686328) (lf 86441664369572614215221262)) (node (lf 48933166964805) (lf 837768494254080052) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282196226605860044900) (lf 134148203995172) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162411) (lf 7231970430594467725324) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 891794097059708948) (lf 13355901063)) (node (lf 92487031301390908245950482) (lf 98959536537616) (lf 1062957271447568452) (lf 92487031301390908245950482)) (node (lf 120410953375891) (lf 117654187327552) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664576181) (lf 122608834625592) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161207443) (lf 98966985670672) (lf 909834881834975268) (lf 14161207443)) (node (lf 66524279136309) (lf 810731500105793560) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510288921) (lf 105012756004876) (lf 6510288921) (lf 6510288921)) (node (lf 16846250203) (lf 1004421477447696454) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361555) (lf 107214597963822) (lf 990885382684344362) (lf 10537361555)) (node (lf 70922862567481) (lf 9150422815860589019164) (lf 70922862567481) (lf 70922862567481)) (node (lf 876645) (lf 990873288258060308) (lf 876645) (lf 876645)) (node (lf 8658034753) (lf 129757338239080) (lf 8658034753) (lf 8658034753))) (node (node (lf 2214830097) (lf 109962102308936) (lf 972892974139195448) (lf 2214830097)) (node (lf 12175256455500754599946) (lf 963869282746941492) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906726059) (lf 115461539381286) (lf 15906726059) (lf 15906726059)) (node (lf 3506487) (lf 972854492306014220) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9597722763) (lf 3342697) (lf 1098959680724336660) (lf 9597722763)) (node (lf 33538930286643) (lf 927841584031383568) (lf 9002956974950468698186) (lf 33538930286643)) (node (lf 5570600981) (lf 963880278936961096) (lf 5570600981) (lf 5570600981)) (node (lf 7986896951) (lf 134155384815672) (lf 7986896951) (lf 7986896951))) (node (node (lf 99516339658901) (lf 119859854393360) (lf 115455700910116) (lf 99516339658901)) (node (lf 67624059232299) (lf 837753100017549336) (lf 67624059232299) (lf 67624059232299)) (node (lf 1117012018962432152) (lf 909804096918732812) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 139105067245805) (lf 990902975072010314) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51131384569869) (lf 107214464090164) (lf 972875381952938034) (lf 51131384569869)) (node (lf 11953940559313576148996) (lf 981870487116922908) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892515) (lf 12818251812) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 8117234002149041668108) (lf 3178765) (lf 3178765))) (node (node (lf 1400995) (lf 117658683703382) (lf 7453367414664683094076) (lf 1400995)) (node (lf 15906611403) (lf 9297996782744185028662) (lf 15906611403) (lf 15906611403)) (node (lf 16980484331) (lf 882810541734133802) (lf 16980484331) (lf 16980484331)) (node (lf 3547567) (lf 1098959680723779604) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 972858889278373908) (lf 155653)) (node (lf 10773348927598900822020) (lf 1135024764781297750) (lf 8707746011679214305340) (lf 10773348927598900822020)) (node (lf 15906414733) (lf 100062001102902) (lf 15906414733) (lf 15906414733)) (node (lf 2072813) (lf 945860936517435434) (lf 2072813) (lf 2072813))) (node (node (lf 13624270987) (lf 3285391) (lf 108856349081636) (lf 13624270987)) (node (lf 33538661834773) (lf 102258876825616) (lf 9003074068540780544074) (lf 33538661834773)) (node (lf 7852466245) (lf 1117002666804510792) (lf 7852466245) (lf 7852466245)) (node (lf 16712130775) (lf 909830485197799484) (lf 16712130775) (lf 16712130775))) (node (node (lf 810733705035423890) (lf 136350381572112) (lf 1062968266563715108) (lf 810733705035423890)) (node (lf 94905178124558541550665754) (lf 981868287690801176) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626072694859) (lf 972882532268441612) (lf 67626072694859) (lf 67626072694859)) (node (lf 141304224719037) (lf 1062960569982378058) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85837127663780156267462668) (lf 1135006070465912884) (lf 7231970451485188653106) (lf 85837127663780156267462668)) (node (lf 1630279) (lf 1134992876326617116) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 107756703440932) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 801717702841630732) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597575) (lf 3244369) (lf 882786895388934164) (lf 1597575)) (node (lf 15771984011) (lf 136352529055856) (lf 1062952873401057340) (lf 15771984011)) (node (lf 1071978770998051014) (lf 1116992771199991862) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679251) (lf 846774592856358962) (lf 7852679251) (lf 7852679251))) (node (node (lf 1155211) (lf 3416479) (lf 891810587452260388) (lf 1155211)) (node (lf 93091568025198314593222676) (lf 113256140750864) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103366625961301253300994070) (lf 981902372954128470) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113643749955258445950943320) (lf 909834883244310596) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12282159239) (lf 107212585173016) (lf 129749620293670) (lf 12282159239)) (node (lf 68723570860085) (lf 9150548914451132366872) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321755) (lf 81370236092436) (lf 6510321755) (lf 6510321755)) (node (lf 1007711) (lf 1098993765584617535) (lf 1007711) (lf 1007711))) (node (node (lf 8117414157133615890572) (lf 1135007172595253302) (lf 882808885621522488) (lf 8117414157133615890572)) (node (lf 118210990497927) (lf 819754092523339828) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892455) (lf 120959097602084) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 9002812825677532119052) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1613957) (lf 3539287) (lf 8707709960891962720276) (lf 1613957)) (node (lf 11142328850567594852390) (lf 1116976278524854288) (lf 7969939303522319876164) (lf 11142328850567594852390)) (node (lf 1513262256589701136) (lf 102262098362426) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 8121131123) (lf 1062972119552196658) (lf 8121131123) (lf 8121131123))) (node (node (lf 1204243) (lf 119857706909763) (lf 134148203675684) (lf 1204243)) (node (lf 65424633258023) (lf 6715317487938654404632) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401673) (lf 107764958093380) (lf 5973401673) (lf 5973401673)) (node (lf 8389615675) (lf 1062957271447494724) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805780629) (lf 963877533110681628) (lf 1098993765584617510) (lf 10805780629)) (node (lf 16980091061) (lf 9297969746852769595420) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 891794096455729172) (lf 1826911) (lf 1826911)) (node (lf 2023615) (lf 120959097700444) (lf 2023615) (lf 2023615))) (node (node (lf 1826977) (lf 117658683621440) (lf 972886377069330488) (lf 1826977)) (node (lf 5973286981) (lf 98962489475124) (lf 5973286981) (lf 5973286981)) (node (lf 1925227) (lf 12818251814) (lf 1925227) (lf 1925227)) (node (lf 3440943) (lf 7453367388276404027404) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13490135173) (lf 3539297) (lf 7969939277134040809492) (lf 13490135173)) (node (lf 102816485367955) (lf 900818886352863248) (lf 7969939304621831503942) (lf 102816485367955)) (node (lf 1089988771729391762) (lf 136347495694400) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135043461982863588) (lf 122609640030264) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1220629) (lf 102265520603152) (lf 1062957271447273508) (lf 1220629)) (node (lf 66524816023605) (lf 9150395792063801491480) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332287234073) (lf 1004400582834143244) (lf 53332287234073) (lf 53332287234073)) (node (lf 70926889558077) (lf 122608834904134) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14698111123) (lf 13087146030) (lf 8117414162626811232298) (lf 14698111123)) (node (lf 11806492703664705568800) (lf 85769423683612) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942147) (lf 1062930883168428052) (lf 942147) (lf 942147)) (node (lf 17249042680) (lf 1099008059235991647) (lf 17249042680) (lf 17249042680))) (node (node (lf 6509830169) (lf 1135017070347386952) (lf 990910671452045368) (lf 6509830169)) (node (lf 15772278987) (lf 9298140896832749518900) (lf 15772278987) (lf 15772278987)) (node (lf 9224444023324234301610) (lf 122610311200806) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440955) (lf 801722100888141844) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548871) (lf 3227975) (lf 6936741465019331723284) (lf 548871)) (node (lf 56628003266567) (lf 119857707090010) (lf 891816087292264508) (lf 56628003266567)) (node (lf 129755929673868) (lf 900819987475267638) (lf 129755929673868) (lf 129755929673868)) (node (lf 7449731119) (lf 990896932791222314) (lf 7449731119) (lf 7449731119))) (node (node (lf 7453250302387237781643) (lf 3277173) (lf 129749620146212) (lf 7453250302387237781643)) (node (lf 64324987412501) (lf 113254932676624) (lf 9002984000946279481426) (lf 64324987412501)) (node (lf 6241689621) (lf 9298276015816687157320) (lf 6241689621) (lf 6241689621)) (node (lf 16577781975) (lf 990896933999181884) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 819744752580083736) (lf 1098999263142838308) (lf 1237015)) (node (lf 138001394393267) (lf 1134990677303099416) (lf 138001394393267) (lf 138001394393267)) (node (lf 104576584825608357357895706) (lf 990868890211549196) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664395965) (lf 1099000918181838922) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506572230805) (lf 100066497396790) (lf 846774593460338738) (lf 121506572230805)) (node (lf 56630687899719) (lf 98962489376814) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047258181) (lf 108864469516324) (lf 7047258181) (lf 7047258181)) (node (lf 3408153) (lf 891789696731217932) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335443) (lf 3162451) (lf 972858889278521364) (lf 1335443)) (node (lf 1400973) (lf 1135043458626453624) (lf 7748524331441874059332) (lf 1400973)) (node (lf 8781650092016033906830) (lf 102262098100282) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 1004410480989077554) (lf 7718199347) (lf 7718199347))) (node (node (lf 1286285) (lf 3359103) (lf 97863514603556) (lf 1286285)) (node (lf 134702859460757) (lf 117654187327504) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748119) (lf 1135024762163822678) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445145505848) (lf 1004418178778546244) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1253401) (lf 1135014318682636312) (lf 972880879511109670) (lf 1253401)) (node (lf 68723839311901) (lf 1116976278525444120) (lf 68723839311901) (lf 68723839311901)) (node (lf 6241869853) (lf 1004396185324437524) (lf 6241869853) (lf 6241869853)) (node (lf 115457138689183988937637950) (lf 990910678095855704) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778273) (lf 927848738104918074) (lf 990895278289027128) (lf 778273)) (node (lf 8486466157489772093634) (lf 819754095744565300) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6912794663) (lf 12818645028) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 909804095509299212) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3440987) (lf 7748515297854340235284) (lf 1105927)) (node (lf 1466419) (lf 85766202163216) (lf 9002956971651933814852) (lf 1466419)) (node (lf 5839151123) (lf 109957605818432) (lf 5839151123) (lf 5839151123)) (node (lf 8121131109) (lf 1099000916571226162) (lf 8121131109) (lf 8121131109))) (node (node (lf 5570256915) (lf 89620398407696) (lf 945859281344233508) (lf 5570256915)) (node (lf 93696104730989123407757334) (lf 702645111196188696) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526963769431) (lf 129755190755423) (lf 66526963769431) (lf 66526963769431)) (node (lf 8255135803) (lf 1098986069003329604) (lf 8255135803) (lf 8255135803))) (node (node (lf 972865490711134356) (lf 107212853477404) (lf 801734195918815274) (lf 972865490711134356)) (node (lf 1564735) (lf 9150404801462079504412) (lf 1564735) (lf 1564735)) (node (lf 778319) (lf 945860935041040404) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 1062970465587028060) (lf 2105473) (lf 2105473))) (node (node (lf 1826971) (lf 13087014976) (lf 1098987168514752568) (lf 1826971)) (node (lf 119310502125765) (lf 7600959377255090946100) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315742763) (lf 107764957872166) (lf 7315742763) (lf 7315742763)) (node (lf 3162419) (lf 882782499758440460) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1138699) (lf 3309923) (lf 9002956945263654748180) (lf 1138699)) (node (lf 133603213598867) (lf 98962489376784) (lf 972886378143219782) (lf 133603213598867)) (node (lf 5973368901) (lf 1135043453861691456) (lf 5973368901) (lf 5973368901)) (node (lf 1135041812513980596) (lf 12818645048) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1946329093) (lf 109962102112272) (lf 1062958370958917668) (lf 1946329093)) (node (lf 11511308769138242404404) (lf 7600878297068635340824) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 136903762043081) (lf 882810539720867852) (lf 136903762043081) (lf 136903762043081)) (node (lf 68726792364093) (lf 1098987168514957382) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1286173) (lf 878304193998700596) (lf 882798992432857130) (lf 1286173)) (node (lf 614467) (lf 8043681221830785957916) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 1099000914557960212) (lf 1925349) (lf 1925349)) (node (lf 3227907) (lf 666609714423037964) (lf 3227907) (lf 3227907))) (node (node (lf 10805813401) (lf 113262784675918) (lf 120953259130936) (lf 10805813401)) (node (lf 129207314800843) (lf 1116991671688364084) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314408036) (lf 129757338239014) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277117) (lf 891794094777729044) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 801722101290909716) (lf 1106053)) (node (lf 1400875) (lf 1135026965952036954) (lf 945859282820808764) (lf 1400875)) (node (lf 1695823) (lf 927841585239539766) (lf 1695823) (lf 1695823)) (node (lf 62129856946281) (lf 122606955855914) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887580933094851559428) (lf 3449251) (lf 945849385739436068) (lf 9887580933094851559428)) (node (lf 31339638464533) (lf 138546787123216) (lf 990910672257384536) (lf 31339638464533)) (node (lf 12544200349672228290580) (lf 981897974907617358) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 2039929) (lf 122608163815484) (lf 2039929) (lf 2039929))) (node (node (lf 5838659591) (lf 89620398735384) (lf 846770192460890150) (lf 5838659591)) (node (lf 9224227824150620029082) (lf 9150485864056349065240) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407855819) (lf 122604942589964) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513899808129212) (lf 990907379560972370) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 103914386137229) (lf 963877534855512118) (lf 9002893911361545863218) (lf 103914386137229)) (node (lf 98530627489893313900199942) (lf 100062001020974) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693605) (lf 111057050353700) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 76972793561100) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409392645) (lf 3342675) (lf 1098959680723943444) (lf 1409392645)) (node (lf 1548429) (lf 837753097467133968) (lf 8707755023276515573828) (lf 1548429)) (node (lf 7584096335) (lf 900822187572265018) (lf 7584096335) (lf 7584096335)) (node (lf 16443662515) (lf 972875382422962226) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154239499) (lf 3473791) (lf 107756703383588) (lf 3154239499)) (node (lf 134153036538004) (lf 119854284357648) (lf 134153036538004) (lf 134153036538004)) (node (lf 118211661586583) (lf 1135026961187209306) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315284696) (lf 990899682979577924) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10330428900450345598996) (lf 819744752848519196) (lf 891820483057057830) (lf 10330428900450345598996)) (node (lf 11658900734477227950108) (lf 6715425576528734748700) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 68725987057693) (lf 81370236256276) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105567) (lf 118754235899992) (lf 2105567) (lf 2105567))) (node (node (lf 778267) (lf 102265520914490) (lf 891820483057057848) (lf 778267)) (node (lf 8486466157489704943750) (lf 7379535397975390371892) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 129749620613156) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227943) (lf 76972793724940) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1237127) (lf 3277149) (lf 8707745989688981749780) (lf 1237127)) (node (lf 32439284424723) (lf 85768349646864) (lf 9002983993249698086980) (lf 32439284424723)) (node (lf 63228026216531) (lf 113256140750912) (lf 63228026216531) (lf 63228026216531)) (node (lf 112434676557187077582389300) (lf 107764957872184) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12013707411) (lf 10939121680) (lf 1062952873400696868) (lf 12013707411)) (node (lf 135252682399894) (lf 83567179055128) (lf 135252682399894) (lf 135252682399894)) (node (lf 66526426882073) (lf 105012755988492) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980598971) (lf 945864779774967878) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959644179) (lf 1134996726765027356) (lf 882798990016839722) (lf 3959644179)) (node (lf 516143) (lf 7896044218846057807900) (lf 516143) (lf 516143)) (node (lf 6510321753) (lf 972858889748545556) (lf 6510321753) (lf 6510321753)) (node (lf 8658067521) (lf 1099000919389798492) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564815) (lf 138549404860480) (lf 111057654333496) (lf 1564815)) (node (lf 118760746303684) (lf 8043708256622689763380) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040960235) (lf 122608834625574) (lf 16040960235) (lf 16040960235)) (node (lf 3424565) (lf 8117513225325939146764) (lf 3424565) (lf 3424565)))) (node (node (node (lf 5033271307) (lf 3228009) (lf 9002983966861419020308) (lf 5033271307)) (node (lf 8929061900174174208146) (lf 837769590141796368) (lf 9003074066341757288518) (lf 8929061900174174208146)) (node (lf 7852499027) (lf 927851481917931592) (lf 7852499027) (lf 7852499027)) (node (lf 8121147495) (lf 129757338239032) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516071190675) (lf 117658683621392) (lf 1062960569982205988) (lf 99516071190675)) (node (lf 33539064487979) (lf 819738702581776408) (lf 33539064487979) (lf 33539064487979)) (node (lf 136354006221000) (lf 891789698409218060) (lf 136354006221000) (lf 136354006221000)) (node (lf 114852675792889672121417788) (lf 972888583004946506) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33537050976269) (lf 963877534721294388) (lf 9003074050948594499626) (lf 33537050976269)) (node (lf 1663171) (lf 927827291588378652) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 122606955348004) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 7453151215494289850380) (lf 3318163) (lf 3318163))) (node (node (lf 319523) (lf 1135020368882270286) (lf 134148204068920) (lf 319523)) (node (lf 14832722117) (lf 837769592691966006) (lf 14832722117) (lf 14832722117)) (node (lf 1639378441399517284) (lf 860285396771553322) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3440961) (lf 990873288056274964) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597573) (lf 3293515) (lf 801722104512135188) (lf 1597573)) (node (lf 10994736874783047434250) (lf 136352529055840) (lf 8707836083671761879100) (lf 10994736874783047434250)) (node (lf 131405532717255) (lf 981884780768084022) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584194665) (lf 105015306289202) (lf 7584194665) (lf 7584194665))) (node (node (lf 1206980094170578948) (lf 3187075) (lf 1098971775351734308) (lf 1206980094170578948)) (node (lf 64325524299813) (lf 1117002666804314128) (lf 9003074076237361938520) (lf 64325524299813)) (node (lf 1761367) (lf 1117005965339394126) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 891820491177246788) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282175639) (lf 981891931351760920) (lf 107756703383590) (lf 12282175639)) (node (lf 35738222026805) (lf 927825093638864920) (lf 35738222026805) (lf 35738222026805)) (node (lf 9224371956933029675162) (lf 1098983321835044876) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056887) (lf 115455701016658) (lf 1056887) (lf 1056887))) (node (node (lf 8117288054694580748428) (lf 107214598307894) (lf 990889781536456754) (lf 8117288054694580748428)) (node (lf 118211393167559) (lf 117654187327534) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443613413) (lf 122609640030244) (lf 16443613413) (lf 16443613413)) (node (lf 3440927) (lf 882782497342275596) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630683653) (lf 3490133) (lf 7748479269057321205780) (lf 4630683653)) (node (lf 129754989936780) (lf 963853888912556048) (lf 8117477227315245695044) (lf 129754989936780)) (node (lf 6510157841) (lf 963872581281824826) (lf 6510157841) (lf 6510157841)) (node (lf 16846315699) (lf 97863514972210) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706439) (lf 89620667195420) (lf 118753161838628) (lf 13892706439)) (node (lf 65424767508531) (lf 138546787385360) (lf 65424767508531) (lf 65424767508531)) (node (lf 9076798002144061472918) (lf 1135043453861691488) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140754200477912) (lf 107764958167108) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 10330573028833030774806) (lf 89620667170844) (lf 1062957271447273510) (lf 10330573028833030774806)) (node (lf 12685107357) (lf 7896017197248293535772) (lf 12685107357) (lf 12685107357)) (node (lf 14832853149) (lf 1004406080929234964) (lf 14832853149) (lf 14832853149)) (node (lf 2056415) (lf 1062972122102333528) (lf 2056415) (lf 2056415))) (node (node (lf 1319067) (lf 1116994973108994106) (lf 990899676335603768) (lf 1319067)) (node (lf 57729259987013) (lf 9297996781644673400884) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040712) (lf 134155384815652) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3244331) (lf 7969840193544191967244) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1253511) (lf 3408225) (lf 8707754996888236507156) (lf 1253511)) (node (lf 92487031319405306755432466) (lf 6442827792) (lf 1098986069003403332) (lf 92487031319405306755432466)) (node (lf 133605092909203) (lf 1117010363385823296) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028069) (lf 111063492804664) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013756563) (lf 98960543219728) (lf 945863679390810148) (lf 12013756563)) (node (lf 35737953558553) (lf 7379508360984463310872) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120901705) (lf 122604942049292) (lf 8120901705) (lf 8120901705)) (node (lf 16846250171) (lf 990900776048754758) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361547) (lf 113262784528430) (lf 93465468141610) (lf 10537361547)) (node (lf 11806208975238779568160) (lf 9297996768450533867548) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 942181) (lf 1004423673115541524) (lf 942181) (lf 942181)) (node (lf 8657969249) (lf 134153237332072) (lf 8657969249) (lf 8657969249))) (node (node (lf 4362346525) (lf 109964249792584) (lf 990907372917112888) (lf 4362346525)) (node (lf 12175328513094792527882) (lf 963869283820683316) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943819) (lf 122609640030246) (lf 16040943819) (lf 16040943819)) (node (lf 3211577) (lf 9002983962463372509196) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10403029131) (lf 3178861) (lf 9003074038853966594068) (lf 10403029131)) (node (lf 31339638579237) (lf 100062001020944) (lf 972888577166475338) (lf 31339638579237)) (node (lf 7852417045) (lf 9150548940839411433544) (lf 7852417045) (lf 7852417045)) (node (lf 7986798647) (lf 882810542942093372) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516071190661) (lf 10939531280) (lf 1062964968028782628) (lf 99516071190661)) (node (lf 32439015923739) (lf 9297996766251510611992) (lf 32439015923739) (lf 32439015923739)) (node (lf 1117012018962432152) (lf 1004413776973873164) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 139105067245789) (lf 1004423676739420234) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85835946946058649289785356) (lf 98963563118627) (lf 990889780730855474) (lf 85835946946058649289785356)) (node (lf 15369576645) (lf 981870488190664732) (lf 15369576645) (lf 15369576645)) (node (lf 1990891) (lf 14965735460) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 666609717644263436) (lf 3244301) (lf 3244301))) (node (node (lf 1466531) (lf 117660831187030) (lf 7748515319844572790844) (lf 1466531)) (node (lf 14832722061) (lf 900819985864589366) (lf 14832722061) (lf 14832722061)) (node (lf 1941739) (lf 882798991828877354) (lf 1941739) (lf 1941739)) (node (lf 3178821) (lf 81367618863124) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 548869) (lf 3342661) (lf 1062930883167961108) (lf 548869)) (node (lf 10773348927598900822020) (lf 1135024766928781398) (lf 9002893916859104002108) (lf 10773348927598900822020)) (node (lf 15906611341) (lf 100063074844726) (lf 15906611341) (lf 15906611341)) (node (lf 1957999) (lf 1004418177033715754) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 3457393) (lf 115454224154660) (lf 11476885643)) (node (lf 64325524299827) (lf 102261024309264) (lf 8117540285406610391122) (lf 64325524299827)) (node (lf 5973254165) (lf 1135017065582428232) (lf 5973254165) (lf 5973254165)) (node (lf 16712130743) (lf 1004413780195098684) (lf 16712130743) (lf 16712130743))) (node (node (lf 810731505810817156) (lf 136352529055760) (lf 1098997064119549988) (lf 810731505810817156)) (node (lf 94905178124558541550600218) (lf 83569326686232) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357961290) (lf 972854491702034444) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304224653533) (lf 1098989367538040895) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127663781805736230924) (lf 1135014320561684532) (lf 7748479285549995622450) (lf 85837127663781805736230924)) (node (lf 47834058006599) (lf 1134992876326748188) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 107764957872164) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 76969572335628) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1204363) (lf 3260753) (lf 891794094777892884) (lf 1204363)) (node (lf 129205167022219) (lf 138549404860528) (lf 1098981670956892220) (lf 129205167022219)) (node (lf 999912930287337614) (lf 900822184887844922) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679219) (lf 1004406082942500914) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537246853) (lf 3441021) (lf 945853783786012708) (lf 10537246853)) (node (lf 103915996995733) (lf 113257214492688) (lf 103915996995733) (lf 103915996995733)) (node (lf 103367511432038939215151126) (lf 9150566962934502342742) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950943288) (lf 1004413780731969604) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429642887) (lf 1116982327987077144) (lf 882808885621522470) (lf 14429642887)) (node (lf 68723570860061) (lf 981868288093667352) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057755) (lf 122605478903828) (lf 68725987057755) (lf 68725987057755)) (node (lf 974959) (lf 1098993770618060882) (lf 974959) (lf 974959))) (node (node (lf 270363) (lf 1135014320695902262) (lf 891816085010481208) (lf 270363)) (node (lf 127008023109831) (lf 7379517383576880857140) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 120952655151140) (lf 7047274567) (lf 7047274567)) (node (lf 3195173) (lf 846753699786588172) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3277145) (lf 9002857866071852417044) (lf 10000375941)) (node (lf 11142328850567594852366) (lf 1134990677302771728) (lf 8117513256112264724548) (lf 11142328850567594852366)) (node (lf 1728595) (lf 1135009369001033786) (lf 1728595) (lf 1728595)) (node (lf 8389566579) (lf 1098976173398417458) (lf 8389566579) (lf 8389566579))) (node (node (lf 3422724115) (lf 13087014947) (lf 882808885621522468) (lf 3422724115)) (node (lf 65424633258007) (lf 6862891440528599253016) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901719) (lf 118760074371160) (lf 8120901719) (lf 8120901719)) (node (lf 8255332443) (lf 1062972120760156228) (lf 8255332443) (lf 8255332443))) (node (node (lf 119307817394325) (lf 981874339434151964) (lf 1062968266563715110) (lf 119307817394325)) (node (lf 139100905971869) (lf 6863008536317934354460) (lf 139100905971869) (lf 139100905971869)) (node (lf 794719) (lf 1004411578487455764) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 120953259155548) (lf 1958111) (lf 1958111))) (node (node (lf 1269911) (lf 117660831105088) (lf 990900775847247928) (lf 1269911)) (node (lf 7047028805) (lf 98963563216948) (lf 7047028805) (lf 7047028805)) (node (lf 7449976939) (lf 14965735462) (lf 7449976939) (lf 7449976939)) (node (lf 3457327) (lf 7748515293456293724172) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1646725) (lf 3162467) (lf 8117513229723985657876) (lf 1646725)) (node (lf 133603213615283) (lf 927840484519739408) (lf 8117513257211776352326) (lf 133603213615283)) (node (lf 1089990970752647314) (lf 138546787385408) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9298276040563618513076) (lf 118760074313784) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 29139004497941) (lf 107214866432016) (lf 1098986069003108388) (lf 29139004497941)) (node (lf 66524279119897) (lf 6863008534118911098904) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526963769369) (lf 105012756152332) (lf 66526963769369) (lf 66526963769369)) (node (lf 70926889492541) (lf 1062958370959122502) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12550627467) (lf 138551552344110) (lf 7305793452179133595690) (lf 12550627467)) (node (lf 1597507) (lf 1116978477548437532) (lf 1597507) (lf 1597507)) (node (lf 942115) (lf 1062972117538930708) (lf 942115) (lf 942115)) (node (lf 3162371) (lf 1099008066416705644) (lf 3162371) (lf 3162371))) (node (node (lf 4362346513) (lf 963883583041880142) (lf 118754235842616) (lf 4362346513)) (node (lf 13893197963) (lf 98963563479092) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 12818645030) (lf 1941613) (lf 1941613)) (node (lf 3473723) (lf 81367618846740) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 155659) (lf 3260743) (lf 7231889370199221420052) (lf 155659)) (node (lf 10847144912193109418018) (lf 119859854573658) (lf 8707755018878469062716) (lf 10847144912193109418018)) (node (lf 129757137682572) (lf 900819988549009462) (lf 129757137682572) (lf 129757137682572)) (node (lf 16040943823) (lf 1004423674591936554) (lf 16040943823) (lf 16040943823))) (node (node (lf 1155085) (lf 3252619) (lf 93462246801444) (lf 1155085)) (node (lf 33538930286629) (lf 6442975248) (lf 9003002015344788996178) (lf 33538930286629)) (node (lf 7852498965) (lf 963883576398102606) (lf 7852498965) (lf 7852498965)) (node (lf 16577781943) (lf 1004423675799896124) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691192343) (lf 878301993096364056) (lf 129749620686884) (lf 3691192343)) (node (lf 138001260109995) (lf 7896107267041817853976) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733439179) (lf 1004423672578670604) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345131228) (lf 972892981051457618) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88521223348365) (lf 900819991971561526) (lf 8707709977384637136946) (lf 88521223348365)) (node (lf 47833655336967) (lf 98963563118638) (lf 47833655336967) (lf 47833655336967)) (node (lf 7047258149) (lf 108858027065380) (lf 7047258149) (lf 7047258149)) (node (lf 3424537) (lf 945832893064970252) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597587) (lf 3227987) (lf 990873288056438804) (lf 1597587)) (node (lf 1941675) (lf 702645106632753168) (lf 7969885260326791331908) (lf 1941675)) (node (lf 6510207049) (lf 1116994970222854202) (lf 6510207049) (lf 6510207049)) (node (lf 16577896691) (lf 891817741525762098) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 3383707) (lf 1062947375842476068) (lf 1171471)) (node (lf 103366241173652) (lf 117655261069328) (lf 103366241173652) (lf 103366241173652)) (node (lf 135804250415303) (lf 119854284406874) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955257345633878072) (lf 972885284470063172) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 31337759301653) (lf 107212853067804) (lf 990895278289027110) (lf 31337759301653)) (node (lf 68723570810909) (lf 1134990677303361560) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718605853) (lf 860285395295158292) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105595) (lf 990910671653404760) (lf 2105595) (lf 2105595))) (node (node (lf 221207) (lf 963877535123947578) (lf 103361072824376) (lf 221207)) (node (lf 7896134315035445444742) (lf 9150404814656219037748) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911047) (lf 6980100132) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 945832893065134092) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617434119) (lf 3473755) (lf 7969876226739257507860) (lf 2617434119)) (node (lf 32439284441139) (lf 900805692213133328) (lf 8117540277710028996676) (lf 32439284441139)) (node (lf 7718264915) (lf 109958679560256) (lf 7718264915) (lf 7718264915)) (node (lf 8121131061) (lf 105015977410616) (lf 8121131061) (lf 8121131061))) (node (node (lf 5570453523) (lf 107212584452112) (lf 972880879511109668) (lf 5570453523)) (node (lf 104465887019158) (lf 702645112269930520) (lf 104465887019158) (lf 104465887019158)) (node (lf 53332287348761) (lf 860268902083624972) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980599027) (lf 1099000917779185732) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269787) (lf 89620667564060) (lf 6936777505910978658346) (lf 1269787)) (node (lf 532543) (lf 9297978754052024352796) (lf 532543) (lf 532543)) (node (lf 1827035) (lf 945837291984273428) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 1062972122370768988) (lf 8658067577) (lf 8658067577))) (node (node (lf 1237135) (lf 10939662400) (lf 945866977925742648) (lf 1237135)) (node (lf 13490512069) (lf 900818887963639860) (lf 13490512069) (lf 13490512069)) (node (lf 8255266891) (lf 107758515421222) (lf 8255266891) (lf 8255266891)) (node (lf 3195187) (lf 8707745985290935238668) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1006739467) (lf 3342691) (lf 8117540251321749930004) (lf 1006739467)) (node (lf 6863008549520194945170) (lf 98963563118608) (lf 9002983994349209714758) (lf 6863008549520194945170)) (node (lf 7852466259) (lf 7896134315027861192776) (lf 7852466259) (lf 7852466259)) (node (lf 1135043461982748852) (lf 6980100152) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 3557007381) (lf 109964249595920) (lf 1098987168514752548) (lf 3557007381)) (node (lf 11511308765289750364184) (lf 7896026202248525037592) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 119311441666201) (lf 882782499154460684) (lf 119311441666201) (lf 119311441666201)) (node (lf 114852675792889672658419804) (lf 1099000917913403462) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 18143888187405) (lf 98966985769012) (lf 8707746001783609655338) (lf 18143888187405)) (node (lf 680003) (lf 900805693824106524) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 12818104356) (lf 1990885) (lf 1990885)) (node (lf 3252619) (lf 6936642381429482881036) (lf 3252619) (lf 3252619))) (node (node (lf 10805805208) (lf 113257214492707) (lf 1062970465587003448) (lf 10805805208)) (node (lf 129206509461643) (lf 1135006070466281524) (lf 129206509461643) (lf 129206509461643)) (node (lf 13429788193594314408036) (lf 134153237332006) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3350935) (lf 909808493555646484) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 7231925398996240449556) (lf 1138821)) (node (lf 32438747488267) (lf 10939662432) (lf 9002956967253887303740) (lf 32438747488267)) (node (lf 5302214727) (lf 927841586313281590) (lf 5302214727) (lf 5302214727)) (node (lf 7584211053) (lf 1062972119015325738) (lf 7584211053) (lf 7584211053))) (node (node (lf 9887580933094851559428) (lf 3473785) (lf 972870983906312228) (lf 9887580933094851559428)) (node (lf 64325255864357) (lf 927851479636181008) (lf 9003002018643323879512) (lf 64325255864357)) (node (lf 12544308438262711205908) (lf 981897975981359182) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 66528440295513) (lf 1062954528037240892) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5838921751) (lf 927848735823216664) (lf 846774590507466790) (lf 5838921751)) (node (lf 9224227824150619963546) (lf 7896134288639582126104) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 120410684874907) (lf 1062954524816015372) (lf 120410684874907) (lf 120410684874907)) (node (lf 9335178535360133824700) (lf 990907373118521426) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121506572181645) (lf 981884785264377910) (lf 9002902918560800620594) (lf 121506572181645)) (node (lf 98531217785703672605851654) (lf 1135009369000722478) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 122609103093796) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 1062926485121433612) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 7231970434992514236436) (lf 2483134469)) (node (lf 1941693) (lf 83567178874896) (lf 9002902928456405270596) (lf 1941693)) (node (lf 6510206993) (lf 9298059835337991585850) (lf 6510206993) (lf 6510206993)) (node (lf 16577880275) (lf 990896933328093234) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154239495) (lf 3506559) (lf 108856349229092) (lf 3154239495)) (node (lf 1499191) (lf 1135026961187029008) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 9298276025712291807322) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140754200477940) (lf 990899676537126980) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10330573015638421454868) (lf 878301993364799516) (lf 945863679390810150) (lf 10330573015638421454868)) (node (lf 12685107381) (lf 6862999529118679597084) (lf 12685107381) (lf 12685107381)) (node (lf 8389369885) (lf 122605479067668) (lf 8389369885) (lf 8389369885)) (node (lf 2105535) (lf 122610042863704) (lf 2105535) (lf 2105535))) (node (node (lf 188431) (lf 107214866743354) (lf 909834881834975288) (lf 188431)) (node (lf 1646665) (lf 7896044232040197341236) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 129757338239012) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309863) (lf 1062926485121597452) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1630343) (lf 3342685) (lf 9002893894868871446548) (lf 1630343)) (node (lf 92484965266054652776169490) (lf 85769423388688) (lf 990899677141106756) (lf 92484965266054652776169490)) (node (lf 102158438020456222074355730) (lf 113257214492736) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104933028083) (lf 107758515421240) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161191059) (lf 13086605328) (lf 1098981670956531748) (lf 14161191059)) (node (lf 35737953558581) (lf 83569326538776) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288969) (lf 76972189581324) (lf 6510288969) (lf 6510288969)) (node (lf 16846315739) (lf 1004418178912763974) (lf 16846315739) (lf 16846315739))) (node (node (lf 3959644171) (lf 1135014318951071772) (lf 909820588183715882) (lf 3959644171)) (node (lf 1564859) (lf 837755299040804892) (lf 1564859) (lf 1564859)) (node (lf 106390194929471084095537184) (lf 1004421474092253204) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034801) (lf 129755190755432) (lf 8658034801) (lf 8658034801))) (node (node (lf 8191210140627507527822) (lf 927851487487967304) (lf 1062960569982206008) (lf 8191210140627507527822)) (node (lf 1663051) (lf 927840485727911988) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 111063492804646) (lf 16846266603) (lf 16846266603)) (node (lf 3359031) (lf 9002956940865608237068) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2885902347) (lf 3260777) (lf 990873288862040084) (lf 2885902347)) (node (lf 8929061901273685835922) (lf 100059853537296) (lf 7969939306820854759498) (lf 8929061901273685835922)) (node (lf 6241804309) (lf 9298086864632337252424) (lf 6241804309) (lf 6241804309)) (node (lf 8121147479) (lf 134153237332024) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516339626131) (lf 117660831105040) (lf 972892974139195428) (lf 99516339626131)) (node (lf 67624059232307) (lf 9150404799263056248856) (lf 67624059232307) (lf 67624059232307)) (node (lf 119311374549144) (lf 1004411577950584844) (lf 119311374549144) (lf 119311374549144)) (node (lf 114852565098911132447113276) (lf 972888576562495562) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51129237020685) (lf 981891933230809140) (lf 846774590507515954) (lf 51129237020685)) (node (lf 1728707) (lf 927827292662120476) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 105015306240036) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 7748299120674179547148) (lf 3326211) (lf 3326211))) (node (node (lf 352291) (lf 981902377450422358) (lf 1099008059235991608) (lf 352291)) (node (lf 15906463941) (lf 837769593765707830) (lf 15906463941) (lf 15906463941)) (node (lf 1639378441600868452) (lf 105014769418282) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3506497) (lf 81370840072212) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138823) (lf 3342667) (lf 8707664924895688933396) (lf 1138823)) (node (lf 10994736881380117200906) (lf 138549404860512) (lf 9002983988851651575868) (lf 10994736881380117200906)) (node (lf 113813078204559) (lf 100063075106870) (lf 113813078204559) (lf 113813078204559)) (node (lf 8657969257) (lf 97862910672946) (lf 8657969257) (lf 8657969257))) (node (node (lf 1206980094371930116) (lf 3219847) (lf 97860293378084) (lf 1206980094371930116)) (node (lf 64325524299797) (lf 1135017065582231568) (lf 1098999263142936668) (lf 64325524299797)) (node (lf 48934106587207) (lf 1135020364117311566) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528305946681) (lf 891820484734795844) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429659287) (lf 89620398997528) (lf 118753161838630) (lf 14429659287)) (node (lf 35738222026781) (lf 9150512885654113337368) (lf 35738222026781) (lf 35738222026781)) (node (lf 9224371956933029609626) (lf 1098955282677751820) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056863) (lf 122609640210514) (lf 1056863) (lf 1056863))) (node (node (lf 8117414157133615939732) (lf 100066497790006) (lf 9003001997752602951730) (lf 8117414157133615939732)) (node (lf 127007486189767) (lf 119853210615854) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676933) (lf 118760074313764) (lf 15906676933) (lf 15906676933)) (node (lf 3473695) (lf 765688906225369100) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 7969840197942238478356) (lf 4630814725)) (node (lf 25841409253391) (lf 981868287690473488) (lf 909834883848290372) (lf 25841409253391)) (node (lf 7583899665) (lf 981886979791339578) (lf 7583899665) (lf 7583899665)) (node (lf 16309182643) (lf 122607492726834) (lf 16309182643) (lf 16309182643))) (node (node (lf 113259295359110) (lf 13086605347) (lf 120952453529636) (lf 113259295359110)) (node (lf 31339772698647) (lf 136347495825424) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 105013293342740) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140754200461528) (lf 107759119622212) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 10330573028833030774804) (lf 900809546141335580) (lf 1098986069003108390) (lf 10330573028833030774804)) (node (lf 16980091067) (lf 8043591149838238384156) (lf 16980091067) (lf 16980091067)) (node (lf 139103053766813) (lf 882810540257738772) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056383) (lf 1098997069152944216) (lf 2056383) (lf 2056383))) (node (node (lf 1319063) (lf 1135009371618508858) (lf 107759119401016) (lf 1319063)) (node (lf 5973286983) (lf 900818886352961588) (lf 5973286983) (lf 5973286983)) (node (lf 13282196222757368004680) (lf 105014769303590) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3309867) (lf 846753702739410956) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13490135175) (lf 3440993) (lf 9002902902068126203924) (lf 13490135175)) (node (lf 102816619602099) (lf 819754091852234768) (lf 9003074065242245660740) (lf 102816619602099)) (node (lf 133605361344659) (lf 1135024762163740736) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104933028021) (lf 122609103093816) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161240211) (lf 107214463729680) (lf 972885277557686308) (lf 14161240211)) (node (lf 66524816023607) (lf 7896017195049270280216) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973286937) (lf 860280996711710732) (lf 5973286937) (lf 5973286937)) (node (lf 16846119099) (lf 1004423676470984774) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550643867) (lf 10939531310) (lf 1062942977796014122) (lf 12550643867)) (node (lf 11806492703664705601592) (lf 900805692213428252) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 876647) (lf 105013293416468) (lf 876647) (lf 876647)) (node (lf 8657969217) (lf 134148204068959) (lf 8657969217) (lf 8657969217))) (node (node (lf 6509830173) (lf 109962102440008) (lf 115455700910136) (lf 6509830173)) (node (lf 12175328519691862294538) (lf 9298122882434240004148) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943787) (lf 118760074313766) (lf 16040943787) (lf 16040943787)) (node (lf 3277113) (lf 9003001976861882023948) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11476770955) (lf 3195245) (lf 3758407716) (lf 11476770955)) (node (lf 31339638579221) (lf 100063074762768) (lf 9002983996548232970314) (lf 31339638579221)) (node (lf 6241853509) (lf 981894676372734024) (lf 6241853509) (lf 6241853509)) (node (lf 7986667575) (lf 1004410481660166204) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626117) (lf 13087014928) (lf 1098993765584617508) (lf 99516339626117)) (node (lf 67623924949035) (lf 900803493190172696) (lf 67623924949035) (lf 67623924949035)) (node (lf 136354006106264) (lf 945860934504169484) (lf 136354006106264) (lf 136354006106264)) (node (lf 139105067245757) (lf 111063493050442) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127537679366701088780) (lf 98966986162228) (lf 97863514652722) (lf 85837127537679366701088780)) (node (lf 13490495621) (lf 9298140883638609985564) (lf 13490495621) (lf 13490495621)) (node (lf 1925315) (lf 105015977410596) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 9002677717688710758412) (lf 3293453) (lf 3293453))) (node (node (lf 1315079680977813508) (lf 117658683834454) (lf 7969876248729490063420) (lf 1315079680977813508)) (node (lf 15906463885) (lf 927841584031465526) (lf 15906463885) (lf 15906463885)) (node (lf 16980484325) (lf 1004410480452206634) (lf 16980484325) (lf 16980484325)) (node (lf 3195205) (lf 846758097832951828) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p37151 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d6636a8314a6af4d5c7f884731fe94d5e246847b21f14d561bb8464a6a748dc20b9242a6a302c4124534f8b5618a4162856904261de4437431786ae0c5a9a6c3570daa0c5a9a5c58d0b7d2f260fb8073043d2ebe2748c7889a7135426784d319092b9657b8ad995b22b945d282e9175d2b9616e82e117912b6657b8ae515b20b7c56d53498e721cbc35e53478ea21bca9a2c11f09751efe1b685d30f7e4d029a1c3570c6218d4189534183ee01e410f480590b220123c3c8590f0d4cfe38686688f131fbc3c4533d81de060299dc4d90aad4ce6304933786aa02c412353358eaa0d82999c3690b260dea998c5910dd617d2997c5950b9a07dc0399325043a4ba43d2532d8d9e1d8c3a5532b86e6154c2a883b4a65301e410e47cd913a1f32993d3270b32165492f5327a1ca1644873531b81c211a2165c35305954bee1a792faa62f1fc43e0c8af0f814c4e42e8795914a1e52367c6d10d9e1612985c5dd0c254c260a9850ca5fb1fdc430c86310c14bee0f58364a3b71b340ac8304a23f153c1ab86df0e951eee31f80e104e5069631785850d0619aa0d1c1a3037a06923d8c569263617d2102c58f04091afe2d680510731080e10191e68d771afc39886ba8eeb4abc2f9876991021ea22b3c6e90be9080e98591eb0ae615c42b7856b1cce080c00f802700da4bec2b085630ace189431391db22f61dd48dd90bd25fa4744045808122b23ec401b93090f4a1da43d887bb043e0bcc88f8277056e084c02891c5079e0ecc25a84b305a94bf610187752376167c8f4930b23d64bec31291db0aca158c03680270b0e15c42b784670a0218741ef92d70be11dd61bc87752616168a97dd2fd23d21dd62c3930b23d6080c2cf91bb25fe4bec40287750f5a42f498b92aea5fb4bf485e52fb86d20dec01c8fb100fa4bea97ec5e704064c2c2c381f30b464c4c1b685cb25fa0f3c8e2861d0b4e17c4990c569263721f444e8866a5fb172c97e5313a3a2447c10180811f6200dc04591590b9a179c98585a303e6007c2c385710ad616a495787a50ed2219c2b4836b238a0f3c1f383b084074c2c8f585870ae615c410190bd03e64c6c8dd859f008a47a40189321205a00ec993911f0b524c4c3d2876910ce123c8f2932906da172c2b4532987ea4742993c6250c4e476c070917aa643080c2b98571261647ac85e9321263646ec0228031018a07cc2c3856d01aa45ec31382010f4a1da43e6825d05e64c9c1149158a64f42f40f9930b23d6080c2b9857126424c6c8dd8045006203548bd86270b0e167c8f482010f4a1da406b91db10ce0dbc2e685690b52447a100c1f304014c960f98037040d4c8e2e585f0a64315cc2b882a1051640b48bd804301aa00c298dd30b23d64c6c021849120594c6e101930b23d615cc2b8931b00614c7e0f9931d853a081a98dc491205a11e406b91daa63317342f8476b83da0532101c203217a00dc7d8876b046a46aa98bc59f217a00fc8dd476b8406447c0fa930b23d6161c85e803f053a46ec2cf91e90ed6080298ac37b0bea4c464008881911e2202101d311217a447c0fa858704054c4e0fa8587040642f2988c76b0c0647a23b5c057238a161c1e0876a90e705b4081476b8f4e1dac4398057238a169c30e85bca6174c2c85e85a1237600fc984530f900a1dd4986c7ad255d4c2e3d68775100a42f42d091bb007e0da42c3837b0b424bfc8dd53098b0e4aba983c69102520b4a982c7a5255d205640a889d0ff94c0e400876f8ede2204980c61d0be14bfe1e391e6a5fb167c8f491e70b0e15ac036836d0c3a4bf42f892d707b94bf6015801f082a105c1d891c4a5f70da4248902d004e005c7338e6906f6122c01c91e51f62065c03d810325f305140a081d6a5ef16641508206a5eb1a4409484ba8f0b1eac44287848bef1e44431889882171b4c28e41058216006408245f38bee156c2f952ed8b9617d296fc55f0b794ae606980d103ad1c6697687b08e2f1c5c39787188f7307f415592b8800f001c00192de8853154c21447798ef21ee2979c7b71023216440852f1913a2052404c76910114bbe40492ed913a21c2975c23921e94ba644e87baa5cf202c40b5169823e075a418c5cd0b9645a23b8c77110614b96003800125c7169c1cb52e18ed621ca3e9c7710fa5202e3b5880aa5bf172c1ee52dd9032223c41752db86e20e0a3d9c7b3113e1f3a3dfc3dd103a1efa96cc5f525af205444e887ca5ab227c3d952d3846a431a968c0d5021120763ba881ca59f1d5c35452cd913a1ec2965c7d10f7b223c3de52c98b5216fa963c0d702114b16091812700614b0e09281210061046e08d811900614b0636981610a394afe2a783e308510d8e1a783628cdf020c11446698cde15bc3344af795ee4afc17382db15d14afe57b8c0905b22c2a57bc2e505ae0b8c57b52bd89b613642618b24a5774aec235847f23714aee8dd847323b54ae606a863504e54ade0df81c703414ad60e081c903414ace8f8829d217d4ac61e59202a55f07cc1014287850e4abc95890d704fa4642143c287052609ec14790b0a5630a0414b90a0a55f4abc143d2b1050e0a7484f52b1a18a0a0c8c152afa16645dc14591b2a55b46bc30e91b0994f329c26c84c71949329e65884c3194d4aae0238108a55311b423f9066a54f160c2c0806100ce00c2952c1eb06c1) (ReplayFast.packedGroup 6 0x19fc08b84a88c171b140a883510a6a1d4c0ef854710b621743f08795111a0c1c182818103061bd43798ca700e6173431380c70be221f497487cd10ce087412d867d0c1621aa9e9c11d05a54f461eb840ea79f1bd43ccc79911554f3608e82d4a7970f8c28d53ada75a0d8a9e4c75506c54e9e9d38136a78f058428f53c582a614bc361850ca7870f8c28f53c18b2a4efe9d093bd8ed217d29ddc3e701194ee61f1816b0dbe147a9dbc39d084d4ed60748180a7671d0425e53b183ba4ebe3af8362a75b1e0c3fb53ab8ec20d8a989d31303054ea611b82350825222e3fc888aa74f1e543c653a58f221fda9d1c4490a154e2e3068248a70f1b0c2855379911a22b29b5c88d10b94d461bd934f900a1e8299dc413081a0f8c2a1533590d6216a994c05300aa075a98fc7730f414c560dd886ea6130e7425e52f78ea614d42ab52e381c218fc13a52a5802a00840844ca78de6164437a48b986d24c5245bc677271522d69c08ca6916707d49a748afa26e4de2452c54926d5228e3ac933a8acf16442b3489f8a924e1a3dfc0790f7d22761aa9350912b0d3c99a488f8ba64ca2444c5492611218e1b592e290b300ec97b48518b324c7a102c1f30409095e0fc825683ff07cc0ff4365869e0d92123c355048d087e0fb821e843b07dc10e43e186da0f821c9c36b07250e661b58398859b0d4c166421383ea084a107c1f5041d08460fa821084930d5412443dd86da0f72181c3510605092e1aa824a848b0d54122421b83ee086a103c1f3040d09760fc825c84b307e412c47fb869e4a921b0c34f06c10d7e1a7835e86bb0d3c1ae437b86d20dea1cac36b07290e5e1b5839687370dac1cd445786de115a284c5490a1114362a4850c8a0f1524283479d8ff61e723fcc7fb0ff11fae3fd87ea8f971fec3e541bb90c606ea41ec86310791e5e43187968fdf218c428478390c61e0a3c8c8630f21004e3f780128f5f1fbc3d747818fde1e023b9c8590ee520a642c88288eff21643bf483390b220ca443c889110d1f1e44487c69077225441d47d5912a1f52421c8951085223645288a2909722944254839914a20e23f1c8a50fc521ae457886a8eef22bc3bb4849915e212241fc8af107d1f8645787e08faf22bc3eb4885910a223242ac88510a9211e44288468fdb22143f647df910a1f7a412c88f1049206644788188efb223c3be4823913e208a3eec89f0fb9219e44e88668ecf22743b3482d913a20b2396c8b50e5922c645c872c915b22c4396486f916e1cb2436c8b30e5921ae456872c8ad321ac2b4486990d215a2433c8670ad11e8e43785688f4321b42b441bb8f4206ea3cfc79f03751e763d181ba8f371e740dd47778f3606ea009c77700251dce3b980128edb1db400947678ece004a98ec1f30b224c72184c35106110c161a88304860f0d44183450b8a92142a251c54b0945129e2a584a6894b152c25244a98a9612a21edc36d07b50f7e1b683de87b30db41ec45578a8e155a954c48725514e6e0f5939aa70b0d5c9c2438386e20e0a085c54f02154d162a89344a6d307ec9b4535986ae4d629b3c37726cd4bee3b092faa683174c9a0531b8c7e4c6a9d0c5952649476e1a891da8d7f0dac35f52c18a7e4b02216c553085914662a7851887e70dd41f944278aa6109a212c553084910ae2a9842a85a30d6416842d586b20b52230c37708c10c661ab831886270d5c189431186ae0c42337c1fb0cdd09be0fe826e84e707f4139446986ee11a2231c37708c50ece1b983b2897f154425f44bd8aa212f225dc55109750b3e1ac82ce85a70d64169427783fa09da138c1fd04e109d60fe8274845307ec11443b586e60ed21d8c37307610eb61b983ac875f0dcc1d7446786ee119a25bc551096d12e62a884b88a43153c290451d8a9e147228dc54f0a35147e2a7851ea72713bc9c9535d86ee4d7297ac55125e91eee0fe87baa60f0d6498351498332041289fc1392013217c3c7c8950f1d401680290092292121c89f539f8aee199a3ecc8950fb145160af819aa007400c8a2539d86b21a1c08e82d2a737151c3b08556a7331d8426d853301d24dec9899390a26f44dc2378489090a41329cbc31f272944de89b847d08f2413a89bd06509224912232c37708c9401689b91390922401289bc489090a4002801d3972006124489b539788fa11e480053958a664db29c9c11f26e14e460ee831f271f05440c0538d88fa491a9c5c7590a964e1c2248849109622bc452885b10824cec0d484a6a7131d6426c853326f6077c43281810f331fec3cc536d83d64db29c3c1590d9a112428553858daa0c4a9abd35721ba3fac23b90e0870701141c153838aa213d29c0c4e109b2131c590537f86b20474167537d90be224e44a8892a6f7151c0ef85330aad4de682b925508e249329bbd07924b211ec94753758e621ce438744658c7e11929b9c15d0142066a9b8c5510d1a0e8c25e5145a012451423d913ea6df35b4795847b1d9d485e823921708f6481a232c0e108c94db62a387610aae4bf41b1536b82a61124284536986ea178c2c2431586ae0c52653d2bd194e1124655536781ae119a9b2c47108f6368c1e98d8aa6c74d8c239846b21bd4d8e87b847f21b94d7e9af8da8a6c3154427c535f9b3a11ac6d1535d8a9e1544230425b83f2096a9adc37701ae1192909c47b2425)) (q (ReplayFast.packedGroup 6 0x55c01d82070f5a1e1ca6e80e50386072c1ac8cdb033605d45a480f105c211ec5b394bb1b990af60ab847b08ee37342018de282af055c69442458f56221432a41579b8a379c15e86a31bbe1a643508baf02ae0aac6e082ad1b9233041ab834d06b2052430d8ad505c22fc417b82f5048a301a56ac357069a2be417b82f5048a2c2230dc35917260b8456a42bd8c360af49f58b988c370d5c9f58c2e857b2ebc0ab82ab1b82371413c8d6f1bce163c10087ab0fbe0bb415e82ad1b920bdc17a861b27d71cdc3a286bd1b8a35bc5d782791bce163c10087ab0fbe0bc409687a725c252ec0218dcd295a52849f58dd28c3736fc6f38cc1069a08bc6348de90c3609120abcd6f175e09e46f3858f1b8a08043d587df0f5a1dfc66083570e6e0d341ac87451bde1adc34e8c2f17323024178810f18d22a4c30480b1113a07843e487830376030c0a88157006e0272a6fc6330cc9537606480c71bb63704a6dc35706b25366070863f04ed53262e694c91b7d535e3be8098a9ab000c002821f25960972a69cc6905c2301a122c609048a1f2c45854d18c6a09c2a67c31f177953369fc809ca99701cc04e54c986ae17142e582290116375aa63c2f5294717345e44baf9ade528c6e08baf04fa37123bec77d0f514aae0cb92aaa98b18cc384866ca98708dc6e454c1833605d459bcb39166e0c845a254bf8be2529e2af85ba975f3714a538baf1b9a52ec5388de70d3a01a46f794bd8b420e0aa5dc7370e8a52de35b94b50d792ebea5381d10e9207540e1859b007e081c3d392e1296e34a40a6806900ba1244246847b1bde378c6ed8633175e1a5427884611bce143ca508dd308520ebaa50c3bd0b4e4d2a5d7d4b71a5200fc2cd82070f5a1e1ca53812d294212446f7848d1bc603c40348dc529463704538933f1b9205d46f38cdb06ae0d641168dbf05ea2ebc16f8bb2a96f529c0a494b6a97312ac9ad54b79bbe3714a588a710d46379aa58c7370e8a1af2a54c0d7020d529e1ac8dc515ca529ca5487370e8a379c35e82050f4e4b84a588dcd296b1684a59c3d3070552c61ac8ae50d2a52b41e38359295f2e9c56e82dd177d52b61db83d12696169c6e954ab808616841e992daa9531cdc3a28033007e37342d092db07a61af2a53c3591b8a2b94a52c7370e8a1adaa51c35706b209c43dd94470c6a376c694847d1bdd52861ab8359018a031c1378dc0a93f18cc9b3548589aa5212a4ec3510d8a21aaa25c1c10392512aa4dc321022e19fc12782d7059622543eb87f0952f526c54b8c7308722a6254bc441086a2a5aa4dca9b18ea10dc641549996762f4c1938bb4a92f117425f549583d607a454646398c7a18e2a49c6c50de9524601d81fea91f071c290548d810a01ec206548b87924d2aa44c16b0dbe1472a20c7532881521e0a886c5060952160888677094d520e3ec87e48fc71f8c45654818f5e1e8a9e7c327279d51fe961803104c20b4aa3ec26506294c4e0ef81530a522fce9898556975f2fcc2db8bf6859b0b8408786790599134e26991f30d3e4a8a269c69b0d4647da268c4d3165a2c442688b2089a7134c5d78caa89c7136426b8b148997132c2714c3982f205ec7bc44e58d8a1b0c61c44cb89ca132a592c129097d138e2718c7d09ce2c3a271c4cd099e2c52265c4e309962c92a3dc6770d5151e606f80db03ad310636286c3188151de0af8339033551d6361852b268d51ce0f1832b0eaa0b8c1b0547186ae057c0eb546f82be0c5aa36c16128d70fa428f4ca18a62136c9b64aa9955232e455f843719412aa6554844108723272554cabb086a2aa2a34c15d277702ec9dd543d822e50f2a33c441190951960c892b8a8c709e4a238286a8c3012c083545f860e51763f187f2a84350841bd534d86824d329d5c1eb27552fb629d8beca8b7057c9ac545985ae2a023e1c6350cd50c2699c87c30611515e0f393390ebe1f04a2ac7f106c9514e0a9852d267951461198316a85b50b40c0544f808601aaa26c121059d512e056819aa893093c8ed544781aa09baa22c1290979510e08f84bca883155c9b586f2a87f0ddc1ba851aa87b19fc165543b87d605a428f543980420402a1bc3e3286550d608b867f262950ce39787330a3e50c60e48428a85f1e640c1542d8f2e1fa23e1c7e30f854f3e0a886c5279e060a3cdc78f0f3550ae3cc86f2a853047c984542782a6142aa12c1c90a3d508e3c08806a84316fca0fd2e10ffd507639f8714a837136c9cd54198086041aa0bc043265200c2a0ad21f207e12448ff5413a6d6155aa08c78f0fea0d929e1c6d32785503e1d08426a013077c26d80e920124deaa06c56d0afa19aaa01c2212805502e421885ea813212c42e540786c6060ca02c7970fed14363df850ca80709a4018540182b6057401853ff8c664d6a9a6c15f26994026804813ea7fb168433553fb8e621ce438a53f98f02220a9fbc22904794fd6344874a8c7318e43a553f38c1a091a9f8c5bf27df4b843d353ed807202729f5c05700d51b7636e8316a7d31d9c3d28206a7930cb49e4460b864e182a9f3c21526714f962d092daa2d315448b453e38eaa0d8c37a93e1911a1fca9efc0f901e600c29eec7810f452fb63698be982c24f0a538cbed14e22fa29edd2e110fd29c62208a70a7b31ebc40353d7a74a04f29ead2c305a9329e36f85208953) (q (ReplayFast.packedGroup 6 0xa0413f8d7f1b72348c0ca834b2a521c346cc84731b491f4611c86951aee055c15c835706b23c543e8812d05d22b945f8952d181619246dc9529055a36646bf8473064e36940cb8b48aa5b36cc6bb86e1068a35fc15882f52a5235cc6cc952d0c5a033c43e8ae78f9a096a3e8c6951e2a011c11c8d7702ae0ae43e88db908f2122c6cc8da501ae065c084823505611f466d995291b3218b4067846d08e6096c6cf8da50fa2065c4408ae70cd20ab46bf952f05ea35cc03f856d0afa1992a97c35706b22fc45fd832d168d2b9e1ab83590dc21c346bf952d1ae60bd40a48ae6aa5b164c03f85c50be954ae1ab835917462e9418f8b34aa53011c6d9873f0e6e072c06b863308ce54a46d2851f1bb635cca958715055a0654963552b86ae0d6433482ad1afe1bb417a8bfaaa5318cc06b8467008e36cc1ab8359032e04241568d7f0a7619942b6807f1b5a35cc30e82f517ed3c566bb815705720d5c1ac8d2308f612442468d991b7236943198f150e1a35fc1578ba30cd60bd42b6807f1ae53c563348235055d3536107856104b520c6a6d88311b0e36646a695291b720aac78a55299062361ca6d84791b3135361ab8359288e09c431a8d4c9e2b11ec6914d4d9b72361c2488d22906353d44188d4d1e2a357ca6d847b1e35549e1a182b4aa4318d41548270a9fb0314a7e54e9864e2fc278ac8311d7935364188d4d1d7935a619086549a9b34441ac80d50f72536c6a6407f86ae01fa6a6c0471a9a3c9c23684731e7e53a47a84d4d808e121423c848b1e1e53a478a483186ae0d64418803f1a9a549ca234d4d906200fca6d835706b254846a684791ad218d4138952784f2549aa90c8312a4200fca93c2050f5a2014a92c3c706f5548641894db06ae0d6413c82a104e218d423d8f26906309341ab8359106209e4a2394c9054234fa418d4db1d5209341ab83591062511ca648eb588fa34fa418c20119da1ea43d3888125c208e4761861d1d86536c75481570b5216eca908ecb055634fc23b8eb507fa08b441885f0aa470d5c2ed807eaa431a7472a551f8ed217c2a8ecde31105546e2d3861d078216f2a8cc6a30b7d3bfe2e685cb1c22376c77f52e7882e001c97392e4aa2f337c6ed8cf8aa2b169c2de55138b9a54462c485a7078218742de93db0be1543e97383dcaa1b18cc9aa550b8dd222e26f7c6ed1bdd542617a8dfaaa0f081ca82d3d906f5540e3198584aa032ff41708c50a9ff15f411454fd81920d5c1ac94db04ee18d479354fb80e601d46fd8ddb1d4553e614b8206a9ef20443d0534b85c24d2aa7ad4f50b1e16346c354f59d7a166c6d654f3a5c216eaa56d4ad10f553c6a6d8f14a9df0d5c1ac80d504ed53b6088947b29d717dc09c54e98292065c08154e78b3a1c2433254dd807e537410354e58d3a29c2a71c03906f6508ca6554e1802a008408354dd8f4e4b84a5054c986ae0d6476594d11c51530e08483490cd901fe03f8228a7e301cc04c53eba5c216f26f4d30f06f5378e3d792ae9bb70d5c6ebc5e3011608a26e9c8670f4a08026e6d3ef0b7937262e6886699b7163c14a8cda9adf174c1ee4d298b1e336e9f88204975f153405c81ba8edf28cc16f8a368acf159c3b78f3f0d3a3cca3b7c6a30d3e3d722b3ce671cda1a6c73b41578ede37346b78567006e336c2028de90b2a53246e492d90ede37346b78567006e336c2028de92992072c9f5873f07f2147c6eb80031bc6055c69483dd07be105c2818dd31bb60f3c9b3856f0705159e3b78dcd27d6378c2b38de9080a0fdc66d8dd700ea2ebc3d6877f013a05eca614baf9ade2ebc13c81fea9770f3c1c145678ede37346b78baf04f2159c66d83f91bae37246f7c595040e1da49764dc9a7d6378c0ab8d29175e1ba46e44567a99235bc2ca93eb1bc6055c6948baf04f24e843d488810bea159c6e4c6ed1b920ab46f754ad8f5e08029f5cd6f175e09e43b78dcd08020fd42018de91bae336c2ca94c9006e4e8403a8de78f4a1eb43d492f10efe22041ee8099087217c23b7cd6f175e09e42cd803f040e1eb4402876f06f5377ea0281809b8b01d45ccc7ad0efe027230dc5a70725055e0ab8def092237345cc859f1bd2532430d8de70f5222046b7859926012e660ab8def0922373424494b31bbd055e0ab8de3091a120c6e694b51bbd055e5cc81570ad616842ce8de71b9a37a423d8ddb1b8a186c3d688051ade00ec9994dc5876e0ef46e98dc1895636fe02b83b29733055c30d87a725c21e9497880e5175e0d5c5cc8dcd08f6376c31994db055e1c343328de70d2a52846e984ab08c24d54280850f004e00846eb94ad076615d41148dbf198301e42e983de973352cc0abd4dd175e09e40ab8d6f0076186c3d6878701e21cdc3a28ddf090e11c46e68ddb080616843198cdb02ea37245c9c70d0d7a199256ac0750139055e0728baf1b8a04cc6ef94b51b9a11ec6ed815729b60aba0abcbaf0266377c0ab82e905ba03a4a6e8d6f06b2186c3d287a70f9a4b846f38ad50b1e15842df8b930cc252cc1e38dcc97270d0c5a64ad582ae2ebc13c82a91b8a370416e825a8edf0f1c6f3461b9ade2ebc13c9490857b1dbc3d441579ade379c2c78baf04f2055c01d82070f52220415e8de929924c0215ed4c302ae03945d7831b055e536c6ed82bd1ade379c5d78dc529b6376c18d858f04f2) (ReplayFast.packedGroup 6 0x55fe7b0957f091e358aabfcf612ab611d478f4e158aa2153c70a8f1f0aa655fc1f9802708c555fe70a8f1f0afa4d7270ace151a2a0ff41fc957eaadb15442a98f371c3255b2abcc2ad0cd93856ac39581011e36c411e80372b023d6c2ca95871c2a01ccabc816d261a0272ac3c54f0aa655f604585e307e555e6abe8d632af23b0445a8aa102923cdc24f8ee5079e55d2abcc54f08e611e4abc8f48ab0b09e4370834aab0718d413a558187ee0fecabfcec108e63d22abed57d08f63b04a5a847d1ec155f62388f36aaf33d84594c70d0a852c663708542916b2a8445a8f1f1632153c2248b29164d2c662a7855308922c6245ad35d2ab6358c3198f610ade22d479b849129663b0245ac8b52ad22a84224854f09862c9a45ac4c10e6a1d0cabc86b51ac622d4abdd55b1e3d552e2a885532a952ca621a8b28916b15442a784f9116a3cdaabccf6109123cdaabbc5510a9e5562abac5510a9e154c1d683af0aea55ce00f83f2aae30354083556f8c6a19b2ab6c49f1dc94fce05c93f2aacf0f44aa44aa18aa2154c5509566aad7124423d8f612ad3557478f47e38d9a1f8ca2455678aa2154c557cc8f195210e45564aa1955e10d42208aa0955f15442a98c91086e2abaab2c75f06bd4f869f086f2aaa310e4647554daa9a3424aa8956388da556c681555f89aa2f6aaa6d54d2aa3557c669554f8d2a4d840349382aa9b3454aa881492a9e16342a884f90d2a5534ab0c879100a0deaaadc5510a9e556aaafc49108f63484681955d8c664d72aadc0d708c555661bb931aaaaf06642a155558542081aaa9c551029213e2aa8c03f19b1553e2a88553076e0ef4aa48cf6aa9b16342a88553294233dc66e85a90b7e552e1db954980ae0ebaaa3c7530df1551636f816b062d550e196832715f118ae31586c504b955062a385310c92228c9be86a8aa7f0cec9ac541fa83e16f2a9ec3c90b1a5462a9dc0510421379e03a85cb1bcd4c363bf930caa731ba43ba551daa3a4c02a9bc6d30a3154d62c792aeaa671624a8d93ef255d03361b780cd00e21d9aa53c5f30be21924a53553182c21482a95c4ff0d0a13daa91c5cb2601535603a85cb07b9501e24e869509f54b6639c87310cc61c42746c08901160c5a592c6911649386602b83b49c1b01d42e592d907b933fe110816706211ece067828304ba1ecc103455d99fe157410087a525d21f3470c4cff84b253543e987ab03fd33ce2ae82068f870aac3e1412f99c604bc13e8ce6825f3834675812f1a16166c01f815708e633fc319847f1a0a52e46738cf3057216b4028820704264b543d3412f855a0d5c0cc812e9c1b00fc2cd82070f4a4ba43e68e0d2a2e4bc4966815719ce0ae4746825b0ac61584311862d042633fc00493670a020f7a746c1570016084c2d48d109c1b055c17a8e0d1c313976319850f26cd386612c82570ac6003c10f4d4d829213fa67cc59b199f00fc1034217aa5a1aa203fc07f042e333a66fc5990c4e081c12d87b38f9a1e92107ccdf0f4a081c2ae855904b61ecc1074cdfa59a1f346a64ccf846a33b210bc07f0fa220c40ab803f0b3608d46718ccf0512031c10b8cdf19ce0ae410387a5259a1f3412d85610c4618b41098cff009a01446798cf9090e341267cc35707a212ac1d993550aea009c1144217818e0a242cd803f08f61234243849119fe342c6828d1d0c66339c0ab82b9040e1e9496687cd25e2096c12b85630ac2083c1098217009a014467983d109560ebc23084150a02143c1f08cf89bf30f440354baf83ba501a447c59b007e4aba097c70d069501fe3e8883100fe39f4675812f045a37e2097cd391cba3a5c01f859b1c460a2410387a9110217342fa86e1055e17342488e9b007e166c14482070f5222043d587df0f4a4bc497487af06d2330c0ab81f5069a0d6433486951c323a447278e830b520ae403c888f26824bb43d18ba505de090417e82ff07ba1d5431481e3025e2ebc4374e5d9a720abc23d848d09223a2474694c51d3539063848e318b3a19b270cc48d07fa3a3203fc7d11062070c0e5807f19c6066c14182af1c3137de0ab81f506ae37da70cc1572a56383615c8ce69bef082c10487a30ece17146fac06d045101fe3e8883100fe0abc4188e290506055c1ab8359045a37ec17a8ba397460ae472a4d2f85720bba03fc2af1bee34bc2488e4908f638c4319848d1c6e0a6c2cd803f040e1ea43d3888125c201fc6fa86e10e123904702c5cd0be937d60ab86690cda1a542ce8e3b1c8216a430e85ba80ff392471886331bea381403f8e410b8a15b433686e10be937de0ab82831cba37dc15c80ad2a553816a918e191c0a3834a62c59d298937de1168df69cbb0a0c2cd803f02ae0d5c1ac82f5040e2e8c3d282b91a660bd4974934106ae0d645d181570572123472e83fd1cd554b63fc889a8fa320c46c387d11af554a63ad8f158d52226c3fc83649b331d6c1b247d18fa23352691c2ad06951f4611a87d11aee055c15c835706b235fc78a82af045a35cc17a8bfb2a5e065c6d282390dda36ca3e8c7d11aee055c15c835706b208d46bf8f15055e0ac4691865f1b322fe46048473063e36940cb8b4c9e2b09ec0ab82b906ae0d645d182f5045a35ca691cd7f1aee0d5c1ac82af0562197c5fc952905ea548c6b947d19aee055c15c83570d2a08e43e8827904f6)))) (q (q (ReplayFast.packedGroup 6 0xe447b0858904564abc7018dc90f494cae40388010f022c66440809d0bea05b458c530f806e365c01b80391c8a0e449878d8a9ceb1a8c5544e459c8a00dc6db4e45872239143d295351b6d3916aab92cd0f9a55ec1c881d30e8636dc73a82d51bda4cac3dc85a904260ae4722557baaae556c79181d30e86002c73a8db705aa37b499587b91c8a09f431682b904b555b62c69524aaaf09e4aad8f23072239d4aab82ab1b6e39146d880cf0c5a1e943e6825b057237b2aabce7504f2556c79183910e6a1d0c2a78f670d6e162c312869d1b6e36c43d588850caa1b8423785431e7a03ec9b053838332153c594532b9cea0e4439a87431ece1adc34e829714e14c3eac48d9125cf0f04973477d8b5216f222acc93012e10041c884551e3e1df42c68d8a9e3f00e46c5477d9926025c22a877d100e1e0498784012ab63c7a987c54f0e12150c0b6809d00ea365a3bec45508020e44a928d8a88ab4cac200955b0722153c2c7803708aa1c242a1816d03324c3c40395251d4e38b473f8075050602743be8db0a61f00dc6f1c58f1bc5115601b83910b1e100498784551d9d4c3e01b83910b1e10049c18455a61e11529c1c3910b1e07cc99584011d4e3ab479b8e2d06da18b41458db10f4a219c2e9822f1bfd4cae20083912aee2e4c1178f1f03e6163c01b932b0f4a1eb440284551d4e3b3c7568f371bfe0db431285d310cd11561c887350e861adc22a532b806e54d278fcd8b1b7a11e46ce4d2b8b5235c25c9c6350556390222acb9306f611541db938297270f241bd464583d61d841b292fd273511567598f4308f23c4a04bcc930722352c04b84551a86163401c83bd06f61ff440484171dca34aa22ac36d072255ac2a8854f0aa6105c1e084011ace16242e5861d29aa31d44f78c971922205c978881d06fa4b8443e87a10b7217b431184550c8a1a54370935d0cca41b204bcd472aae324c6a58b931a8e34ac0fa807506da0e44ab5858d0072552c1bd8805012e359c2e587a10c464d742278d50812f00e42c6954b06f61ffc97088070f02154c2a8956b0a9e16fc2de932b0a8605b404b84410872323c2638f1ea657552c2c6803906f61ffc970956b0b7e1c246b6869b1e3f4c946ab4e718c3a17b25c9cd47038a07340478e71033656246a187350e864c9402b8f1f265635b42b58577172539c66a38e712aaf56246a14e71872255b46ab80750b1a00e41e4837b0ffa4bc41ef85cb1ce2359a78fc07500720e442c68d5707920dec3fe92f107b61ffc970956b0e6a1d0c2a786430d361ad42dc8435196139c66ab854f0a861c242428d6c9927324c7388d5d1a963c7caab556da64a351aab5c5a91a55555e6b68d5d0916350a78fcd6d07223c7c2408d569e3f3c7c6a8850307a631c4ac48d4698e3153c2a983c1082e31c278fd35d0ade52ca738cc931ce23c7caab956987a6559e39a87430d6e4e0aaabd55b2aae11ac2408f2aaaaf3d0c23a8f129ec316a46ec4f1f9ce2324c78f955b1ec2122c795479b8f3604da992c5510aa6559a72fc69d1cbd3d867388c9308e63c7a7a4c69d1cb13cde2d48dd09e3f3b3caad84751d593c0eaad8eac9daf035413a4e7199263d54047840f2ab63c647388eb90b3e11bca598f309ce3023c1bc840a9927023c649840a9c7f023c2054c93aaba023c2a88553081e52d47388e3f1e623c6464995891dbe127c20b8c8e99273cc426184d91d2a1cd42a887430aa6105c35e8c929d2b562476f4e3faaba38fc7898555011e3a5420b8ec1ab123b5a74ac1c5039a153c2a98c950a5a14ac5ba8c9f0e16068271fc54f0aa6140c2358e3f2b123b6c20b8c950882325a71fc08f0a9e38fc2998ab29ce33bcc77c846b1df938fe0e281cd0a9e294c55981a10a621c2c55b4e15806e4aba6d8c58f2649358e31a80d5055609d2551c6a5112621b21c8cdb11e6e2a8caae8f1f072211ac7a44391872236c479b8aa31ac63b04aae8f1f07ea3c0cac5849f082e15442a984db191d36c66b18e151d81358e551955d1e3e153cab584731ac63d246d88e950e1a555a6d8cdb10b3600fc7388e3f051e541a772c0510b5a0e5a71fc391025a15441db957f09ee3cda551caa31c7e3b0270ac391025a154470a4e3f9ec20e4409685511dca358c2448e3e9eb72064a6a4ee59ec20e4409685512ab63c7c2378e3f9e6e38561e984f695472a8c7b04d158dda17d245ac05726550e461c88ec1116a55ac6b1955b1e3e11b4ac04aa3892211e4abd8d6287230e4478f8aa108920e4478f95691ec2385478187350e86153c2a9846f1e6e1adc9c183cd1dca105c64a8c9708822a8a1c8d55b1ac6385478185510a9e118c9ae80210aee4cac7728391082e55a47b08f5b1c2a3c0ca6a8d15080655b21c8c54f0aa2118c010935d0aee4cac77295691ec2556c6b18371263638fc063862703f23d6c2c88e151e06172c1b68aa1103a20643d0848f07223d242018d1500ea00d43b65569aad21684ac694b31e6d5636550849f2b173b94ac4c5510aa65622abfd54b07763b92ab6c48f1e913d6e7ad956d2afd562602b83cf075d55b6ab68f49116a557478f84771ac611acac0c1491e6d55b6ac0956d2ad6358aab6c709116a2a842a7955b0a863c7c07d8e410aee0524ab6557f9eb63d84abf8f492b12556c78f840108f23b02ac4cf611ac61244ac0c4011d81) (ReplayFast.packedGroup 6 0x359c698838509820f526b3cde319ba359c6f2c4031bc9359e6f18cdd1ace37646988553080a37b42aa861d082e326a6b3cd31070a13046b38cdd1bc72c6404b4d6787f20f5258ccb191ace37a46f182951cb2557423d8e649bc737a4aae8d670b1e34c42a88e17090e11ec6f18f129c2f37a4aae8d670076163c58c8d311d5a11c475982072a9e1e9c970858f10d20f042df4de9963237446b3858f1632039469885510a9e1244243936f1e860ddc98d8e4d0512378ea6e869509f2375603484f49acf2c646b38d8b092236f26b3cd672aba36726b3cb191aaf11ec6c54b19963215bc2d0935d1aae36f423e8d9c9aaf34c458c856f26ba16846b3859f08060fd46f1847d1be52c6669894b30706355c200840307ea375458c848908e2378caae8df29633163c77c8d0916323cf26f1c58f1a063bcc58c8f229bab4d946d18d9d091255746de4d679ace3d5423e8f189acf123c23b8f2a9aaf355caae8d671eaa12247984d67891e120c7a14d579aae120c23b8f129aaf3c642388f309a9717142e58e171bb121ee6f1887a9a63375469885692b12374499284871bc134c6ac48dd1264a3784696d55b08da3772649c03b2aa922d61db92da90d3169445a85a90b4e37523e7c7b91b850ffe44085ec847715a404b955b0476367466c8405080e362c2398da8847715a41ff87cf17aa08ec203873d039a3a3c14188691c712f5604b8c931a1d21a6a288d628f9f025c3e7886907fe2f542b44c138aa2154caa44bd597aa08ec3e94bd583a61d0c16a87b88fa71f4c13e828f1c4d1f4e72982831c411f3e2b4955b012e101468194ab0fa50ffe2b4955b0b3a025c3e78c1307fe324c6788d031a1e012c1fb92db19fa140c5ea84171a5a33da1ffd55b07fe10142038ea71d5a3ae42818bd507fe3a9c20b8ea1264a11ac7594bd58a9e154c5ea8c950cbe32662988c9898270e4401f858f2a0d1f3e1c8858f0f9e00fca8347cf8ad2556c2ce80970722304c3e7804b0802101468792db1a0634b61e687d388d634223e7c58f2ab6074c3a18f371d5a374416a8e590f7238b431680cf0572096c3e787d325aa1eac1098001040d325e2a88c7198e2557c5704c71899a139c56f4c138ad2556c04b8c1310d231c47564c138ad2556c2ce809703a61d0c2a7855308020fdc2028d0f0f8633f466e8cf71a06105c67282d30a0633a415c8c1298e30e441ff84051d4e3a842038eb90a0631c41ea806926c121a6aa68cf08ad3025c1c88cd31a4e15a46b3858f10d210146a18aa1807e37a2434caa1080a350a2b4c3911a4e163c04b8cd31a5a325c6b685691a960fe41fe8d431aba0f1c01f950a8ad3325c6b68d311a5a0e44693858f03e655ac04b8cd306da15a444088691542350c2018d5d0dd239c2434cd2703e6325c1c8858f1a5a55ac6b68d3106da21a4970861d1d0e16e264bc09719a60e4464b8aa11aae16846a14c979a5a325a70bc54f0aa602041f94d2d8b9617346a595871a59355e1db8aa11a86351e02492da992f385c693809719a60e442a785531dd2350c2018d5d07f2352c281861d192e320465784170aaa351c1e68d569dd3163c01f930306f53a1e2b488810c9217b2698c5510a9e18943138d512ab234c2707c8710b71372630e8d75882e31d2695c3c3077a3aca649d54d080233c23c0c1f70b1237223bace0f170d025e04b95870eea324c1fb8d271e3e35d41fb83fb0722362cab688070ffe1e0497093f1078e16340e987430aa636a47438d2b1ae20b546be8439088216a460a934b16353a1e0a4847f1b4534ae69585bc94a32954528843514ad39fe0bd809c9927324c3ba8d269c2f55746a84c939c2e1dd404b83911926556c9af8391192636a473f8e871b1539feaad84731b39324eac38d7507ea362c01c85892a4a173403980391925386e1e495612915385e6db8775812e0e4473f87751c2e359c7748e1b2ab63c8a774c5a91bd9386e2a785530b1e4c144048e1b006e4abc3d687a70efe201497093f106f616f476395891dd210e4220839308923252987c279020d4c1601b858f2609386e1db957507823ba2550d54b077a351a15ec5cd0b1e0af45504e178eea173401b83910b1e5472707ccb50a5232ea3bac0972b0e39fc0478d2d0eea08f2703c5f30ed24e823bad587006e385c1c88e071c1e4c3c2c7861d0eea153c2978535195d381eac3955b2706381c70d83f508f237fa987c0370b1e153c2a992af0f5a1ea43bf8881013a01b41f985c526012a8601b8aa09cff00dc1c8858f261e201ca928e7ea61f00dc6f183909cff153c04b85530bb20fcc03683f707f600dc1c8858f1d724c3401b809d02f608dc73f4f61853a36c2769c0d502013a1e1e994ab2acd397e20b8ee49c8b508c04e4e038f9a0962649c54f26552c66a918655882e21f422ad2f129a9025e649809708aa391432a85cb00ea4c3c1c88589011e2c647018e5f0dc2383420684172b12364272fcc93012e115472283910b124c3c32a80750a9e150c0b6809d0f02220ca914b198a9e1eb43d4877f1631380e1c88e45261e2a862c492ae8cab4c3c1c88e450b12365c32a92af0722556c77987ad100a380c7539589296a3b4c77c849f1541380e2c495248cab0e4478686551c063a1a32ad55b1de618942c486eb263a0a743d588851cbe1952701d55b1de63c3431281f306de)) (q (ReplayFast.packedGroup 6 0xba458956178bbe08a2aacd559178d13466358b65064e30b2265c4cb09a11c76aeb871c96bb0c74194832b16b9585617482e515b9584e1728c109887054c0a88c42ac2358445a1831f17755846194831d16b1583e03e807b03ad583602c83b0ac17093ca1e560989de510ab03cacd01de2b82b02c4db09be3212b01c027020557f617095fcac031a7494b55f383f607f44e4954b13511e2eaf9878aabff0ddca448a14a9d753ac35655fd8e9e57f2aeec4e12bb957f60ec84e101d21924af853798d864de2a83c33904ce541a9c4c0e9271157a629995e88fb73cdc3ed87d710c21e4444888a30272123c35455fb8652514a70cce1907a957e606a92aaabef07741948360ab230b94ac855f583ba0cb444a952d2bc157ce0a98776abc715dc2be8612908b578c422558183b20d843fa87f70f1e1e5cac055f1821e19e4ade547385c629c2333c667050d085e17494730c96085aae0c5372b8157be08795d29e8707947a155ed82be0ce412f8314abd707f416855e983b2155c42f885d0f1e1e54ac0d5810271579ea4e86c5064e228437948ad909622b2af2c537285b4f0c1938151285937663088dd8abc705443ce55e18e9e192435455dfa0d611b482a55dd81d6193cade55db808e040aaecc7330e82196435b4127897612dc09383b0abaf0ddc1b984b684c7098c16955d584c64f4aae9c4db03ca03a489f937aaba31b340ac850a8e3b4b1425e46af8c6619aa355c6af0e3a1aaaae7c1610339573632486f2ab9702fc0eb55c983be2932ae3c53b0a3d569625e95a5096d57169aa8520991b32343278bd2ab8714840e384beab831bcc3ccc7990301504e3298a7086071b141815237a826524a70bce1724ba0f0491b55bf8a7e4f1aaded4eb0d511f8e2a487e2ab77009c01080beab73097c9835547a826551aadbc117094d56d607480eb16851f8e1a987e2ab6709dc15955b180ae109aad7c3b921c556b63a985310aad56ae22484a6ab53138426f8c88ab4f0ba416e8c24ab4b048c23355a3a09e41641de9070ab43097ca9f559f838e0b4aacec10f1e6d566e28f851902ca4d52accd3a51235565e2d38d28ab2b19e417086acab270e7430945f78bee04f2ac8c32925f9563e0b5816308cd563609e85f70d513f3e01f80371f9d04a609482d4ab1700840354bd988662f62a9dc5ad2a754c3642587f2861700dc98693f0835300dc986809a830f0c2c1594185830a069c0c3413f80764aba09dc13f035204eaac0c1af030155fe2238496aaf714842a1557597b229bc21b8be6aad729dc16d8a62aacf313c60782dd16255586ab0956714620b6c519556785c20b9c52f5561950229c416c8a44aabf557c5388bad05c22b8aaafd55f05ce0b6c57a555f984a0b64598555996120b9c6345557808a01aaaaac055097d553e29d870eaa9b54f459884db1971552e0b58318aa83315c21b8c62aa7b138426c8b2aaa4b19e47a1552380b612c41d944e389b6138aa8ec6c310d553b600b94ecaa371ccc3a086610d6d542e06a8272a5fb4e6c97e87fa813f1a7494e409b813e000c04d550782be0c52a76c01f00d5537602b83b0a83f507c1bd54ab82b6038a70dc58d1c351ece31687b2a92f1354a7648b98b2622e2713c1e71c4d04be418812ea9171654a915487806e54ca73fc0731cfd337e1458cde9e871d3c7a153018b124c0245bc4cd116d37769c08ddc98df00ec637546d8b5254f2a28c5892a3551162c992eca8471624a9148a58a5a2292451c54711454d762cd935ca837049416a53c98d12525a9e1c327290d4dbe29e946ca6cb07749e4535f8a764f0a5f4c53d17d121660f988588ff71d843fd52c18a9e4b029aec03f06f54d2e9a5935d137e0c7c4aa535d86420cb449c534b93522754193893ca6570f041e390d8a63701cc2e6821ca6274ae408453058a4a506a981c3e70176109a96ac0430292041a95ec0430b420f3c96d4ccf8b1a333a939c691288934be13e8d2e9e871364aa04f378cf20b2a54bcaa5152d3cc60b0851c954f1b5c5534f1f80b60eba774c1c7037e0672553c16108b214f428e4aa5954e2a94219843f19352a965538aa508622ae22eec5dd07e52a9e21e843b085e2a9a747c5af07613a1e02c81d69ce339c480d82831fe539c614d82852151389e1ae93171139385e1dc83c724e537ce0ab8e6d1c2238ec17a82b90ab904be0978cec9bdb18e413a491b83c604e248cc919123616126f4c1dd03ce078c5174de58a8e152c6554adb9bca03bc0748ada9bcb2b240758b389bc7112429690669bc30c7418f8b40967b0c7418f8b3c9bbb4af459692bd099232aa151c24f0545376630785849ba318d43324dc78e661cec3874dc38ec61ad26b8c6d504be0cec18a81c7059d33762388489090e33747674d6783be06026a5c1df030534c616f82dd165934b630e8417093e324266ed55d1d5931be14a82068f9f1d64989423b9a620dac43481d30e862c6404b856919ba35c4aad81f30b1e37743e78d2d05aa1ee46e1862d18de37441de8de30476081c6f687a51a96219a637cb1918de37842b4809719ba556c6ee94b51a5b37cc23c84751bca37423e7c7cf1be60a5c6e347cf83a61d0c6e382d504fa1f3a637cd310786359c6968dd1163215442a980970ad23374aad83f91bba376424f841718dd34b658c8d2d0ad1378e01f8d709acf) (q (ReplayFast.packedGroup 6 0x35c0184df19be25c541f19718ae370f2c7af537186e20df49b857198a9a151c7b28f5f0c3a326ab8bc2e92b795c566f88f650a92151c7af861d195d37c61ca83f71d990e561ca8803878e3d7a1cac0431b76152c2a3935d0ffa200c3ff8809108e4b841ca812d029239e47a084eb0d463d7a1cac3950a9601ac7af8df11cf21afca368eed07a23d021cac54d0a96013402b83951dd95bf62a685472df95afe2a096beae270514a0b571189e25b72701c2b903fe15743d285631c055c3e220843917ad5c3632b865d1bb15c2e1ac86870e955c261a38716ae0f1a1435b57058d1a12f2646c63904e128b6a098c8c930f504c516864f130d504e32494128c6f18ec31b874aae071a243a5863b097d5c0623a90dcadff11e487c56fda6ba110c4128800adf718c4317874aadf31b0c29586eeadef32b41908c3ca7170c5407186df0db21182734c0b92715399e7348e6703ad5bd63ca87f306b95bce34186810b0959062fd9640ade31a14b77c39d26125bb60e7842aadd71fd497d56e9822219dc3ad83650fea1e3c42188931236521423e86a8adcf1d8c38756e585d24beab71c56714e15b86047873f00fe065c0ca87149b87195c6e156dfa2f647ac14590bcadbb1a1425e56db88be1482b6cc33928dd5b5e25e871d01464ada093c56b0ade049cad2846700420ec2b6ac5d907e55b4e2d8874aada3103c20596cf8b3e4b6ab66c50319012f3621f843917995b2e0f38362ad934f841b147858076081c3c280f0ac57079cb1556c783ce4eb69d680c2ad8b15ac02cc05908495b0e3198460ad8318d413b40598766016421456bf8692181438b56598fea1fc43ec87e12cb20b2a11dc23b07215ae61b783dd103e207400984530f41588e1b996b8a8fb022c6eb947d00612e1e1908b86ac2f585cb114c6b8eba1d4c63556bd995e32ec2978b80ad7714cc2928b7cad4f321c626832d16dd46d68da91bf0772472245bc525116d5a4e11096a6ad0b166cb49567f832e5a12b26c1e12c9958763ab961c84c71a2c131559d85c25672aeac5951c2956fe34595d4aa0f1b64a83545b8da656fa094c69102514f2609193c8a6df1b6c9b743418682516aa53c58b294d530e15694c2aaab015caaa4c7dacfe32142618c7cad7316bc2c256b78eb2155ab3fc4d92cfd5ad65008449141d5ace90d83c723fd5ac68ff93d9219d5abe1ce9272ad5b22bc89b848708da41b2b55c3b9078e4832b54c59f07054e9609e93a506b95a9e0b3964aad0f5a9cb438ffaad4f11e42488ff0ad4b130c59156a3964a13e28abc5cb0b9a455aac0c0e92b015a8617a90aca13b04442524d6f80f235ba84ad09d212611e484a569f80a24c7ab4ed0f91fea11f4886569b8b2e4442b4cd025206a11e481553d999f24f649ae5697856a598c15856958b1e4a8ab49c5930b1a443ab48c47b21f55a3e2c785950b36496ab46c03f1a515a2e25a8520ad135a24248847b23c55a268e1847d23715a1e23d90fead0b011cb105683902a0f72b40d0dd1fd611f4873567f898e31e2b3ecc7909922c42b35c31f2cd52bb616f8aecacf716542c49102acf31074985556b8c7e55aab3bc595040d59d691a8ee5227959ce4389450ace3105c879566f8cc6168ab36cc8905be303ab35c151175d2ffe1708bfeabe3482490d921d1f7a521c86751b5878e0f048da4d3185c257c2568cd3115a159560f182e92cd158ae3ad965506c934c6174962a989734c462582e915e5419e833847920a158162c7830a89c7138cb028b1109ba2cb2b34c75f06c92a862cd8aa0accf078c09b5665983e0b74595566381aa040ab30c65f0d6d597e2d48d2891171d7c310888b275d3c563ad86950cf234c478a565d8cee128ab2dc5b70c41585eb0b8321065a2d5ab0bcc47063e2e1237ac6c502a21bd23ccc6c302a614bc28546f58f321bd2568cb4d05ba2b42625cd3118412d6e6258321065a2d6a625cb89063e312aad9d5b30569564e2d7959285471f54151474794962a522efc7490e8e177c11496170106075ab2cc1af0609595e32484d90a625102b2ad52d0d554f7654a832f14c530b602882128bef04442fb947a8ceb0cac61646738ce619d49ee53b58a6e4ed2542c6050e29292e5258a4d064e2a129b8d3710b09594e191832516d159469948a8094970c841968a4aac9f0f1c2c68aa0ac9b078c0ec8a4cac970cdc18b5649a04645dc14490b2ac8f040c157564582be590e19e8314985b0c9461656418c021612b1fc88d0ddd50a62779428ac6758cc57f556b81c2119a549d56b2c7e2a4c1738a36ac7f0b8c1728a44aad729c453182e914615166a2c956b15255166a2c82e505be297aa2cd45914e158f607282b2ab670cdcad9563b868603ec15a56398e761d0419b825f2b3e0c52540c04100d51dbe540876f05d20b8453b4a819526291416e8a80ac6f58dc195832d149158de52c832914e558162709604ac6b1bb419a563385ce2efab18c32516a558be2208a9eac5b0d0c07b819aab871cec3a095c2ac572b2416f8ac4ac533fcc01b8f78a46f0c8c613519d8a6a48da83bd07722120a248ce5617810e585ab13c4ff0405589601f803b209d588e5b18c2b064e319ab10c0d70205587e31a827296cb58445e38c2d06462d92b0ec7590eb6318ab0dc73b04620c54b0b55a795ea0b7c58454d3ab4e534ab0ccc4f1912) (ReplayFast.packedGroup 6 0x1ebc6ca8f611d0933d66808cd199a233d42bb8d071a4b0f446e0445599f63bec7788ef708aa3522689c54d0a9201e42e983e099af15342a4854b0a8e32941ce8c9496d7015cb8f48779b8212ac2bb846526b64d546e78e2b1a82031401d8cdf0572395a42bc58b006e145ea7c8e5687030e542b58f0b0b3e145c1db83811eb20f041e58ee71e763704790859f1b6a161c23a8f4d08060fd468c8f05006e200c40f87af29f239ca1c0c58710ee36bc1c08f35008a215c1fa84811e8d0e0643b8daf0ade161c2a6854b0702215c1fc83f51a263d1c01b84750dd23c745b587a50f5a1ea4404877f110217d42f9848f0abe10fc6b08099297200241cd8ee290af3c042e58df1103e206c97887af0ee221f49988e9319ae3c7442b8f470dd24bb242bc4031a26215cb954cd78a92152c312847508ae3d1c23e80c5019e358471e8199054e042243bc3b70b0e0f041e5861d10ee335c02284751a4a3b4477b805708fa5c746a44d258c4a15242a58df11b1e207c40d86eb0f5e1dc422b847d0ca6001406296771b42369c6c08d250332347e0a4810299af15ac66b8d1f1b3637c4978887d2915366e77b8dc11da1363e2e58df125ae17b268fcef1116b5c646f8487787960f041db83f910ee15ac66b856f0b0e0fd445a4cd79b1e36846e08d9a916b187466b94dd07c622d266bccf51db23b7476a86e91a3e381a45acdbf116a335c7889367091e355266bc6e90c3a12ac68080370be6220c3d794f91cc522d678b84ab1e5d21de1fc83c1076e15cc2b885870ad615242a58625008a11d41fa8d0d1b4e3b7401b805729ba22d41f3877110ee00c2666c54d0a8e37c42218823102d14e634286b48a2f145c1ca8f0b0a7218742a3837d1905324e30d8ed890ef031422b482b8c362024b394827905221e42e145398b3e14e42c388271e7620ac64948278d36209c42388770b7e16a46f54c938b3e0f4c6498d650806123c7a64c938092052454088558042040a415c59f1b6a333429c856f0b0e151442a8f3b08063d344158c931aca06240c783d30292594242ac48108063d32413c69b0a96151c275848108de12240968f4d1e4259fc6b245398b3e15bc2c38cd70a7218746da88272e2634647a68e1510571e94404861b1dce123c24084751aca3ceca5c8f20904f14e430e859f1a3236d466b83cf1dce186c40987af104e0f4c7a684811e75209e7b08db11d320a840cc8d648a73335c0b6859f0b0e15342a4854706fa110cb89882b104e1ebc42a92c91d9a34647a685390ca636c2766c5490a8e5c947668d0ca59315242a38db51b4e3b36374853899af167c2b7854d0a92151c9648db519ae18742218821104e202497888550c36200c6c78d9507ea369c23a86e90a72366c0bb84811d9a3492964c59f0b0e15ac9648d190c3a15342a485472e52110c410880925e2186c6f88cf519f653741f18c80ae530f3c1e98cf51a0e383e2d3861b0d36202470752c98b3e161cb9297290f4e4b847398deb0d3a4b22b94c5872e4a167c6d8827905420a2c6b297291c85583620f960cae4b15342a3861d088620ac41188290f5e21fc43c93a10be217cc2af864b0b71145e78583952e4a145ab95d3a110b209e49638d60ae53012c9684857806e216498e8d6103323a4a28bcdaf1a26167c7ac85730ae215bc2c385490a8e0df41c0851702da5c4c7a386e90a72215cb93c7af2ba95c4e2a485470a7a31fa28bcd13006e3d6428b83f51e02379c5b5d3a1052e39ba28bcd130a9a15247a3840f08ea3c7428b8b6b07c62db228bcccb0a8a05dc6b0962101ae4d9c1f585172e255c96785859f1eb2161c1ca840307f23d1c78086e91be24bc443e92ecae47015cb90c3d12e3f010cb8ec14900d55c6e30e8ebea77b17349de4f6588ea123c75594b91a813d7e2a685470c3a110a7a9d35d0916369a7a0c4ab0ade15ac9aa802107a20eca794c80d101220643fe83db00060dea785c6030b45200e2a68549100533466808cd119ea52e46834e139a2608cc7094eed8282051402185730ae2151497c92b900620224b07840c9d9b52e46d04e799e9a34641fe8f049b7711e478e4873808618942a4854b006e57543d287ad105a1dfc22b846f001e0314758809d029221ca6b5c07d25f22a0268fc27905423514407c0d725a911560a4967e872b3d7c73c8dbb1d9a11541ca8d6b0a96151c68f83d3079e3d0477681330d46186c2758847101d347e6dd8ecd008a39e422a83951ad615342a396cf1eca18742c484431a3e20aa040c07b010210a26f8c54d0a92172c1ec461b8a9a152c30d4dbb9cf20e546b5803d08aa3d7c2c6837b100e347e3d78c6f1b75200e03a83da88ab11544018ecc88ab0edc1ca8d6b008a115468f971b1e824b6c2b58f5f07823bb46df84ab1e5211dc2018f5288ab0e546b583b7008a5b3c7b2854d0a92152c01a92db1ebe15ac2c38dbb07820f2c7768f411b7e12ac79480c9116a1dc422b84770ac63d4c98083f510fa115478548b58f564aba1cacf5f072a3b346f88f0b2e3e20842a685472e423d9430e971d116a110ab90c3951d9a37c4785854d0a92152c2cf8405116a347c03a83db102e52ec405861b1dd95c7e2a6854925e20f641ed85cb00ea3d942028d1e916b0e54766804b11695c766f88f0b072a3b342a685490b3e3d942e583d92e334bc443e9422ae2b))))) (q (q (q (ReplayFast.packedGroup 6 0x151c43b8d0d06ee350463c8cad143e353a63cc82101be31e429d8d8e98f334342a58547095631e26a0c54b0a8e10a421281c909564d7c6564d0d9042037c43b8d890a8e343429d8c869a1b037c41088771b12151c686843f0a762af2686c0df104221dc6c485470a7632ea43bc54b0a8e31e406f8da7194e0e541c08455104221dc32484c10a8e34341b98d491a8a286c4da84f1123e350429e894a9a93037c4108da71a1a12bc1b98ca7072a19241c081ad0a8e1ceca988d4913b632145b78c331bb213c43208b11049a03a4af24d49870220841ca864908aa037c43b85231b4e329c6868373095e1ceca988d49087e36c26a4c73b035a151c65c8a17188a2e042788dd91a922caa6d8c73b035a151c55d88fd14aa2a1c2788dd91482352632080e91a91369e1c080df1042151c1bb8d9b095611642128dd91b43276c47e843f142d366e2a5854718f331e4654843f1559363e21284270e7650926c4c5190a361ceca184d418a6e3502410c54d0a8e152c64783951042327c3248c9d09da2a5a6a0c0e91a81356e6f393a0994f05ac6534d41836a06b40dc8327274e0602410c0df08aa0e041ca853b0a8e1534a2d8b750a96323c41084ef10ed20862a585470a9a323c2608b1b01d221dc2768c9d104235026a7c4591bb13526126942c9a8b109421484ab074e07243c885209a1b570c21247918dae1b6c2c240df8a9a152c2a3879107c6323c686879107c6037c22a8381072a15342a3887709da3272686c79107c6037c22a8381072a21dc7a3854d0a8e13bc324864f091611d42478c9f1a1a2f5a6a0c729035a06e438f94ea9a1b3afc78e8d6107ee0dfcb84962099f73b8c1dc8ebe8f2315242a387911962186c260845519c213bc59385470a9232bc67acc610e5206b438f82e90d5a54b4b344c3f987e32ba3c8c5490a8e1e4455948779e8e122c24788739d7e358442bc04b25b51e462a3861b09da15243c6cc7f087e32ba30dc5490a8e152c65240df8a92152c2a380df194a15342a5854707c6323a06fc85710e6037c2778ce081bf15242a38873164e21dc3c681c7098211541ca81ad03721c7c30d80df08ce124409b8791113233842768cb10c9e56545f08263183933862a4854719a33344657461b90e6186c43b878d01120fcc0e481c706ea0e041ca88b5085612bc66b83a70a8e152450481cb0a8a33842488479031a353a670c543265a13fa45ac741083a12fa43bc45510e615242a38395092221dc65788b509da334663f8c3f887e2aca45ac5490a8e32c43248cb30a8207ba43bc1471ac11e36439854d0a92151c64a887709561e340ea874908551e3643988772ad612b4255852306ea13041ca85490a8a06b40dc854703ae02145048491116a31fc27784ed164e32c4324864f19662f842a0953f16f630fc3c6813919270b849838c1c8f1b15242a3878d0f2a4e4463048b58a8a0ee46a280d7282d21de22a8dbb072921ce1ca845510ae143c6dd485788aa0fd475f482b803600b40814827802e580a30dc3e90c3520861748c548c3715342a4854707ca3252275c54d0a8e326a22ac82b104e0e5427584550c3633bc45a83fd1d49186e41588210c360e5427584551b12115442b8d4110e621dc75548578c3a21643d487a711024b84a534827904e20ae42b8820904f208430d839509d6115475b84751d5634942bb8f649043186c1ca84eb08aa0e0441083c1104d208630d839509d611541c08821104f52cc74f4821905613aa30dc39509d6115430e854d0a8e209c6498ccd10423344670861b101a20942214ce19d3e0fd47684821992618742a6854708862084404851709023b62668c58b1e5e383c76e4c9387820f2c76c4827872a13ac30e858b0a9a151c64983cb0d36209c2214c93872a13ac22a8eb110af0e04a5d48478dd217ca22ac61d078e3d7c66684851042208c40487ff0a2e1244999848b08f200e467a845507fa3d4a275c3950b16324c2758ec5078e121479d848b092211e47a68d651e42215c2558ee70c36202442387fd1e0a0dec01c8ce090af035c2a5854708c6143c29d840d18f232b4b3f84f30c9232aa275c23909d5211e2a685491e5113ae649839509d6211c1ca83c719a20e541e38cfa908f33bc7528803108e207a28bc3c10c3513ae2758c930a2e0e52423c7af10ae362228bc3fb108e3adc24784751a823aac28b83c11d3e52e42bb8d248a2f0fec4238eb708ea3aac677858b1b1200dc43b8e9f0c36204c3d7851690ef0f4443b48478b160f1c24584911a1a356c01c837b0ffa202430d97231db913ae6498395047213ac1fd88471d62122c7974847890a120475b44eb8b16152c2a3840b1a920f2c34d848519de3a94401881b102e211c40584eb0c361224237812d1d3e3504755804300ae5884035853d19ad35267588d071dee0f1c40a4c93870235246cd840507ee363c6838ef71006205c405838329760edc6494d9b9a923cec6c7c381296535261c08395079635242408f4d08060fd468c8f051006205c405861b29763b9a6a4c40508020fdc1e58381072a12046868efb1006205c405861b29763b72680c5d90b0933861eb8e7899a308e42c58815090a15342a48ce106f61244001847907b6340440b8cd11016186a670c7fd25e2344c1178ce0902b00e4401881506f533ee11c8cfb0b1600e41bd8807046e) (ReplayFast.packedGroup 6 0x15242a38ab319621e3436dc68509da4c22288c3db070202f405d81cf01b61ca42a481ad03721c7c2a38a0b1412144463f839d0db620bc2608d0c905f151c2a483db0a2231fc1ce806901b6190c2a481ad0a8e20bc60e8f1518c120be592956b260d1b6e5048a0b0c8616841ea84c109de2c9cac682e105ce30745f0869100ce51fa288c5490a8e0f6c61f445986ca54b435343db870207542a280db07b65bec05d81cf0392151c1f1935f084a0dcc1ce83a7105e116427886850e9612ec36d851119c210242ce8da10b09116606d86690cca09e42c3856d0b42167466684ab194e08a466b84591d4a3afc6fe8df10c3a4bc443e931888b311641e38f1d08f605246b044598a8e320c22c861d1be23c0266bcec51eb236d41e393d8999b036c2ce85a10a8e21cc641891f1d8a4f646da491f81b6168430e8cd71d7d20be1ed83e3084a0e741c081c926be07542a280db2df620bc271866509fe16842ce8eb119ae3cea417c3db07c610941d3839d06e60e040e4935f03aa151406d96fb017a073c39281b5035a1c7c2a38685223e1d2c36d8ce1105e12ec2888a81081520be1d38373073a33841f186430956362429e891f0b0a1674540840c87b70e040e781c901b6190c39281b5035a1c7c2a387410e7618443078423097a12fc1bb863307b613b42788ce119de276c5888be926be16145b78c870cc233d41978bce87b71d041c081cf084612fc22d80db0c660ddc2108d8f017a02ec0e494e726be340433280310b4202ac2064381905e0e041ce8d06870320bc95f8381105e341c1d484ab01b60f6c27f873b083a14840b281691b120dcc29d8d0100c600c21edc82f0e760e0468384ab083a14840b28169194e3624a98860f0752036c3218725036a06b438f854709e214ec48f94b507b5247e50f891f129633ec4da43db8a8e1c7c0d681b50e4a036c32184f1199a0dcc1ed8030999b321c5888b6f19f630ca1edc0db09e2151c66680ab081a1674b11863507b64c1c689d66518c5341e1f184269a0315cc2c1866499eb14dc67a4cfb8a6e0c9c67ad42b276933862d092db00361612417c3810982036c32187290a9206b40dc871f0a8e338427784ed105e32c4593956b19265632677ccfb078e0f0474f4ccd9cde0f1c72b4c0385c2300a417c4c109de13b41ce8b2719622c946578c1d05c21aa444d87f92cd231821edc0db0c6618d431183db0c3a0f1c41794b51c563334401c5490a963a947558cef019e115c96e8802999b15242a5822d080a3a947558dfd019e115c96e8d12905f52d476243db8a92152c7808e3d1e3a033c22b882f103237c468988031c263d621c0c0db0a9a15242a58547070233d43a08ccd0c4618d43198d4509764d141ce841d038e31fc59384df1dee3c4471a80cf08ae20bc40c8d1307b6200c705806d2c36341a666c7412bae183c06d95a5073a107466685a125b6006cb114ccd81b615246808dd90b3a33344398cd72e36320267ac38101b615242a28547085210ac1ca839d074e33d463f887390e63ac41e58ebe9a0315242a38a0899eb0dd42d092db003633d2666cec51e76121c2368d6526ce3c8222ac3750b3a34021c0c381257d0e56b7d86330c5e074425d43818e920e541c083e3084e0ea422a438181b60e5431987412bae183c30883810b09115606d85a108aa335c7528eb11d7e0f2c30e8ccc99af21cc22c8df11e02365430e96fc90e70f1c1e28f3488b34bc43fe881710463d7c9ae8dae88ab036c2ce85a10b0e3c147628f3b1eb20f1c243847f102a35947a68d191dda59fa1cac7411a9235121c0c73b0702071c1f1968b084d0e063a085472612368206fc7330e625bba06dc0df08aa0e5466b80df08aa0e546a783950702037c06d88731b36116422a8db11e6a12246b04db187c60dc42a585470096035c6d88d8f073a0e844fd80310f2250ea6d8c04b0a96151c29d853d2c42369c65686490d7637926d3c39d28521d042124d9b90e6116406d839f0c220f8c2124d4f9e6a11bc78e4d4182ca00c2439c39508aa037c06d845910e6335e66b8f3491170fa429d85f9081121ce2a685470a96323c1e780451e6a1204244846f1e8e358478e853b0a7a588464f811f2e22192464e44598a8e153422c8d4118e5116606d80df08aa0e0439581ad0e3e151c43983771b3611646a089db1bb2353c1d387910b0a0fb42148b9b0392147c54c8c832e264d7c62696a711165b2c2f387f10bca1f049f34d4f9bb2109421583ed039e5c142c24d4187020e0c6a04d498e761074a4784ba90e711541c08873072931e60e4841f0a41036e06f854d0a92152c2a380db194a325463c8d45897212dc0e7874108550d86a0283609a83037c22a8f35078a3afa66bc4851d7d036e2a3854919a2037c1c085470a92153464a8cd70a96329450483772606343406d92a708cd3436b8293090e821a242128cf587ca161206fc4550a92152c2a384c101be32945598caf087e31fc27784ed164e33d465848739e3a11e423e887298f3335c6684877884a109c3a08821839e12fa06fc0df104221dc63c83d1084a109c39d81c90a4131e641080df1a1a109406f88211a1a363c29d8c789a1b0f4443b4c7986ee21dc4108381072a152c2a38c7913f632b46ec86490ca63794aec8bda98f30ddc22c84ed1bb2286c3248a1e90ef208406f83810a96)) (q (ReplayFast.packedGroup 6 0x168406f854d0a92151c64a86430e4a06d40d6871f0812103429e85230a76023c5ba8c9f07b60c6c193853f18751166afe8b1a87b750bc37941a581b616842b580df0a9a151c63994dd19dd037e22c83e30c3612d428881a507b6037c2a38c8301b616742d084590e5e190c39281b5035a1c7ca1985230e06247c6438be9081a3cec3778ec510e6023c45484870f2e05fa25ac61b034a0f6c06f8459102a1ccc39780db0a8e50dc1f18be90e06109421486f50cda12d40e481c10c4632ec643843f1579188e2a3861b034a0f6c06f88730e5e036c3218725036a06b438f862301ca0aac15695c1062a585a311c5470c3606941ed80df10e60534395862290e72dbc417cb81087e2952395c61b034a0f6c06f80db0c861c940da81ad0e3e151c67a80e92d4e35541e58d608c472c44595843f14810f6e30d8459034a1ccc39780db0c861c940da81ad0e3e152c2a3943707c62fa438184290dea2de465681c1039e4ffc0a68c5b07b62c8230dc459102a0694399872f01b61acca1b83e30e06109437a8f410cc911662a38549034a186c22c8cd10a92151c2a58ca50e661cc41ce94290c462c9cab58c9288b3186c0d280db0c861ca42a481ad0e3e152c2a38ca508b231fc06f84c10d52226c3fc836518c1116630d85490a8e1cac6308459195d1cae30d882f112e221c39585490e3e151cb2d8cae905f036c32187290e3e1aa41e586a688b3036c3218729035a1c7c30e84588c37069430d873301b615242a38cb10d665bc4668482190420ba416f8af09043300c58248158a8e20542a481a50e621ccc06d86330a963294311839d19a1205606d8633034a1ccc39783e30de9200e5b78b1101ce2f3a37ac42518f210a2311c821085514fe11695448a23036c2d0887287db0e746a2438185be57d20d2c1a50d2a0e0406d85490a96151c65283ed0a2214fc5bc85b50cca16842ce83e3081116d631886331e6114fe2a58547195a14dc2a585470a92329439281b5035a32a4656864307c64ee46c48c3d0c660c9c332853f0b4238fa288c3810a96151c1f68cad0a9232940d2869501b6190c3948725035a1c7c29185110bce539c37786230c66229c45088930fc220bc5bc83e30802101c6538c3d064e4f3c37a93c31952200c243847b0d4a3bc42da85b7102920be31885490a8e152c61f45118702152c2a383ed195a152465280db0c861c940da81ad0a221684654852307c614f42068b79011e14fc18d8327187a1e360b58ca708ca33ea29fd42f268d144629181a50d2a036c1f683810a96151c6568549194a190c39286650c660f8c29e8ca716f230f41938ca90a7e4d1a1f6c5490a8e152c1c08ca501b614ec2a485470a96329436983e32b3618cc6c441a58702036c32187250a9215140da81ad0e3e152c2a38ca513fa27ec6f2851116f220bc5ed80ef0f1a0c6cae08cad0da65c3432b865d0e1a330cacd93ff07da32fc0d24cc38da65c3432b865d0e1a042cacd81cb07da06960d2874a8f1b152c1c085470a222de44178bdb01de1e345908de50a92329406d854519ae330c69d93ff1a1a05146704d0d8a92151c2a58ca518361ee4712824f187a341e0b58cfb8dbe0c52670c687273a047431a8ed702d6329c88f842103ad335e1948c5a905f152c1c085470a222de46f280db0cbe32b4417832d18b520be1c08de50a8e152c2888b7901b6197c65685370c861c9438f86f311561fe455696cb18b514fe45587f926ca316a288c5470702152c3c68b211bca27ec4fe8549194a036c32187250a8a06b438f81ed0a7e32b441786610cb2376462d851119ae225645587f906c520be1c0854b0a8e151406d8549194a27f44fd8de50f1a2c840f6853f195a05845ed882f19c233ec3368d0d112933ee2a585470c6a18c49ce8315183630f4192824f1c4933861c085470a961e34590854501b6152465289fd13f637940f6853f105e0c6c44a866d0c62151c2a583810a9230fe5f48ca4912b036c2a585470b42167467d8ca919c23c8423d8ec4905f15242a3854b194a05846f280db0c661194336939d0b3a32a461f86df2c8514fe0b086d32e1a197432f945b258214fc1f693ff034a067c0ce874b0e160fe4b70478d870237942a485470a96329406d878d16f222545ed80eb1a0e32b496093ff105d341e2a585470702036c6f2889517b6341c686c32b18b5341e370854b0a8e0e0406d8de5112a2f6c075878d16f215246528cfb0cda18c45f44cfb81b6152c2a385a10b3a32a46708ec51aca3a649ff81991e4211cc7a64ce18a92151c2a58ca50c3a3a4c29e93a8987f152c2a38c3d17b6306c138824f1c7a187472148958a96151c3c68b7913f627f42a48ca50c861c940da81ad0e3e198432f8659195a376462d8511187e447c61e8cd7114222ac3f087f9060a225412682dd05a2306a66bc9fb13fa1bcc37885230bce0f8c5f484250812103c3c88ccd80920e7c96d4c3f8e722fa2288c54b0a8e27ec4fe8549194a0c6cb7b85112a891e362a585470f1a316a4e3c32f19e920be2a5854713f627f42a48ca50a8a1b4cb86970b18360b6469a478d81d205b4096854b0a8e15246528725036a06b438f878d195a197c5ed810505c634d23c6c64319ea0c6c197832d064e271c5e089c51852198432c95451bb2144611196f3223d0f6e1968cf487030e040e783db0a22) (q (ReplayFast.packedGroup 6 0x39540ff87a50f5a1eac974877f0fda086c10f8241047e174440a820905820afc3b980cd018a09dc31a8ecb066205c40dd886f06b61b941994331866a025419886e503ce4c5240ac83105ee39541ab873706b21d1475e88150556222a40ac08f06360d5c0e181cb06b234fc0cd8175168d157617b82791b0e055c40a8e55057208042ad855c902b0bdc13c8d8702ae1e943e68e550572380c002825685ef361c0ab835706b2247c17b88151cfa0a0c5d1481585ee361c1158235046e37ec6768ec30d93528c97487a52ba90bde48f8d8706ae1b24676803705ee0a0c73e822b046e37ec76185952baa1eb43d4877f110220541a586e11c0920561158dfb1b0e00dc0b694ca8d9308b411a881485ef0d641a68157198a361c48f8e55057207fc5c58ba50f4a4b343e68a5f175a079c05886090ebe1b2412d800b02aa032c10981bb0f3a16ac3fb88b105ee5b2a364c0b103ce1584364862904261cb443588b1009e1fc43e3879d2d960be4123491f86ae0d6471494c929b2511c44dceb51d51222e76586b70d3a2fe2439c62926292056a848e7c8f1700d40ba809c8e571654a8f95d48e4b0d5c1ac94d904de0aac754846f1d951c7e15c8e288deb4ae40219313020e063497c46238c4641cc929847b2515188eaef848708e2492a2a6c1e303ce2902288c5111b5115160fb80730ecd145e0fa969e8a23145c75c8e950722144428b8eb907f23bf42028f4f25ce54ca28bc59b007e0e4495787ad100a0dec1db83bd18263b7a288cd0f0a2e3ae4ac48edf0a223bf41fb8f4f2baa1e9c970945107211446288858f0721144668780750a2e3ae401b81f3255e1eb4ac48edf06d6025c288877300a208ea28bcd0f0a2e3d54aae8f1908f6025a28bc49108f2145c6ae453fad064d7228bd55b1e31144606480c71c7255dc78c44eb8ea6551a25aca33146a093c51842a385461f92258c53503be510222cc525260a502444f43f18a56227a1d2c52d284d098e34284b6835b212c42041a58f1604e206fc1df17e5036e05684128093145c2a585470a9a037c647826309da1a140248b7501b6190c39281b5035a1c7c0d286331b8619649a28c9f17ae271c58d41a58a9a151c06f85170a96323c131868509d60e8c0248b75034a27b44f58549192a036c32187250a8a06d40d6871f0b0a0e9458d80e907e232fc6b08459193e4cb42ea8c9b0c3a359222cccf506360c9c61d82232a890fc658d8b750c86041432f8c9f19ea0cb462a43a58a96151c2a680df191e152464a851704c613b4342934508b627ac27583a3034a27b42c28791074a01245ba80db0c861c9438f8459079e019401883f10a3e148c258865f193e31549b2832d27c112c62a3854d01be27ac2a58c8f09d6145c1d181a513da16142a48c9501b6222c336445980ca186a131c4eb0a96151c2a680df191e145c1d2804916ea06944f689eb0a92325406d82630c3612d422c8065163511662a68547193a152c64786430e5206b40dc871f01d214fc27085111aaa30543e1930684c715342a380df193a06942a48c9513da27ac2a58c8f09d6145c1d1879100922dd406d86230a3a14ec64f86650cd218bc22c84ef09622c6cafe82631829116697a934508b23052311c54d0a8e037c0d28549192a27b44f5854b191e13ac28b83a30f22036c319858528d6036c0d286330cca151c2a680df0a9214ec64a461b82d2350228bc0df152d13ae06f8a970a8e037c2a6804916ea152c64780db0c861ca40d681b90e3e13ac319862f164a582425b8c15163613b430d44eb8a8e037c2a6804916ea06944f689eb0a96323c2a48c9501b613ac25a8517023e5824b6e87310cca19ac9c987390b0a14ec2fc83450e29145e2a685470a96323c9398c1516ea190c39481ad03721c7c58d85170c37144464e853f81d21384ade45178a8e15342a58c8f24e6305458d851116ea5b7409180e91a6a012c081451185ba315225ac54b0a8e153464786430e5206b40dc871f096913ae2a380df0a9a01245ba854b191e036c3218729035a06e438f83d5096b130427684ef193a2c6c07495bd05c204a460a40498a9a151c06f8549192a14f406d80df0a9a15242a38c950a96323c0d284b50e5206b40dc871f152e27ac4f680490b6a4dbc2c2868d06fe0e8c288871d097a5b5c1f58ee909d6103a288c9eb0b6a27b49b7858527262c6c0248643098213b43328c9d0cd60d1c0d180e52e2e3152024d36f0b6a0fe402480a328b64b1496d866509da4dc225ac0ad01b6037c2a685490a8e32542da81a50826144461d851703461c2c25a45178dbe16d40b084eb062a0aac302866c8a23151c2a680df0bce31542888605193d144606d86430e4a06b438f8321112a1bc2275c5b50e1655e225ac3390cd906962a6854701be27b44f5854b191e152464a80db0b0e16842ce81a5076e12d4288841307d613ac7ac8f4d1d8a36d49ae87fd100e20243d785171dce0e9429f80a9006211cc22d8f208a7f3b1401f854d0a8e2dd42a685490a8e325411a822d040e551429f8e9889d7037c2a685490a8e325406d859d0b42144420981a5076e161c275861d1b5e3afc01f935d100e1ebc0568b75046a08b410395451d2614fe1918c3a89d7037c275451181b6037c2a685490a8e32543218725035a1c7c291853d0a762dd464f8c55065a5b2225ac0db0b3a) (ReplayFast.packedGroup 6 0x1c443758bbd17962f7c18f84490f462d145f28dd72a6109461288e3329b63c3c2b08f2d0f66354c15584751e7d1ece1288e3329b63c3c2b084771e591e2e00684050129158613c800d012a100c6828d9f08020fd479c81711de909466cf82510ac21e2c3d1c00d012a1004201823c8f171e2c3d180371a091e8e1288e8b0ac2382417a800d012a055c0e8873f03aa1cdc0e181cb080a1c5473380ad138d1e2e0e182511d16158470482f504f2055c0e881d503962e2a2b0c561006e08b4682456186ae375c77a822f1e72172c1b682511d1609e40ab81f50b2a37bc1038f2d0f5a1ebc3bf85611e7e189c57887a28ac3165400680950806341403a878b07be354a128c2371e7208ac7048d9f04f208d468293a10f5222042e693011e6500360068f39046e15846cf82511c6600fc2cd800d1e723a2c5cb87ed123e0a0c10387a50f9a4ba403982f5043e1ecc9a085631e1e3bd412e86330a1e03142334b979b3e09447198e8b0506003479c803f02ae07440ea81c3039634141198e0905ea2e2e7018e668fdb3cb46cf82511c660a0c2b0803f0b361cfc0e5820708e612343d68f0f1aa61dfca4f8e7f0a3e376c70445619b3e3cfc2b08e8b001a3ce43f6891f845e38223f6c03f10a2122c79687a525d20944719800d1e720bd49a083fb1de915860068253846e3ce2128d4db1e1e094423c8f3e84a3536c78783571ac60942006c3570ac23cfc0068e3329b6358c787825188f6354a006cd9f001a4ba43d28593007e0944103400d9b3e0034047891f1c12164c1bc803f00fe094410387ab0fda094c0b68195032e3a2c79682f52c69094e48f8e090b2600fc12882070f522204006808f06f201fc2b08f3f1c0a1b841298e8b05ea1bb43d993411e5a3c3c72e8ef484a70d5c6914251801a023c1bc807f123e382401f859306ae09e41418e8b032a0d2c370820da77a4aba006c91f1c1217342c9836902ae341401c80731b3e00340b694cb0ef61dfc97487ad29464c6c1068206801b247c7048d051b3e2de47458073007217342c98369198e055c0e881d5069a070c0e58b8b25d2528c98d82fd05fe090410693a1277e1eb43bf809d1cce0ae4006420d83ea094c1288867041a1d9a5c5c3570f4a21f410395851c092de6a63828325d21e949d0491f923e00fc6cf491f84563a2c1ab8dd71dea158479f8593123e08b46828d9f07bf01d42e5828327424efc3d287ad25e21dfc1ef809d0a020c9ca4f87b31e1d247e1158e8b06ae375c77a83791aa60a1448f808f00fd247e2c98d0500ea05d404e877f0f5a081c6cf456186ae11e478794db1c66247c6cf85611d162de47048dd704623bd40b88d0496f3367c01f84791e1e536c719891f0c4e164c1b4815703ea173410387a510ce2bc62d48f328ac3367c01f84791e1e536c719891f0c4e190c2c985e706d2055c0fa873f06ae1cdc18d86eb263a1c443d287a90f9a2204a228ef51bb638242e682f50ac2219c1058b96938f0ae4a97491f8516367a44dc24f22ed222e2a893f4910b0a1c538487386820c5436c866c9073534c598481580865c52392c1c706291c7e2ab849b0dcb20e442e45ef8eaa054c2978bae8ba30c7c9d8815128bd16ae39083048b2f15ac2bb866c8acb190c38945618c4e0bd412c455d8a16142436583dc82e316540b8435bad125a6219ac12909f50cce09d833183c65042185c58f04010bde90183c123f104be0978cd485db07ec11e42eb88165b542094261aad6527c158421d8b36163c8df421b8b2616342cb92a284231634b4d4171806e356a0b7c68705a504c613082ce819b1a1c9e640cba802066a006c03703fe1e94974931b047e17342ca87a911021f3496687af03ea0c2c98c81db0ea2032c109800d009e21cc3d140cb8ac216ac12d886f019606ea04ac359069a055c6628d8705ee09e40668e7d045608d411b8343068a37ec6768ec329f604c476580951caa00462e693a10f4a4ba410f87a911021eac3ef87ad0efe1f34997823f0482165401b8010812b04c476580cd1cfa0bdc1ab83591c525364153889a8023173417e82ff0c4e0ae412d80110016032c4598171012a07740ec82ea812b02540f38b488263033473e822b1bf608dc76185cd046a33b4a7d8d8705ee09e49d087a525d2087c3d488810f561f7c3e68157265e08fc1208595006e0d140fa8cc5069a0d6415482ad1c5234fc72a82fd05fe031c15c825b0aca18a43b3804f02e205bc098878482e306ec3fb886f02e2302c9d785ee82e31d543a782ec819b0bdc13c8d8702ae0d5c0668dfb1bae08bc1168ea31d8633b42e58595274253ec01b93bf0f5a1b84375877f1d961e2c04e8d3f02da0c9c155952f0e3e3952066c2f704f2361c0ab81f506ae0d6406682f51c5253644188ea929f600dc1b781711d96358c31a8d3f04ee05d40648019004207fc3d287ad0ece1e1c028847101e23a74757812d1bf105c606682f51c5220c46c3803706b20d5ca6c8ea905ee09e42cc88510c4a1eac44287df1caa05c4108869d1d7908466b482ec82e3361c06682f51c5220c41ac835729b23aa401b885108fa34fc06a87251d5e055c3d292cd25d218942cc836f29f607d40b88867041608720b8c1570abe0864108953b009a5c8474e40cd86b20d5c2ae8e2929b23aa41b78d87106200dca7d82f704f2055c0fa8cc5069a)))) (q (q (ReplayFast.packedGroup 6 0x197c72b8e2b0c5a112c2279193140e27e41548ca723fe38f44d74e5786e20dcc91785a724a134662c0857106ce0dc41bb866b1c8236243118975071a112c7154ba386e209e45d1904f1bee346414d870d23fd2e8e13c8371174647fc14791ba9cab01e403a8e329c870f049284e3f83e600dc03a93e89c7b0c844754e3986e237f2719ce391f9138ae0f985950b9652041034e0f9c120dc47078e2b21be0dc46fe837706e249141db8025003a01ac23a925508ee413c71e91931c664aea71ec5710f8603343dc4e3386e20dcc917827d04021e949668e33227138e6119916a9c6b0e3c22b4e2983e60ddc1b8924506ea48ec1b3862d019e219c3b385cb0ba601d47144e3380a216b410982b705721ee48c94e2b9c12383c1b9837708e649941de92889c5345ac7e4823324a5383e704837106e6493c93583bd252934662c085711c1d2d7668c8b5c9c2741bc827847320c9383e3368df69c1745ec14591ea9b630dc41ba8db09c130dc41b983d51c0f23bc4f0844113b9380e1b8837307a937f62c792508e4b097c16882cf0e721c925d1c02f003a2e8a6fdc37106ea0ddc91d847924ed37e639c872f0d7130b62d68c2c9bef0dc41bb913724aa37c683a847b251937be35b8deb8e721c426d4c9a7164a281a4e8c53b1b51273626096ac91d727444e6844111d536c6056840a9b4336846d889569bcb13dca9584be923b247465389129bb70dcc1bb810f0222373e4ce8b2513f9370e4718b2511ed0b363ec82cc9b8314cc29288d31a7e23ea6ddcdbb143a1d745124dbb8eae1d6450c4db19b6228826dac437088227ca4a2c937164a25126d8c529142936be88690ab050242fa6d4c37506ee54da6d0cda10a5e14d45054da1929a149c4a44d9f8a6e14c44a64d9b823e12e26cac4ed1b131a14aeb4d8781de194cae04d69a42a488423992029acb0dcc1bb8d61823e13bc25c4d5d8a7a34fa6aac1c7037e067a6a9c37106ee4a1c9278479252d353e1bb84d709be13742628921143a2a144fe4d4986e20ddc943924f08f641ba6a0c0ad082134fe0b0943e9a7740ec82085032079042eac192e301ba042a69ac63b08c1061e0c382b49a4707b4a384d19865a15825aec56116ba533a687c1ed2b9d343619096569a0b1acc3b24cfb87f610a267ac6610d7533be19e914499db0b54670c5b10d2236fa66bc321292533562d886851b7d33461b983a32a062e422eac5d50bae1d2a663d60f2b9513ae32984db09d533162ce8cc38c6619b265fc44114a5329614b828f243d326e30185fd0b0913ae29884ea99270d0c0d14acfab6a2b3c0778ae28c831cbc3204c498d0e2e1e3b186bc96b3143c2a14b098cc2168a268c4d116122d641968c4896130c7c5c34af595ea2c2416e82d9178d323e86f90f708f63fca63cc4db19512ebe5d790e098e7048c5c84c3f9bae0cdca3e4c3d8c66119a609c7410e661af21f7c0bb07dd300eb47968521ca16248714bf38cae19742c24bdfa2061a74883409f813e4a625ebcb0d064a2be2584cae305ae2c225ded415177a40dc2429046977b121c244920697630cbc6184af5975a2bd41718c06975f2ebc7f9910101ae4d8a5d7c46d08fe43e406b8ff4974706640844b9780720dea5c8c68509752e2e829848924b92d466e882ae967f00f41bd4b378b1a16a4a0f4af1a1821a6c86243ef87de10a256ac43716392a1608f868509e212ea4e3c54108252616287956a923f0c941279449290650f2428c5a92a311fb66eb822b062918de31b84668f471684336478b8c66143c23346ada44612449004255898e1ab2129c31f276109462b6857d0cd900360068e8b04aa367c12880370f1638240398b991b3e094caea8f388f1700341158e8a84a7003411b8e8a84a300347458253001a3a2c1288255846a3412128cd9f0b2a09441ab800d1d1605b41a582550dc20f7e2fa9727110509561ab85cd0b9638246eb8ef4801b003404a82551aa60f7c0ba81791a0a100c79643df8f160c6c39f8737150a1e8c3c583df04aa354c18d800d012a0d5c20187091a0a3ce401a8d9f047a4e846eb87ad1dea1dfc56a47a384aa354c14d8d9e8f1709546a9831b04a2003404a83570386072c3c584031a0a066c0ba85608f1709546a9831b04a20d5c0e181cb1e5a067c0bc8561966e2d74b298b5087bf09546a9825106ae0d6479f829f1b3e00ec2cc8561040e1e943d783df1e721bac23e8bbd130a2ec45c88f0f29b638cc063862705ea1e8a1efc2551aa63cfc14f85610f160f7a2b0c73f06361cdc3888713001a100404a43df84aa354c18d825106ae070c0e594c11a0909566cf835704a20d64a238e33001a025412a85611e5a100420183f51e72341477a8595006e0f7a2b0c00d012a09542d0835704a20d64a238e3305060c6c39f81c30396148c3f6866d0ac218cc3768f0f0a3a3ce420283f71a0a068477a817b0a062cfa3f6c31b0e7e1cdc54245618a4619b45f586330a4a14745f2425584a2003404a804b0636070c0e585611e1e035c08482550f6702b40d04255801a02542b08f0f01ae3cfc2cc835704a20d64a238e330c4e0a0c18d873f0e6e10049558f390e2234143758bbd006e21445bc898517622e4412a87a50f5e1e8e6fb8e088ac33cfc1ab825106b2511c71982830636003404a81d10e7e1cdc3a28447097611d479684011e72) (ReplayFast.packedGroup 6 0x2774245898a93bb25dc2c085710cca0dd41bb927b08e6262e2a1896692ef16042b8866507e2241c225802f003a0dd41bb8ca71382192493d927f08f6347c831497586ea0ddc23c8dd292cf0dc41ba8377247a49e423c928090df19e416f86a88ff70dcc1bb89af164a262a306ccd726d64e6a1f8c3f10ff6241c4b3860d12990fc64378d3f07e122de1708f4290df14f41f8c90712ce0fc4306c8eb08a71b140f58d0c87e3259c48383f110de1b141a88a0b133a152450c8d9b0c921d3c22584531b5221b44ee88931aca5784170892087e321bc4b38907089618344fe8d9b1416267470481ad07e121be1b98377164a27e448389670e9e1b141a888b713fa366c50583f10fde21bc2298a18916f0dcc1bb8b250c1b22dc4b386c50b0215c43068665120e112c1c384f912ea595c0f488f692eb0c94b1d8974916f259c2c085710c1a199448388b71aba373c192963b12ed373e45b86c52cae07a447d4d5d889613e41c349678c1a1fec4ab8d5d0c1a28843068a150a921fec4ab8dd5120e33cc1a887590a4a22dc50389e512ce216a4f2c8a303ca373c4968d6513c937561ba83770d821b34a988a148ff723ac483860d1bbe28840ef844b0eb237f42ab885b10ca1fe470786c106ea0ddc3668a150a42071c0de885d0f2a0dcc18f93990ff64e4416f892d01ca269c0a68b251ba9383e3ac854719e60d444b3c86b12ce18245144dfd8a6628826efc5370b0215c43068665120e0c9c324816d05e60dc41bb8ddf242e0d2c19386490e9e1b1437988a10fc24f0c12682b29bbf1b14483874f064e192437988a90f2e03949c888ea9b7721dc4fa460d93a21832456c677115a227a6a0c37106ea18146a049f38eb60ba4ac049658e8212fa306c90706e60dd41bb8dbb1bbe286450788b7140237f44b2860d10ee27ca6fec37306ee22dc5008b25134219e436685470a4a0d44435885b114607a44814ddf9bbe282c22088fa9bbf36ec1a889070a921b346ef8d9b08a621bc3f78dfd13da10e447f4e09889256da6fec37106e60dd41bb860510ee10244fe8523113d377e220890706e60dd41bb88b711ee10d443b88f2944b0b7c97d4a1d9f963f5423c8fde920f28745128441120d374e2488fd3032e41823ebc8ff12c215242bc87d70eee374c79b8159049a0d044db48ef91de11044f0442f885e10ec4f94dd3929a15e447f815312c21dda497c85f0fb2216c4698dd31bbe1ddc058892e9bbf053c0ac893b2a7e5684126959d126d374e1aa892e99e70dcc1bb867719e5373e21d8a289b870cdc12f82ae9b53366c2bc844b08a616dc5514d9b86e60ddc33b86791b9d27e62a5854913f125860588960923b0dd41bb891c9b130c9c9c7499186e60ddc4c88b2513cd353e1b983771b85352665389c09a330dcc1bb8111021e36a2679c6791b5125161b983770cee19e44a24c93adca23aa5d1c0ad19252e4eb1f885c93b311c4923492988d6413248cc7610eaa28822f7c32d0bdd033e31680ce906b07b40cd8833838e053240dc3cb2465112e260837106e6112c1ea8d4f13b915e61aa89608897130c22544538c122582225c4c10af2112c6c4845312421364494457993fa16042b8857f0af2136c26b891900d227623b8c8f708822802280cddf2d95114e2608d8909c2136c50e445183ba054c0c0444d8d861d54379444b86e60ddc6cd43e1a8ba4f0a1cdc37106ee0e6c6a48477091a49121cdc37106ee384a1c7c68705a109769668c2c819f033c17a825d25964d021c6c15f06210e2e90483bd24350e261dc8388870f0e1c70483b906e60e261e3926c870f383c1b3837106e60dd41bb922f2476491486f8ba3070e11441c48fc91c7238fc028913887130ddc1b89245070e113c70790df174607cc1ba923b06ce101c92985950b96395c6e943878a02383c1b890df174607cc1bb924506ea48ec1b9922f1c1200bc1b3838d24a616542e583890716000c01b8fc92556395c1c787a11066207422b838707c10e3e312862d071d0e2e1b88e0921be0e3492985950a02383c5d1836706e648bc1ba923b06ee49141c485cb005e0e2c103800900ea1e947e492ab1cae38ac7148625071f464c15592548713172c2ca800f000a114c1038e2b0f4a0e2497883e0871b383c1b890df17460ddc922837524760dcc917838d080e3f2401b838f0ab6157c2b182070f4a202441684570016105c1cd438f86e2437c7078501080e3f2401b8e55174607cc1bb924506ea48ec1b9922f1c120d9c1c580cf08a6464c5c992550b32081c3d292f110ce0e241f0438d9c1e39541b890df174607cc1bb924506ea48ec1b9922f1c120d9c1c68387071e1134225877107c220746fe87a08ee30dc41ba923b06ce156c2e98e3f1c651406707837121be2e8c0f98377248a0dd491d8373245e38241b39625209e032468c92531caa14041c5855b0ac6081c3d2882d1c6a1d9a280c5811c1e37dc1b88d1924a6539c6c48377248a3824280844906ee0dc492296b5087e23da1c5c1f30ee20e2c1c380130ece20d43d28cf28ee307cc1f08e3d103e206c1c787af0ee233ce67984569cab0dc41ba8e55247538f6009881f07c134666fb837121be58947078ba306ea48ec2c085710b2a081c3d488811a32199437092ec9a333824707837106e648bc1ba923b06ee491486f8ba32c4a37dc68c83671b12)) (q (ReplayFast.packedGroup 6 0x129c25287210e4e141c44e8247185a1ed43de9340804b0094096841a834b23ac17181f7034a237a0fbc1f711d60b8c0d2843712f507de47582e3034a25c400e81f7039e04e20fbc37506e6109a0d2c1f7003902ce47582e305ba069411980af06e60dd405880b312b209544ae4233834a02bc1b9837511ae237c1198255ac7210b2119c01d017225c40fbc25f071d06964ad80b111c504e634382d4822b10f447741138ea6155a00ec90702260e941bb83750272329c0fb8113034a079448387590a8e04b4119844b005e0dc400e837304aa040c4a28949022a228c42f88930d52193c89b893309f22c9449b810f125d095609c82330682093436a837706ea329c08981a503ca241c2258255073657b41a389990fee149443088a28737044c096844b0b0200bc2b8801d06e60ddc335810704e65a8c6fb4347834a044c649890684ab07943ac8679021e1f6a09cc1f7022606940f289070eb204b411983f108960dcc1bb893b04aa27442a089b30a4a228c42f878f1126106409c80e501d60e6c4b684f9068e12746aa87fb097e19e439887390aca1aa220cc113120e0e9617488ea84ab044c1f8810f02221fea0fbc907022623ac1748907034a1d648048112834b23ac47f89610226078411989d114160fc44db86d51bb6241c6cd857908961d6c17495dd12f606944a695ed133a1f5ca2a41a58a920692089c2330a0a08cc4e88113022b04542928533129104564a6852d1415044e2178907022604540348920822b112c3ac88a326f607a44694113822a044c2248418822b095421787710a7d044e42e879510b6212442f88430466274421783b70dc20fc4483844b06ce0ddc0fb88c3136e24ec4d988e712261d640ef8153074a359428487210d8e1b2c4d784a3094e044c08a85cf0c9e1934433849102fe024c45c8e3f0c0a43f22e7c8931076241c225836710ed07de21781f70a7e173c3b8c8cf088224922e7c42f03ee14fc6b287708a7f24846b289fc83ef216c424885f112620ec421823313a210bc1db890708960d9c33b84a3094e045c0fb88c7129a282c4ce88a5074a173c38d86c70a7e21de35284970926169c2c6803d26a114fe11989070c9e35c44bd41f783ee10661f8891d04ab01a421741f783ee217c483867710ce12443ac849d1126106427c887704aa052429f4877920e1a741bb84f9029241a2433c907089620ec1b88377092a0394924853f8c860dc41bb869d06b507de21783b70896241c33b885f11261d6442184a30d4a169c42d8849094e06bc28586c70e4614242e781b70f8220ec1b38497092600f42c6837b0ffa219c0fa81f7049622fa282c5411a8110be225842f09ea0e1a217c37306ea0ddc43b8a96834b03a40d2441b803a01aa20cc44b070d0b3622484a7035e4e1a119c2330832243a119c92d059a16042b8866507e2241c1b8837306ea106c20b842f0c92261c4e089f50816102421384250466072439d964a885f10642c085710cca14141bb842f251d14161f8837506ee36846cf8d48885f24b420c85810ae219940178371003a0ddc239937702060dc41bb9377089605246a9441b86e60ddc20d848b08f2499a20dc37306ee49a42399270883336c44838975125a0b342c085710cca241c225837306ea0ddc20c928d24d2105c20d842f09f2127443b899113ea27b445b8916885f03941b9837724d205b41b8812d06b602b47eb807521fe00f41dc841726ba14fc14a87fd100e157c4048789072e002c078441b86e616042b8866506ee10649348f2508964a3429e852306e20dd483681970835106629e892d059a16042b88665120e11ec217852306e20dcc1ba84171dd6417c0cb840d0bce1064505843711f5106620c80490a0a11244ab8cf31442281c3ac933513c9255e024874f2df2228443586791b3610dc6a7492d925a255c29e890712ce25d63248a211216110451449678b0215c4332837106ee49341ba837326a610be4ba8449120e259c4fa899113ce27b421788b713ae359448b496786e60dd41bb887711ee259c4fe497586e60dd41bb89e910ee282c47d896788825ad24abcdb1125b0b342c085710cca241c1b8837306ea0ddc487892d12ce25d432489572bfe14b492392310892105c6dd8a0692eb0dc41bb9259249a140c4a485372bfd259e2c085710cca0fc44838371138226cc324852b24b124b62c085710cca0fc4483837106e60dd41bb8ca71b1e27044d6864926a5243e1f8837506ee150c65389b711ce11044dd42cd8b0215c433283f1120e0dc41ba8377059a48e4921864908ea261c23e89c112ce412c6538a150892281c2a1837306ee2c944d3844b01f6288449689e503ca3464170913e859b16042b8866506ea0ddc4bb82cd24f611cc4b3853d0b0215c43328375059a25dc1bb927b08e6259c23d9063032e0dcc9318f07089649fc1b8841b881a179c0a48049120e0dcc1ba837709f22c9443b89750e9e243c6cd8a0b083627b2487c9070e9e262c487899903ca5be49b588a29317241c3a7804907e219e445b8917123a106e20d93792df122de33c88b692eb112c510892d134e1d640f28d30859b25dc2c085710cca241c225837306ea0ddc324864d091637ec4c384790922259c930906112ea0ee407d8a21172e24b427c87fd093a2c944f28809134e217c35f82cc92ef16042b8866512ee) (q (ReplayFast.packedGroup 6 0x7ec98384510fae0b0c0a78311034e260c4d289bf063a20aa0d3c1fd00564c1c22887d70586069c2c185730eaa15e41b187f1026a1f763e081fd03f6053c188844b06aa236c4b4897f12d64ce430486c505fa21ac44e82c122ed1f5e0fe87d70af238946e58e511b020ae413e89688faf07f44c18505050d0b0e22881fd260e00ac225835503f61f5c4c18a2712122694304875f03ce0b5cb3487f70fe2226c161886b063a1b0418989be8faf11440fe93070056160c2b985790fae07749b287f70fe21f0409a87da8587112c1aa81fd03f60b5c8bb911b22a60b0c11f81ba8fb7112c1aa81fd11b625a44bf80b10c1206ec12482c3057f0afc8bb47d7805611442bc875503fa4c1c22587d7050e236c4b4897f12625b2c30484590fe2226ca4e896a8af30cac2bc47d780561412228c02b0b0607f42b982f992de04d633682868057112c1aa81fd005a07ec00d82af05620be409a89d511d2273c4d480b10c121d44059831306221f6c22c89c9293e1b040a7898d127a15240159435138a040c5428d00826b0be40fe82b1055e112c2288135115e18243af81fd03f64d2c188814f06261b0415882af0166527c3ed827908960d54016801b020634043ee8a850fae22fc0ee832d121228140589434917f112c1aa88d1128602c40f39434915f253c1968a2691371fc43e087f706aa02c40f3889d10ef0b240dd47d78a9615244fb413581ca07f422c80fb11ca26e44888d0103ce0e3c4c482dd021e59a43fa878f0269114617c81fd055e114422c80fb137e244465089b488a30be40fe82b10c860abc07287d7144e24244df89550ebe5b2c05987f714261e5c29684508faf1e0c3fb87f30f2e223443b853703f610643eb818490ef24e44a780b328ea251a3c1c7552d964d9446842f983fa0abc158844b06aa1e0c4ea8a2712121d7c05881e705f25b2c3fb887712aa0544024843f0376278c0868069059e24ac08789a490ef1e0c4848a2713aa1d7c0fe82af05620be4b6587f50f1e079c07280fb125634041c789a5021e0b7409a42f993aa079c22580b105e60d540fe934b01f624ac680838f134a043c16e94572cd20bd417c87f71c3e06ea3c1c78311d2273c433c44113951e0e0fe82b10c860abc07287550642219c3c188ab0ff25b2c1b188d103c603ec466478383fa0abc07282b10c86219c19087550d8a07ec37885e7047a02b446881e7011e112c190875511a202c49d640c38fee1e0c06147b7860a1edc183486786421d5436281fb03ba4d940a887f70fe61e5c446817d0fae1bc2415c2d71135199e2c181fd0ae609e433345798af2116441547dd83fa25a44d282af01f61f72415c32b065a24c2408c1fd071d1fee01c94ca8fbb263419689348fb707f40fd831306221ce4acf47d78bce1ef6047823c8f6f086445947b5821a0b3a3b9c11f2e211dc6338949c8df33fe413f90ae858b0bfc16182c526291bde26c95ac8b9f173c47e46c7888210e44f546a992960c7c4da464d91d2239418f88d08b9f10d447845ab8b562824296894a8b5714cc29289468acb20ac2c1802d26aa253c49189ff0aca28322c0c82b0b0600b49aa893d122a27142b289c88aff079cb34457992de260c190896a8ae30c84b6541ad835a227a2b2c0e91bc514fe36293e28a2f07f40fd833f270914162c185730cd911660fe81fb067a0e32176c605015a0bb2225c96312be110446a442f83fa40541458fe682d716ac16540b382d602ca20dc1fd03f60cec9c244198df21c6c37b43f18d621acc3a543a5a2fe460c34d917a8737321c5b7852f18fd0e1e67093cc86ef123423d91dc86eb16a42c785be86e71a0c2d94371a26e22bc4e68df086cf1d549f0835e833f08d40cf434784560c6212ac5ad0a2d08ce29685370a6632ca0d2c327179504f60ef81dd03b62a3a059c1fd03f61b7c18c402b83ba076c4744025803a073c05d80bd102a053200ec0b3003a04f4475401d91d6112c1c3801d09e624840f18ddb005600949eb9668827b00ac012844b0c8a110409e40b39c0e00ac21d80b2805706944f0844b070e286400e84f304aa00ac012844b06ea26845008925022e23ac3b086452ba614c429289511452516c507413d8a463702015c02b124a0dcc1bb8b251402044447581e3004a112c09e878f2dd62862015c0cd00390096012802b034b286421e89028057009421d802a816710fc47f402f8cfe3822015c8ff087e00967038069004a24843b880258166009447582dd05c600ac47189a108822672015c8eb003a00ac2bf8229076e1604017837306ea1a1c09c838f021a073c1268275084e07dc0d28233068e0c84510890b086e27d21a3c91903c6112c1b9837706c61fd43f8878f0fc2599c8ed834706ce0dc423d90e886e3007434a8375185a1edc966881110e23b94a50967086cf07d41b3837106e60dd41bb90d92126437486d92d300a230b406480791f161edc01a8772868f0dc41b9837529221e9496692f1185a4f648b38cc1245509566ca801c8467239c4db8437135907de3b19660834b0074225838709da069447388d711ee23fc47993971cd2116446987c911f634fc4308523273506966da89ed0872286208ac7dd0f4d02ce47582dd01660694471895b133a04541bb8375194e2664179801d08964c14292885f10b6210c3e088491c0613b44ca81110892) (ReplayFast.packedGroup 6 0xac18d82db0cf21f8c472802b0636116428b88e911a2242432586c30a5e0d9a011c01b120a0fbc0fe80b311ca008c016937f11c20b6c1279183213e0a840a4842e805b006c48280b311ca008c26081fd119a00b417388e10b560b44338821780560d2447482171211008e1f781fd0046233401682e711c24c1c47a84d52dbd008e1f781fd26fe238416d824f0749006e40888e1003602cc4728023005b093c1f7802b03fa233416c85ab2306427c150842f046e0d240cc918112121ba48be40238046240200dc9010036008e03488d68037231c40888e107de09e42c1802d0ae6006c46682d9004613b4234810729660d6a011c023003601aa463c3ef0d7516ae46883ef04f200b400d88cd0202039c21790348b0307a40ed894a8acb41bc95490508a0b0f8c20743ef8056238c11b85050e1a08d428b85730b06006c01694c306921c142e781fd11be01a49d4840f07c616ac83b856529660fba2b2c02b063623f446688c711d10fbe2d58583005a119c034881100560c6c22583cf0d7a351433885650b021824220861f07de28243f189b48a0b09e428248e384f2160c2b9866a91bf235c4ef8a17087a240246bc8d711fa10ec47648d7887e11044ed48d591c210fc4c745cf91aa173c4f88437142d23562e789008d8f02cc28b8a128b9f1b1c2e7445f8dae117c79848d38a7a028c1f5840a80b7016c74348cf8fb60672151c2a32891205605e803086770cec40a822325b21612463c4db05c64bf2461c70d0c66563c9ac4689896e49cc3448272872f53dc1cb48bf8e821ccc35b48bd851e08022e1c0eb05c61324088959906b9170602594a88ab3170c2ac85c0917716bcb6948b39bea1d9a0d6c1ad005d007600e8c3e915f00745f9482b803a326a40ac01d2c811f7600e88148f2300743c8461b803a186a065c01d01951f6e00e94008faf0074b7947b5803a4f523d8c01d2e191e4e00e94028eef00746ec4771803a4f7a3b6c01d282d1cb600e932c8d9f007436746a9803a4b0a08dc01d0235199e00e92c4806300740184585803a16120b5c7f50fe21f643f0816a8c9b31c4538460d8056145c1a489388beb00b400d8106830707f40c1898c8af30f1c5cb457183fa4dfa2a6c1e327490fbe015831b1336264c48684cf26d902d605a840c872b147417543078eaa1832121c1df04850bfe3aa857085fb15441ca42f989da5bc2176c2ad22910b1e36995c68423166c10842c58b1e31ba161c1eb0a9904c60908130857f0594b6d42bb8ec231aa129c60f07dd090e3a9919c848307649da42178eaa085a11fc31d2ca5056e0ad962c82fb0774afd40b5882614f41f9402b816a0bb4015410d805a006c08440c383fa1ed205ac0c302fa273c05a81fd03f600ac9c2810c83074dfc48a417d816a07f40fd802b270a1aa40be810d129d05f60fe81fb00564e1405a831f0d5226e4086c4410c9902d605a80c3021a267c22088e0821b030c08681fd03f600ac9c289b903fa07ec015938508822392086c0c302fa151c161844b06aa07f40c1911705fa04343048243139e4eac3fb81bb0576446a086c1fd0306445c12782c305fe0bf42258219018605f42a38355047e092408687c90f8e06ec163872c847f00ac302844b058602e4840802b0dc207ec11e91330b2a17d443e888325e21ebc6b78cf922560fe489341aba62e09220c1c2c308960864061817d0a8e00ac370835503fa07c4120823f0416060c85086670ec24eac3f881ab02a20c0430288bd10d6463c33d85950f6106ae9d587f703fa112c0be854706aa0afc0dd4183889608fc120854706aa0bf408682c482fb07ac0ef893c821b1d843ae89ce818707f40fd802b270a26d44a5810d0896272c47e813d142e094c05880c2821b00ac0fd808f0c0a08f205ac0b51396252c0fe930713f6152c0ee81fb00564e144da81510896181411e808f11fa02c408687f72d961d6c1c78a1a821b00ac225835503fa1e5c0dd8183021a0c1a05ac1fd03f600ac9c280b5029e05f449c88d102b210dc4a3935f128105f60a781fd03f600ac9c2815102a623944d8843726be26aa05bc9a902a224f205ac44b05f202c4474844b05f202c4468844b05860be49d587f70f2e08fc05a80b7016206ac84081fd222e00ac37081f103f6181411e9133011e17342ca817d117617d4063803b11021db217cc02b0c0a07f401581fb047a023c2bc852305f115e63b885790a8e07f4225835503be1ed43bb47718f261fc46a593ab12790c1e169852327f50b0e16183071396252c22588fd142e4ce498b8252860f0b0c183866791d211044e74307860e15e64688441129d0c1e015844b03fa07ec18f8151222a453c9d587f10f821f8418387230d9a091c05888f922a60ae4302853b11c20be69fd82d0858707f40fd802b270a26d44728441137104d64c48811137900ae2c181fd0ae600ac09a82f8834f1b0436186c52be504d616181a70056112c0fe81fb0eaa15e409a88db12e625fc0f396cb0a9618243fb87f10f82199c0a787dd06220b443b8896a8ccf112c46d80b106aa07f43ed87b5037504d6015858303fa15cc09a44518fc218243628305293a086437885eb11650b0e0d3802b08960d540fe81fb13aa260c5138909140a199c05881e70a960e3c4d282d7022e59a43fa87f70fb206ecb05814f062226fa0d3c02b03fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x153c11982170a4a14ac5c242178a9e08cc5bf853116f5073601d8d28838b15442a780c50192118c7954195832a148c0e281cd041702b40ce419584320d24aad8219032a0394164852b0416085c04b8d028593082c10c852303a607140e687430a9e02b41a1819d17c2318416482d705aa3072164c0e5012e33a2105c20b06920862127cd210516339210cc523038a07343d942178aa2153c65684491965082e292854f0aa6082421b8c98841314c455b41bb9df2140c78941b98c4a189c75695771c5906d626c937a8357194c29b86f2830702b40d1416b8e821ccc308860f01861ae20aad543158e0c84564414f91521fbc4538843059904d62fc85ff0fad0436260810d086a55342618b911645043626084c309b22c5c5c88b1e8187198432c8584816f138426d8c9c81671f0c06a87b905560334083407784ee09cc1549544805b1a2409184b88037006c0158077005a24241a288da805b01dc015802d068a289c2208a1e805b006c0164077803600ac18d81fd00ee236c48088e906860cdc468878311ca07743fb87f30d8a05443cb888d016e4d1c0598180816f14d447e4077803600ac18d802d06860cdc03b89cf129e26e40f3875506c6054436287f70fe621843cb888d142e14d49cd8d6709121bca03bc02b003600b419b807702a902ce0728643056501de015801b005a0d0c18d858100ee1fdc9d7886680ef00ac00d802d06861604225860901620c6c43393af035600ac00d802d06861604362875108961824058831b06aa4ebc3fc84411296054402481bb036a030c4cd402d92fe11044bc40239f0e3ee41458fa28037006c0168077129e076c09a899f03060fbc2e7841500560c6c0fe89cf046e08d41ae87f70fe21fbc3f080230166093c9e19183213e16641b340b3937202cc28b8a0d144e1efc9e24077826a00b44cf88c90306006c1f7802b0636112c4e78235067a0d240f3835d1372289c3fa87f1049e1b143ec87e12cb20c0c18287270cfa389c1048076809f0a8480a402d826a006c1f78279089600ac0fe8237046a053c179802d0e361d7c3a8898d13aa093c1a480b7127a043418480ef203e3dac8108fe50b22085a016c14f0056112c11a82370c1200b409a818300360fbc2e7804f131a093c179802b02d60d243b180b7127a069c0ed89c90d9a06e20b5c24f05e609e4015834b13aa1b140b581b902b20b244e441b9889602c4015831b06aa0c143f287e90fce1fac3ec87c7113a06d40dc8729059506d643b88b082d707a44e5404f829e0bcc015844b046a08dc304802d026a060c00d80b107de09e42e7831b06aa079cab294571c4e1fdc3f887f30fc222340b581b50696082c46089a50d8a0b244cb854902b206eca4e804f0f6e1944228420b8056053c179827907de006c0c18135005a112c11b831b2aca1fc43f0816b036a0d2c3fa87d90c12389ca2b82350b9e093c105820928920b2450988c504310b2629e850484331b1403b8304836b00ac18d83490ec624d4a2481a7128d05ae0c1802b063655943f887e10fee1e5c00d81e705e608dc09a83ef04f205b41a5876302d6069ca29899682d70544015831b049e0c14360870f0a464cf20a7c02b046e00b40c1801b07de0c6c0a7833f0c1a1d8c4d4956502d626c40d3c6d32a9d05ae3fb879703b600ac18d9452829f112c01681350306006c05883ef00560c6c1aa814f13aa26944df81e72aca116436387f712aa15240a981bb021e045c4958a0509e21aea0a7c01b029e055622089b4829f00b409a81830036173c20a81fd03f602cc22c81a702d6053c18c86c10e7605544e48153127905560da875108961824015831b06aa55943f8886b0cfe05540a98943087e0be449f41a780560c6c225898d132e24d4ab283a528ad05ae22c80b30ea2060c00d802b063605ac0d3893d03b6361a0b5c44b0c1200ac18d956502d61ca444d416b80560c6cab287f100921d44225860906aa21ac361815588822822016c135030600b400d802b0636112c1aa8a23134618240aa816b137a02cc508854913a6145c3af956514561fc444d951c82d7055409a802d1346288c0c1801b0b9e093c225860900560c6c11b823513a61d7cab28e270fe205ac3f081b905925124a4e8a1114560f8c29d840e82ab00b451181350306006c1f7815483e31deca654155889618244d188cb00560c6c11a89d32aca515c71387f5041608243ec8077137a02cc22c8a1102a6254a03bc077035e112c0fe81f1049e055410c82cb2306427c7d1867b0b3200dc98f4135830600b4225801b0162173c20a802b06360d540fe9307102204d45118a0313a618242a581e70ebe5594a2b87f70fe2030c0dd830110d619c49e685c3124d04d615b802b0636112c40881351446274c05984590a2e5594a2b8a1112a628ac1d2c7f70a5e054c36187ef0a19060e01681fd03060e3c9bf892705c6274a0c1c18305b20b8c4c6418380360e94034842f030610fc4e1442f939e0b5c4cf43a5922a0b5c486418385ae2352016c02d05ca0b6c1738182805b193c0164367851646047d18217a77a5752016c3ef004600ac8628237046a47dc7dc85cd2baa1ea4440930123e9008e0fe81fb229a423c1459160803707f400d89050046238498382d126fe23d433888cd09aa0b9c10b85aa8047008c47c8901003624143ab844b0c12) (ReplayFast.packedGroup 6 0x1bb42f946258f22147a2c8c5cb06da1644312932126451cd630d83eb01191cb61f5851a8e5314d42938b6c82cf059c37ac16300611bce97085588d8f1a1c2798b868d735514ab5468986a6043c3cd467d89b603ac1718761065257a22edd3690bb61032165c537059519ee32485370831194621a8a408c9f105c221464b8252119231cc027020d18de0c481d6824712ec9a28123020d183634284f10d7117fe2ff860d20da122c826460d88e611d482b45ffa0ce41e2043c08703ad17e636283270961016e2ca82008027004c02d45d5802622ea1f8c01307e1173e0098c8c8b87004c66345ab802617522c1c0130c6d16060098d228ad3004c6b5455380261bd22a8c0132e05153e0098dec8a97004cb07451780265bea288c0132e15143600993128a0b004c97c4469802618e2231c01328c90f6e0099470872f004ca3c439180261db21b7c01326510d86009872c868f004c95c430180261d2a0ebc01303ad0b2e3a795cc8477054436283da83a7077418f8361272107160ee83292dea05f20ddc1ed1dd205320cacb0709862c0a04bc037006a3f9a009c1c5012e071400981d30aa2065466995631a12554c0a484f70d2a0edc1c888692d1a33620cac505038a004c1b481950a2215441c885690b1a065c20382cb2bb603540dd8d9708d236dc6bc823b0c5a4c9427b83011b210b2e0e2856900260e441e381d302924f6411dc1c5002611a42368da283f3187498c41c5802600f40e2956d072107163ff92e10ffa20240dd81c500260654288839110d216342de861d1b6e08ec1fd8d971cbe36449928da32a3235f20e2c1c5002506ee00981bb038b0f1c1c841bb83a64f6400941b989b62f6a009c1950a2206e420082cb03720654288840307ea004c2868da28027004c23780130372065428883f52b1206ec2a885531dde3d9c786849f082e0e4430e8c90802706e40ca851107ea100cac481bb068e3bbc7b38d211e1a3cac1b5841700ea556cabb94d51ada39340e2881f006a07e41c8801300a22c621a3c3472ab612242b443478372065428883f50806074c7918ef31a0605c46ce42cb837206ecab441b985963acc9928ea103720f041c841b99b16065428881b9080e33c45ea8035072221a40dd8ecf03a63d24694424f846a0ad20dcc2cb1d664c94750824f1d4e105c1a381bb1d9e06e476385910602154c1c883c10a950c062e584170aa60edc1c888690c3a27bc3d08397103a00241ee424f85963acc992834703763b3c0dc81950a22561c1fd8dff1d8e17341c888690f02093a165c4630377145c16581bb19e2141475381950a22154c1c883011d66101c9928ec71d420dbc1e08dc88a97187463a436f80d20b2a180c3910a2e1cd42a8874309820c0435e836e8597145c0dd8cf10a0a3a9c0ca85110aa20b2c759840726c24c9427b8ec70d2a3a841c8823b076e162443485bf25de397a165c5511bba0b2c28b81bb19e20654288854f0cbe02b42a142cb8982074c39a8743192e1af453841bb8596145c759855107220c040dd8ddd06df01a463e42cb8a2e0b2c04b803506dd0b2e03a807305950dbeaae85171d5a03249928ea10476014472c839103ea0dbc3b387a5058a362a28bc1950a225574a5a9589008a100c2d0840125b60fd41db8391047621a40fa8517012e00d42c0854b1db63cf477c80510b96162403a84172d7116067608ef31e46397c20b8f5b1019152e0ca85112aba52d4ac4840308020fd41c8851708e2025a28bc5510aa6342468d8cfd1a0634b467b450d83a63cf477c81711a1114160ca83fd0a21135626c84c717b511a66ce955b1a4d118e66e84631d9e35b4236955b1e55118e66e848508de3c0c6a14459acfa114626184db161d112e2bb866a868f0da41b58ea086030edc1e48300861303541ae424f90fa4c020e9c30903a639ec1278e2104f206542888d7d054234dc04b80d5255633a20e9c309049e388413c81950a22074c2a887430aa618d41c882d50f7209cc01083471afa1c34ab7856b0b420ed472c8e5b085f0ef4550424f8612093c1418d7c849f093c18482891af9093e184842f049e34da164c0152871093e04b81950a224e0c12682c9046a093a217c3091ca50fbe16b8a32874b28cc16b8a3686cf010c0348ed286130c241a381950a220d9c386955d04f215a414a827f1b3a35e431a866d0b42355a1b3c3671b7a0a646934367852a0a5c6b6435d80860422184c74303a60b541ae8309032a14440728279012e0d9c14b8d212bf239321b3c0e5012e06542888cd92bf235e21aec1950a221ee49c187d31af209ec6c14347868e0d7469b828f1a790d7614a829b1ca50d1e6be8d270522360a184c28104fa36f212ec25d0f490c1616c8c048203010c0804303868e0d2a180cd2b0aa2154caa48ea08593025c16442cd893e1afa165cea72b0e37fa164c23519b108661e08d74842f2964529852714a906ee39a87430d79065610c8217059611ac23b82c9032a55742a78391012e52d479e8d0907f206ec30e96bb195d085e165847308d611dc39e82170e6a148c1648715043206546a182cd1d650b2e39e82170e6a148c1648715043255740ca82cb1d5a123423f8d511e260b36156814902090b2e10c955d0e6a52d478987430aa60e4435e8e751cc90b26302821684331cd439e8523042e18143874217832a)) (q (ReplayFast.packedGroup 6 0x1ca6b0f863501ba0364394827093bb3cc41a548e98b4e23a24edc7630d6d275e457854293ab19b44e9d5e30a2d17762f085dd0a212746aba970f14ce10d453643b98772416a4e7c87b06e92736174947293971bfc6fc46519486194451d41b9899206e22efc427084a07040e785de8aa34ecc2a846018c0223924dcc03f137127263b188e48e271d8c389492786b2249a3f2c7db0fc92716ad28ddc8d6b180435a49c39fb205d48374371a6aa0dc245ac8b509f12706a7f827691bf0d1446f45db8aea15b42be85da8a1f143cb6149bf937e5a9459549bf899231e24ded25120e2124494d49bb8a6614c45b94955807225524dcc03700763dc24dbcdd71a0e55f24dac58f03511ad63b186b4936707ec07094d9044200c24d8d24f27b244024d7c441087230ea4d6cb7714ae10dc5c049ab8eee10aa4d4d1a7235e0ef48d249a78e721cec2d949a591f61ed24d1c2d10d1619924d0d629006a3e424cfc29d27b126760df819a83f316240fc41ab865e06aa0a7c52b029d00960e080248ad301ec2b440cb8056032a4c9c1e31325266e1dc807882770b9c09d486f8b2a381236cc75b10dd01de31a807684cf1b64133430d8c7a0c32396c1df25ed1b5e0b4872c836b1d640da42bf8dae0afa4ccc06700c2265e00d803080230a04008450183b614024caccd12db921ce0af88728ad3007c2b44993898e5ba24c8c1632715263e27089f28f2707f43c941cd8b5207324c6c29b053a40d2136c16304d9262e86d908321b201e484949899312262c195832d1681114626b845091d700ac3b888ea924311dc490924c93172f141978b6293132e14633832917d5261e16782d503fa23ea3dad5eb0f69260e1718b1491df23bc16b96129043208465b48ed989623b2182c30512ff25fc57082d715e525fe16e82e3175525eea5782d705c62baa4bccc0d16220b7462648d7868a235a136c02b04da0c5a4bbc0dd03ad099e133831292eb03d40a6497392e625d45e28323185525d66f08329177125ce5b18de116ad25c6132831084db088c1368314834b06945d9423f847e2ec24b7c667097525b62fc8c26923b4ddc48e938d0bfd25ae59d8bbf065a2f4a4b4c685170d222e445830084870c9c12146b58fae1ad437d8300861b0c3413849678e761c524b1c0f701fe00c21afc75b06bd03f607e80f500610db61b68e2a92c3186c28d47b383961eca4afc1c7011a1aa2234c31702c611a4189495d8b3a1992097c12f00fd25461e883728a9b1534579895118351536087854c92b7123c47e481b84be4f4a1c4c81b0712390c917481b878a0efc40d45518aa25c142c24959918a23a44abc03f1f0d255601e8f6892a70f1497f468d8d1a16ca486c68d12192546088854c8e530d5c0eb439b87361ca42998b72929f14945bf494d807e2cda4a5c56b0aee19924a4c0890c360fca2e9d1252396475c03cc5d300f2105ca878e5e928f046c0188347029909561b58254928b055456947198e3230b24a1c943162a2bac16f8afe82571a140954943aa020b741748c109283012cb67493f88fa48b22f2c3e50bc91dd63ba85350a4e2df249ec74503a212f249cc73912711ad63eb86b4927722eca7649398bca23ea49bc6df2a9524d699595af21d524ce1f3842892633f6c34e8fdc925f009c05f492d8a2e19ac2b58692870319e41c0492b8b1e1e12493c8fb06010a36862909f051a3f9a47bd0c311ee40ca492c88d0831248e85b8417217100b63dd802c921f136c4874921891a17fa48ec5ff09224dda48cc0e300610c165e28305160d175e2eb86d90b09222e445868d0b09245e57082e11755207640e8c64922b298c51882dd14bd244e1e590e2922313fcb8384f6921f1324556490d874616ca0cac19509b6132462d44eb83ca13aa485c52b18c123b660288ed18c9082629282089213079451b40df82a2037a04fc4d3013d241e1cb9354920b3ec434d8fb492072d64206490189121a7494a48ff971214c45c143b18baa0ec247ed02f23e211f48ee48fb8d1e1a2c2c248f98c36147a47bc289230123d606182b291e71d5c3ac8c8291e342d486083bd216d04ee27080eb027523be5fe82db18a123b61708b0691c7238c47692270d3e486a476c69d0d46487a475c1ed033523a601c88c491cf239c90183c323f1239e1dd83c924190bdeb5582f687ff0ffc43a48e58fae1ada471d1b3235e1a6c8d548e194fe0b7454848df91ae1ce40fb48db8b52233246bc65f11ab1d8c38848d1a3ee47bc24790328e5f1ce439786b6919b00f446248cb84ca00c2464c1ed22d1231e8d982a1204509b61368584918b1634a0f48c188522a5a45dc1430296075a451c29921ad12963ed81d68947035401841af90be216c42188490946129439081af0a15226e26188a32816597243bc0532b6121a62d08cc290cf219c51880ef145d219e07480eb149120e61ab82650a9600c23b5c11b0ed5207e53c8a9d05be2a2a40ec2db1809204616f8a708fd7199c25f47e98c3614723f3c1cb038606723f2c08d00611f8e14a8299220d1f6606c812a8fa72e640ff47c3a9a6569c41c47b798b20b7460c47b38e7e147a3d0cde72ba91e6e1fa90288f0757543b488468f03313416f8c0c8edb2f0456f82dd17511d9e33384b88e97172c395474381120214282446988d209ca008c073002117862f083f28e7b) (q (ReplayFast.packedGroup 6 0x311c5484cada1be464c14191fe995708841328998994b16bc6df45538aa6066a64dcb4909522d82121ca6d14e629241218a6096e709ac5b945df9bae177a623cc9b151d0a8e6118c47054632ca651d44b19f6060a64fcbef2a4a2eb2632cb41149211045a14c37957a14ac55948ff91fe14cc29b8cbc97f729c45398a5f146222dc536492fa54a14344978108977b04145de4b4f97f6302c18f8b4e97af063442a4bbf8142029c0184bb5976a2efc18f8b3a8c77484c90045ff834a18ec2ff4b7399fe319257ec1c90382066a354c639020e1aa406a82d2865f5264197963116e50cbe1978323186d15866278c8b065a2dc211fcbd7063a0cac57e41a5834a15845ae823e993710d42208a8c834b2d740d2856099335a9c2688a032c5d315621c8c548ca3194458d84391655325e2208774992711043228bc6902b02ec40a4b53863a2d4a4fac7330b65033eb5880cf27b227d2648c1751fed30ae6159356991b4d8c8804c7989ba13146554c77874e1a32638cc210975064e5e88a6508822f3a0c6c193031a075a625cc4b25e918e600b863898db4c1c6258b2498d702343334245848a081a633c48508da3c9a54fca9f190e1104645463d8c7a51ba632c6a905a531867e884751f8d317610885990b1e497262dca9f191610e463b4c51a1ae2a849034c3f98a230fcb8090e698a34434b7f90e0968b43449ec9200960b14942988be49437286c50aca1506560c746234b038e62314250dca1b178918eeaa2956b0c752bee57d85330a6218145a24afb968214dc3028bea8c770c4c188863b2b1d1ab6356904095d32ba457c8b05035a2c0a579caf3164e2bec0d68b2098b32a1c53e8ab3035a2ab2629c44119692e162958ab3192a10e4657490b9216319a5bdcb850a562dea628c7390e82222a625d56b2a8a4b8a61fc48b08e643fa067d0f7212e43c406790a898774bcc6164c2f9f8a3e747e180791f4130ae6158c3b185d30ae14d8c2a98770a245509184985f3fa4550903698570a0c550901696eb26b452a843916e9308639c87410e8a222a597c095078a003235cc6b929b1247e5798b21165e2bec48f8b26983b39c48ff8aa1219d277e22084c309b628f20dcc9bf13be06e42208ae084bf097c40d873906252cb68688295208117c659685f0983309ec1478d768f231e442904c1183324dd23c0c7811909301634f86a31fc12a9e9b78aa70b092ff640e8a71178a0b7c5d54bf38eb21a9236fd4d90dbe55aa5eac6cf0e21207640e82d705ca30825e9c8fb27992e9e4c4843d149923be2998644823723bc08d40878106021a08dca71174e0b7c5df40a98152028c08d454f81aa153a1d2c3a512292f2e31a838e95ff3e649ec8fd092f752bc4bd8aff05b22ff25d8c6ff07e12e666bd82831c392e4e1cf83a709ed2e460f48b898ea62e4c0894b6783d2044a568c12909ed260e5c49615130629c2505ca0b151d2936b1b93dd149925ae50c896a85c32b445a48ac905c22d9a5c4d63318a12dfe3b788ed087a250a596d31106f5257e0e7895e85cf2dfc1738b2d160d0b9e17382e318c92dfe5388bc505d22b82596c2e51659224644886a496fb42dc847907f00f242e25bbd1bd27b242fa5b6d0b327b24692577c2d715dd232eb4988cb06252d6e05380a10f692d668a991a9223601e48d34b578b2a547c1034b23a1460a048734b19a2f242d414591c2962f1654a9c44d589aa29c258aca7109b213845704b0da3762a8485e4945817e0d1a273d61702aa139c4f8415582aa2514586831f15f927c65ad89f09453475434d91d8944f0ab499f472d9452289a305c60b0e59156630e8558961f23ec16a43ad82520eb478f85b105a92c2e42b840c95d712ec6ee4693860217543494855802a215256ac8fb05a12b4e32594d8958f248413b4905920a3ee2555d1f721860a8414590332a164602529c4c315bd28ae2978ab2945332948678293220d231e46390b2944f42f48d5829d23d5288e490827494431ddc2124a1f9f2e05d47fc4365acd20d94b0e8cb8929f08cc298894e94372ee41908bea93e327c4617832718d9286650d8c53065e2d7a4ecc15727b235cc6c680791b2524a632f8df911ad15969548565090624a22b2d2a913b215924eec34b1432150a2f0d48913b9144e209840d0a26178250dc32b06522dca50cc9370456341a50bd6b3078a4ac250acc2b064a319a509d5450a85284690e861d2435283e9ab93d9240240dc506c47723f9282e55e8321150d2826b439680940f11bc2448ff0940b2814948847120f52816237848920d1280eb0b84d10882292a4f1c9e314062af421c8c9e940710d42208aaa9403280426384c91615280662e84e1160527fe6028c6118b606b461549fda1ee3fcc23e9106821b136c086462da1ee18b485449fb8b324a8a4fcc9f927b247e48fd912700f2458a4fcd0c92122431c840899b219527de30e90e28d6b17ec35a49f5a326491491d80cf22d527ce7f48487218d27c65ad8b66924f1c0437d892693df054c28449ed873e0f942c2499d838e26724f5c61b0a4127a6328844115a9098e35d868504c62e1c43449398e8224e24f3c56b273d279613a95e30a9d278e5608cbb086e328a4bbc66709760f4425f492181b225da48ed2f507a22c922ffc91d0bfe123c49049e1a0624304144917e93bf29b451884cf14d1) (ReplayFast.packedGroup 6 0x5a600d833309da090c38483fb0bfa13ac2a181690186196403083d100ce0dcc30d873b0a421806232935b055d05a62ce87091c82165ca6282bf0f2205a44cc44eb803608e419984ed048610042fe87090b3a0fec32184f30d2a148c260822f0bce0edc0b6853d09d609e406185a502ba0f44033837318961ceca3786010e0e2df44fc88e113fe2bcc16e8c2306422fd2470c4e513c51c1e4dc93d90e0e34a46178075247d180613c816d0c860edc07b899913c627e4036870716fa13944ff8a0b2cca0c844d744e589ca10d421b858b91c2290a272c4e5292a2e22275c333048613b400d82390a7a5b0c1fd822f1c8218d4275944b133a0234030806713321f6c07144eb89da390431a83b70bce130429184f30c861c241fd84010a7a4d0c2c580e5071e0f442fd8aa116fa2bd425a897f13fd12d622088e7064a428427584b4864b08fc192832b05b22fc22fdd3430c8617ec50a89ff12fe46922fdc2bb0e3e07941618ae88b1714fc183844103d22fbc6208b88860f298c539830714c1090e19984f3045e179c00d85fb0b16150caa28a890a4613040d28105053e14fc121936d1349162e200858b07f608e411783b702da14f43008279056a03dc13083d1133201b4383898b212a538c4c68afe8e0f4f643e98c2e8c030ccc45f8601053e328c4e8460186660fec45f8601050e035496a460193a20f4421245fb8bf61c1c300453f94da2b840f08beb178a2ee450d853e8667148c117801b071a190c384859d0cd2539c6e8894b07f6537c3179343055e10045288069076e09e415780e50982006c413885507a2019c16889f9196a25dc0aa84d113e22f643ab8d31169e2de4a4b833318012de617082e929d1294611c822f01f603fc27c83d114a212fa3dbcbff0f6d2966a31829e932b30645cc4565898215924c9c2e91325253e05e940e925b028ca3449018c2231da251c1fd094500465bc8010916707d445948fb8e6224b200ec1fb003920e62478900883707f441c433b88360cea463c4ed1329101e4a78b7a871b01a42038a5904de0fdc202822f17560ad495a80f7118d09be52c83f706fe1014203826f045e23ec0828bbd071923ee0b68bbd0e5a23ec85e8fb1192a474252ccc93047208bc30185fd0c0a0ac4203826f076e1d9464b92b714b1325e00d8b0f14261ae46388ddc87430e844994c9384de0edc64980671779325603a87d2977b2c5414f9571050d175e14f950b050d101e2eb82b1056a09bc52c86050eca035411786030bfa101c20083fb076e006c29e956b133202340e78b0f18e23774509c8ed1619175e11786030c0a100413783b70036324c1ea85d71426139c5de4c4b92be2c3a509c6051425175e2eb83a31bb9175e2eb8b151bba0a7c625946299271cb447d8b0c8baf175ca374c6b815a576a610d1d3238e456c03c912097ff0ba45ff4bfb80e61f4a1d0c3a119792fde27c8261097d29d65fb89af14e92eae1bf969696eb10e464a4a5980ce5a5a528c1c7039e31aa4d6c9ad16ea110452849e58c7a05ec0bc8f6c93135aec2998525197d09be4c48a8904dd0ed649983b48fa700dc3e948ed91da1dbc22087c2931309bc00d85fd0c0613e409480ad0c0a0ac43b2898918424adc1e88a59097d262615a853d04c20fec07f85fd0c061814056822f09f21d94610806107a2330c25f81cf011918f681191ad02ee3e9a137c3d304dd0e363028183053e2bec47d8989235909be11789e50c0a13041db863d11f62db44c48605045e006c137838d17560edc47d8b6d143629c45fd81e90882327a5d5d30709f123ee53882e71526110461b463d93ca006c143810504df035411788fb2a1618f413748fb8c0a1d9411c822f00ce0f4447d49e5853e181426083b7003608bc11c876500ce0f4447d8ae516da26244e88afd19a6068a4c4c1a5149a2624aa28c97192526962208bc691f7180c2fe8359134a23ec5b982d505a2009c981882b12be27942d9873b1d192dce1ac89a511f62dcc013930313ca0b42169c95f05a506b65dc8be117b606b45d545819dae542c08e858099cb00e47228b96931b11e47c7425d84ba0802463c08d13311dae053876a9147434414b9222853f0a7c67288c711463fa2463c29305223fea14fc8c7131a431414f8fe699fb019402f803099f71cc46104cf7873e16ca679c1e92b9133c695991ac99d3175c18b4ce5852a0a3c14b904699bb04a427c4cd984e609b41384a299452474234dd1f123ca1a6c8f64c4b98964c1a61bcbc705d22b8a544c2b500865a5a45ac8b50855296611786b89497564c25b47478e8e292c544831f14b12f66b268de915d1281e50390ff08e23fea5e6c1d50e9210a25e1cc991783134421d9616976f482c908916500f244ba0aec39f0c221092046c15d01192ece65b8192974f21dc0354ba5974e25aa533ca67179a2f6259ec7770851299e533843114dd2ac65db8b3d17812a0e5d98bc3174a06b45e048e784122a245588a83035a2ada104c209186d0e2e473838b23fd335e2db84d099a70fec2134cd18d0a1c72663c19103160dba1dcc3c70771317600c958a8b17317410890e70b16438a661c7dd198517de0aa84d113e259343ab85f699871d9427c8c2112ed32f640a842a996f32dc537843d17cd32de21f843b14d932d630d87909967209cb10896e926700c440a8932988f)))) (q (q (ReplayFast.packedGroup 6 0x1fae34287ea927f4aec8de91dd08da4792492c73312cd247e15392d0923331f426b8c78921f01acaaa84cb09f60032325c64b0d71068e2a081a2817f014c05f40e38392038a320c7310c8124364868c391385243681f8fbd02ee4862483c40508061c5a2d7c5af2cf112b62568906921716a410949098ee20532473c7330e761c42470c491127d235608c8974870313741c043df8b2a0f7a463d1030c3a4412336c6bb170e19b2451c96b26b21ab2434c5d507651ab65da86ad06522d4a410c2651321204613c834a901f1b5446a41c5838a31fa380c46505650ffe2c4861d07fe514237dc6fb0e021a4a3f2c48d14191f66aec951b0eed1e462d088568e9b18749024713805633a2383d1bd06ee40ba37ac129019a13d2225c56b08951bbe5e3936d17cd1b5e67d84be8d6b086c99346ada46e2d7a318c7372839180616b82e5184917ee4088bac8bef099415745b5853253922b2d1ed206205dc7da454d8d465802273c2072cee27ea161c2c309cd0786161854d03c22a3a071c1cf01c620522a6c2c309ce2c1a290c843193500b6939802c8a330e745104501988e55042208c5489cf07a448444e594c6191453644b5867a358a22fcde915910fce5768b00872b11dc8dc438da3860a2c8bc408d846e0232192c3cd084d0c460aa8b44860f038c0de814c85fb1a8c70d42f988da3fc2169c73113e90a4e3a786ee84df1f6c48c423f862233fc37a416996a20ad20aad0d1231609f48d6410d99e2228c149828f2219033e5b083231851023611c822f076e006c04680cf0b3e18142fe840107ee0dfc0868c4b047e0c1c32186651ba2537c3179343055e039403083cf00d205a425b88ed18422d642738154847f304c35d80c3079e0dca086c0cf06fe0fdc20085fd0c0a023411c822f021a19a4034826e821b167c1db801b18261aec9a487d710d238c428c863526860b4c1e78069084a278c0868c21041214845c2410d93c6274457a8325176e0824295852116e9033e0468239045e0c1c086823f0c0a17f4067806900ce09e42ce83b7003619946e894df0c5e18c49a18ad5071a0abc072801b0ede1f0c17c82fd09ce0b8465996471ad2280406986a30ebe147462185f70a010e365868b6d09ce0bf695b8aea85f30edc50940cf811a0fec2fe8605047e09e408683070b3a08bc1db86651ba2537c31780cf00d21d946ee8a4b05f908fe08683f3060d0436183859d011a08e411783b700361a54a588c1326921ad4030806900ce08fc32c88cb0bfa20ac2d28373121a0e7c17c8c4b0c0209e41ca82ab0fb2117c4df810d0719117e6478aa1054649421cac0cf137e277c1c6c6510992554448742f984f2006c1fd894905f20aac23281a30a990be613c9349055e0e3c9ff84e5072a14740b692b700da278c17c8195021a2e143288b7709920b7460d42f9991a2a843e98fc88547163ca5685be847f08e417c840b011a52c400d8c130d6a0c1c66280610b2e167403382f9196a38c431a838f045e4d0c2fe87d70d7a1d3403486430472179c1db852313ae08fc651899d118e386211fc0e502460e3411f845f137e06544ef82c306c625fc3f989250545117e586918904fa433a11fca1b047e136c5868af5051e12d21c6c1b9019d0be6183808d2962006c60986b51c6218d41c7822f2686165c662859d0bfa1f5c0338069076e0fec22f838d05f227442b28c1c871b0edc70c83e30719117e0918107020a117c1c6c38d0b6a06544df89df143625fc95d91ac8b6b32345508cac871b13ac0dc89b0860f023435d838c811b0f4c0464243904e2514081416983464ad407b87e4811b18142da830700ce01a41e8808d048605a4260822f076e17ea2ffc4d10e8e1104b0b45fb84f21674321801b1ba2537c33282af0afa18c49a1964701ca2b5406993c90a3a17fc0aa8b6d05c217de2968537104105564f884d102aa1d5cb268d310bf62d3c2fb8537169517fe5bb82e10ede1f0c0ed8b450bf727c40aa87571a620ba45bc8c0a8b6b0c1c13c806700d20f44030808d048605a411c822f076e006c276865f0cb217f4205882b06e61cec30888cb1292139415784650a9b278c5018a0e89cb4ffc4138394860f090c18383f38c0a19a2183c08d048601a4082806707a205a426083b70d6618142ce822f0bce006c66282511c622dcc31a9343034a0c1c6158afa860f46b45968306811b090c2ce8169047208bc00d81a3256e4ad41e8806907e613e427280f7133202342ec8cfb11a62fda272d2d5279219aa1f9c23902d24adc12181a30b3a019c05982cf045e006c03087db062201a41e892b50c8613042f383b709da4ffc1f9827901ee197c32c899913561b5c272853f93c614c45c244e596ee278c27289ff15e63164b3282dd087230521f9c239256e0b3c1f986051c6216d410484eb0a422854485897f0a9a247a290c5250a62314a275cb0517d614ac5f043f3847208bc30292b7059e068c07285e71c6216d418385fb154242ac868827b217d0c1e29f8b77060e0cce2208af484870f4c1218169071a1cbc38984f3045e019cb4b810506661ab4082829f15f50cce08285fe84870f4c11c838d02d213b412182b108ca068c07b827902da0edc4cc806d187e4f643e98c611439090e1e98239071a05a4279872f0bfa068c31c92b5117e102c12183f307a210aa121c80f1e61) (ReplayFast.packedGroup 6 0x283e83d817b1efe101483e882d20c6172ca88905e8433418c02b88770432417a506c43d195d20b60bd83f91efd202e0bd8f7f20f63fec2c783b7079e0f4c82f9075011a41f40fd83f920c5115e03489be83f7187420b9423072621fa0bdc45720fa100483c81fb20c641ec7fd858f046e411c0bd874688af07ec8318ffb006e41ec2c78de72a6907ee1fb907d03f60fd483c41fba0f618747fd858f008a5754a43872b0f4a1ea43d3905f0abe158c2e6882d11024b8402b83cf0b7a404c2f983cb03f6022c83a8031018a0e0c2b58dbf1a4a1274836852b08ad0e4e2d3880b25c2208c1c985b9099a110a505c3c720f5280e2c7861d25be1caa500c58f00a218c472f49f988ca0ae416547b384fa0b2a36bc6670dad1dd63ba96bc8ba714d451544798ba6457a023c235008d049e06b92aa808f27e40cb8127012a1ecc5018479008e28047444047832e023c09388310f66011c15892c69403023c09387d10f6627e40cb8a03053a025439f83570e6e2802501c095011e1f44418873f06ae1cdc1658e9b050628062cd803f0472081c38887ad100a2f041bd49f9811e049c41887b306ae0d6402394a5046a29641588a710ace0524a548ae51cc239dc23a8e6a92230f4c03541278f6652943d98737024e147c1e989108a3f07443a2800d1bba138c1e784bc824f1cfc3a481d503961d1403481491a8e00341fc84031232147c214812692ef052452c96e28f671ecc3a2897700ba052400694b113f24d1448c49fb9dfe3d5a4fcc01b014a1f724fac04713b7317408149778f66317463547b38e8a011c4ed840307f202943d9801b293e01a44bb87370e8a52d4a5b8ddd0019276e04783b7012a2a843e849cf8292010c1e98c5d020653b44ff94b30ae615bca5e84ff09ee1cbc3f583918722119a4afc6e904890e465f48a9685f3164c68a426d85f2323a05ac0ad0169057e19e826c815307b40af895f029a07b400d80a883334c8c03a94cc82bf03cc0af835703da06641c8850500f60cf495a439180360e420ccc95f02be06640669349062a1ee435d4083810602fa4afc1ed003605244af83db015302a4677495f82920cf4a254951806e4fc205bc0b7163524e613c82509253187486048ad806e535caea487b806e273a366c2b5053e29c22a4d08f2186544c85b435186a21522095c70d13b5006639d8951269100563a087390e62005400c812a835f130c2248525035e4e6a2a4c6cd0a9222b2350c08d1251156e2ad8206896f2c0c25b46998382073c0a645bb92be24e416a4245806e0a5c122856327810b2e00d90b12342163c724887b078e0f2c1e091952336465c022805713fe04b40a4814b028640848c1829505963e94201854b233e00c4062878502f208d48c842cba34221ec1e5919b078e465402283c1232e27fc8c190b122320524810858f18de1e9c97085a913ea468c30e85bb0d421a643d48881052a04b402b801b1c96391c0b881f923324c042f991510116171c2e4803110d60314450878502ea0b2a4fad1a110f60f2c8cd83c713f121ee858887b007e00dc8ca8fa513ea42c443d80371f4a00fc8ca8033223246842d4858f0c3a16f4438880913f627fc8cb8e5f07f246624ffc057079e01aa4fdc87b216246848c180371f4a00ec810803f232a05248cd86bb07f2100c3519199233e4b9c2aa8c85079e465a43dd119234216a4858858f13f6468c30e887a93f727ec11c8fa493f742c48d091190b52163c4fd887b90f616f24fdd1a10c3a468c4fd8237050d27ee8c19119234216a4858858f040a34a43d686a3100a466c5cb89f9a32a167e2cf94b293eb10148d149c38d0e276a4d8d5d50e561e9c2af94f2935f015c02283830ad636fc6928a8500d51de62c485bd27b64c6235bc089127518c62d4881310121de43d788710426081c16d83748aa700f401c8f7e8823173425841a3815a036e3028991138d028605086050692068c57287631bde104437e86051322036a208c0a103462b941a486050ec6150438a434196b64adc16a41a3834633741a487630d0e1adc1a086fd0d0e2d6c95b813886831d8c30280a106921c54343835916b604e40e381bf039e154a0d1cc49015a0d0405081a3020e55c4a264341814226441a480a70086019c4ce898319da0e22050c541014106267f390b508f642ea050c0a103070d240c140a18c0a0d2401580f70a8218c41a080a1031e06241c843418c0a1504b8482ab06820d244c8823d1bae10424d2cc5d2831264630280ad1322068e1a481a293235afc1a4804b015a150495a89910682103c6eb823c932318d415585812ae126361e78424915703cca5548a78e6237aa353c75b0d4d21b62719626908b4fe43fd47538e5e1c3a3a3c0371b8a3852122c599052e0912378c0430299151e7d98fdf052e3e4a290caf10d461a7c88842f98a42121c17c4521a1ba11c47f544b18c3a0f1c2f8435382a64e8a08bc5470962317c54a8b69181630c40f483530952045c42244b189621d1c2988b9089631d4c37884b10a42229a425cc87189a1d5464c86f111561fe49d596cb1531210651195bb04e904ae288812a836719dc3618449290a2104421884b10da06cc9c3498b99061914627497f8a261034985830092eb05ac215496b8b9a087a4b3c2b3060525564dc895487c30f849b2494995de2b7a4a2c2dd182d)) (q (ReplayFast.packedGroup 6 0x4be08a8237012a163408a822b046a04bc01c819b1b6610446b9412f825e1f4412c82971a390bf61ab83592a4109660ab85a9012a20c409787d100fe00fc10280470f4a347467192cd057226ba10dc3c703ef1634a104115812a086c1178115047235ec7368ce7033700fca9a87ad100a0a7208ad4f5012a0d5c08a8e911b5a00fc95787a50f9a066ca6d8f1b03ee52946b1825883ef536c10d809506ae0d643a2862729b63c6c0fb825988f6357a0fbd4db06b2052400687b918cd066e1478e1102ae38ec6f982b905ea158c12c4115843602542bc81f7022a0d5c1ac8831025e01fc1588976822b04b40ab85a9007204540a482fd0019045601c808f0386072c1ac819b011a0db4157811b0dd616dc538899502291bae0ab835706b22d946bf8e2304fa0ae45d6436d811a536c0e181cb011e066c1b686050c8f0d5c4f88cd7193107de2bc809506ae070c0e583590e8a5294a5884f3025e052404780390336191ca6d94d103ee2f0c1b64647829213cc34a812d03960abc08a83c7114515e610d809506b215e432386eb055e02341e3897a8dd752c4375808d2e3d1baea52802b0e921d1402b94e10b6609e432c8455078e2762323c579043602540ab835706b22b94157808d1286513c3e183bd00ae16dc7408e2f1c020ae417a8bf88af3086c1ab83590e8a536c2bc862795ca023462e82770c6a0ad4021890e8af30d5c1ac94a50c6a09dc0468c5c86db34e423d8e88822b055c6bf8e232a6a0454697429d8b1a15e210dc21b025e0d5c047823d1bae1032097c12f008e01fa10dc09502ae086c41887d100fe00fc0238ceb1a22338c68b8d1d047a0a742d48627042a0db4a8b421b812a1ef44cf835706b2296410d8eff1b5a3d7474886eb2781086e1ac835714b2529404787370e7e1c4410d82b514ce29c4727869d1d35086e04a803906ae375c54381570b520d6452c80430292086c52e8d7f1d363a0c323836c950f055c2d4800d0ace386a533c3570386072c0cd82b50349086e1ac835714b2529404a8dd7043629743758db91cee3c24572874702da5a5a52ec09506ae375c01c8a5d27b222e42e58d9294bb0f1c04a499f9eae36cc7b18e97078e267a528c0c701e1292e2e685f094570d5c1ac82a7288d2876255950c942b4d741bd858d2181284e62e834328c1283e40a84268f4718d43d14a0d99f625ba4ffc4cd2d6d07ee2c481fa93cb182412449c984f204124e2c345047926be66f800b042525c62d383c30b7d1c567a094b28d9f161436785ab0e29232e15495828e6b0cdc465402980521cd247dc74111f515c62b88bd286a714b41a9458181f616022b4c0470ad1044e298811292ab01144ff48ab823222aa31bc37912a90b0e0b1897083c30b0c0f0418f831e011c31b41eb83d633ca1b2d2fb06c924f626089c48d5309e455545f58bea1aa22f8c5930be1232e01588ca88d30d5c2344735803e1cd22a8c93d0aa123ee3a288fa924f0edc533491180562f52475c6c30a4e141a46acc3b1dc9233e7c38aa11f51212e45796e683cb0b5c53c411383ca136c08941dd80964b1a0ecc1d903b6077451b46fbad3a1bec7fd847721fd1bee23a848f1fe118f64f2863d1f6605d481746c184f2165a2f3ccf525b5175e02289108af707b446743ab962228e42208b1286e308b48b94117989a110462740df82ba15ac1c1837101be184421481cf084a0eac0ae857b0aee15d42b58b0f022e1aecb8f85d7046e0ad22ebc5d7176516c61e39042822f037c1b88611084a10a405d86fb0c0a05741d582390816073c0e081c9074e15ec2bb8e31105a150c08b814d26923174ae2411786e2037c2b585750c222f3421285b1085202ec37d860502ba0eac11c840b0a8615ec2bb8e31105a190c29181cf161e179c05783a7070a13041f886b30d82447c2ff8237055e0934507884b26da045a37dc0df0c2210a405d81c1039210941d5815d047208dc37d40df86e2184421480bb039e07040578425074e16c41d5815d179a15ec2ba856b161e23545408927029a26bc260808f0812148c0568235045a23ac2a195451786037c4e48643049e29645d949c997862724417813d0092283c506824d087e0abc65d8c1f19523114631949b1765037e509936d0576309c06f8b5e94272a646418c4d0ebe5b1a507c049139220bc506843f197631141f08c62941b2ae45568abd14ba29f4543867f0ea21824af349c9887a10ec9b68a9091ab057446a49278af615dc2b580fd029219b2475c9c90dfa0fc246ac56b124d1bee475944f03350dc630884290176073c0e08425074e0eac0ae8bcd06e223522ebc2370bad0dc62b58383046e15d42b5857b161e15dc27a8a0d289e31741b886fb12b9283627a857b0aee15ac0a680fd141923562ba856b0af62c3c2bb892715020104018823509ea2354506c66b0bae2eca493c38308191bee49386fa94170ad4416c0fd289d202e0b083e3081218942078ccd1b1d140e86083c1216d08661e88a9682f73fec0bd905714162a820bdc17b1efe202c202907d20f618742019079043241d41e585551905086683d880b02f63dfc202907d0c3a20b410c840320f2418c02283830ad615cc50783c120be349483689610a06283455a4a0f90160e0c2b9856b20f605ec7bf840520fa18744168219080641e48318045141e349483689612d99) (q (ReplayFast.packedGroup 6 0x3db4117900b00e63f9c01b90310b1e08dc811886b19ca28549ec863d0ffa0c8c1fd92e9268240a2435c3c720610fde02283f7076e5b3a1fbd6a91fce40c42c783f71c2a10147b643f7879e409c3d2880907ee40a472f8ffc90d31a5443648319fce223c81247438e86279a414c82910622b2a113c57d038e073c3338627044e0c5a423c1112b5520ce37e8703060106f60de88328cab1954a11484588ca04a43dd484190aa513a418c0e901de2b72414c0e901d62cea3f4c08d04791f9e0a4805300aa16aa3e8c34d1fea0a6488647cda97a1aea3dec0530859174e7f98491220d007e00b801f0ba201aa10bc2170ba62adc2948abc8f6f11d423b817a8f63046c3cfd459087a2ff21a6c29506991e76aaa8a808e1704a42b884fa8e0b55ac46146ff8cd61a1c33645dd8e325142085c70b021509d603486f48217042c11a870d082509c631a82a90cd5042e11a82a90e1a18d40fe85a1067e09d4138810b004e19ac20787050dfe14443d885dc8d27065418282e3098625220d9cafd0d25012602481b28d130124344478780922a8a3a8c0490f3d1d2e024879c8e9301244584745809221aa3a1c7050dfe0c0239fc65b0cc61dda0cec1ed033a3ba40e486928e6f3044453471780aa513a388d1f1217e0a2c8be45d5a3de18748f6453789821aec271407d9376321c29b8b6e80f701ec03e85d48de300e499945c3810a170a2adc08d044608f21edc3db0ab51bae27986ba8dc741241e190528d9f006c07c814104b11ade0f6801b039e014c05d89088d27006c031805d04b1004e00983ae8677047c0f686f104b1097e1a295bf04be0cec40d464f80ae32f222dc03108b61fa2006d3fb0b660032273c88128450a3610284e6809f0a34027817b05120b2a027c28b009d191e9e6806a8c573fdc01e90e28c533e5464890d2801b00343674627801a2b1a2eac00d1275174600687428b9f003466345c3801a1ada043c00d010d16de006897e896f003425b45b5801a21022d8c00d10d112b600684ac8487003412145ab801a2f5a0c6c00d0319160e006892e8af300345d84567801a1a4a2adc00d1445153e00689208a9700344e94545801a222a297c00d128d147e00688ba876300341d84517801a2322009c00d0025143600685d487e300341f84505801a173a26fc00d0b85129600685aa890b00342c14463801a152a22fc00d0a2d1046006850c880f003428243ff801a118a1cbc00d072d0dbe006836e86c300341b04347801a0d1a180c00d0601075e00681d687e7116426f84c5164105861f1853d02c2102c207894103390db615592d086b3150c1fe89ea846708cc203435784fa0a5480e434d852e05ea106c59504190cc6006808704510bf636a88d684b7196c331858484b300340f684a484af00340318946848b0e14b2e41f18a8a07c211fc00d13a9076619b872483ab27b459e41cb890a121c0bd40cb83da032a0e1c77b0efe4ba43d6855b1791068600687310e721d0418b854e813b410c7f4819f206e0274822861d03420fd4201903b0e963dba0d0d041033e40dc0d083d3207e15541e79039076e0274822861d1fd2521ca288f6f10f20fe4414864f2075068604e9045033e40dc82081a11ede0fe481d85cb038605ec3748717008a00ac1ff903900ae120481f87151a76258414f82b517c9070e0cf94bd206d068604e90450c3a3fa42ca819f206e00dc957872b0f521e9c2af888125c2211c2de817b079652d481f419f8b623fa47ff809d208a410c0abc61d129902768218fe90b1e08e47b7822f201a00dc04692af0f4a1eb4978877f100a027414e9036813b01cc01b83f70802181481d8951013a41046608d6f0a5e10542198c5a825f0a3c13d82911fc901fe2908bdf2179011e02e806302cd0046015822d015608fa006c07f025e00343a481d503b100360e181cb001a00440cf87e6802301fc39b8745296e011c39b873f00fe04bc00880452d9e1c3c00688ff02ae06846af81d18d3a05ea0d0c12f008e1cdc39f807f00220114b67870f11fe159c27f812d02ae00340e5848f1eba36e432382c500760a5474d87ad046a259c3c38d1d29fa05dc0784157808e1cdc39f807f025e0114b67870f001a072c7368d331cee11f43238e611c9e536c4b34047825e52f403f401180fe1cdc3a294b7025e01fca5e800d1ab23d147358f510b6a0acc23e94f0801b04bc03f81570e7e0d5c39b834d06b2011c3c88857128252942c3856f0e1e53bc00681a11b4a39ac7a28d0b19923d4471b8f4b0d3a091400882b90dc626c45fc8c090ba22d320d0c00d00fe04bc3c887370e7e2504387807f025e1e44a5288ff1a9a159a006c0470386072c0d0822b00fe04bc42b85730ade1e44a52804b008e07440ea874514260524006891900ba12ec3b8802926cd083e198891a83b30fd4460419b8f6e0fcc58f412f80fe0f4c39b874500d252dc28f411583b2593422f40c780ba018c01840958b26211498c407f825e025403f80471a2102560978157018e357c7368115145638ec15c80951b5a09f467c87a5259a30b477080570f5a2014a7a8b97076e5c7c59740c7822a08dc04a8039025e04546d68ccb0636055c7ab89fb09223d7417e8e3b0512031c67c8b57091a4f043d287510f9a18ac736934705722284107825b04ae1824314949c825f04bc6bd964f0129) (ReplayFast.packedGroup 6 0x20b21b7c001029200cc00d806b18ba015ca7080358fb232f2000c0330c6e11640008537296a0f4c01a83f525b615ac45f845706de109222bc0010a6e18dc22c83d3152d00d622b863708b2000429b83d3296a00cca59856b0ada15cc45f872f109600d420784bf07c62a5a25fd4b30ae60f4c1198a97097e008432744bf926615ec62e4035806a00ec01b8f7a806b3e4c01a8ff4893f10ac05e85d688af18dc22c80010b3e14da000c581011a18dc22c8581093e138c1e784bf0b4e0edc000869509fa162430e85b910e220241cc849d08ad127e24f8581898218dc3e68458893f00ec01b84c10c6e11640008695076e0f3c00d8f7318261aec7be85a70b42163c2df887110120e64972849d093e105c7bb8f750c665b0c1f4856386e6161229bd6290076268227ecf97006a3fe2271cff7006a3e5225fcf8d006a3fb222cc9b91f1600d47f5429d853a1c420ebc4e319a21162044d48d0112075a25bc6870f69113626584fd00b510b627f805a85631d5444a844c84bb5c7c04b42278cce00c440a83a912ca10b2041c59513610016002808d010502ce379887e801b05a4334400581060f3c1e9804500c201a41be82270aee098c12e82b1129600343a089250a8214ec25b893d013a02cc002400d85a615dc015868d001a377420195f0896f00ac3bb8463935a03a41bb42b184c6238c15a82b109464c0c554425d84c6112c231957104b9098e6098372844f089c131825d896e434c8d79225226248348c6859504fa0ae412e44b7800a0edc25b90d52166420486490a10b12214415c8718896f00141db84b72252446c88b85a70d4609f415144b7800a0edc01584b704f252a4a308639020a51343b3938110f602b43498fa6896f16a418582a30f4e1a8c97091b128a2469a002c05b225a482490d921d219e462425f94512a6609f415c856310e20014573426386fa0edc05984a32cc61aec47180a304c644b490d90cf10f63ef2131c0a306fa00ac6ee8aa7047a55ac11284b6844f0df4015809d08c6098c13c82af0c6a16142e284bf099e14dc0b486d10346377493981ef044e12e44d986b88a6f0edc34a853702660dda267c3e5144112fe904921b2a224872131c463013a0df41db84bf0d2a4d241318581099e209431a8cd8899f133c29b458197961bfa29bd0b3235e073488d44cf95ea0c143b68a11099e294a25fc02b0cd61abca068635096e20943268a7100b6284461b44638d76238c366436f8e2a36fc54289548107020ca5e8097856a0a7c5d94083808a5b3ca5e8083012e276c0a488e30d760dbc0848141028a00ac02e882d0723021c11e436f81ea0354442409781060114a5e8403120e00ac4fa8149028a050404b84630392206204bc02b029205140a088e30d76118c1b788ff094620b40aa8bb2810702b402292db0ade5b3ca5e8391029201742c08097010608f21c8c0452d9e01ac1c887b31f810e4638b804500d6014c0c68c5d020e52f41c892db0bce238c29b886d2432487c7de895f219d0e460228c5d0e2e255496d856f297a54ac27b84ff097e1cbc1c84581829203ec2c088e30d7622123d9c0452d9e52f402b90d52452483c912803707821ecc8d8486b811e4f4241ac27912f520c67c4803f1f7e07dc2d48f9a904b0274b24829504fe428204bc6b7012d206602e852e8f7b015c3de480d81461dc23b5c02b0ed620d23d9c2970d3a565a3a8c7510f8e091a2fcca4914e62984a0985f88f3700aca2582588e0f017c03281668dd32bd421f89148ca328e454582dd14f118f6a338c888bdb17b4689843d0b1517b621f843b14fa164654782dd1481149e27f84e300b50fbe0828adb00e50cce0f5813d16c50bd602d8953079646fa15ec669282605ea14ec1f31b5d083619989148407080c2208a308407080c2208a36840711041f74137826e04440878ba905c6300202dc05b053a479202dc203046a46ac1169159047247a485e86ed10de21f444192e90f5e0834001803b12d601cc17982f522f6358c396805a841b42f4101822d22b208e410691e8853b149c2018203853a08bc85e8fb1006e080c1db82bd079e2c32101c2030b224b6c2934591808a149e8dd92ff16190af68f391e9217a54cc8e2429d9f6245648f3829d05790e5621c9604853b08dc8d590bd006e54d43d6877f100a39fc14e91e5080246ea15ed0bd23ce45647d882bd23d10dde4f4865083231c1c1bb83948317062c0c881d689c30f8c6d34475863603740b182af0349106e5728072880b010420d43f78f6e4a4c247906a87b357549f78a0283e70a5c3d940cb89c22aa204bc6cf019501ce0398f6d07b2409420290312066162430e80731eda0f6481281f30b4205ec1fc8403205240bc2e586e90bda21fc9708fe7206240cc2c4861d07b2409404b8ffc83e70f64812903100e63db41fc840303e6351a04bc0970ef901ce7f383d9204a01cc81990310b121874aea872b1ffa1e9c2af809727d50f661bc9031204a0f1c7f3935d100e1ebc41841f3a05e40cc814840903e60f3c81341f38c3a172c1db8589082e07cc406886300120f4c1ee902d0726205a0f9c5cb104a2064440844307b2149c2f64097a06216a4819861d07820f2c813902d0e2a52d4815817b03e60fdc7b68097162e16443cd902e87ef100c23a902e82af0f1c0ab407380e60fdc81240738472))))) (q (q (q (ReplayFast.packedGroup 6 0x167411f419b8ede1f0c21c819a872b13ec0948b7e830f061c21e843f1655061e521843b148105e6a86870082033174a2785cf02010326044840c80df16a42d39142809b444c2bb806f01920fe494284cd08064a8425e92a3009a011400d971f00f62a040bd8031025a03148fb834d18de24ac3d281790a5a4bc49148cc1046245d2064c4bd25461334026806f008a15dc7f18037019249d41b583c10b4e47dc8a58051140218c49428ee500365c7c2e1817b069a00c42718c6f018a10e41ca87a514ca45d42f1818711650326266804d0aee5c7c266806f0aee12f4a59856b29ba105438a92931fc64a8c026804502f603241fb92a107ea4a148fb834d18de1e949788d6f22ea01ac096892b02ea08ac91443f78aee01bc38a83f680df497c03783c7254501be2bb804d099a5c7c92f93d9069a47da026c05d00de05ec01d914b00ae49d40268577099a47dc1a685ad254612f41e086311a52501c35f406f80de497c02b9275085e4a8a060c02118d501be2bb8149004231ac2bb814910aa05b4010946104f212f4951914b01ca015c93a84c1099a3f8c70a87d3136a1e94038806f259a30b41e080c10d120eaa2bbd29d25460f2c88985771fc64a8c04f887b229515de2bb85b5099a4a7404f86bb08064a842aa8c848b6b4a8c1e5929c8aef4a8c94e925f0792444c01f86b506f61ffc970914b28da47da266d11300d24a8c8fb84cd24be0edc2bb834d27b115de266925f007e1ad41db950523ee133492f8043199e09e4ab881f2899b47dc1db83d312aa4a7404f9275254612f44b8887110124b348a586bf059a30b424e89f9252512f62ca969489730c5c4d387128317062c164433986721c92140c53d277107560ea89aa84ff1d8c32f860c809f013c13f82970501121648b8a708763169c2c784e286634d9498693c484070d4c3908580833b02140ce41b3868602144ce81b281e719d407941a18b4e16a48a04123899a51ec9be89fe823718d431340fb84060b52042c1ed010a03ec0a480a90d76068c128801b00d2017405d8771066224b454b40f9803632f454b40f3978e0c845dd4085829201a40b680fb0246017400d880d0ee21b3c05d81ed010e03cc07c8815010a1f6c32385b526fe0cf40d04085810a19a41d88a2d02363ee48fa91d9218a163c3a343b18f3e016c26e84d7193a10cc55d412381e603e407d81ed00360524034805d01761dc43678087010a20549a6945b0b6a0ec409189190f62016a091c123097a4d9c2bb94dc876302ec39887390e820ec424284b9123223ec02d8737023625041c445b580ba01a4323937f0d1616d2269c2a500b50f9e1f3840c854b0a94a2c409f89a6027c02d45c5878e2cda2d1c1f31c15097e12f881a8b031324423457b8b2a4c62014c6830d79005e00b802888b318dc22c4299839e0a622b9c0050fca18ea1c9c3c10725090e42a82428ac714f440540498a560122258c58d096107ee1e581fa871b07cc1c64557803620b2256c7630ea50a660df84ac85030a0414c8fe489cf173c42a427f82f60b2c13f804e873707244d54217842e0e6c21f877489c7373416244579252430a0cac4290e764f1a011c02303e606547cc44558472489212fc68f04bd09069b2832d280a0902210c6490561101e27387a887ff0f2c02d436f846a0012197c05b090e01ca18cc073053646c20cfc295051e067a176c299052e3fe216dc43b151d0aee53e843b14fd07960f28a8a854b2ff422081e084a7313c21e8c62841b55644e68ae305ca2cc2104c44105cd080e9bf868b1dad07860f08c07178e0b6c63441e18c0217ea0cac2811f090636b8c800682df006c50741358ba203f2083c763026a0c0205dc1410e2d02be05d80af07a213cc1e9801b000200cc083816f01ee063446f933a831b023405d416f817602340b78001017602bc27983d307a200cc00d8107031a035406b85a3084a006c1f288e50c82158a0b7c001017602bc279810507a20f4c019801b020e063406880d502de1a5435981a30622117c00d85970b0a161c7188643020a05b41e983b701ca104c29182ed000606540f088cf007242d20f0c1e109820c1410682bb0e3e3394418827b1f0906565508fcf006e233c7e6861d15e906360008033003613cc083860f0c2222fc04680c3020a0634210840c831b03440c68412820f00d40834137881610343028542815f1aec05d806900c2006c00080330c86094c18c8105295255c408381a30fb60344639934902de00ccab88639011a02bc18a93f6815f00cc08394a9020a039418d914907fe17840578137137e06543af82030baa1a4c0dc420383c206541b187f50faa13ac10486932d8e00dc152413783c2039402d830515ea0aec10181370f1e217c22082090aad0c6612980bb003633d4061816b0fae33da129c0bb00d20184000803304a6266425180d306220ab49a483150fd2177c1e785da862304140d1825081770004019836f08ae02ec05e805d29c102f603584070d9e034c08440bb86de1aec1b780bd00660724000801b01761f740358815094622ac63984bf09c6115ca5e838909fa0c44340845507ca22bc99d4311a6921fb418c8b8704a201f4197830327ee0fec18844fd8ad615dc341866c89c7304c21244bf817a107c06f83b288af006c22b80bb017a20b222bc01b02d625d42148057003e) (ReplayFast.packedGroup 6 0x2ecc2a387d10d5242fc8f685d501050a362fb869508ca12b41198097063609340968395019a09e4b4e828d0f561f7c47e82f126da31641f0882f087e16621f0ca9f16de0f84619460f917e07241edc42b152d082e30094b30ade050c2fb820b03922e8c1ed420b8bee082a306d4b50c031aec022806927c9166662283e1197512f62cc84bc8bf743ac84c8079211517de03487cd09e22a5ca5a88bf29660fd4b62446f88e211bc0bd45e3940e27f20e5c9bd03962e2a2e9d2d7000d134e26985d321bd17860948465071d176e0948465289a4d522ecc8290139175e1a581a5013907160e28b6e8ba30cfc40745cf820a03ac03945c19906136c4c545b5890612040bd4587ad2e04121ccc2a7073255c21afc35f0fea224c36c44d383963fac24490e6872b0d2c1ca44118df2430a1efc29504fa407a17bc2650daa5a4c063408782921aec3708141028a010c0428605010e0d1411a822b123e04242088583059e035c20a82f717660a9458580230b0e15bc35491571c1a0f7c85c42f78d76107c17b84d2810f0174021801b010e02942da4087808601743028141028a006c11e80870b6b128c07e82871765166e2cd8b3915860b7459a459b8b362b2416b8ac48b370b8c16c8b488b1b377409488ec8977537c332862f09750f9e05283e688a30d0c11e43f388a20fca075d60701d203ac5a0458b855a0c0a2bbc6a72a5a36622a7c57d07ca14620c8c19100e5138e6e889a2868f00dc3d04147820a051c1a344d18ed2081a266c4ed2d5d12c62788968894b13dc02d4475810a02b468744338fee5b2a218c11f0db50ef629e839a87730414567807287370e741f18d8e8733021448f41dd8b8202140ee4395834a00121aec167062d0b862d481f68597015c2d842bd8dc20af214cc7631bdd086e082886700e508462968be083fb01145d340f18c7a2a72007c59b27421e143d6800f0efe4fb2005c03d0f1203c4005849114a21ebc072837919f20e540fe82cb14121244232849d0956084488882e121dd07f63d78cf905321e2423d8395007a2944853863503fa43ec24690f906ba539c72086950d661ac425280c30b4a086a1aec03d21fa0f1c30e8b37210d0a661ca87af19f200f43c480f1018a002c528950d143a127414c90ad214a1634170c3bd06b90a661ca8789007a03c4062950d0c660a6450e8c3d0f5e33e4005837903fa211415483990252192c36f839b05c20ee427f88d313310ee60fe84ed07e219843bb8a9685c30b8427680bf15950e66a86849d143a0de486090b711e216341aec5a706ba0e621cdc14b010e031a1cac789007a2944248848708f603c406287af19f2441c24690f7187a44043c590f12a1a42a40948077220608bc88285cb09610d7640487fd167d0d0604281ed26e61daa17bcd4512310bbe042835c84cf0fe421242578252095c9e684f684af1a1c27a41bb810a06ea060c01b010a0d0c0f6805d0d324dcc12b40bf817e46d413382b70bd902fe17b82ef180604b48da893501820e240a483b900362a9498180c7018a1e141db80bf176605b41a2933a85ef0bbc8da893501820e240a4801b154a4c0c06380bf081a0f949fb85f7196d0bbe552930300360e241db86050c0608dc11782f705de050c0a4806300ba031c3cd847509722f0a177d1b5126a030413382b70dd20edc62e8237045e180c8da8267056e2a9400d82ef008632f43ec8b7e85df0ad4157863504ee26ac0e484b884cf46d41cd83410c06006c552839505de0e241db82670d2a10c421e870b183d10c621f82ee84cf0bbc21f8266885f1f9cb8f42678682180c302801b154a0e541c483b7086208dc11782f70866099c268842f08561f643858c248867180c3bb882b06e616cc3478c2488630d04301860500362a941ca80bf076e2eb45e38b0f046e08bc0e380bb05ee267425c8b5c868346d449a80c1196e2a94177930300360d04063813106a310fc21e8c1e868346d455282ef00360e241db8c5d06820d4421f87c286a302fc49a91b50182300c10087a5259a2a9420683e500361f645848cbd06e6161402180c3077223d470b863f11c230b4801434182520d02177c2bb076e0e245529303003604a41778131018e0d0627d81390fb25bb2177c3b7071202fc1a08413025224d48da80c1180608043d587df0a462a9420683e32606006c52d8a6314d629bc53486090ebe2b44096937f018e0bbc134835114c10e6e0608934868308dc3018605154a0e241db82f7068208bc1cd4341876e10bc21584270e820fec1a082ba885f014cb8f944a8737006c5e18a4d0972099c1cd43958ada15f42ec8a2081830e24060829502920ee2060c279076e0a3c14a82f702020ee205fc3b7071246d403d8041017e030425b839481830edc1c480c1008201ec8da83b9126a0a5405f8c5d099a093c11a82af0c6a01ac029823900362dfc58489ab085e162c2198c57128a2c72217c43f086210ba266c01b124e32f43a087b50dd102fe1db91b501820ee449a8295176601041c483b700f608e460191b501820ee449a8295025a006c02e8031018a1e140b6814b046a0bdc116824f055e0b0c098863529b2153c5e180bf11be59bc26786d709e910be5468a3b05ba29ea060c389076e5c7c0a480c087730ee421742c9ae3e0524164442fa0920f0482943f7861633e4a489052847f)) (q (ReplayFast.packedGroup 6 0x4e0e480132b7612e413b423f855e038c11f4169846e181412e86690b3a05240b4456187c6158212ec05d046e0972318c3fb2af5189e4828c051261153634d854d253e1a7c94a460b95520ba41bb43df887a295a08bc11715150e965f7897d13022d0c3058bba85b324541d282e305b229da1aac005218d097e34283de83a30744039425384a62a420f2c25f03ca082c21d82d7151d097e21f825e81630d54058874a85a70e7c1694625a52a122494f461b9fe63de48399059290e41c2308cfdd24de013488394872535073694c910520e607348a3403f807200fc7cb419f833e184485f829121a1184614d82952359067e8288ff5033e01ca307c1e714a90d8ea8a8fec806b00ec1b1401b803600d2306c01b19f909be00d826e8a9f006c2a740c78036031a12dc01b04b5041e00d8106826b006c09a41d78036075a113c01b044d0ed600d83b4899f006c267460180361f622fac01b0e0d176600d8bbe88b7006c22d45cf80361cfa12cc01b04b1075600d81d486b3006c1ac45c58036258a023c01b008d146600d85188b83006c50641678036059a2ddc01b1415158e00d85628b3f006c36b40fd803603f22ccc01b0b75161600d87ea81c7006c0714575803623e21d0c01b074115ae00d89ea8ac3006c4b04551803624ca2a3c01b1969151600d88148a5f006c638451d803633ea287c01b154d13ee00d89ec89a3006c4eb44b180361542252c01b12dd126600d85448923006c297448b80361892061c01b0185009600d8024890f006c415446180361f72216c01b0c35106600d87da8823006c3eb43df80361c721ddc01b0eed0d8600d83608753006c2c243698d0e17d21b1c4d110dd0d7e1eb88ea863f0ba421642fd87de19142e742efa3aa18748eb42c587e6129215cc8f707be1042153d5a30dc60eec1e4905a851718cc6f2427f803615d42be83b31355099e002838a84bf024c08b844105ae3032107c3c905ed078e06b804305de52a20ecc00513e6027401580050b1e07648d282c50f4e4b8489383cb10a10766243809c83a74b44042957083570ae4028890a830b0da49a786f082d747dc08ec28b230103a63a487cb27e5028608285d8812703a464180a103a6313c0498c8b03462dc447784c3096231ea049c0a11906313c97d87f3111a1fdc3f7879710c21fd441d81d301d22a5c54d8761003614c45b384c1098631ec3b98a850752111c1338b71023a05ac5e880ef0ca606ac0c284190932172404985f083a702846418b1309b6313c2e088ef0a6211845b840a19906074c58984db01422dc46279567272e19f461a81d917a102860508c8b0a622c4c26d8c4f2ace0b8c9b68bd106420ce461a41d3990603a40e980a9010a068c61a8c8b0a62313c1908a9726da130426186b7037a145c63d41d399062dc42998a9b03d203a46278761152e04749b683630982130c3fb8c7b0fde047c0b58bd105ae04e4607416b803603a45428025088e09fc0b58c8b257e1e64640411d989e2dc40748329063e158417e8bd081d3322408e8b71189e03a464184d90a6623bc9ca93972b220bdc2b08c3504be2f42074cc89189e1d6c08e8b7116265864ad480e913260ee4107807318f6043c60795b9260e30d4b3182a71ac60c7c0e9804b234a122c8d9411d99122a6c64184d9086e31d408e8c83131614c42928c8b17da320208ec2f703c607b4042811d0dea05320f1d61919122c4cad484911916192402d84fb189e078ca94835f0cf20c841958c0f186a56e45e8435f8c920d7c0948c0e8923028421644618346322a22ad40d0cd24d64114442b888e27ba1f0c1112ccd0eae13881392c3d0e5e30e94be872b18742e24219a97a1032018ca4f08822dc2015c005240600ac86982190826103455080052406285c05f8031013a0eac913847b242a12ac2874219800a480c869808d1542285c05f8031013a1234910847b07f6485469284ab01be5522018c005072900ae0208005240600ac1f083b7142e02fc03d80572e4200c4035809d0296086423d9215095612fc1cb43e1a1a60014901888f0f5a201401f933308a90eae04e80050922480a1cac3b7017e2dac50b435d80360104116835c830715040c1410b821619a21b6c5a104e10d462f8855f1189065625f954882c314f41f181610382065217ecc350c0a0bf219dc3550ea10c2e18580f105ca2ecc17b8a9700364f340988ce12606031a185c3ab05d203c217bc2f7103e1e04220966c85ef045c40f42f18036011c17b935885974db418242bb8036132ca7686670aa10a762d385a9226907fe44781ff061600dc7e6428d98ba058c28f428587a20c0425782ca84cf1adc19d4187830e0eaa105c351057504be04696a8815f2094041c12f00e60a6c142909e80b30514010c069008a0082013c2b3009e2eca010c0830bee082c96d93e50ad615bc14e88bf0d7613c4057802700422a5c1d9801b085601641f1846101c603f45d940af8d7613c445f80ae8417020c2fb92db2d9e4f942b5856f095a22fc35d84f104162a5c02c83e308c222ac119420b89e24b6c2b580af952e006c6df8cbc810702bc041804b010a0db437540af8106021402592d110ae052467a40838c1a1804278846509e613042fb801b0d2a167c02294b3095a15ac2b788bf0e5e36fc105860f0a3a08cc54b8cbd04ce02bc146826504d2) (q (ReplayFast.packedGroup 6 0x7e097805b04e6475c8618177023a015c4aa801f04e201ca00fc045025e007a08ec12f224a01148e5820500ba09ec039801f8f22016400f80fd0946013404f811d14e109ee097805b04e3011424493e50099081602293e504f507c613c961e82ef01a4030812f079e472c8f9805b079609cc8eb90c3008a449413d85a1051601cc01d8177082a3b9440988090f5e21c4102837506320ae434a827082ef430c039803b07ea0fe48f78fb702ee07c423b91e083e30fe47db91cb224a01441b5805b0c660a64abe846722be03140f842998c6616841fa83eb07d214541d4845b04c63772145c12f07ea47bc23591e1293e0fac230427b825e47cc02d83cb0b1e1aec04f897110e2202435f849d1bb909ce09790c304e609ec09791f304e6016c1e594bd0d76027c078427b825e47cc892805b07960f5c2c783cf2396397c40987af255e04bc01b8fb7045a11e2139c12f07ae52d4026825d025e430c03988590f4a202413991cb0e2a11f48f04273825e47cc1e08e5f224909761e98045085e052442080ad2da1094e2c48407255d09260b68ce480931d3c33b85810092053cb7c883f0c2a224211fc08d0106272cb73423b978e298c2208bc484470c0c18a42118c0e0922083c019095a1cbc45f810683cb006435d40a1832602845d94193868a020a050c083068a068c050800d00321d8c291870f0da6064c63240a18032270c27984ed09820034041831b0ec607940d380a105962a0a0f2c019001a17420d6c30508820b620c9c9890421028654186450359020e00c86050531006632e80a10d62020c1b083f1003202840d1865f0592020c1f886d50af21d8c12b850505d5020e041800d124a0284a5a93a8819f046418340a18106197c00686570cba19b49fd82350cbe003432b865d0cda104434381a301420e0ca5d8069020a05a41bb84630c36136c18280728143020c04bc00d0825020e041870d0cbe068c04b8069020a02745678105013a219c22080ea812f020c37e87090e1a197432f81a30ec6033c288830107e21a1404b85f701424a9411f81930126079495640a188221a1434c805d04fe2a5a04bc1050142025c04e40cf8cae19741dd8a968107033c32b865d01060eec32f89d0819f033c19486570cba020c1dd8500819f068c32b865d01060eec4d640838cba1bf43b1870d0cbe088c32f86fd0ec60c04342808303462ac4288852312e6130c067853b1505033e32f81a304761104b0840838cba1bf43b183010d0a0fc4288870d0cbe068c041831d0652088c5aa8b4705ae016c261897281071bf43b183010d06144438686570cba197c66c80830cbe1bf41f881a30ec6144432e870d04460c04341865719b21a1406782530bee4d6c12e805b098a01a4356425d851e09ec85490a308da429a129c10507de2b6c13d859b20360c8c2648af8847f0edc2d8838a8447144418084690446104211dca49272e2982091c759024508e630289c682d315b40b4422f801a4cea0f5c00d1205070e042879a83770c9c11d40bd808602f2008c235002101263a7804882d315f42674137905e10ec1ef4135827a07ac3078332821b094c21f82da81af11945044097959e10fc43340778fc60d347f9400d811a0032009c4e7289d003600982370c0a025c006834100ee4d24609810d00ba018c54b8551026a1ee407a80d301ae2ecc5d286310ac2085c0aa4135952e004c03b8c13269208dc00683410c0a08bc34c81bd08524afc18b83fb042e2f0c0ec9218821b01dc066800c80ef003430185fd0ae2004c11b800d0682025c3028603045e01dc02d82f700ba018c086812f0f62285c5e1934305860eec2a8410d8c0a1d9404b854b12b901de48c8013001a181404b8603023e12ea006c0970c0a180c11b8135001a025c11b810d026a0abc31a848704f2181430185fd047208bc00993490822098c325807705aa04a41d681c7133a0fcc318890d279608cc8b8910117f63f6203bc09700260434a5e8135047200049a48237055e18d413c94ed18ba1814117807704ee0bccb6c8543046605a41f9890d249e45c48808fd903861fea09ac10d012e17f4009944f00ae04d413180c2826b180c2fe80bb130e025c30280130eca537c2978134821b3174a0c809718ba08bc11b86030c0a00340099349021a560c175410d8c0617f4208934306260c5c13981c705a9025e30286030bfa08dc009810d0d761d9409b80970176010ca27898700ae2b9415d805a826f043430280130d761d94a7686030bfa08dc15a85bb0176015c4c384b1026b2dfc226410d80ba004c09b82390376181411b812f152e025c20583e3026a085c0868bb2826f180c2fe8239046e08bc009840107f608fc1a081372a8a01740318571085a296454b809717664eec2ab423f87f608dc54b809710ee513a009c237002608fc12e971e847f025c009c23f0026181411b828b289e38c431a82eb815e2eca145c605047e004c02a8057051638c211fc23f00260bac32c84f7090e240454b42eb802653b412e82370b75097611f88bf00a6015c1ed423f802613fa0b4c239090e240417540138c0a0974117814902d2033411b80130d720abc662401380ba0524031860504ba34140b48143046e1e6c06684f1045e052c009851f008e10b42a1811b055e175c0d285728027167411f8635090e004c1dd84bf06e5) (ReplayFast.packedGroup 6 0x17c0a58149028602244cb88211bae2712045c019281a112c2a083f50a761c24048808b2c1a0314419867102760ecc2578691096602f409e82a505e904f600c80930c8603c409a82f7022e15dc30e86228277015c04840c5883a55cc747408b8122015c00c83fd0a761bf4381870d0e1216bc22f823d011655f46eb839d0ace03143f68163133103166eb80670f2502461fa80bf0a820ff429d86fd0e1a1c2400c8523047a55f42ef87050122031409d83d5098201a427c891d02e504ee00c813b149e2a7426c9591151504ee2208092818b02fc062809308822992062c3d500d213e448e80c50882558410d40c5aabe0ee2048c23d042a02fc1eb80190c8602445388bcf17ce2f845a08b8d14da0f5499c84c10f8a1f2444987ef114a22245ed8721123a358424292ce812308f410a80bf003202445b78b3317062e0452a93390f8a1e3c09d80691599024609e823d2afa085405f8019012232c463f8b9f195e2acc99c87c50f1e04ec0348b26812308f410a80bf0122024c54c8b9b26721f243cb817d1899024620a823d0bbe022c60180bf07ae00641ea80910fda071c0e485f511690246260815301de08f410a80190dc2190c184813f08b20274b0f8329018a06a445285091112113c38d87230d962a3c048933717422e545ce8d31033902463e287c910761e5c24d817f1172024482e8255200d06a6426884f0f1e20ec3e3849b092e0dec22487ff104606a42229339088506a65d08b9d027606766b08ad682e723b417e413f923a09a430684f8825f55bc439411d977629842208bb8820f022c25140cb80761a8c66d40b9869a0bb488940b786aa433423d809c8167006411f40a387b248d2040caa1218101c61978024803b00740388a9707a602cc0068639104e234c15680a3081a55f43f4401d80e22a5c1e980b301022a5c03085c5055a010c4cb80d301a201c41e980b3001a02d4289840d003a1fa205ac1ef09bd02060068105062202d2038c0b3001a01c42b685a10102041431c80b4810301c467a80b680e302cc021807103de090a038c0b300862a5c05b93490102304c030800d0832140405680710cb217142288225003a10441d4840d257a16ca038c0b306ee274403882e300b502de05983770196016c55482e90a0102ce0348a9681034ffca4f96210a1e14f41d1943b04bd01c6260863906ee0c4426d84c90b822aba013d0c3004e25642af85f0804f00e44ab40258012007c85a821d237e003454b91c10c3a024c05f82f500ae5c7c039803b027e094c3d487a7236e220497085c3083e15ec1cb91550d2a375c14680c709fd007e8df808d238218741db90b5043a44743be83d910ea3ea4440822d0af64552004c01f004e002401283f900b6137401283f5010201149f280708103009402d83b7079e01841fa8081218242dc0599450810302047da8fab1f661874a2880b910e90206aea83d90f4a47244049123098e1afa038c05b0a42189c2a683d9090247d202cc39900090096012805900b604bc10c83b7079e01c485c91d507b23eb2038c1fb040a430432a90b680b3016c2908627040a28a2012c4030d2a016c022812f00b22a5c43b80df03fa02b403894bd0766153405b8a97085202040e480250a3612949ba8216816f1cec6e38575046501c621287412886246202cc69500b6011409783cf00d20df46ee953d0c3a0bbc2ea91c90aaa105c05b816f0a3211741f640378ad6150a004c01f0012016c097811d006e0bbc8ea83cb07b2024c7d6806100d20f3c09782ef00b60114aa686bb0032304c9a48403084a15d429f91d2806f007c1fc8059023a016c1fa803701260184038855907b221d47d980b9910215ec7cf808b090611ac03984611f5d01c67da91ed2baa1cac3d485cd1102457439e822b000900de02d83cb077e3ed48f691c9006e2c5c4aa91f5033a4af42b2813680b304742ca805b025e18747da83f50baa155403883bf087e47240d489550aca016455d407180b604bc2ea85550c3a448c7da95d50f4a20243d6877f259a185c2ca810723921afca9d8ee5094202e421c8951115a06a403881730675041e1e78955033a01f40838c84823b002402d90b921820f2c2ac80b390e24b34404812f08ae43041e58093079e42dc05985cd211e0184022907f185a0b3477282b72176105411589b3136d02cea8890c08013016c09785cb0166115c8608589079604741e583d7124642dc2d383930b72205c43883dd1012002443141fb9f6a07ec7d5411d879e024a059c05b016608147da811d23ea100c24091ec823b016c05982051f6a165408e92ed080647b4376836e840b16541a3411d8b2a21f444192f10f5e04fc9578073000e4af420b91c8816718741e580b32845009e0138205023a0fd48f6848f139e01ca08ec2050c3a0f4ca5a809307820fe41fa811d0a063eac3c191c6823b5c8c38a811c840b52d48fa861d040a0f041fa91cd23e25c8c38a87b723c508161e98092804f009ca5a90c504ba01cc8ec803b04a647d2013c2050e2a09741e994b5008a2a5c0b780e1004d081612e8073040a100c12b847d2175095e150847d239e05c47d74205a96a097408ec95b00e5007e097827323ae047400f4177854201ca08ec12f218652d41fc8fb7006e52cc2b783f507a647cc12b86a9023a25548e583c110d2565a08ec14911a1)))) (q (q (ReplayFast.packedGroup 6 0x2b4c23e8559251100ee01d8039069a000c35d8a7105660ad4046822b066e11bc25e82010f522b4c4408a0520d607e4808403b80720d3400186bb14e20ad41db803b009a072c037d65f20090136001808d091201342da803b097a0d341db83cf00de189411a83f51fc2356c941406f81961224037406da53649f41fa883880a31a7c35185b525060fd494f403f8102009201cc0250006016c236847f00e202341db803904f201a4030803f27b2430a01fc279004a0de401f8b7727b259fc85d403f804a164c9ec8043004a42ec7c384612c4201b41244039800601c4012805b08da0edc0f190bb15420092013c20d071e2bd200fc07302f6074434f9070802302940644003804e0edc01f8aa1011a0f4c60180a5133202b4030806700d20f4411682350006152402890d5003e053401c84a3010600442ff4051876e2a8430e81470072034406980b50b0e04140b486010cc219641b983a88007000c015401f87a60234013801f045a0edc01f8aa118060294030806907a243b4846909b13364bac1fe910b00a21ff459f8ff908e6118487e4051876e0682001d10f0bf6426487985cd07fa442437682f9117221f4001862b25d2087c25196a0807f02341e98027180602b403483d1076e009401f8163045a08d405188bd0f4a1e9c40492cd25c20144074923322763b940e28c2c81d3020c2ff95450a8608cc92b40a38e9a00aa01fc02507a602340138c03014a2664056806700d20f441db822d046a04fc01c84b701062bd413c82c3040217fc3d3802b25c204f201cc20d02621f0a013c027004a0f4c046841300d20f441db8c030072058c01f87a50f4e202496692e100a248cc0ce913a80a3187491a85a7227a59d42df80511216105434a819a807300e405190e51b0a43642d394512a221de443888750b8e17248498809259a22042f9822b21060d542ee8ee52a761b9c16080e88147300c01f87a725c254540518fc2807f4abc0ff8e15117a116413c91491f7500e660190e324b63f349198ebb0e5638542e385cd0b921e943d4916d10124b3444085f3045600fc89d4027811a0f4c206806100ce0f441db8aa1180606a40138dab21d6443c7ca86f100721ff44008a4b0be2202496688812132171c2e485f30456422c01fc02b0d7e3b94a9d8c2d0dce19fc07440279542009c01f908511d23e0201fcaa1166e1df422c803f007221c443a8f8d259a22040d593191f0a041c7c141a9811a0f4c60183b7154201a41e8801f03521874876803f0b4e0dec84681f70ffa014434a8809259a3b9410981c5882a066e15b819a83530edc1e9808d003e2a8403483d121d6443c7ca86f10ffa422c0d0c809259a067602885ad1dca084c21a84390b2105ceb3a861d24663b9489d416393ee43920a6cc03027e0534315910f00560dec2f888010b962204879873d07fa44220a6c13f1806051c84688db1ff1051e0a6814707fa0d4401e8fed25ce3fba0a6c14d091a02720a6c73d10fe12349708362828f06844668ff4827f300c872908321b2438c1aa95110efa172c43a90db11020ff439e90e0827b0a742de413b826223b200fc3b7003e2a8422b40c58c161402055cae1146211045714091a7863624126963c8117022c21e843f1975022e560843b157901960f680850299017e075886708822b3a003c01900be1c343708643000e130427a80650116173c048802b018a0064386802b0116173c02f8709176615041478283053602ac8df879127fa18d480e40ab86f202fc20684ab084602ac0528227028e01ca062c607082a148c04980f1176623cc147829b0d56226444b883d110e188424d80c523a9024600c800709ea022c2e784c10122148c5d9853b0a82045c18586450389024600c870d00be001c03284f50116173cb278bb30a82024409b40bd887e10ec55d409181de024404e88772e3d024614780248117017c21284af1065019600c80070982017c20a87090a4601940458379078e024c30e861f0a82103487a808f022e08b4185864521362dbcb3587be8117019400380190e061bf40458541026e52f49958d4d050a3fac2e780ef1765022e049870d06aa1c2430e854121ca1e442018a1f0061019600c800700be1c3438486e10a8201948718791080618a409b803180622dba032d10f21e610541bc80c5017e353406f8d252d223fda003c05f082a1c2437080650806001c045809121c6443c87983c50189024638480650806022c0038091079202f2062c5cb288a174c45c40bd8126006438480f10c3a1a8c86140919226439430e80928117006400380650806017c20a870d0e12022c1e58541012603c430e861f0c321a5c3518117026a08b41a7836515421fc48b79241240a1d1417d87be81171b846018415011648fc92d92ed10fa4bc46b7822d22d9022e1e28aa0800f0194201805f0e121b84044808b2c9e49f40039298811748ec00392528113437c88188c7078e024a003c4150b2a4bb443e888325e21ebc00392ae80cb017c384821880bf1bf4381870900320fd41fe808b04f2198c02f806507ca173c12d84990a1a13d448c80bf0126231c9ec8fc9245e4944a43925280cb1c2438683fd0a7655f411e405f8116196c33183fd0e1a1c2402f93690479017e384870d0e061bf41fe808b07ea14ec00c850d07aa017c27c89012afa271202fd39300ca) (q (ReplayFast.packedGroup 6 0x218453781e92b5a32842618ae308622f72037c9d1176600ec18d823b00ea0d2419f8b43177601bc53880a10166148c9cc8ae308621bbc2618bdc80df00ec11d8761063629bc219807506922d0c037803a80eb2fbc5d9806915c600ec11d831b194101be43081b480cb0c6c0418bef065a03cc0548b4280a30f8c9af81a70a7654dc0b2839b2a19012608f806480772f9c005c0510fee00ec3f7800a80772ecc0348074801700ec632800b14e20124220823b13a22ecc1eb83e317c20cc42968beb13de02840374075809211040058a71007603ac57080510fea1e3c11d89d1176601b45ed81b907c1014601d8c650092110411d800b14e24d949d88beb0636020a01dc00b14e20124220823b03ce27445d9800d00a22e3403481a3015a2b84207840d0a4614f41bf837d17c200ec03780752ba22ee419e812f0d7501d6006884f10a61f1c3fc93390afe08542cc830480770034056840f0a7a2f845d9840d06fa0dfc29189d1171a05742768325079a2f6c2a2842502221cec0af811d113e056401d4051801629c4024844113a22ecc21c843f07ae0f8c5f081a317d613ac3618b8d0c1201a403a84c109da2f6c2248507109a213c42187c7005e014446a889c80eb002c5388bb3009211045c689d107c62f840d18beb0d8613ac1eb823b03ce01bc283884f10a61f1c3fc933905fe4ebc10a8bb906364d24a37406f888e11241f68bda80a32f6c57081b9213901260058a71176602340248a7300321d8c05080b314da069c2a0875d14d63194028853914d1014653684c326f6217c42d8843109200bc1018a5f0d8e28c2024c04914d62ecc0058a7113a20f8c028806d8db6073c9db4051809229ac4e88a6d0a620f8c53484c304764db418d83210f1a2982024cbb300d20122026c4ed0db60fb41ce81cf088e0d7c213404994da02ac089885b09b6274420a852b0d862ecc1db800b14e208ec27282d905ba296c02484cd14d1012642487c1089206bc28588d503622792005c05114da2ecc3ab869509b20134535852500160de41bf837d009229cc361941300da29a433b8449029e124c149883d0c3a22645f9406d93a22ecc1ce854f260614742cf9609088e02ac24986e5022501265d9837d06f229b429284d913a2003434a899118ca06d40a981df10be216c42e883b10921e5403683d700921f3c0bf831b10ce369c4c68a6911ce1124321849280930f5c0ae81b510be20ec29284d900ea01bc0ba8049092a1ccc2248425073a29a2037c1b510ba1e5442d884903be054c29284152712060451880ed1b4e0264534877b08924bc42ae404983be0c6c0ba89110c861c7a005c05100de002c53980ad0471002e005806f00a229b40268a6b0a4a13644e88bb30d2a504c15e80850156012408988b714d2217c52f839d107655fc592400b80f20f5c037816d00a201345358a6d09b232dc00688dd11b21d5c34a8081047219a453986c32826023c30e86170bd617a40058ec91fa21e1c339809a801703942a9847b266623ac40388490016216c089408f8d86149492f829308f622a43f788ea810302b4037407980de0034056840c80df0144536804d14d6149426c89d1196e2ecc00687570d2a31940da815303be217c42d885d10861f04424879500da0f5c2068a5b011e18240bf88671b4e29a433b84491136129c1c281b7084a084403c824680db054c536852513a22ecc452850914d2111c1ce8d61164a02ac56c95ef14bd01360288a6d09b227445d9800d0eae1a541f1806d081a102429e853b18ca29cc2fc81b5194e217c42e81271126223415e88671b4e29a43c6831b009901b65d989d107c6253c0ae8a6d09b2003434a837906fe0df421685630916151c1638c650a46111c53981b52826217c41d849280a31d5c34a8441001a2ecc4e8805107c605744a7806d06f20dfc1be842d0ac6122c2a382c70a46111c0ee8beb057a504c0758da7131a2f6c26a83bb09260afc41b816f107e0912036c00d176627441f1840d0812023c291853d0a7631945f581db282606ec5dc8ca7024e0af40758da70f1a1194118893680a308ec22089d1176601b45c6839d17c20144632852d00d21a54570810501d60b9c4c7841b28ae0c6c10a8c6c80a3079c220869500a202b406d844115c259543f9888d0d2a0b9c58a8be117d613ac361941305261874b15406d88822ecc5ed823b132601a4055405197c207b404280ad030633bc5f584eb1436504c158404d8cee19eca0984c70c3a1a9201dc0b110a500d602e80fc805b000c00f84d3079e000c00f803504f2013c01684650bc500d601a8003003e01fc35d803b1fee1224888403b94e20acc15a83cf0006023401d8ff908e243f419b80e129b249cc0bc403b85660f3c01c80030c3a178c232927300d21f0a01ac003003e01fc35d8039220e3fcc3f18a7108fa43dc159863f01c20f3c001817924e656ca00fc039069a000c046803b013e007c1db804d00a20f3c03684bd006901b634e861d076249ba01ac06d253605c43248fdb006a0dc2028c039000600ec1db808d013e013400f834d0d4616d4028862502e2100c602404d809a1a8c0e5404d869a072c34e93d924a900ee01c8003076e00ec02681cb2c4a0d34037404d80720d3400186bb14e200ec04684bd056a08d429b82070f4e4b8419b83cf05660edc0e6861b0c22) (ReplayFast.packedGroup 6 0x3c005804f069a21141ad40118f4a2024007800d081a104c09580110d66165c2db9523082a02fc0498aa102e50046007800b009e0d344c2835a801f006c034808b001a003c00d81450282004401a40f5828a052407a81410d760ab406380b98ad20e4200dc0b90036018401c800f008603fc4aa80f3021e1712079c13b020502e600d800318261aec0078043003e03dc1d0801c803f000c35d82ab055a4d246098cf50d420234021810303de034c1218315003e08b42f2841101860b4c35e401f845e08f44aa85de8037003ca27805718ba09e400f8025001e010c0458a97015602fc00d830a803f0de405c400f801e01a40078039003e23b400f800f01e60f3c01c81311332043e98180c4803f003c07983cf000600e400f86a12692098c01b810d818605a4083c3770a02278c16e8105015a0d0c002855b064229d2082c377135a118c1968241013a32840a8833717e903ce0078069001e03cc07fc08d0072031447683e702622662079c00f000600e400f8c1326920234584869504f20fdc3d392e10f52220460183b727b20f54076837701e60e5c1ba913c81e74944099905281db196427d839f081a030c11685e4806f000c350806700c202346e184b702720e3c2f080a5037e0aa49b987e91bae00dc20740b9817e4f62051c4f1032a147a047d4ed18ba27041148dd7027204a43de80f2801f003c045c009008a09e454b80ab011e022c04082e905be061c105805d279a04c405c408f952e01142f380fd0c02255424f400f801e09e40c380ab0146023c045808109d20c7a047ca97082a09e41fb87a51012003434a808f01264f640b98057150210341f280c30b4a0e9c5c982a307e64942047c193152e003405f80571502103411783e5068626740618ced074e17b4162400f811e09e454b80ab0146190c0458081017e003c1c38345000e082c03682f105be2b4c0c8408ba7b20c2c012400f8156020404580bf070e082c16f802500e60f141e3848d07021914b15800f14a9028e54b82b5049e549c076408f8326033402e8063001a09e454b80ab0c02154408c80ff045e023c116823501264f641618bc3014503fe1a181c2811f02fc0458a97045e04dc1168235065a01b435c8a1701ba2a1404740fd808a179c0a5802081e7073c13f40ed868a08ba048c6c5012102ce059813881230244321934680b7016c064807281d717640d940e980161cb4064805081c30824549407780ee016a06dca8b08823132068c00d2a5613dc1f886df061e1e7411e40cba79a2b42064c14929c2000cb8f40bd8e5e16c205cc7410aa1029e0538050801f05b4006812d03da02148f980ad19de3ed40398025218211ec00791df04f24b8c4f040b58a7a11d2059c121024a17644ce40b1866e002a055c10d022d029eb60806c81430d0c005409f868a002a04dc1ad15e9026658c838d1645023e25f851e810302f465c843d157d01e60f9816a80eb0a5404e406f8016040462e806f2b060ae2037c0b9218605dc8fb40138292004a036c2af015e002a027c2b3009e002a032c08300a2551436e84d10466067a028c29f009b0ad4005402f948200bc51b806500a228fc0268a2f14860ddc0c3806f148e020c18d93ab26da1fdc26089df0fde01b404c83ec80df003437083310bde150c435402f948628dc3af804d145e014451f802f00162a4cafb87f70f2e05f2017ca45146e014451f804d145e01bc5238a41036a136442f8843272e01d451a8a3d005e35c451940759482013451784d9036a21943fc9397146a2894adc8a3280df01345178a37065a014451f8a45022a1084032c051147e01345178529148101460288a47009a28bc5218a37022a0cb49b287f710c229041bb81870a6a4db41f186f713be01b452240519482290c21d8a390a7600341bb943700a101360d18a471486019451b8a410a624eac9b68377030e1fdc26c89df077a1fbc522804d147d01961bb8a4100ca28dc1908a3506360cac0059507148601bc21d8a3880df290400681d506fa2c24522800309b2016c392876e80cb290451b8321146a0cac18d8a4300de029c21a80650a8a28ea037c1c1146e0c8451a832b001651dc0ad80ff0a8a0dda032c00b045a0b0a01dc221132d002e005803b17662744037806500ea2eb403c808f168614cc0da808110b613bc2708da707da21245f1809987ae10aa047c075175a019434a803b14de07a40d181e12a4a2fba040cbdd09b205b40da885f108600bc2548be3070a0f8c3c68d8f0a760e9203cc075175a2b8c08780650d2a2b6401d8759116e574c5f781a3168501d64e88bb30102019401d807900ea2d0a03cc079007601944e88bb314de07a461b81a317de14c4324812317ba020600196ae80f301944e88bb30076020403c8b43010a07b4056823b030633bc5f784531775020627796ae80f305b401d806500eb136403789d1176600345ee807517c60f8c3c683a500a214eca1b407580ca19dc01d81b510b621243e0885f108614cc26c8a6f086e0d4c44f88a508921c8c3df84a7036e091c5c74065847601bc538808317de29bc01d843713a232dc5d98075065a03cc190806516860a045718be309d61b0c98284db10be216c42187c1109201345ee802f089206bc2c08507270e235439387bf0362092c5c7407594e201bc0418bef13a22ecc01d93ab0fee))) (q (ReplayFast.packedGroup 6 0x178a0aac3390015054e178800a81830304005410184f204020a8c6010015053e13c81e0829b1014005414784f2211209fc2790f6101fe002807e827b1714005413b800a1bea09cc2790f4504de13c94d0826709e4a3041318aae002a097c005125104b60028188825709e4394412784f20c0a092c27903a5048e655800a824309e45d2411f84f218e208ec0051919046613c89dc822f1cd40054115800a2822089c00504d9044600289128187030c005410f9b86002a086c005175d042e67a800a82131c94005410584c2002a081c131001503feb25800a81ef09e4a2c40f384f2560a077c00526ad03b6002936281cf09e43dd40e184ca002a06fc2a90015037607b800a81b300147f540d7800a430206ac0051f0d034e0029102816f00147f940af800a423a04cc0051f21022e00290f0810f001483f4085800a420203dc0051fed01e6002910480eb0ab4005406b800a433a02cc00521a9011e0028354805b00e403488ed02622664052801b00d200e4476813113321c9403387e91bae08940238103007200b412d80df0189011e002801b00d200e447687250fd2375c06285ff082a00ac1aa90d52102432c0c68394803700e4023801b00ce018403480031826016404d838f027204a406c83d509fa0ed202cc06900061aec0f2804b0f460e3a025c09b0071006e023801b0071011e1158235000600e4034804700860ab435d845101e5011e034822b046a11441a28003007200b4154804b2692304c67a8059071e0f54076804680b3000c0258c13269200b403483450072255401b83730219012e002802d055201a41158235068a000c01c83b70096300c476812905a218bc6ee85db220644148448f91212e437c31681f50b5217340c2404b8072168427188ec8093001406b804e808f0ddc28089e305ba0412020c005118d00be04982791006110401780e7149d00ee00280b6804f099401d4015809603e2008c18701560ba4040400f85ee149a002c00f0016004401c801500ea0a3c002827d0006018401381e3008e01048c4846d230d011e030836701aa1762013c00f001600e41478005052e0edc628800f001600e403a8043051e00141db87e9004e2a8402040279ac61e4c3dc4015802200e40078015003701a40114015802201a400d8011008a08d401c800f002a0da404d4015801e002c01c829504fa02341db8027057200541ec8f6a804f000c35d800f03ca1e8a00dc01100d2006c00780110072008e070820c80370044034800f0036004400186bb0072008c1c781ad004d008e25a8366803708d400880030072003c0058295076e006c55090530d46413a00dcaa11ee2414c43d900080230044022800f0016006c3c88009051e01640f9401b8022003c0058009297a0d32008c011001e006c02180c9004608d42b4803500ba031c251944d00822a8417a800b051e09f45fe84d723110106007800b004a0a3c13e9184806b08d404180c9269215a40a280850086002c02e80c709461184248835d0b0631cc0d284bf06b2099c03e81548047004400d81450176003c0068033004608f405c80430016017406384a301a611541434023801e004400d80330046289c00781e3010a0324021810903a65134152893e80470044115800f00360034005808700462a8402183990131008e007808506960bcc064804300160e640f9802300f202642d186c907924572019c1450176032400681e52692033435d87b9006608f405c8145010a0324021805d018e124412880d3044619ba019c0850b16011c1a5401b803600cc11a800f001601d403840338066004400d800f001601c413e8295006a4dfc00a901b041e405a01ac00f001601c403a810b069900ce008801b001e002c03880750456033414a827d26921aec0f281bd001a00cc55082a719aa13f46df8049268a21141814033806a405c17994d08037003c006800b003608d403a802500e60c6414d911b02ae00aa00dc00f0066006c0058041004a01cc55080ef0cd2060c09b4041801e0034019801b00160a3c14a809d267e104a019c011001e002c0198041045a08d403d84b700a201b404185972c3e534406e80a900c900ce22c800f001a300c95787ad0efe0044278800b0dea006c00c85971b7e01ac012807315420a6c4d4822b00aa00ca035c4f1001e00642cb8dbf08b2003460192af0f4e4b8434a800b051e09f414a809d00aa005480b94a12031015600c82510b2e0c34a6883f1015208bc3094011801e002c62e801112aa0024aab828f04fa0a5402a8053000a062c1a694b50b420eac1678015203640641e1897a8023003c4d28011001e002c038828f052a0274035898315ee0d3415381291b7e3384652874280d7003c005801100e20a3c14a809d046a09f4035838f002a405c80d83c912f501ae62e80110d76003cac182f32c3e04a4006800b051e0a5404e822b006a2a8415384fd1b7d00d67b890550d92403a008c4ff002206fc62e800f027200d411a80512c3e01b2008cc5d001e0044035823500a201b4b0f8139066901d6147807480d7004427f8035801e00346018459255e1eb43bf8c5d001604e400d961f015e08ac04d8033801e002c0128073051203bc7d187fb229900561ab89e08023003c0e7801100a201b45688728802313fc0068c0300aa01ac01992af150253b400a80108037) (q (ReplayFast.packedGroup 6 0x21042c28053020a063c0b08a968027000c00c8c5d00da014405380d102a22a5a005c4c10006317406480e900da2b440f8400780060014003800b00260054078807f00ea00745bf8070803b000c00dc093001a04a42658040802b004c005801180060014008803880270054005c007013e028405882350636000c002869500261aec00580df00020e3c00d802d002e061c26d8978803717b401c4013800e028404f80b10636000c260802d0006004c0018005003600941bc91b509ee12ac096401b803600142f6401b8006006634380ca800f001400180070046149a00ac0050013000c27f4007800a000c080823518ba1a54000800700120cf400b8835071e005446586ba802f009401f82e1010d00260038005000604040048017106a00bc039401782520fcc01780b6800f0014001822b046a0034003800902da0cf403780150136009406a80af025e025200ac00500062b42004c4c1000a000c0048ad10135002602f805a800f000c0028c5d00721aec003833d01e60e3c04d4007800600140f280390202317440885ed0d0e506c1c7826b0252555c9aa8112800b00240668015000e0014278814b0042012400c86c1002e01b409581f1026e0724add80a900ca08b411740178012001400a814b004213c400380490032050c066806300ba005c19e8259016a003409b96c3291a09ba00bc007001200140a58021046a08ac27880cd002a018c02e88110096059c02a8127126e046469a80ee800b00540028009000e000c0f280170682286400f4017802a1a640de800903ca4d240668007002e2a1428b80e7024d005e0018009002a1a6460983db0006001c00481e50d761b046df40058012001427880070982000c0a58021002e03a404186c11b7e02fa00bc009000a052c010806300ba13c4001801d0036106400b401d80061d8c00c80bd017d006e004800502960084031805d000e000c4088167002f028c05f40058012000c00381e5002a00141a08121003d00160048003001a005c0f680210009005e00481bd03ca03349a48007024e039c35d8003297a044a00ac009000e000c01a8032801300240018093000e0034078815905ca02aa004c015000e09d400480d7078e009200ac0150006001c01c801700a2007c14880b700f60f24a5e80d8802f000c01c8015000e005c09f937f02520db448c8076802f00e41c48387027d00560728003000e005c0a48141059e4f3467680fb04d21d0400a8388802f005c09f80d70792009200bc05b001320740a7844101ed001e00480070006003407a40098012001c001805d026202ec0a2800d017100260038149000e01d4001807f010203c2003c0030012013403680070032003400b84f10d62119401d806300ba050c0a58647005600c200bc009000e01b400181bd2692018c044805d019a005ca6c8112802f009c07f40078012013403686350006005c00d815315a600dc0a586f5023609dcadd800701dd006e02e8063002e0024026806d000600740068143029600a400d802b00620e1c05f403180da046ca2585fe8057009c0a6823c8037000c004802900ba006c087810301d63262014c00d00560164023809d010a00f41ca401d801201b400180c1003e007464c810f00350076060805d00c600745e080e1014a031a00ec00d047a009c2ff401b801a000c01440178012013400194bc8013000c18d8235014202c404f8009003a190c044805d002e1304278801b017e08bc1d7401b953e00c400d896d1899005e001822b046a0024050809f003a037c0448699012e150c0f58017019e031a00ec01d0d76012e2788048803b013c2fb86bb09e2119409d4009813e028411b8003003a018c02e800901be52d49bf8029129602fc69294dd01c6147c2168b2901dd002600e80030dea013c05894d9022a000c004804b05ed00b6049801b01b5007604f80b1014208d4001802d01be4dfca5e894b003a0e2411794dc8097020405582df041500e61ff80d6805b000c0278063005a040c9e683870e8203e2016d4d902ad00a604982f702b1007617b8070800b00141e28110803704d40498a9f00fa00c49d7936d0fee1fc43f98c330f2e1f844468090801701d435d40038016023400d808300d2000c9a486bb003a019c01480e502b62724016811f12720494987964527ee03b40cb810c805b01a400e8067005204cc092944d009500a6046800b003a000c00d806d0052051c089402980061aec0418138803f0764035401d811a002c00186bb003601a4030802d003e037409e85d9047a0894061802905a60072016c08d0016000c9a4801b00da00e401680368073019c0308123022d00de0368ad3022500b604680030016304c35d93490072006c0418069079e0dcc061803702d2041a005c03900d2008c00580ad001600e4046800302da01a400d823d11da05546eb858d008201e4069809901160314b3d8415031a0662005c08d001601a40118038801700b4005404b84f2012a011c2790045017e13c805e804f009c00540eb81d6002a083c107001500d613c803480ab09e402a403384f200ca07ac0f50015007e00f800a81230244005409b84f2026a064c2790191016e13c805a81d309e40744037806e002a07ec2791349022607e800a800b0014044406f84f201ba0adc27903c503ee13c80fa82b3001422b4157800a) (ReplayFast.packedGroup 3 0x1c0008003000a002400d800e8013001c0008010800f00140048001800e000c00294ed18ba020c00586bb0002004c036801f001a07c40598a188027000c07e400d80721aec036801f03e20a4425b80b700f601141e480d88003000c002800b0d7653b4a5e800d0002010c05d944f00ae014c2d596dd03ae4ffc08e4001801a000c002800b0d7652f4003806d003e004c000822d0c96044a000c0930d2a000400b897908821942009c083000604240598c98801b000c002800b0d7652f40858c13000e003401c838900ae2a04a27823d00da17b4084808f0759002e0038003000a53b400584f70026010c05d971f2e46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37151 : (runProg 6 (evenMask 217) (s37151,get4 s37151 0) p37151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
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
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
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
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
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
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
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
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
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
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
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
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6193 := (m.poolC false [17, 33] [30] 0 0 (by decide))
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
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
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
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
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
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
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
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h42 h68 h84 h86 h88 h102 h104 h106 h112
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u82 := (R u88 (R u84 (R u68 Z1008 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37151 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R Z7058 u83 83),(R u1 Z3 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R Z4684 u120 120),Z7693,(R (R Z886 u20 20) u22 22)⟩,⟨(R u102 Z1967 102),(R Z5602 u96 96),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u86 Z2797 86),Z6314,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z227 65),Z3813,(R (R Z7177 u82 82) u83 83),(R u65 Z227 65)⟩,⟨Z1292,(R Z4836 u72 72),Z7814,Z1292⟩,⟨(R u42 Z2148 42),(R Z5780 u120 120),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u127 Z3045 127),Z6498,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z506,(R (R Z4038 u72 72) u120 120),(R Z7283 u82 82),Z506⟩,⟨Z1467,(R Z5004 u96 96),Z1467,Z1467⟩,⟨Z2295,Z6079,Z2295,Z2295⟩,⟨Z3214,(R Z6619 u116 116),Z3214,Z3214⟩⟩,⟨⟨Z694,(R Z4411 u120 120),(R Z7576 u92 92),Z694⟩,⟨(R u102 Z1757 102),(R (R Z5187 u112 112) u120 120),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2537 113),(R Z6191 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3380,(R (R Z6901 u82 82) u83 83),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3689,Z7106,(R u65 Z25 65)⟩,⟨(R u86 Z1057 86),(R Z4720 u112 112),(R Z7727 u116 116),(R u86 Z1057 86)⟩,⟨Z2019,(R Z5648 u112 112),Z2019,Z2019⟩,⟨(R Z2881 u24 24),(R Z6404 u92 92),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u86 Z281 86),Z3873,(R Z7216 u82 82),(R u86 Z281 86)⟩,⟨Z1308,(R Z4877 u72 72),Z7851,Z1308⟩,⟨Z2198,(R Z5835 u120 120),Z2198,Z2198⟩,⟨Z3089,Z6536,Z3089,Z3089⟩⟩,⟨⟨(R u79 Z550 79),(R Z4108 u112 112),(R (R Z7339 u83 83) u92 92),(R u79 Z550 79)⟩,⟨Z1504,(R Z5043 u112 112),Z1504,Z1504⟩,⟨Z2347,Z6100,Z2347,Z2347⟩,⟨(R u63 Z3237 63),Z6667,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z721,(R Z4460 u120 120),(R Z7631 u116 116),Z721⟩,⟨Z1798,(R (R Z5504 u87 87) u112 112),Z1798,Z1798⟩,⟨(R u113 Z2575 113),(R Z6215 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3465,Z6936,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3718,Z7124,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1142,(R (R Z4747 u72 72) u112 112),Z7746,Z1142⟩,⟨(R u40 Z2050 40),(R Z5699 u120 120),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2961,Z6442,Z2961,Z2961⟩⟩,⟨⟨(R u40 Z368 40),Z3923,(R (R (R Z7235 u82 82) u92 92) u116 116),(R u40 Z368 40)⟩,⟨Z1350,(R (R Z4902 u72 72) u120 120),Z1350,Z1350⟩,⟨Z2242,(R Z5891 u83 83),Z2242,Z2242⟩,⟨Z3124,(R Z6560 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u68 Z593 68),Z4158,(R Z7366 u83 83),(R u68 Z593 68)⟩,⟨Z1536,(R Z5111 u112 112),Z1536,Z1536⟩,⟨(R u102 Z2394 102),Z6131,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3257 127),Z6687,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4512,(R Z7650 u92 92),(R u79 Z744 79)⟩,⟨(R u40 Z1824 40),(R Z5536 u96 96),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2672 u20 20),(R Z6242 u83 83),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3536,Z6990,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3762,Z7146,(R u84 (R u68 Z177 68) 84)⟩,⟨Z1264,(R Z4814 u72 72),Z7770,Z1264⟩,⟨(R Z2130 u106 106),(R (R Z5743 u96 96) u112 112),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3006,(R Z6470 u92 92),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z452 65),(R Z3998 u72 72),(R Z7253 u82 82),(R u65 Z452 65)⟩,⟨Z1404,(R Z4975 u112 112),Z1404,Z1404⟩,⟨(R u42 Z2258 42),Z6043,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3177,(R Z6590 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4356 u87 87) u112 112),(R Z7433 u92 92),(R u79 Z648 79)⟩,⟨Z1629,(R Z5142 u96 96),Z1629,Z1629⟩,⟨(R u49 Z2515 49),(R Z6159 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3274 63),(R Z6708 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4580 u120 120),(R Z7676 u92 92),(R u15 Z763 15)⟩,⟨Z1897,(R Z5577 u112 112),Z1897,Z1897⟩,⟨(R u113 Z2743 113),(R Z6276 u83 83),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3589,(R Z7035 u116 116),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3642,(R Z7067 u83 83),(R u1 Z8 1)⟩,⟨Z934,(R Z4694 u112 112),Z7700,Z934⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5606 u96 96),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u63 Z2815 63),Z6330,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3830,(R (R Z7183 u82 82) u83 83),(R u65 Z238 65)⟩,⟨Z1296,(R Z4848 u72 72),(R Z7834 u116 116),Z1296⟩,⟨(R u42 Z2152 42),(R Z5786 u120 120),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u127 Z3056 127),Z6510,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4046 u72 72),(R (R Z7287 u82 82) u116 116),(R Z510 u106 106)⟩,⟨Z1473,(R (R Z5009 u96 96) u120 120),Z1473,Z1473⟩,⟨Z2317,Z6084,Z2317,Z2317⟩,⟨Z3220,Z6626,Z3220,Z3220⟩⟩,⟨⟨Z702,Z4422,Z7583,Z702⟩,⟨Z1771,Z5192,Z1771,Z1771⟩,⟨(R u49 Z2542 49),(R Z6195 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3420,(R Z6906 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3694,(R Z7110 u92 92),(R u65 Z29 65)⟩,⟨(R Z1075 u87 87),(R Z4728 u120 120),Z7732,(R Z1075 u87 87)⟩,⟨(R Z2027 u104 104),(R Z5657 u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2927 49),Z6410,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3878,(R Z7222 u82 82),(R u102 Z291 102)⟩,⟨Z1321,(R Z4881 u72 72),Z1321,Z1321⟩,⟨Z2214,(R (R Z5857 u112 112) u120 120),Z2214,Z2214⟩,⟨Z3094,Z6546,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z557 79),Z4116,(R Z7344 u83 83),(R u79 Z557 79)⟩,⟨Z1512,(R Z5048 u120 120),Z1512,Z1512⟩,⟨Z2352,(R Z6106 u83 83),Z2352,Z2352⟩,⟨(R u63 Z3242 63),Z6671,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4470 u96 96),(R Z7635 u92 92),(R u15 Z727 15)⟩,⟨Z1809,Z5515,Z1809,Z1809⟩,⟨(R u49 Z2598 49),(R Z6220 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3491,(R Z6972 u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,Z7128,(R u65 Z68 65)⟩,⟨(R Z1154 u24 24),(R Z4754 u72 72),(R Z7756 u116 116),(R Z1154 u24 24)⟩,⟨(R u42 Z2084 42),(R Z5706 u120 120),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u42 Z2977 42),Z6446,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3963 u120 120),(R Z7239 u82 82),(R u1 Z415 1)⟩,⟨Z1361,(R Z4910 u96 96),Z1361,Z1361⟩,⟨(R u42 Z2246 42),Z5939,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u63 Z3137 63),Z6565,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u68 Z606 68),Z4172,(R Z7391 u83 83),(R u68 Z606 68)⟩,⟨(R u86 Z1546 86),(R Z5116 u96 96),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6139,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),(R Z6692 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4534 u96 96),(R (R Z7657 u92 92) u116 116),(R u79 Z748 79)⟩,⟨Z1832,(R Z5540 u96 96),Z1832,Z1832⟩,⟨(R u49 Z2705 49),(R Z6250 u83 83),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3542,Z6996,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z3767,(R Z7160 u116 116),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1273,(R Z4820 u72 72),Z7786,Z1273⟩,⟨Z2135,(R (R Z5750 u96 96) u120 120),Z2135,Z2135⟩,⟨(R Z3014 u106 106),(R Z6476 u92 92),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4006 u72 72) u96 96),(R Z7259 u82 82),(R u42 Z472 42)⟩,⟨Z1413,(R Z4980 u96 96),Z1413,Z1413⟩,⟨Z2262,(R Z6056 u92 92),Z2262,Z2262⟩,⟨Z3194,Z6596,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z659 79),Z4370,Z7445,(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5147 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),Z6166,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,(R Z6884 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z767 15),Z4632,(R Z7680 u92 92),(R u15 Z767 15)⟩,⟨(R u102 Z1905 102),(R Z5582 u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2755,(R Z6286 u83 83),Z2755,Z2755⟩,⟨Z3595,(R Z7042 u82 82),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3649,Z7076,(R u1 Z16 1)⟩,⟨(R Z940 u20 20),Z4702,Z7708,(R Z940 u20 20)⟩,⟨(R u102 Z1975 102),Z5615,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2849 127),(R Z6338 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z249,Z3858,(R Z7191 u82 82),Z249⟩,⟨Z1300,(R (R (R Z4856 u72 72) u96 96) u120 120),(R Z7841 u116 116),Z1300⟩,⟨(R u42 Z2156 42),(R Z5825 u120 120),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3063 127),(R Z6522 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4074,(R (R Z7291 u82 82) u116 116),(R u15 Z519 15)⟩,⟨Z1494,(R Z5017 u112 112),Z1494,Z1494⟩,⟨Z2327,(R Z6090 u116 116),Z2327,Z2327⟩,⟨Z3225,Z6655,Z3225,Z3225⟩⟩,⟨⟨Z709,Z4440,Z7587,Z709⟩,⟨Z1785,(R Z5430 u87 87),Z1785,Z1785⟩,⟨(R u49 Z2546 49),(R Z6200 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3437,(R Z6912 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3703,(R (R Z7115 u92 92) u116 116),(R u65 Z34 65)⟩,⟨(R u86 Z1110 86),(R Z4737 u72 72),Z7737,(R u86 Z1110 86)⟩,⟨(R u40 Z2036 40),(R Z5662 u96 96),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u113 Z2943 113),Z6426,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3882,(R Z7226 u82 82),(R u15 Z308 15)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z4893 u72 72),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2224,(R Z5864 u112 112),Z2224,Z2224⟩,⟨Z3100,Z6551,Z3100,Z3100⟩⟩,⟨⟨Z577,Z4134,(R (R Z7350 u83 83) u116 116),Z577⟩,⟨(R Z1521 u22 22),(R Z5054 u120 120),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u42 Z2360 42),Z6120,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3249 127),Z6676,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4494,(R Z7641 u92 92),(R u15 Z732 15)⟩,⟨Z1814,Z5520,Z1814,Z1814⟩,⟨(R u113 Z2634 113),(R (R Z6224 u82 82) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3498,(R Z6977 u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,Z7133,(R u1 Z104 1)⟩,⟨Z1241,(R Z4760 u72 72),(R Z7760 u116 116),Z1241⟩,⟨(R u42 Z2090 42),(R Z5715 u96 96),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨Z2983,(R Z6451 u92 92),Z2983,Z2983⟩⟩,⟨⟨(R u65 Z434 65),(R Z3978 u72 72),(R Z7244 u82 82),(R u65 Z434 65)⟩,⟨(R (R Z1389 u83 83) u92 92),Z4919,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2250,Z6031,Z2250,Z2250⟩,⟨(R u127 Z3152 127),Z6571,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4180 u120 120),Z7422,(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5127 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6148,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),Z6698,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4544 u96 96) u120 120),(R Z7662 u92 92),(R u79 Z752 79)⟩,⟨(R u68 Z1853 68),(R Z5548 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u49 Z2718 49),(R Z6256 u83 83),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3557,Z7000,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3793,(R Z7164 u116 116),(R u1 Z199 1)⟩,⟨Z1283,(R Z4824 u72 72),Z7793,Z1283⟩,⟨(R u42 Z2140 42),Z5763,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3018,(R (R Z6484 u92 92) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z480,(R Z4018 u72 72),(R Z7267 u82 82),Z480⟩,⟨(R Z1420 u20 20),Z4986,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2278,Z6064,Z2278,Z2278⟩,⟨Z3199,Z6607,Z3199,Z3199⟩⟩,⟨⟨Z685,Z4392,Z7479,Z685⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5154 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2528 113),(R (R Z6172 u82 82) u83 83),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3324,Z6891,Z3324,Z3324⟩⟩,⟨⟨Z811,(R Z4638 u120 120),(R Z7684 u92 92),Z811⟩,⟨Z1917,(R Z5587 u96 96),Z1917,Z1917⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6291 u83 83),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3614,(R Z7047 u82 82),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,Z7098,(R u65 Z21 65)⟩,⟨Z1038,(R (R Z4712 u112 112) u120 120),Z7723,Z1038⟩,⟨(R u40 Z1980 40),Z5630,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u40 Z2865 40),Z6346,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3863,(R (R Z7199 u82 82) u116 116),(R (R Z270 u22 22) u38 38)⟩,⟨Z1304,(R (R Z4864 u72 72) u112 112),(R Z7846 u116 116),Z1304⟩,⟨(R u42 Z2161 42),Z5831,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨Z3080,Z6527,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z539 79),Z4098,(R Z7331 u83 83),(R u79 Z539 79)⟩,⟨Z1499,Z5031,Z1499,Z1499⟩,⟨Z2342,Z6095,Z2342,Z2342⟩,⟨Z3229,Z6660,Z3229,Z3229⟩⟩,⟨⟨Z716,Z4452,Z7611,Z716⟩,⟨Z1789,(R (R Z5462 u87 87) u96 96),Z1789,Z1789⟩,⟨(R u49 Z2550 49),(R Z6210 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,(R Z6916 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,Z7119,(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4741 u72 72),Z7742,(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u40 Z2040 40),Z5682,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2953 113),Z6436,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3886,(R (R Z7230 u82 82) u92 92),(R u15 Z320 15)⟩,⟨Z1343,(R (R (R Z4898 u72 72) u112 112) u120 120),Z1343,Z1343⟩,⟨Z2237,(R (R Z5869 u112 112) u120 120),Z2237,Z2237⟩,⟨(R Z3120 u92 92),Z6556,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z588,Z4142,(R Z7357 u83 83),Z588⟩,⟨Z1532,(R Z5104 u96 96),Z1532,Z1532⟩,⟨(R Z2372 u38 38),Z6126,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3253 127),Z6682,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4502 u120 120),(R Z7646 u92 92),(R u15 Z737 15)⟩,⟨(R u40 Z1819 40),(R Z5528 u112 112),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2668,(R Z6230 u82 82),Z2668,Z2668⟩,⟨Z3506,(R Z6981 u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,Z7140,(R u65 Z127 65)⟩,⟨Z1257,(R Z4767 u72 72),Z7765,Z1257⟩,⟨Z2121,(R Z5730 u96 96),Z2121,Z2121⟩,⟨Z2995,(R Z6456 u92 92),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z446 65),(R Z3993 u72 72),(R Z7248 u82 82),(R u65 Z446 65)⟩,⟨Z1397,Z4966,Z1397,Z1397⟩,⟨(R u42 Z2254 42),(R Z6036 u82 82),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u127 Z3163 127),Z6583,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4316 u87 87),(R Z7429 u92 92),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5135 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2509 49),Z6154,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3270 63),(R Z6703 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4568,(R Z7666 u92 92),(R u15 Z759 15)⟩,⟨(R Z1892 u38 38),(R Z5563 u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2732 113),(R Z6264 u83 83),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3575,Z7027,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3799,Z7169,(R u1 Z213 1)⟩,⟨Z1288,(R Z4828 u72 72),Z7804,Z1288⟩,⟨(R u42 Z2144 42),(R Z5775 u112 112),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u63 Z3025 63),(R Z6491 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z496,(R Z4030 u72 72),(R Z7279 u82 82),Z496⟩,⟨Z1455,(R Z4991 u96 96),Z1455,Z1455⟩,⟨(R (R Z2291 u106 106) u112 112),Z6070,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3203,Z6612,Z3203,Z3203⟩⟩,⟨⟨Z690,(R Z4406 u112 112),(R Z7568 u92 92),Z690⟩,⟨Z1712,(R Z5179 u112 112),Z1712,Z1712⟩,⟨(R u113 Z2532 113),(R Z6184 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3328,Z6896,Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4676,Z7688,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1957 102),Z5596,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2787 102),Z6306,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3619,(R Z7051 u82 82),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3637,(R Z7062 u83 83),(R u1 Z4 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z4686,(R Z7694 u116 116),(R (R Z887 u20 20) u22 22)⟩,⟨(R u102 Z1968 102),(R Z5603 u96 96),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6320,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3817,(R (R Z7178 u82 82) u83 83),(R u65 Z232 65)⟩,⟨Z1293,(R Z4837 u72 72),(R Z7816 u116 116),Z1293⟩,⟨(R u42 Z2149 42),(R (R Z5783 u112 112) u120 120),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u127 Z3049 127),Z6502,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4040 u72 72) u120 120),(R (R Z7284 u82 82) u116 116),(R Z507 u106 106)⟩,⟨Z1469,(R Z5006 u96 96),Z1469,Z1469⟩,⟨Z2300,Z6080,Z2300,Z2300⟩,⟨Z3215,(R Z6620 u116 116),Z3215,Z3215⟩⟩,⟨⟨Z695,Z4418,(R Z7577 u92 92),Z695⟩,⟨(R Z1762 u106 106),(R Z5188 u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2538 113),(R Z6192 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3397,(R Z6902 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3690,(R Z7107 u92 92),(R u65 Z26 65)⟩,⟨(R u86 Z1058 86),(R Z4722 u120 120),Z7729,(R u86 Z1058 86)⟩,⟨Z2022,(R Z5649 u112 112),Z2022,Z2022⟩,⟨Z2912,Z6406,Z2912,Z2912⟩⟩,⟨⟨(R u102 Z282 102),Z3874,(R Z7217 u82 82),(R u102 Z282 102)⟩,⟨Z1311,(R Z4878 u72 72),(R Z7852 u116 116),Z1311⟩,⟨Z2210,(R Z5836 u120 120),Z2210,Z2210⟩,⟨Z3091,Z6538,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z551 79),(R Z4110 u120 120),(R (R (R Z7340 u83 83) u92 92) u116 116),(R u79 Z551 79)⟩,⟨Z1506,(R Z5044 u120 120),Z1506,Z1506⟩,⟨Z2348,(R Z6102 u82 82),Z2348,Z2348⟩,⟨(R u63 Z3238 63),Z6668,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z722,Z4462,Z7632,Z722⟩,⟨Z1799,Z5509,Z1799,Z1799⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6216 u82 82),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3467,(R Z6959 u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3719,(R Z7125 u116 116),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1145,(R (R Z4748 u72 72) u120 120),Z7747,Z1145⟩,⟨(R u40 (R Z2051 u38 38) 40),Z5700,(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,⟨Z2965,Z6443,Z2965,Z2965⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z3926,(R (R Z7236 u82 82) u92 92),(R (R Z374 u4 4) u24 24)⟩,⟨Z1355,Z4907,Z1355,Z1355⟩,⟨(R u42 Z2243 42),Z5911,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u63 Z3127 63),Z6562,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u68 Z600 68),Z4166,(R Z7369 u83 83),(R u68 Z600 68)⟩,⟨(R u86 Z1543 86),(R Z5112 u120 120),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6132,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3258 127),Z6688,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4514 u96 96),(R Z7651 u92 92),(R u79 Z745 79)⟩,⟨Z1826,(R Z5537 u96 96),Z1826,Z1826⟩,⟨(R Z2673 u20 20),(R Z6244 u83 83),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3538,Z6992,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z3763,Z7151,(R u84 (R u68 Z181 68) 84)⟩,⟨Z1265,(R (R Z4815 u72 72) u96 96),Z7775,Z1265⟩,⟨(R Z2131 u106 106),(R (R (R Z5747 u96 96) u112 112) u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3009,(R Z6471 u92 92),Z3009,Z3009⟩⟩,⟨⟨Z455,(R Z4000 u72 72),(R (R Z7254 u82 82) u116 116),Z455⟩,⟨Z1406,(R Z4976 u120 120),Z1406,Z1406⟩,⟨Z2259,Z6050,Z2259,Z2259⟩,⟨Z3182,(R Z6591 u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4358 u87 87) u120 120),Z7434,(R u79 Z656 79)⟩,⟨(R Z1630 u24 24),(R (R Z5144 u96 96) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2518 49),(R Z6160 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3291 127),Z6710,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4586,(R Z7677 u92 92),(R u15 Z764 15)⟩,⟨(R u102 Z1899 102),(R Z5578 u120 120),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2745 113),(R Z6278 u83 83),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3591,Z7036,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3644,(R Z7070 u92 92),(R u1 Z9 1)⟩,⟨Z935,(R Z4696 u112 112),Z7701,Z935⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5607 u96 96),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u63 Z2824 63),Z6331,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3832,(R (R (R Z7185 u82 82) u83 83) u116 116),(R u65 Z239 65)⟩,⟨Z1297,(R (R Z4849 u72 72) u96 96),Z7835,Z1297⟩,⟨(R u42 Z2153 42),(R Z5787 u120 120),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3057 127),Z6514,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4048 u72 72),(R Z7288 u82 82),(R Z511 u106 106)⟩,⟨Z1478,(R Z5010 u96 96),Z1478,Z1478⟩,⟨Z2318,Z6086,Z2318,Z2318⟩,⟨Z3221,Z6627,Z3221,Z3221⟩⟩,⟨⟨Z703,Z4424,Z7584,Z703⟩,⟨Z1772,(R Z5418 u87 87),Z1772,Z1772⟩,⟨(R u49 Z2543 49),(R Z6196 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3432,(R Z6907 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R Z7112 u92 92),(R u65 Z30 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z4730,Z7733,(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2028 u104 104),(R (R Z5659 u96 96) u112 112),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2930 49),Z6411,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3879,(R Z7223 u82 82),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1324,(R Z4882 u72 72),Z1324,Z1324⟩,⟨Z2217,(R Z5858 u112 112),Z2217,Z2217⟩,⟨Z3095,Z6547,Z3095,Z3095⟩⟩,⟨⟨Z562,Z4118,(R Z7345 u83 83),Z562⟩,⟨Z1513,(R (R Z5051 u112 112) u120 120),Z1513,Z1513⟩,⟨(R u42 Z2354 42),(R Z6108 u83 83),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3244 63),Z6672,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4482,(R Z7638 u92 92),(R u15 Z728 15)⟩,⟨Z1810,(R Z5517 u112 112),Z1810,Z1810⟩,⟨(R u49 Z2609 49),(R (R Z6221 u82 82) u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3493,(R Z6973 u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,Z7129,(R u65 Z70 65)⟩,⟨Z1155,(R Z4756 u72 72),Z7757,Z1155⟩,⟨(R u42 Z2086 42),Z5707,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z2978,Z6447,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z420 1),Z3967,(R Z7240 u82 82),(R u1 Z420 1)⟩,⟨Z1364,Z4911,Z1364,Z1364⟩,⟨Z2247,(R Z5943 u116 116),Z2247,Z2247⟩,⟨(R u63 Z3138 63),Z6566,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u68 Z609 68),(R Z4174 u112 112),(R Z7397 u83 83),(R u68 Z609 68)⟩,⟨(R Z1549 u96 96),Z5121,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6140,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),Z6694,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4538 u96 96) u112 112),(R Z7658 u92 92),(R u79 Z749 79)⟩,⟨(R u40 Z1835 40),(R Z5541 u96 96),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2706 49),(R Z6251 u83 83),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3543,Z6997,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3769,Z7161,(R (R u68 Z189 68) u72 72)⟩,⟨Z1274,(R Z4821 u72 72),Z7787,Z1274⟩,⟨(R u42 Z2137 42),(R (R Z5751 u96 96) u120 120),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R Z3015 u106 106),(R Z6478 u92 92),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u42 Z475 42),(R (R Z4008 u72 72) u96 96),(R (R Z7262 u82 82) u116 116),(R u42 Z475 42)⟩,⟨(R Z1415 u20 20),Z4981,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2267,Z6058,Z2267,Z2267⟩,⟨Z3195,Z6597,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z660 79),Z4374,Z7448,(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5149,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2525 113),Z6167,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,Z6888,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z768 15),(R Z4634 u112 112),(R Z7681 u92 92),(R u15 Z768 15)⟩,⟨(R u102 Z1906 102),(R Z5583 u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2764,(R Z6287 u83 83),Z2764,Z2764⟩,⟨Z3596,(R Z7043 u82 82),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,Z7081,(R u1 Z18 1)⟩,⟨(R Z941 u20 20),Z4706,Z7719,(R Z941 u20 20)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5627,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6339 u116 116),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨Z258,Z3860,(R Z7192 u82 82),Z258⟩,⟨Z1301,(R (R Z4857 u72 72) u96 96),Z7842,Z1301⟩,⟨(R u42 Z2157 42),Z5826,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z3068,(R Z6523 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z525 15),Z4076,(R Z7292 u82 82),(R u15 Z525 15)⟩,⟨Z1495,(R Z5018 u120 120),Z1495,Z1495⟩,⟨Z2329,(R Z6091 u116 116),Z2329,Z2329⟩,⟨Z3226,Z6656,Z3226,Z3226⟩⟩,⟨⟨Z710,Z4446,Z7592,Z710⟩,⟨Z1786,(R (R Z5432 u87 87) u96 96),Z1786,Z1786⟩,⟨(R u49 Z2547 49),(R Z6202 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3451,(R Z6913 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3704,(R Z7116 u92 92),Z35⟩,⟨(R u86 Z1112 86),(R Z4738 u72 72),(R Z7738 u116 116),(R u86 Z1112 86)⟩,⟨(R u40 Z2037 40),(R Z5668 u112 112),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u113 Z2946 113),Z6430,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3883,(R (R Z7227 u82 82) u92 92),(R u15 Z309 15)⟩,⟨(R (R Z1338 u82 82) u92 92),(R (R Z4894 u72 72) u112 112),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2229,(R Z5865 u112 112),Z2229,Z2229⟩,⟨Z3109,Z6552,Z3109,Z3109⟩⟩,⟨⟨Z581,Z4136,(R Z7351 u83 83),Z581⟩,⟨(R Z1522 u22 22),(R (R Z5098 u87 87) u112 112),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u42 Z2361 42),(R Z6122 u92 92),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3250 127),(R Z6678 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z733 15),Z4496,(R Z7642 u92 92),(R u15 Z733 15)⟩,⟨Z1815,(R Z5521 u96 96),Z1815,Z1815⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6226 u82 82),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3500,(R Z6978 u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3741,(R Z7134 u116 116),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1242,(R Z4763 u72 72),Z7761,Z1242⟩,⟨(R u42 Z2093 42),(R Z5716 u96 96),(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u42 Z2984 42),(R Z6452 u92 92),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3980 u72 72),(R (R Z7245 u82 82) u116 116),(R u65 Z437 65)⟩,⟨(R Z1390 u92 92),Z4920,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2251,Z6032,Z2251,Z2251⟩,⟨(R u127 Z3153 127),Z6572,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4182,(R Z7423 u92 92),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5128,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6150,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3267 63),Z6699,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4546 u96 96),(R Z7663 u92 92),(R u79 Z753 79)⟩,⟨(R u68 Z1859 68),Z5550,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u49 Z2719 49),(R Z6258 u83 83),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3559,Z7010,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3794,Z7165,(R u1 Z200 1)⟩,⟨Z1285,(R Z4825 u72 72),(R Z7795 u116 116),Z1285⟩,⟨(R u42 Z2141 42),(R Z5764 u112 112),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u63 Z3019 63),(R Z6487 u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z486,(R Z4020 u72 72),(R (R Z7269 u82 82) u116 116),Z486⟩,⟨Z1447,(R Z4987 u112 112),Z1447,Z1447⟩,⟨Z2288,Z6066,Z2288,Z2288⟩,⟨Z3200,Z6608,Z3200,Z3200⟩⟩,⟨⟨Z686,Z4398,(R Z7480 u116 116),Z686⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5156,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2529 113),(R Z6174 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3325,Z6892,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4640 u120 120),(R (R Z7685 u92 92) u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1923,Z5588,Z1923,Z1923⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6292 u83 83),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3615,(R Z7048 u82 82),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3666,Z7102,(R u65 Z22 65)⟩,⟨(R Z1044 u22 22),(R Z4714 u112 112),(R Z7724 u116 116),(R Z1044 u22 22)⟩,⟨(R u40 Z1983 40),(R Z5639 u112 112),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2870,Z6348,Z2870,Z2870⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3864,(R Z7200 u82 82),(R (R Z271 u22 22) u38 38)⟩,⟨Z1305,(R (R Z4865 u72 72) u120 120),(R Z7847 u116 116),Z1305⟩,⟨(R u42 Z2162 42),(R (R Z5832 u112 112) u120 120),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z3085,Z6530,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z543 79),Z4100,(R (R Z7332 u83 83) u92 92),(R u79 Z543 79)⟩,⟨Z1500,(R Z5032 u112 112),Z1500,Z1500⟩,⟨Z2343,Z6096,Z2343,Z2343⟩,⟨(R u63 Z3232 63),(R Z6662 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z718,(R Z4454 u112 112),Z7626,Z718⟩,⟨Z1791,(R (R Z5469 u87 87) u112 112),Z1791,Z1791⟩,⟨(R u49 Z2551 49),(R Z6211 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,(R Z6921 u83 83),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,Z7120,(R u1 Z43 1)⟩,⟨(R u86 Z1122 86),(R Z4743 u72 72),Z7743,(R u86 Z1122 86)⟩,⟨(R u40 Z2047 40),(R Z5683 u112 112),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u113 Z2955 113),(R Z6438 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3895 u72 72),(R (R Z7232 u82 82) u92 92),(R u79 Z341 79)⟩,⟨Z1344,(R (R Z4899 u72 72) u112 112),Z1344,Z1344⟩,⟨Z2238,(R (R Z5870 u112 112) u120 120),Z2238,Z2238⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z6557 u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R Z589 u4 4),Z4144,(R (R Z7359 u83 83) u116 116),(R Z589 u4 4)⟩,⟨Z1533,Z5105,Z1533,Z1533⟩,⟨(R u102 Z2382 102),Z6127,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3254 127),Z6683,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4504 u120 120),(R Z7647 u92 92),(R u15 Z741 15)⟩,⟨Z1820,(R Z5529 u120 120),Z1820,Z1820⟩,⟨(R Z2669 u20 20),(R Z6231 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3517,Z6982,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R Z7142 u116 116),(R u65 Z129 65)⟩,⟨Z1259,(R (R Z4799 u72 72) u87 87),(R Z7766 u116 116),Z1259⟩,⟨Z2122,(R (R Z5739 u96 96) u112 112),Z2122,Z2122⟩,⟨Z2998,(R Z6460 u92 92),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z447 65),(R Z3994 u72 72),(R Z7249 u82 82),(R u65 Z447 65)⟩,⟨Z1398,(R Z4968 u96 96),Z1398,Z1398⟩,⟨(R u42 Z2255 42),(R Z6038 u83 83),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u127 Z3164 127),Z6584,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4320 u87 87),(R Z7430 u92 92),(R u79 Z645 79)⟩,⟨Z1619,Z5136,Z1619,Z1619⟩,⟨(R u49 Z2510 49),Z6155,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3271 63),(R Z6704 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4574 u112 112),(R Z7673 u92 92),(R u15 Z760 15)⟩,⟨(R Z1893 u38 38),(R Z5573 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2733 113),(R Z6270 u83 83),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3578,(R Z7028 u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3800,(R Z7171 u116 116),(R u65 Z221 65)⟩,⟨Z1289,(R Z4830 u72 72),Z7807,Z1289⟩,⟨(R u42 Z2145 42),(R Z5776 u120 120),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 Z3031 63),(R Z6492 u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z497,(R Z4032 u72 72),(R (R Z7280 u82 82) u116 116),Z497⟩,⟨Z1456,(R Z4998 u112 112),Z1456,Z1456⟩,⟨(R Z2292 u106 106),Z6071,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3208,Z6615,Z3208,Z3208⟩⟩,⟨⟨Z691,(R Z4408 u112 112),(R Z7573 u92 92),Z691⟩,⟨(R Z1735 u38 38),(R Z5183 u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2533 113),(R (R Z6186 u82 82) u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3372,Z6897,Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4678 u112 112),Z7689,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1958 102),Z5597,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u86 Z2788 86),Z6310,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3620,(R Z7052 u82 82),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,(R Z7063 u83 83),(R u1 Z5 1)⟩,⟨(R Z888 u20 20),Z4690,Z7695,(R Z888 u20 20)⟩,⟨(R u102 Z1969 102),(R (R Z5604 u96 96) u112 112),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6326,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3823,(R (R Z7179 u82 82) u83 83),(R u65 Z233 65)⟩,⟨Z1294,(R (R Z4838 u72 72) u96 96),Z7817,Z1294⟩,⟨(R u42 Z2150 42),(R Z5784 u112 112),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u127 Z3050 127),Z6503,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z508 u106 106),(R Z4042 u72 72),(R Z7285 u82 82),(R Z508 u106 106)⟩,⟨Z1470,(R Z5007 u96 96),Z1470,Z1470⟩,⟨Z2312,Z6082,Z2312,Z2312⟩,⟨Z3216,Z6623,Z3216,Z3216⟩⟩,⟨⟨Z696,Z4419,Z7578,Z696⟩,⟨Z1765,(R Z5189 u112 112),Z1765,Z1765⟩,⟨(R u113 Z2540 113),(R Z6193 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3417,(R Z6904 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3691,(R Z7108 u92 92),(R u65 Z27 65)⟩,⟨(R u86 Z1059 86),(R Z4724 u120 120),(R Z7730 u116 116),(R u86 Z1059 86)⟩,⟨(R Z2024 u104 104),(R Z5650 u120 120),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2920 49),Z6407,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3875,(R Z7218 u82 82),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1314,(R (R Z4879 u72 72) u112 112),Z1314,Z1314⟩,⟨Z2211,(R Z5853 u112 112),Z2211,Z2211⟩,⟨Z3092,Z6539,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z555 79),(R Z4112 u120 120),(R (R Z7341 u83 83) u92 92),(R u79 Z555 79)⟩,⟨Z1507,Z5045,Z1507,Z1507⟩,⟨(R u42 Z2349 42),(R Z6103 u82 82),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3239 63),Z6669,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z723,Z4466,(R Z7633 u92 92),Z723⟩,⟨Z1800,(R Z5510 u96 96),Z1800,Z1800⟩,⟨Z2594,(R Z6218 u82 82),Z2594,Z2594⟩,⟨Z3488,Z6970,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3724,Z7126,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1151 u24 24),(R Z4749 u72 72),Z7754,(R Z1151 u24 24)⟩,⟨(R u40 (R Z2052 u38 38) 40),(R (R Z5702 u112 112) u120 120),(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨(R u42 Z2968 42),Z6444,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨Z406,Z3955,(R (R Z7237 u82 82) u92 92),Z406⟩,⟨Z1356,Z4908,Z1356,Z1356⟩,⟨(R u42 Z2244 42),Z5915,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u63 Z3128 63),Z6563,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u68 Z602 68),Z4168,(R Z7387 u83 83),(R u68 Z602 68)⟩,⟨(R u86 Z1544 86),Z5114,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2401,Z6135,Z2401,Z2401⟩,⟨(R u127 Z3259 127),(R Z6690 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4530 u96 96),(R Z7655 u92 92),(R u79 Z746 79)⟩,⟨(R u40 Z1829 40),(R (R Z5538 u96 96) u112 112),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2700,(R (R Z6246 u83 83) u92 92),Z2700,Z2700⟩,⟨Z3539,Z6993,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3764,Z7158,(R u68 Z182 68)⟩,⟨Z1267,(R Z4816 u72 72),Z7782,Z1267⟩,⟨(R Z2133 u106 106),(R (R Z5748 u96 96) u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3012 u106 106),(R Z6472 u92 92),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z459,(R Z4002 u72 72),(R Z7255 u82 82),Z459⟩,⟨Z1407,Z4977,Z1407,Z1407⟩,⟨Z2260,Z6052,Z2260,Z2260⟩,⟨Z3190,(R Z6592 u116 116),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4360 u87 87) u120 120),Z7440,(R u79 Z657 79)⟩,⟨(R Z1631 u24 24),(R (R Z5145 u96 96) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2521 49),Z6163,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),Z6711,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u15 Z765 15),Z4588,(R Z7678 u92 92),(R u15 Z765 15)⟩,⟨(R u102 Z1900 102),Z5580,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2750,(R Z6280 u83 83),Z2750,Z2750⟩,⟨Z3593,(R Z7040 u82 82),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3645,Z7071,(R u1 Z11 1)⟩,⟨Z936,(R Z4698 u120 120),(R Z7702 u116 116),Z936⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5613 u112 112),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u63 Z2826 63),Z6334,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z244,Z3847,(R (R Z7186 u82 82) u83 83),Z244⟩,⟨Z1298,(R (R Z4851 u72 72) u96 96),Z7836,Z1298⟩,⟨(R u42 Z2154 42),Z5788,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3061 127),Z6518,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z512,Z4070,(R Z7289 u82 82),Z512⟩,⟨Z1480,(R Z5011 u96 96),Z1480,Z1480⟩,⟨Z2319,Z6087,Z2319,Z2319⟩,⟨Z3222,Z6628,Z3222,Z3222⟩⟩,⟨⟨Z704,(R Z4426 u96 96),(R Z7585 u116 116),Z704⟩,⟨Z1773,(R (R Z5427 u87 87) u112 112),Z1773,Z1773⟩,⟨(R u49 Z2544 49),(R Z6198 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3433,(R Z6908 u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3697,(R Z7113 u92 92),(R u65 Z31 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4732,Z7735,(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2029,(R (R Z5660 u96 96) u120 120),Z2029,Z2029⟩,⟨(R u49 Z2932 49),Z6412,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3880,(R (R Z7224 u82 82) u116 116),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1333,(R (R Z4890 u72 72) u112 112),Z1333,Z1333⟩,⟨Z2219,(R Z5859 u112 112),Z2219,Z2219⟩,⟨Z3096,Z6548,Z3096,Z3096⟩⟩,⟨⟨Z565,Z4120,(R Z7348 u83 83),Z565⟩,⟨Z1516,(R Z5052 u112 112),Z1516,Z1516⟩,⟨(R u42 Z2355 42),Z6112,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3247 63),Z6674,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4484,(R Z7639 u92 92),(R u15 Z730 15)⟩,⟨Z1812,(R Z5518 u120 120),Z1812,Z1812⟩,⟨(R u49 Z2610 49),(R (R Z6222 u82 82) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3495,(R Z6974 u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3737,Z7131,Z88⟩,⟨Z1235,(R (R Z4757 u72 72) u96 96),Z7758,Z1235⟩,⟨(R u42 Z2087 42),(R (R Z5713 u96 96) u112 112),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u42 Z2979 42),Z6448,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u1 Z424 1),(R Z3974 u72 72),(R Z7242 u82 82),(R u1 Z424 1)⟩,⟨Z1366,(R Z4917 u112 112),Z1366,Z1366⟩,⟨Z2248,Z5947,Z2248,Z2248⟩,⟨(R u63 Z3140 63),Z6567,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4176 u112 112),(R Z7411 u92 92),(R Z614 u92 92)⟩,⟨Z1553,Z5125,Z1553,Z1553⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6146,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,Z6695,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4540 u96 96) u112 112),(R Z7659 u92 92),(R u79 Z750 79)⟩,⟨Z1846,Z5543,Z1846,Z1846⟩,⟨(R u49 Z2707 49),(R Z6254 u83 83),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3553,(R Z6998 u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z194,Z3773,Z7162,Z194⟩,⟨Z1280,(R (R Z4822 u72 72) u112 112),(R Z7788 u116 116),Z1280⟩,⟨(R u42 Z2138 42),(R Z5752 u96 96),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R Z3016 u106 106),(R (R Z6482 u92 92) u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u42 Z477 42),(R Z4010 u72 72),(R Z7263 u82 82),(R u42 Z477 42)⟩,⟨(R Z1416 u20 20),Z4983,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2276,Z6062,Z2276,Z2276⟩,⟨Z3197,Z6599,Z3197,Z3197⟩⟩,⟨⟨Z671,Z4376,(R Z7450 u116 116),Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5152,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2526 113),Z6168,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3321,(R Z6889 u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z785 79),(R Z4636 u112 112),(R (R Z7682 u92 92) u116 116),(R u79 Z785 79)⟩,⟨Z1911,(R Z5584 u120 120),Z1911,Z1911⟩,⟨(R Z2774 u38 38),(R Z6288 u83 83),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3602,(R Z7044 u82 82),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R Z7095 u92 92),(R u65 Z19 65)⟩,⟨Z1023,Z4708,(R Z7720 u116 116),Z1023⟩,⟨Z1977,(R Z5628 u112 112),Z1977,Z1977⟩,⟨Z2860,(R Z6340 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R Z268 u22 22),Z3861,(R Z7196 u82 82),(R Z268 u22 22)⟩,⟨Z1302,(R (R Z4858 u72 72) u96 96),(R Z7843 u116 116),Z1302⟩,⟨(R u42 Z2158 42),(R Z5828 u112 112),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨Z3071,(R Z6524 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z530 15),(R Z4078 u96 96),(R Z7296 u83 83),(R u15 Z530 15)⟩,⟨Z1496,Z5019,Z1496,Z1496⟩,⟨Z2338,(R Z6092 u116 116),Z2338,Z2338⟩,⟨Z3227,Z6658,Z3227,Z3227⟩⟩,⟨⟨Z714,Z4448,Z7596,Z714⟩,⟨Z1787,(R (R Z5439 u87 87) u112 112),Z1787,Z1787⟩,⟨(R u49 Z2548 49),(R Z6203 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3452,(R (R Z6914 u82 82) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3706,(R Z7117 u92 92),(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4739 u72 72),Z7739,(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u40 Z2038 40),(R Z5669 u120 120),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u113 Z2947 113),Z6431,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3884,(R (R Z7228 u82 82) u92 92),(R u15 Z314 15)⟩,⟨(R (R Z1340 u82 82) u92 92),(R (R Z4895 u72 72) u120 120),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2230,(R Z5867 u120 120),Z2230,Z2230⟩,⟨(R Z3118 u116 116),Z6554,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z586 u4 4),Z4138,(R Z7353 u83 83),(R Z586 u4 4)⟩,⟨(R Z1525 u22 22),Z5102,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2364,(R Z6123 u92 92),Z2364,Z2364⟩,⟨(R u127 Z3251 127),(R Z6679 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4498 u112 112),(R Z7643 u92 92),(R u15 Z734 15)⟩,⟨Z1817,Z5522,Z1817,Z1817⟩,⟨Z2658,(R Z6227 u82 82),Z2658,Z2658⟩,⟨Z3501,(R (R Z6979 u92 92) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3746,Z7135,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1247,(R (R Z4764 u72 72) u112 112),Z7762,Z1247⟩,⟨Z2095,(R (R Z5728 u96 96) u112 112),Z2095,Z2095⟩,⟨Z2987,(R Z6454 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3990 u72 72) u87 87),(R Z7246 u82 82),(R u65 Z440 65)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z4955 u87 87) u96 96),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2252,(R Z6034 u82 82),Z2252,Z2252⟩,⟨(R u127 Z3154 127),Z6579,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4186,(R Z7424 u92 92),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5132,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u40 Z2465 40),Z6151,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u63 Z3268 63),Z6700,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4550 u96 96),(R (R Z7664 u92 92) u116 116),(R u79 Z754 79)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5561,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2727 113),(R Z6260 u83 83),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3566,Z7023,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3795,Z7166,(R u1 Z201 1)⟩,⟨Z1286,(R Z4826 u72 72),Z7796,Z1286⟩,⟨(R u42 Z2142 42),(R Z5765 u120 120),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u63 Z3023 63),(R Z6488 u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z488,(R Z4026 u72 72),(R Z7270 u82 82),Z488⟩,⟨Z1452,(R Z4988 u120 120),Z1452,Z1452⟩,⟨(R (R Z2289 u106 106) u112 112),Z6067,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3201,Z6610,Z3201,Z3201⟩⟩,⟨⟨Z688,Z4400,Z7488,Z688⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5168 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2530 113),(R Z6176 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3326,Z6893,Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4648,(R (R Z7686 u92 92) u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1955 102),(R Z5594 u112 112),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6298,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3616,(R Z7049 u82 82),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3668,(R Z7104 u116 116),(R u65 Z23 65)⟩,⟨(R Z1046 u22 22),(R Z4716 u112 112),Z7725,(R Z1046 u22 22)⟩,⟨Z2015,(R Z5643 u112 112),Z2015,Z2015⟩,⟨(R u40 Z2871 40),(R Z6402 u92 92),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3866,(R Z7201 u82 82),(R (R Z272 u22 22) u38 38)⟩,⟨Z1306,(R Z4866 u72 72),Z7848,Z1306⟩,⟨Z2189,(R Z5833 u112 112),Z2189,Z2189⟩,⟨Z3086,Z6534,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z544 79),Z4104,(R (R Z7333 u83 83) u92 92),(R u79 Z544 79)⟩,⟨Z1501,(R Z5033 u120 120),Z1501,Z1501⟩,⟨Z2344,Z6098,Z2344,Z2344⟩,⟨(R u63 Z3233 63),(R Z6663 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z719,(R Z4456 u112 112),(R Z7627 u116 116),Z719⟩,⟨Z1796,(R (R Z5495 u87 87) u112 112),Z1796,Z1796⟩,⟨(R u113 Z2572 113),(R Z6212 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3463,(R Z6922 u83 83),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,Z7122,(R u1 Z44 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4745 u72 72),Z7744,(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u40 Z2048 40),(R Z5694 u112 112),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u113 Z2956 113),(R Z6439 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3903,(R (R Z7233 u82 82) u92 92),(R u79 Z344 79)⟩,⟨Z1345,(R (R Z4900 u72 72) u112 112),Z1345,Z1345⟩,⟨Z2240,(R Z5871 u112 112),Z2240,Z2240⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6558 u116 116),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R Z590 u4 4),(R Z4146 u96 96),(R Z7360 u83 83),(R Z590 u4 4)⟩,⟨(R u86 Z1534 86),Z5109,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u102 Z2383 102),Z6128,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3255 127),Z6684,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4506,(R Z7648 u92 92),(R u79 Z742 79)⟩,⟨Z1821,Z5531,Z1821,Z1821⟩,⟨(R Z2670 u20 20),(R Z6232 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3521,Z6987,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z3759,Z7143,(R u84 (R u68 Z175 68) 84)⟩,⟨Z1260,(R (R (R Z4809 u72 72) u87 87) u112 112),(R Z7767 u116 116),Z1260⟩,⟨Z2125,(R Z5741 u96 96),Z2125,Z2125⟩,⟨Z3002,(R Z6462 u92 92),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z449 65),(R Z3995 u72 72),(R Z7251 u82 82),(R u65 Z449 65)⟩,⟨Z1400,Z4969,Z1400,Z1400⟩,⟨(R u42 Z2256 42),(R Z6040 u83 83),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u127 Z3165 127),Z6587,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4340 u87 87),(R (R Z7431 u92 92) u116 116),(R u79 Z646 79)⟩,⟨(R Z1627 u24 24),Z5137,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2511 49),Z6156,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3272 63),(R Z6706 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4576 u112 112),(R Z7674 u92 92),(R u15 Z761 15)⟩,⟨(R Z1894 u38 38),(R Z5574 u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2738 113),(R Z6272 u83 83),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3582,Z7030,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3810,Z7172,(R u65 Z225 65)⟩,⟨Z1290,(R (R Z4834 u72 72) u112 112),(R Z7809 u116 116),Z1290⟩,⟨(R u42 Z2146 42),Z5777,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u63 Z3036 63),Z6494,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z499,(R (R Z4034 u72 72) u112 112),(R Z7281 u82 82),Z499⟩,⟨Z1464,Z5001,Z1464,Z1464⟩,⟨(R Z2293 u112 112),Z6072,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3209,Z6616,Z3209,Z3209⟩⟩,⟨⟨Z692,(R Z4409 u120 120),(R Z7574 u92 92),Z692⟩,⟨(R u102 Z1750 102),(R Z5184 u120 120),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2534 113),(R (R Z6188 u82 82) u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3375,(R Z6898 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4680 u112 112),Z7691,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1959 102),(R Z5598 u96 96),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6311,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3632,(R (R Z7056 u83 83) u92 92),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3641,(R Z7066 u83 83),(R u1 Z7 1)⟩,⟨(R Z889 u22 22),Z4692,Z7696,(R Z889 u22 22)⟩,⟨(R u102 Z1970 102),(R (R Z5605 u96 96) u120 120),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2806,Z6328,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z237 65),Z3829,(R (R Z7182 u82 82) u83 83),(R u65 Z237 65)⟩,⟨Z1295,(R (R Z4845 u72 72) u112 112),Z7833,Z1295⟩,⟨(R u42 Z2151 42),(R Z5785 u112 112),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u127 Z3051 127),Z6504,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4044 u72 72),(R Z7286 u82 82),(R Z509 u106 106)⟩,⟨Z1471,(R (R Z5008 u96 96) u112 112),Z1471,Z1471⟩,⟨Z2316,Z6083,Z2316,Z2316⟩,⟨Z3217,Z6625,Z3217,Z3217⟩⟩,⟨⟨Z697,Z4420,Z7582,Z697⟩,⟨Z1770,(R Z5191 u120 120),Z1770,Z1770⟩,⟨Z2541,(R Z6194 u82 82),Z2541,Z2541⟩,⟨Z3418,(R (R Z6905 u82 82) u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3692,(R Z7109 u92 92),(R u65 Z28 65)⟩,⟨Z1069,(R Z4726 u120 120),(R Z7731 u116 116),Z1069⟩,⟨(R Z2025 u104 104),(R Z5653 u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2921 49),Z6408,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3876,(R Z7221 u82 82),(R u86 Z290 86)⟩,⟨Z1320,(R (R Z4880 u72 72) u120 120),Z1320,Z1320⟩,⟨Z2212,Z5855,Z2212,Z2212⟩,⟨Z3093,Z6540,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z556 79),Z4114,(R Z7343 u83 83),(R u79 Z556 79)⟩,⟨Z1510,(R Z5047 u112 112),Z1510,Z1510⟩,⟨Z2351,(R Z6104 u82 82),Z2351,Z2351⟩,⟨(R u63 Z3241 63),Z6670,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4468,(R Z7634 u92 92),(R u15 Z726 15)⟩,⟨Z1808,Z5511,Z1808,Z1808⟩,⟨(R u49 Z2597 49),(R Z6219 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3489,(R Z6971 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3729,Z7127,(R u65 Z66 65)⟩,⟨(R Z1153 u24 24),(R Z4750 u72 72),Z7755,(R Z1153 u24 24)⟩,⟨Z2083,(R Z5704 u112 112),Z2083,Z2083⟩,⟨(R u42 Z2971 42),Z6445,(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3958 u112 112),(R Z7238 u82 82),(R u1 Z414 1)⟩,⟨Z1357,Z4909,Z1357,Z1357⟩,⟨(R u42 Z2245 42),Z5935,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3136 63),Z6564,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z604,Z4170,(R Z7390 u83 83),Z604⟩,⟨Z1545,Z5115,Z1545,Z1545⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6136,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),(R Z6691 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4532 u96 96),(R Z7656 u92 92),(R u79 Z747 79)⟩,⟨(R u40 Z1830 40),(R (R Z5539 u96 96) u120 120),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2701 49),(R (R Z6248 u83 83) u92 92),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3540,Z6995,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z3765,Z7159,(R u84 (R u68 Z183 68) 84)⟩,⟨Z1268,(R Z4818 u72 72),Z7783,Z1268⟩,⟨(R Z2134 u106 106),(R (R Z5749 u96 96) u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3013,(R Z6474 u92 92),Z3013,Z3013⟩⟩,⟨⟨Z471,(R Z4004 u72 72),(R Z7256 u82 82),Z471⟩,⟨Z1410,Z4979,Z1410,Z1410⟩,⟨Z2261,(R Z6054 u92 92),Z2261,Z2261⟩,⟨Z3192,Z6595,Z3192,Z3192⟩⟩,⟨⟨(R u79 Z658 79),(R Z4368 u87 87),Z7444,(R u79 Z658 79)⟩,⟨Z1659,(R Z5146 u96 96),Z1659,Z1659⟩,⟨(R u49 Z2522 49),Z6164,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3317,Z6712,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z766 15),Z4628,(R (R Z7679 u92 92) u116 116),(R u15 Z766 15)⟩,⟨(R u102 Z1901 102),(R (R Z5581 u112 112) u120 120),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2753,(R (R Z6282 u83 83) u116 116),Z2753,Z2753⟩,⟨Z3594,(R (R Z7041 u82 82) u92 92),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,Z7072,(R u1 Z12 1)⟩,⟨(R Z939 u20 20),(R Z4700 u120 120),Z7703,(R Z939 u20 20)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5614 u120 120),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2846 127),Z6336,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z247,Z3854,(R (R Z7190 u82 82) u92 92),Z247⟩,⟨Z1299,(R (R (R Z4855 u72 72) u96 96) u112 112),Z7839,Z1299⟩,⟨(R u42 Z2155 42),(R Z5824 u112 112),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3062 127),Z6520,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4072,(R (R Z7290 u82 82) u116 116),(R u15 Z518 15)⟩,⟨Z1491,Z5015,Z1491,Z1491⟩,⟨Z2326,Z6088,Z2326,Z2326⟩,⟨Z3224,Z6654,Z3224,Z3224⟩⟩,⟨⟨Z708,Z4430,Z7586,Z708⟩,⟨Z1774,(R (R Z5428 u87 87) u120 120),Z1774,Z1774⟩,⟨(R u49 Z2545 49),(R Z6199 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3434,(R Z6911 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3701,(R Z7114 u92 92),(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4733 u72 72),Z7736,(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u40 Z2035 40),(R Z5661 u96 96),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u113 Z2940 113),Z6414,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z300,Z3881,(R Z7225 u82 82),Z300⟩,⟨(R (R Z1335 u82 82) u92 92),(R (R Z4891 u72 72) u120 120),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2223,(R (R Z5863 u112 112) u120 120),Z2223,Z2223⟩,⟨Z3097,Z6550,Z3097,Z3097⟩⟩,⟨⟨Z568,(R Z4132 u87 87),(R Z7349 u83 83),Z568⟩,⟨Z1519,(R Z5053 u112 112),Z1519,Z1519⟩,⟨Z2358,Z6118,Z2358,Z2358⟩,⟨(R u127 Z3248 127),Z6675,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4492,(R (R Z7640 u92 92) u116 116),(R u15 Z731 15)⟩,⟨Z1813,Z5519,Z1813,Z1813⟩,⟨(R u113 Z2632 113),(R (R Z6223 u82 82) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3496,(R Z6976 u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3738,Z7132,(R u1 Z102 1)⟩,⟨Z1236,(R Z4758 u72 72),Z7759,Z1236⟩,⟨(R u42 Z2089 42),(R (R Z5714 u96 96) u120 120),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u42 Z2981 42),(R Z6450 u92 92),(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3976 u72 72),(R Z7243 u82 82),(R u1 Z426 1)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z4918 u120 120),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2249,Z6030,Z2249,Z2249⟩,⟨(R u127 Z3151 127),Z6568,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z618,(R Z4178 u120 120),Z7412,Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5126,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6147,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),Z6696,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4542 u96 96) u120 120),(R Z7661 u92 92),(R u79 Z751 79)⟩,⟨(R u68 Z1848 68),(R Z5547 u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u49 Z2717 49),(R Z6255 u83 83),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3555,Z6999,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3774,Z7163,(R u1 Z195 1)⟩,⟨Z1282,(R (R Z4823 u72 72) u120 120),Z7790,Z1282⟩,⟨(R u42 Z2139 42),Z5762,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R Z3017 u106 106),(R (R Z6483 u92 92) u116 116),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4012 u72 72),(R Z7264 u82 82),(R u42 Z478 42)⟩,⟨(R Z1418 u20 20),Z4985,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2277,Z6063,Z2277,Z2277⟩,⟨Z3198,Z6600,Z3198,Z3198⟩⟩,⟨⟨Z682,(R Z4378 u96 96),Z7451,Z682⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5153 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2527 113),(R (R Z6170 u82 82) u83 83),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3322,Z6890,Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z810 u72 72) u96 96) u112 112),(R Z4637 u120 120),(R Z7683 u92 92),(R (R (R Z810 u72 72) u96 96) u112 112)⟩,⟨Z1913,(R Z5585 u120 120),Z1913,Z1913⟩,⟨(R Z2775 u22 22),(R Z6290 u83 83),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3613,(R Z7045 u82 82),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,Z7097,(R u65 Z20 65)⟩,⟨Z1037,(R (R Z4710 u112 112) u120 120),Z7722,Z1037⟩,⟨(R u40 Z1978 40),(R Z5629 u120 120),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u40 Z2862 40),Z6344,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R Z269 u38 38),Z3862,(R Z7197 u82 82),(R Z269 u38 38)⟩,⟨Z1303,(R Z4860 u72 72),Z7845,Z1303⟩,⟨(R u42 Z2159 42),(R Z5829 u120 120),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z3079,Z6526,Z3079,Z3079⟩⟩,⟨⟨(R u15 Z531 15),Z4092,(R Z7321 u83 83),(R u15 Z531 15)⟩,⟨Z1497,Z5030,Z1497,Z1497⟩,⟨Z2339,Z6094,Z2339,Z2339⟩,⟨Z3228,Z6659,Z3228,Z3228⟩⟩,⟨⟨Z715,Z4450,Z7604,Z715⟩,⟨Z1788,(R Z5453 u87 87),Z1788,Z1788⟩,⟨(R u49 Z2549 49),(R Z6204 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,(R Z6915 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,Z7118,(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z4740 u72 72) u96 96),Z7740,(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u40 Z2039 40),Z5671,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2952 113),Z6434,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3885,(R (R Z7229 u82 82) u92 92),(R u15 Z317 15)⟩,⟨Z1341,(R Z4897 u72 72),Z1341,Z1341⟩,⟨Z2236,Z5868,Z2236,Z2236⟩,⟨(R (R Z3119 u92 92) u116 116),Z6555,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R Z587 u4 4),Z4140,(R Z7356 u83 83),(R Z587 u4 4)⟩,⟨(R u86 Z1531 86),Z5103,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u42 Z2367 42),(R Z6124 u92 92),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3252 127),(R Z6680 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4500 u112 112),(R Z7644 u92 92),(R u15 Z735 15)⟩,⟨Z1818,Z5526,Z1818,Z1818⟩,⟨Z2664,(R Z6228 u82 82),Z2664,Z2664⟩,⟨Z3505,(R Z6980 u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3749,Z7136,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1256,(R (R Z4765 u72 72) u120 120),(R Z7763 u116 116),Z1256⟩,⟨Z2109,(R (R Z5729 u96 96) u120 120),Z2109,Z2109⟩,⟨Z2992,(R Z6455 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3992 u72 72) u87 87),(R Z7247 u82 82),(R u65 Z441 65)⟩,⟨Z1395,(R (R Z4962 u87 87) u112 112),Z1395,Z1395⟩,⟨(R u42 Z2253 42),(R Z6035 u82 82),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u127 Z3162 127),Z6580,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4188,(R Z7426 u92 92),(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5134 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2477,Z6152,Z2477,Z2477⟩,⟨(R u63 Z3269 63),(R Z6702 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4560,(R Z7665 u92 92),(R u79 Z757 79)⟩,⟨Z1871,(R Z5562 u112 112),Z1871,Z1871⟩,⟨(R u113 Z2731 113),(R Z6262 u83 83),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3572,Z7026,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3797,(R Z7167 u116 116),(R u1 Z211 1)⟩,⟨Z1287,(R (R Z4827 u72 72) u96 96),Z7803,Z1287⟩,⟨(R u42 Z2143 42),Z5767,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u63 Z3024 63),(R Z6490 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z491,(R Z4028 u72 72),(R Z7278 u82 82),Z491⟩,⟨Z1454,Z4989,Z1454,Z1454⟩,⟨(R (R Z2290 u106 106) u112 112),Z6068,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3202,Z6611,Z3202,Z3202⟩⟩,⟨⟨Z689,Z4404,(R Z7567 u92 92),Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5169 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2531 113),(R Z6182 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3327,Z6895,Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4674,(R Z7687 u92 92),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1956 102),(R Z5595 u120 120),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6302 u92 92),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3618,(R (R Z7050 u82 82) u116 116),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3670,Z7105,(R u65 Z24 65)⟩,⟨(R Z1048 u22 22),(R Z4718 u112 112),Z7726,(R Z1048 u22 22)⟩,⟨Z2016,(R (R Z5647 u112 112) u120 120),Z2016,Z2016⟩,⟨(R u40 Z2876 40),(R Z6403 u92 92),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3868,(R (R Z7215 u82 82) u92 92),(R (R Z273 u22 22) u38 38)⟩,⟨Z1307,(R Z4867 u72 72),(R Z7850 u116 116),Z1307⟩,⟨Z2191,(R Z5834 u112 112),Z2191,Z2191⟩,⟨Z3087,Z6535,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z545 79),(R Z4106 u112 112),(R (R Z7338 u83 83) u92 92),(R u79 Z545 79)⟩,⟨Z1503,Z5034,Z1503,Z1503⟩,⟨Z2345,Z6099,Z2345,Z2345⟩,⟨(R u63 Z3235 63),(R Z6664 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z720,(R Z4458 u120 120),Z7629,Z720⟩,⟨Z1797,(R (R Z5499 u87 87) u112 112),Z1797,Z1797⟩,⟨(R u113 Z2573 113),(R Z6214 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3464,(R Z6934 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,Z7123,(R u1 Z45 1)⟩,⟨Z1141,(R Z4746 u72 72),(R Z7745 u116 116),Z1141⟩,⟨(R u40 Z2049 40),(R Z5698 u112 112),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u113 Z2958 113),(R Z6440 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z3914 u87 87),(R (R Z7234 u82 82) u92 92),(R (R Z349 u72 72) u87 87)⟩,⟨Z1349,(R (R Z4901 u72 72) u120 120),Z1349,Z1349⟩,⟨Z2241,Z5883,Z2241,Z2241⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6559 u116 116),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R Z591 u4 4),Z4150,(R Z7361 u83 83),(R Z591 u4 4)⟩,⟨(R u86 Z1535 86),Z5110,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2384,Z6130,Z2384,Z2384⟩,⟨(R u127 Z3256 127),Z6686,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4510,(R (R Z7649 u92 92) u116 116),(R u79 Z743 79)⟩,⟨(R u40 Z1823 40),(R Z5532 u96 96),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2671 u20 20),(R Z6234 u83 83),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3524,(R Z6989 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3760,Z7144,(R u68 Z176 68)⟩,⟨Z1262,(R Z4813 u72 72),Z7768,Z1262⟩,⟨Z2128,(R Z5742 u96 96),Z2128,Z2128⟩,⟨Z3004,(R Z6464 u92 92),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z450 65),(R Z3996 u72 72),(R Z7252 u82 82),(R u65 Z450 65)⟩,⟨Z1401,Z4973,Z1401,Z1401⟩,⟨(R u42 Z2257 42),Z6042,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R u127 Z3166 127),Z6588,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4354 u87 87) u112 112),(R Z7432 u92 92),(R u79 Z647 79)⟩,⟨(R Z1628 u24 24),(R Z5138 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2514 49),(R Z6158 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3273 63),(R Z6707 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4578 u120 120),(R (R Z7675 u92 92) u116 116),(R u15 Z762 15)⟩,⟨(R Z1896 u38 38),Z5576,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2739 113),(R Z6274 u83 83),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3585,Z7033,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3811,(R (R (R Z7176 u82 82) u83 83) u92 92),(R u65 Z226 65)⟩,⟨Z1291,(R (R Z4835 u72 72) u120 120),Z7811,Z1291⟩,⟨(R u42 Z2147 42),(R Z5779 u112 112),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u63 Z3037 63),Z6496,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z502,(R (R Z4036 u72 72) u112 112),(R Z7282 u82 82),Z502⟩,⟨Z1465,(R Z5002 u96 96),Z1465,Z1465⟩,⟨(R (R Z2294 u106 106) u112 112),Z6078,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3210,(R Z6618 u116 116),Z3210,Z3210⟩⟩,⟨⟨Z693,(R Z4410 u120 120),(R (R Z7575 u92 92) u116 116),Z693⟩,⟨(R u102 Z1751 102),Z5186,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2535 113),(R Z6190 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3378,Z6900,Z3378,Z3378⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R Z4682 u120 120),Z7692,(R (R Z885 u20 20) u22 22)⟩,⟨(R u102 Z1960 102),(R Z5600 u96 96),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2796 102),Z6312,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3633,(R Z7057 u83 83),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37151 ok37151)
