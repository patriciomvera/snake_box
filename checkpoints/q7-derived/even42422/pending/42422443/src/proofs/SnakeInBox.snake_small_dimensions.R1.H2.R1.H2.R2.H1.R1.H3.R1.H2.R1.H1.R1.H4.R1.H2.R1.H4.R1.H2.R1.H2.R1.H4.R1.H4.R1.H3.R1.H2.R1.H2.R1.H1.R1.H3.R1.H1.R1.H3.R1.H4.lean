import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s38850 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326211) (lf 7748299118475156291592) (lf 57349)) (node (lf 8117414155484147122316) (lf 10939433012) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15772278987) (lf 837764092583641132) (lf 15772278987) (lf 15772278987)) (node (lf 6912794663) (lf 1004406080392364044) (lf 6912794663) (lf 6912794663))) (node (node (lf 1188972292932182022) (lf 3473723) (lf 129752305074196) (lf 1188972292932182022)) (node (lf 1035923583015338118) (lf 1135020366734786638) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 132505178595473) (lf 927837186387722286) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980484269) (lf 1062972118746890278) (lf 16980484269) (lf 16980484269))) (node (node (lf 7600842263877932630150) (lf 3440993) (lf 9003056034351061729318) (lf 7600842263877932630150)) (node (lf 1466419) (lf 113259361976336) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 8265105217603160948794) (lf 1777753) (lf 1777753)) (node (lf 13724936101521842143284) (lf 1004406082942500914) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 14563860629) (lf 13087408144) (lf 120960775323736) (lf 14563860629)) (node (lf 33538661785629) (lf 1080949679992766492) (lf 33538661785629) (lf 33538661785629)) (node (lf 1827035) (lf 1135030259721961556) (lf 1827035) (lf 1827035)) (node (lf 139105067180253) (lf 1044943972181205062) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1597575) (lf 3490065) (lf 120955406614536) (lf 1597575)) (node (lf 1826977) (lf 117658683621430) (lf 1826977) (lf 1826977)) (node (lf 15906513093) (lf 8043618180232095678508) (lf 15906513093) (lf 15906513093)) (node (lf 13282160193960349040680) (lf 1062926485121916940) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13624270987) (lf 3342661) (lf 8707745989688981749780) (lf 13624270987)) (node (lf 10994736874783114616842) (lf 1135024766928781398) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 102158438020455122562727954) (lf 688180) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040714415) (lf 972882534281707562) (lf 16040714415) (lf 16040714415))) (node (node (lf 720655664502898824) (lf 3178861) (lf 107764085456946) (lf 720655664502898824)) (node (lf 7852236853) (lf 9298167898639304491024) (lf 7852236853) (lf 7852236853)) (node (lf 51133398212635) (lf 1008923970718318656) (lf 51133398212635) (lf 51133398212635)) (node (lf 16577798361) (lf 1062947375842844722) (lf 16577798361) (lf 16577798361))) (node (node (lf 3959660571) (lf 10940022812) (lf 9003056040948131495986) (lf 3959660571)) (node (lf 516151) (lf 981879282806915112) (lf 516151) (lf 516151)) (node (lf 9445746397715736690848) (lf 630578720997998600) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 9335178535360133824700) (lf 1044946171204460618) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 7674512144379207122956) (lf 4630683653)) (node (lf 6510092321) (lf 1597504) (lf 6510092321) (lf 6510092321)) (node (lf 44535523139655) (lf 927836086876094508) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040960235) (lf 891794096455729172) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321394720907) (lf 3490127) (lf 93469628776486) (lf 86321394720907)) (node (lf 59927477723179) (lf 79169132494864) (lf 59927477723179) (lf 59927477723179)) (node (lf 51132995624981) (lf 1135026961187029044) (lf 51132995624981) (lf 51132995624981)) (node (lf 9445818464107210014928) (lf 13154115652) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12013707411) (lf 3309941) (lf 129754989428796) (lf 12013707411)) (node (lf 103916399648939) (lf 85766202359836) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956382669815962) (lf 16107044948) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615707) (lf 990895278490615868) (lf 8389615707) (lf 8389615707))) (node (node (lf 1286173) (lf 10939269160) (lf 8707854098070271393852) (lf 1286173)) (node (lf 1728707) (lf 131948911951912) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 1004410478170505224) (lf 1892515) (lf 1892515)) (node (lf 2056439) (lf 1098992671106433104) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10134560903) (lf 3326251) (lf 91269397528596) (lf 10134560903)) (node (lf 1315106070263595048) (lf 14362894422) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 8191291231262545068174) (lf 9298167914032467279916) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429734148749317144620) (lf 1062930883168428052) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1140973575) (lf 3211609) (lf 9002812839971183280166) (lf 1140973575)) (node (lf 129754989961356) (lf 9664102416) (lf 129754989961356) (lf 129754989961356)) (node (lf 48934106587159) (lf 12482773050) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443662547) (lf 14496292952) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981059645083369476) (lf 3506559) (lf 114362765934666) (lf 10182981059645083369476)) (node (lf 35738222026805) (lf 1008892084880932892) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101305051) (lf 1135020364117213262) (lf 15101305051) (lf 15101305051)) (node (lf 68727732084829) (lf 1004421477313478724) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 121506572230797) (lf 107213927120940) (lf 8707836095766389784658) (lf 121506572230797)) (node (lf 127008023109831) (lf 1080977167783411752) (lf 127008023109831) (lf 127008023109831)) (node (lf 958565) (lf 1062972116733624328) (lf 958565) (lf 958565)) (node (lf 8657838145) (lf 1044956066809110620) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 90119) (lf 3293449) (lf 7674593206973476683784) (lf 90119)) (node (lf 778273) (lf 119857706909748) (lf 778273) (lf 778273)) (node (lf 8634058124478159274122) (lf 94563637559340) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15638257863) (lf 891789698409218060) (lf 15638257863) (lf 15638257863))) (node (node (lf 79174032212100) (lf 3375425) (lf 7674647256766074994708) (lf 79174032212100)) (node (lf 7046766601) (lf 119859854393428) (lf 7046766601) (lf 7046766601)) (node (lf 132506252353681) (lf 442420) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584211047) (lf 14966669354) (lf 7584211047) (lf 7584211047))) (node (node (lf 10035172900632860393480) (lf 3539297) (lf 108863060230186) (lf 10035172900632860393480)) (node (lf 11289920813158069854226) (lf 131951059927056) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 189121973370964) (lf 688192) (lf 189121973370964) (lf 189121973370964)) (node (lf 2023543) (lf 891817741525762098) (lf 2023543) (lf 2023543))) (node (node (lf 1319061) (lf 963859940119330832) (lf 127558113624156) (lf 1319061)) (node (lf 103916399599773) (lf 9298140883638609985564) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332555800657) (lf 8855446079352376918102) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304224719069) (lf 1098987173548294214) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1335443) (lf 3178773) (lf 9002812823478508863496) (lf 1335443)) (node (lf 1826971) (lf 102265520652346) (lf 1826971) (lf 1826971)) (node (lf 15906513037) (lf 927836086473326636) (lf 15906513037) (lf 15906513037)) (node (lf 1621357445551783976) (lf 860280997248581652) (lf 1621357445551783976) (lf 1621357445551783976))) (node (node (lf 7453250302387237781643) (lf 3260743) (lf 8117504222524730900500) (lf 7453250302387237781643)) (node (lf 129204361732267) (lf 1080987066810892384) (lf 129204361732267) (lf 129204361732267)) (node (lf 133605361344659) (lf 16107044916) (lf 133605361344659) (lf 133605361344659)) (node (lf 62129722695761) (lf 1004423674591936554) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 936836693155233928) (lf 3342701) (lf 120958225186866) (lf 936836693155233928)) (node (lf 65424633258023) (lf 85767544438812) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439179) (lf 1080987063388209216) (lf 121510733439179) (lf 121510733439179)) (node (lf 17248985305) (lf 882810542942093372) (lf 17248985305) (lf 17248985305))) (node (node (lf 6107127819) (lf 85767544659996) (lf 7969876248729490063420) (lf 6107127819)) (node (lf 1441187619047702560) (lf 95661001654312) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 876647) (lf 1004393985495842824) (lf 876647) (lf 876647)) (node (lf 1056863) (lf 1098989372571549770) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13221568645) (lf 3227941) (lf 6936741460621285212172) (lf 13221568645)) (node (lf 1319057) (lf 13086916672) (lf 1319057) (lf 1319057)) (node (lf 100949364644899552838074382) (lf 981879282807242796) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943819) (lf 1004413777510744084) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537246859) (lf 3244369) (lf 103365233573926) (lf 10537246859)) (node (lf 7315234829) (lf 1008885487810969616) (lf 7315234829) (lf 7315234829)) (node (lf 51133264076869) (lf 524342) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153054011731804368) (lf 14966898758) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12013756563) (lf 3187075) (lf 115461874925636) (lf 12013756563)) (node (lf 138001394393259) (lf 1134992876326256668) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555816989) (lf 131955757547606) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599027) (lf 1062954528037240892) (lf 16980599027) (lf 16980599027))) (node (node (lf 51131384569877) (lf 119857706909736) (lf 8117513256112264724548) (lf 51131384569877)) (node (lf 1459221259480481796) (lf 119852807749672) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1990851) (lf 909801897895477256) (lf 1990851) (lf 1990851)) (node (lf 2023663) (lf 990907373118521426) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355835527) (lf 3440943) (lf 9002758786880050085908) (lf 13355835527)) (node (lf 1368103) (lf 15033983072) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 95663149187118) (lf 1712209) (lf 1712209)) (node (lf 139104396091627) (lf 1004396186532397094) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5301723147) (lf 3359067) (lf 8117414160427787976742) (lf 5301723147)) (node (lf 11142328850567594852390) (lf 1080943082922737680) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 65426780905495) (lf 1135009369000771642) (lf 65426780905495) (lf 65426780905495)) (node (lf 16846315731) (lf 14967079004) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537312389) (lf 113260637044803) (lf 134153975529546) (lf 10537312389)) (node (lf 33539064504365) (lf 117658213859356) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103053766813) (lf 9298122896727891165262) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329366077) (lf 1062957271447494724) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506840682645) (lf 1008900885470511148) (lf 9003002018643323879512) (lf 121506840682645)) (node (lf 1035941177349128326) (lf 138546787287080) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638241477) (lf 666609717040283660) (lf 15638241477) (lf 15638241477)) (node (lf 2105585) (lf 1062977062656868447) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 1106053) (lf 3195149) (lf 97865662087176) (lf 1106053)) (node (lf 188431) (lf 138549404860468) (lf 188431) (lf 188431)) (node (lf 14027415693) (lf 1135001672419278892) (lf 14027415693) (lf 14027415693)) (node (lf 16577781959) (lf 1004417075508805644) (lf 16577781959) (lf 16577781959))) (node (node (lf 2885902347) (lf 3506497) (lf 7231970434992514236436) (lf 2885902347)) (node (lf 25841543503883) (lf 131954482479188) (lf 25841543503883) (lf 25841543503883)) (node (lf 63228026200147) (lf 102260219002932) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175194347) (lf 882798991828877354) (lf 16175194347) (lf 16175194347))) (node (node (lf 10035389081661512712200) (lf 3342691) (lf 118758665027626) (lf 10035389081661512712200)) (node (lf 133053390676130) (lf 9298086833846011674640) (lf 133053390676130) (lf 133053390676130)) (node (lf 15101272279) (lf 16107044928) (lf 15101272279) (lf 15101272279)) (node (lf 2023667) (lf 1004417078058942514) (lf 2023667) (lf 2023667))) (node (node (lf 1777813) (lf 1134996725959720976) (lf 134155988795496) (lf 1777813)) (node (lf 103916332482716) (lf 94561490010152) (lf 103916332482716) (lf 103916332482716)) (node (lf 106390194929471084095471648) (lf 9298240000213807661152) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 139104664527069) (lf 1004417079669555274) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 872488965) (lf 3375389) (lf 7748515291257270468616) (lf 872488965)) (node (lf 1564815) (lf 107214866645050) (lf 1564815) (lf 1564815)) (node (lf 15906611341) (lf 1135001672419377196) (lf 15906611341) (lf 15906611341)) (node (lf 1925227) (lf 14966489108) (lf 1925227) (lf 1925227))) (node (node (lf 15944059559941) (lf 3195211) (lf 8707809040083765051412) (lf 15944059559941)) (node (lf 8633913991695816810658) (lf 702640710196887568) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1089990970752647314) (lf 1008919572671742004) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13577380161132323209296) (lf 1098983323848310826) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 3422724115) (lf 3457393) (lf 107764756545596) (lf 3422724115)) (node (lf 11437512784544503480342) (lf 8043555121041219354652) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 121510733373595) (lf 117661569302606) (lf 121510733373595) (lf 121510733373595)) (node (lf 2007257) (lf 909830485197799484) (lf 2007257) (lf 2007257))) (node (node (lf 12550643867) (lf 1008895937198424092) (lf 7748569363040101335100) (lf 12550643867)) (node (lf 1441222253865320480) (lf 3624304680) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1892581) (lf 9127583752) (lf 1892581) (lf 1892581)) (node (lf 974943) (lf 972891875097378896) (lf 974943) (lf 974943)))) (node (node (node (lf 882786900221427845) (lf 3162407) (lf 107761535320076) (lf 882786900221427845)) (node (lf 1400995) (lf 131952334995520) (lf 1400995) (lf 1400995)) (node (lf 131405666967751) (lf 8043744281021662281772) (lf 131405666967751) (lf 131405666967751)) (node (lf 15772246187) (lf 1004418175557320724) (lf 15772246187) (lf 15772246187))) (node (node (lf 95118293082253) (lf 3162451) (lf 114360350015526) (lf 95118293082253)) (node (lf 130304812884139) (lf 774698305040252944) (lf 130304812884139) (lf 130304812884139)) (node (lf 48933972254741) (lf 688182) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852679251) (lf 13959299135) (lf 7852679251) (lf 7852679251))) (node (node (lf 1220629) (lf 3416479) (lf 129755526299716) (lf 1220629)) (node (lf 138001260109979) (lf 837755296893321244) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725987057749) (lf 138553095848026) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846315739) (lf 1004411581708681284) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280084) (lf 94568939159596) (lf 8707836088069808390212) (lf 85837127663781805736280084)) (node (lf 125357547602052) (lf 688168) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315726437) (lf 1004418174752014344) (lf 7315726437) (lf 7315726437)) (node (lf 1958079) (lf 1062972121699680338) (lf 1958079) (lf 1958079)))) (node (node (node (lf 7305658333200028598407) (lf 3162419) (lf 107762072190996) (lf 7305658333200028598407)) (node (lf 30239724199943) (lf 16912449603) (lf 30239724199943) (lf 30239724199943)) (node (lf 62128917192721) (lf 837765193840148526) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091621) (lf 882796792805621798) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731956871) (lf 3178845) (lf 7748515307749944885286) (lf 9731956871)) (node (lf 131403384971431) (lf 102264245534736) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441748167) (lf 131953878499386) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007157) (lf 15839256684) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 734172510832263184) (lf 127557308317776) (lf 5838921751)) (node (lf 68723570860077) (lf 138548935098396) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980353181) (lf 9298239990318203011150) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792889672658419772) (lf 909835989198389318) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914386137229) (lf 11678277678) (lf 103914386137229) (lf 103914386137229)) (node (lf 58829979639883) (lf 1080987063388209192) (lf 58829979639883) (lf 58829979639883)) (node (lf 1099008067021611204) (lf 1004396184787566604) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3187075) (lf 5460866824533992112136) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 111059801817096) (lf 1597573)) (node (lf 1319067) (lf 1597494) (lf 1319067) (lf 1319067)) (node (lf 15906611403) (lf 1008900880973873196) (lf 15906611403) (lf 15906611403)) (node (lf 1908841) (lf 1004421473555382284) (lf 1908841) (lf 1908841))) (node (node (lf 10403029131) (lf 3195205) (lf 9002857866071852417044) (lf 10403029131)) (node (lf 32438747488267) (lf 1008923975214694486) (lf 32438747488267) (lf 32438747488267)) (node (lf 63227757748243) (lf 5637668916) (lf 63227757748243) (lf 63227757748243)) (node (lf 16040943823) (lf 1004413778987139114) (lf 16040943823) (lf 16040943823))) (node (node (lf 88520417976457) (lf 3178857) (lf 134151828045866) (lf 88520417976457)) (node (lf 3557187605) (lf 1080943082922999824) (lf 3557187605) (lf 3557187605)) (node (lf 51133398278219) (lf 117653516222528) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577781975) (lf 1004423675128807474) (lf 16577781975) (lf 16577781975))) (node (node (lf 972865490509791368) (lf 89620667072540) (lf 9002893911361545863218) (lf 972865490509791368)) (node (lf 1135011022429847708) (lf 11543085096) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 9445746397716005191888) (lf 122609103093823) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 9445872513900345131228) (lf 972888576562495562) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1409392645) (lf 3522845) (lf 8560262102494514708488) (lf 1409392645)) (node (lf 4362346525) (lf 1080966176089964602) (lf 4362346525) (lf 4362346525)) (node (lf 1062970472298791052) (lf 119858310889516) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 7315742763) (lf 846758100181942292) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887652990688889487364) (lf 3342667) (lf 8707836061681529323540) (lf 9887652990688889487364)) (node (lf 1417261) (lf 8264843985735028801552) (lf 1417261) (lf 1417261)) (node (lf 64327403610195) (lf 131948912214068) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507192074449) (lf 12819333180) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5570453523) (lf 3539315) (lf 115461338054716) (lf 5570453523)) (node (lf 67623924949035) (lf 95667980976156) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029675210) (lf 138552290541646) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1908953) (lf 972882535489667132) (lf 1908953) (lf 1908953))) (node (node (lf 12550627467) (lf 94568939094056) (lf 8117540273311982485564) (lf 12550627467)) (node (lf 680003) (lf 5637570600) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 860290892048072712) (lf 1876131) (lf 1876131)) (node (lf 2105591) (lf 1004423677142073424) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4764803079) (lf 3424553) (lf 120955675049996) (lf 4764803079)) (node (lf 6778429481) (lf 13826023502) (lf 6778429481) (lf 6778429481)) (node (lf 113813078204559) (lf 8265123224305089069100) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722712109) (lf 1004423673115541524) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 10537246853) (lf 3342675) (lf 127554489745446) (lf 10537246853)) (node (lf 129754989961386) (lf 8043555114444149587984) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327672045589) (lf 123151745450038) (lf 64327672045589) (lf 64327672045589)) (node (lf 7718199347) (lf 14094426194) (lf 7718199347) (lf 7718199347))) (node (node (lf 46732801187861) (lf 3359103) (lf 120959567364166) (lf 46732801187861)) (node (lf 9224227824150620029082) (lf 9297996768450533867548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492374438441861204) (lf 963883575726997582) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16846119099) (lf 1004417079266902084) (lf 16846119099) (lf 16846119099))) (node (node (lf 86322065875085) (lf 11544059948) (lf 9003056050843736145988) (lf 86322065875085)) (node (lf 12027664488512300269574) (lf 16107044904) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7852630117) (lf 1004423672310235144) (lf 7852630117) (lf 7852630117)) (node (lf 8658067553) (lf 1062968272133914712) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9740061023700435124228) (lf 3522871) (lf 115458653700116) (lf 9740061023700435124228)) (node (lf 95668720124038) (lf 963883580894396494) (lf 95668720124038) (lf 95668720124038)) (node (lf 15101206735) (lf 11677630510) (lf 15101206735) (lf 15101206735)) (node (lf 139104396091565) (lf 1004417077253636134) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13892706443) (lf 3342685) (lf 8560226090190170095654) (lf 13892706443)) (node (lf 1071961176664260774) (lf 981863889644290064) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8191327264458147414166) (lf 8265069188806141919290) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13724936101522781798484) (lf 16375513183) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14429642899) (lf 89619861782544) (lf 120960372670546) (lf 14429642899)) (node (lf 68723839311925) (lf 8265069172313467502620) (lf 68723839311925) (lf 68723839311925)) (node (lf 778331) (lf 1008926169741606996) (lf 778331) (lf 778331)) (node (lf 114852675792886373586534460) (lf 1004418178912763974) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6936696433977169445004) (lf 10939269172) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12175328513094792527882) (lf 95669054717996) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7047274567) (lf 860285394758287372) (lf 7047274567) (lf 7047274567)) (node (lf 3260675) (lf 8707493781512778776584) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 9002677715489687502856) (lf 90117)) (node (lf 8117414157133615890572) (lf 5637693492) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15772377291) (lf 94562295382060) (lf 15772377291) (lf 15772377291)) (node (lf 108203214782563847118569510) (lf 882810539720867852) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1188972292932182020) (lf 3506491) (lf 134150351650836) (lf 1188972292932182020)) (node (lf 2751782921) (lf 117658683621460) (lf 2751782921) (lf 2751782921)) (node (lf 16175079633) (lf 1135002771931168814) (lf 16175079633) (lf 16175079633)) (node (lf 9298240007368016167084) (lf 1099000915765919782) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1187857) (lf 3473761) (lf 97867943788586) (lf 1187857)) (node (lf 32439284441139) (lf 9664364560) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332287348821) (lf 8265123232001670463546) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549875) (lf 882810542271004722) (lf 16980549875) (lf 16980549875))) (node (node (lf 1237129) (lf 927831143100301328) (lf 127557845188696) (lf 1237129)) (node (lf 68723570810925) (lf 1134992876326518812) (lf 68723570810925) (lf 68723570810925)) (node (lf 1827031) (lf 1135039055815114836) (lf 1827031) (lf 1827031)) (node (lf 139105067180221) (lf 1062958376529264710) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1204363) (lf 3522833) (lf 127552476479496) (lf 1204363)) (node (lf 1269911) (lf 119857706909750) (lf 1269911) (lf 1269911)) (node (lf 14027366541) (lf 8264979109117012951084) (lf 14027366541) (lf 14027366541)) (node (lf 13282160193960349040680) (lf 1062972117002059788) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11476885643) (lf 3162439) (lf 9002893894868871446548) (lf 11476885643)) (node (lf 10994736881380184383498) (lf 1008926174237950042) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 102158438020456222074355730) (lf 14362001460) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8855513644349823500462) (lf 1004421475568648234) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7674566190327676371080) (lf 3195245) (lf 111062620389426) (lf 7674566190327676371080)) (node (lf 7852171285) (lf 9298239956233342550032) (lf 7852171285) (lf 7852171285)) (node (lf 104575551798932480008470554) (lf 1135024762163740736) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2023657) (lf 1062972119552196658) (lf 2023657) (lf 2023657))) (node (node (lf 6107144219) (lf 13087506460) (lf 7305793462074738245692) (lf 6107144219)) (node (lf 516143) (lf 1008900880973791272) (lf 516143) (lf 516143)) (node (lf 843877) (lf 1004379691844468744) (lf 843877) (lf 843877)) (node (lf 9445872510601273245884) (lf 1062960575552520266) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 565253) (lf 3522847) (lf 9002677717688710758412) (lf 565253)) (node (lf 1319069) (lf 113260637044800) (lf 1319069) (lf 1319069)) (node (lf 100948774286038799349235726) (lf 8265069181109560524844) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846266603) (lf 1004411578487455764) (lf 16846266603) (lf 16846266603))) (node (node (lf 95117487743115) (lf 3539279) (lf 6936741474914936373286) (lf 95117487743115)) (node (lf 59926403964941) (lf 9664004112) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135158341) (lf 1080987063388209204) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153054011731837160) (lf 14966882372) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161191059) (lf 3342709) (lf 134153036005436) (lf 14161191059)) (node (lf 103916399648923) (lf 10469408796) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810525) (lf 16912449620) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 1004423675799896124) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237069837) (lf 1335336) (lf 9003002003250161090620) (lf 51129237069837)) (node (lf 1613893) (lf 12482723880) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 891817738707189768) (lf 1990891) (lf 1990891)) (node (lf 2056431) (lf 1099000918584492112) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208302727) (lf 3391789) (lf 6936723450620822208532) (lf 11208302727)) (node (lf 1315106069726691332) (lf 14631067738) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 8781650092566125297806) (lf 837765192095268910) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788193594314407980) (lf 1062972117538930708) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 3154255887) (lf 3227993) (lf 7231970444888118886438) (lf 3154255887)) (node (lf 1433647) (lf 927820693310439440) (lf 1433647) (lf 1433647)) (node (lf 65426915254343) (lf 102260219052090) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662515) (lf 14967046232) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840616371454885892) (lf 3539327) (lf 120959835799626) (lf 83418980840616371454885892)) (node (lf 35738222026797) (lf 1134992876326354972) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709890977949) (lf 8043744299713359953998) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727732019293) (lf 990899676537126980) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 121508719730843) (lf 963864889196724268) (lf 9002984000946279481426) (lf 121508719730843)) (node (lf 118211393151111) (lf 119852807913512) (lf 118211393151111) (lf 118211393151111)) (node (lf 827461) (lf 1098983321566609416) (lf 827461) (lf 827461)) (node (lf 2105597) (lf 1062970465587028060) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 155655) (lf 3326217) (lf 7969741112153366380552) (lf 155655)) (node (lf 221207) (lf 123156241842228) (lf 221207) (lf 221207)) (node (lf 14027415749) (lf 981879282806980652) (lf 14027415749) (lf 14027415749)) (node (lf 15638257831) (lf 909804096918732812) (lf 15638257831) (lf 15638257831))) (node (node (lf 1138699) (lf 3408193) (lf 7969795161945964691476) (lf 1138699)) (node (lf 1333122667058085896) (lf 123156241842260) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1080987069898670224) (lf 5637586996) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7584211023) (lf 860285396771553322) (lf 7584211023) (lf 7584211023))) (node (node (lf 10035389073414974177288) (lf 3162467) (lf 111062083518506) (lf 10035389073414974177288)) (node (lf 11289920815357093109778) (lf 138548129792016) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 189122443157590) (lf 14362001472) (lf 189122443157590) (lf 189122443157590)) (node (lf 7986896983) (lf 1004411580500721714) (lf 7986896983) (lf 7986896983))) (node (node (lf 14563942549) (lf 981874338628845584) (lf 129757136912476) (lf 14563942549)) (node (lf 139100906021037) (lf 8855446047466539712540) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332555800609) (lf 9298167937122211463254) (lf 53332555800609) (lf 53332555800609)) (node (lf 141304224719037) (lf 1099000917913403462) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1597587) (lf 3277077) (lf 7969840191345168711688) (lf 1597587)) (node (lf 1237135) (lf 12483584058) (lf 1237135) (lf 1237135)) (node (lf 15906611397) (lf 94563637657644) (lf 15906611397) (lf 15906611397)) (node (lf 16175145191) (lf 765693306889125908) (lf 16175145191) (lf 16175145191))) (node (node (lf 1155085) (lf 3293511) (lf 9002947938064399990804) (lf 1155085)) (node (lf 102815948431499) (lf 1135030262339436640) (lf 102815948431499) (lf 102815948431499)) (node (lf 1089990970954113218) (lf 16912449588) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13577380161132323242088) (lf 1044928579018416170) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 936836693155217544) (lf 3285391) (lf 127555295051826) (lf 936836693155217544)) (node (lf 65424633258007) (lf 774704901304713244) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003542139091) (lf 1135030259721961536) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105589) (lf 882808887433527356) (lf 2105589) (lf 2105589))) (node (node (lf 6107389979) (lf 107212853379100) (lf 8117450201319434911804) (lf 6107389979)) (node (lf 1441222253865320508) (lf 11677319208) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 942183) (lf 860280996443275272) (lf 942183) (lf 942183)) (node (lf 1007735) (lf 1099000918181838922) (lf 1007735) (lf 1007735)))) (node (node (node (lf 10000375941) (lf 3260709) (lf 7674611223571009454092) (lf 10000375941)) (node (lf 1843361) (lf 117658683621440) (lf 1843361) (lf 1843361)) (node (lf 114912858300615) (lf 1008900880974118956) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943787) (lf 936830092729516052) (lf 16040943787) (lf 16040943787))) (node (node (lf 11610988683) (lf 3260753) (lf 107763280150566) (lf 11610988683)) (node (lf 59927477723149) (lf 1080943082922639376) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327672078421) (lf 5637668918) (lf 64327672078421) (lf 64327672078421)) (node (lf 1153054011597586640) (lf 13557555274) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 14161240211) (lf 3219847) (lf 118760409858116) (lf 14161240211)) (node (lf 138001394393243) (lf 85766202376220) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718605909) (lf 138552827412566) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599019) (lf 1062952873400983612) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569869) (lf 123156241842216) (lf 8707809066472044118084) (lf 51131384569869)) (node (lf 11953940565910645915652) (lf 123151745286184) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990819) (lf 936853734980976648) (lf 1990819) (lf 1990819)) (node (lf 2023647) (lf 1004423677276291154) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11208417415) (lf 3457327) (lf 93468420816916) (lf 11208417415)) (node (lf 30239724216359) (lf 16107462768) (lf 30239724216359) (lf 30239724216359)) (node (lf 62128917192783) (lf 1135002771930906670) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177963) (lf 12819152934) (lf 16175177963) (lf 16175177963))) (node (node (lf 5301723143) (lf 3391835) (lf 8560136018197622521894) (lf 5301723143)) (node (lf 11142328850567594852366) (lf 9664118800) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 103367511432038939215151174) (lf 113262180548666) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16846315699) (lf 15570821224) (lf 16846315699) (lf 16846315699))) (node (node (lf 85771907383428) (lf 117658683621443) (lf 115462680232016) (lf 85771907383428)) (node (lf 33539064504349) (lf 119857237147676) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980386013) (lf 8265123242996786741326) (lf 16980386013) (lf 16980386013)) (node (lf 68727329235005) (lf 1062972120760156228) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914654638221) (lf 1008913530458210348) (lf 9003074076237361938520) (lf 103914654638221)) (node (lf 1035945575395639430) (lf 1080981565829988392) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443613413) (lf 1004393985764278284) (lf 16443613413) (lf 16443613413)) (node (lf 2105569) (lf 1099005865245966440) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 103363220307976) (lf 1138821)) (node (lf 778263) (lf 102265520603190) (lf 778263) (lf 778263)) (node (lf 14832722117) (lf 94562295398444) (lf 14832722117) (lf 14832722117)) (node (lf 16577781927) (lf 945832893937762316) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033517067) (lf 3522881) (lf 7674692292762348781588) (lf 5033517067)) (node (lf 58827026571307) (lf 138549404860500) (lf 58827026571307) (lf 58827026571307)) (node (lf 50033483997203) (lf 1008908577555300404) (lf 50033483997203) (lf 50033483997203)) (node (lf 16175194343) (lf 891817740988891178) (lf 16175194343) (lf 16175194343))) (node (node (lf 79724190736521) (lf 3424615) (lf 120957688315946) (lf 79724190736521)) (node (lf 133052920774802) (lf 963849490866536464) (lf 133052920774802) (lf 133052920774802)) (node (lf 1777879) (lf 16912449600) (lf 1777879) (lf 1777879)) (node (lf 2023655) (lf 1004418177570586674) (lf 2023655) (lf 2023655))) (node (node (lf 1319049) (lf 89620666974236) (lf 134156257230956) (lf 1319049)) (node (lf 138551150198956) (lf 94561624227880) (lf 138551150198956) (lf 138551150198956)) (node (lf 106390194929471083827036192) (lf 105013293342740) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 139104664527037) (lf 945866978798223434) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1409359877) (lf 3391773) (lf 9002893888271801679880) (lf 1409359877)) (node (lf 1826959) (lf 963872585778118714) (lf 1826959) (lf 1826959)) (node (lf 1062970472298791108) (lf 113261241024556) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 7449976939) (lf 860285395295158292) (lf 7449976939) (lf 7449976939))) (node (node (lf 24740957921293) (lf 3244363) (lf 9002956945263654748180) (lf 24740957921293)) (node (lf 8633859947400709554314) (lf 702640711002193936) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8929206034056095482002) (lf 1080977167783411764) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13577380161132188991568) (lf 1099000916034355242) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 5570207763) (lf 3482023) (lf 108864268189756) (lf 5570207763)) (node (lf 1531963) (lf 8264916049926136627228) (lf 1531963) (lf 1531963)) (node (lf 138003542139035) (lf 119860592590926) (lf 138003542139035) (lf 138003542139035)) (node (lf 17248887001) (lf 1004413780195098684) (lf 17248887001) (lf 17248887001))) (node (node (lf 14698127515) (lf 1008913529384468508) (lf 9002947960054632546364) (lf 14698127515)) (node (lf 565315) (lf 102258474123304) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 14966390792) (lf 1925349) (lf 1925349)) (node (lf 909407) (lf 1004421478118785104) (lf 909407) (lf 909407)))) (node (node (node (lf 1105927) (lf 3227943) (lf 114358605185036) (lf 1105927)) (node (lf 1466531) (lf 138549404860480) (lf 1466531) (lf 1466531)) (node (lf 114912858267791) (lf 8265105209906579554348) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224444023324234301610) (lf 972858889748545556) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10537279629) (lf 3195219) (lf 115459861659686) (lf 10537279629)) (node (lf 130303739125901) (lf 94567664025616) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327403610133) (lf 15033172022) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679219) (lf 13960208464) (lf 7852679219) (lf 7852679219))) (node (node (lf 29139004465171) (lf 3473789) (lf 134153572876356) (lf 29139004465171)) (node (lf 138001260044443) (lf 102265050841116) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555767837) (lf 131956428636256) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846315707) (lf 909834883244310596) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280076) (lf 94568939175980) (lf 9002983993249698086980) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 14362001448) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 972852292678778888) (lf 7852597349) (lf 7852597349)) (node (lf 9445859000902036996286) (lf 1099000918718709842) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1122313) (lf 3391797) (lf 108861583835156) (lf 1122313)) (node (lf 56628540203047) (lf 16913031292) (lf 56628540203047) (lf 56628540203047)) (node (lf 1513271053890756686) (lf 11677466670) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16175177957) (lf 1004410480183771174) (lf 16175177957) (lf 16175177957))) (node (node (lf 11745239183) (lf 3244381) (lf 8707745999584586399782) (lf 11745239183)) (node (lf 131403384971407) (lf 837748701165731856) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804250415315) (lf 138550948364346) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329415253) (lf 15838576735) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1237139) (lf 89619861667856) (lf 129756331606096) (lf 1237139)) (node (lf 68723570860061) (lf 927827290783072284) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232520860) (lf 981902372551442516) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672658288700) (lf 909835982755938374) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572181645) (lf 13087653934) (lf 121506572181645) (lf 121506572181645)) (node (lf 50033081278475) (lf 1135039055815114792) (lf 50033081278475) (lf 50033081278475)) (node (lf 1892455) (lf 12818939916) (lf 1892455) (lf 1892455)) (node (lf 3195139) (lf 76974940848136) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138823) (lf 3375377) (lf 114358336749576) (lf 1138823)) (node (lf 1319063) (lf 113260637044790) (lf 1319063) (lf 1319063)) (node (lf 14832722061) (lf 837764092986343468) (lf 14832722061) (lf 14832722061)) (node (lf 62129454243881) (lf 990868890211549196) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11476770955) (lf 3227973) (lf 7748515297854340235284) (lf 11476770955)) (node (lf 58827831894059) (lf 1008923977362178134) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438020456222141603906) (lf 119852807749684) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040943791) (lf 936853737262678058) (lf 16040943791) (lf 16040943791))) (node (node (lf 114908697043081) (lf 3211625) (lf 8117414162626811232298) (lf 114908697043081)) (node (lf 7852171315) (lf 1134986279256752144) (lf 7852171315) (lf 7852171315)) (node (lf 67626206978131) (lf 119852807913536) (lf 67626206978131) (lf 67626206978131)) (node (lf 16577896681) (lf 1044940128856637490) (lf 16577896681) (lf 16577896681))) (node (node (lf 1269787) (lf 89620667088924) (lf 9002947954557074407474) (lf 1269787)) (node (lf 138551150084252) (lf 927836086473162792) (lf 138551150084252) (lf 138551150084252)) (node (lf 8302034753247350751392) (lf 127556167467103) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 9445872513900345131196) (lf 1004421477716131914) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 106501) (lf 3359007) (lf 9003056017858387312648) (lf 106501)) (node (lf 6509830173) (lf 1135009371618508858) (lf 6509830173) (lf 6509830173)) (node (lf 1062970471896088716) (lf 123156845821996) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7449960523) (lf 1004406080929234964) (lf 7449960523) (lf 7449960523))) (node (node (lf 9887652997286160605194) (lf 3359055) (lf 9002983966861419020308) (lf 9887652997286160605194)) (node (lf 4094009387) (lf 8855139796094808195088) (lf 4094009387) (lf 4094009387)) (node (lf 48933972369429) (lf 138546787287092) (lf 48933972369429) (lf 48933972369429)) (node (lf 141303419347177) (lf 12617244732) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 82814444134824463330082835) (lf 3178869) (lf 118759872987196) (lf 82814444134824463330082835)) (node (lf 94902964506261946789871642) (lf 783712102706954268) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8191345281055680184474) (lf 14362001492) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153056760913527000) (lf 972880879981101116) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 14698111115) (lf 10939170856) (lf 8707836083671761879100) (lf 14698111115)) (node (lf 1614019) (lf 117653515960360) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 1004406080123928584) (lf 1925351) (lf 1925351)) (node (lf 2105583) (lf 1044949469739343952) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2617434119) (lf 3162411) (lf 127552744914956) (lf 2617434119)) (node (lf 3557138437) (lf 1335380) (lf 3557138437) (lf 3557138437)) (node (lf 131405532717199) (lf 8855419034664868462636) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727060930661) (lf 1044940126843371540) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11611119757) (lf 3408215) (lf 129753513033766) (lf 11611119757)) (node (lf 129753983303820) (lf 8264916043329066860560) (lf 129753983303820) (lf 129753983303820)) (node (lf 64327135043605) (lf 138546787287094) (lf 64327135043605) (lf 64327135043605)) (node (lf 111830139851395719213236274) (lf 14093639762) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10182836931262867980292) (lf 3383707) (lf 127556637229126) (lf 10182836931262867980292)) (node (lf 9224227824150619963546) (lf 10469507100) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12839366271999406669852) (lf 981897974504915022) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9298289549712696230074) (lf 945863680263340100) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914386186389) (lf 13087637548) (lf 9003074065242245660740) (lf 103914386186389)) (node (lf 12027736546106338197510) (lf 16912449576) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315693637) (lf 1044909887320743944) (lf 7315693637) (lf 7315693637)) (node (lf 8658067521) (lf 1062968266563772504) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1188959098322862084) (lf 3359035) (lf 118757188632596) (lf 1188959098322862084)) (node (lf 126455515504802) (lf 981897979403911246) (lf 126455515504802) (lf 126455515504802)) (node (lf 16174948559) (lf 117659421818926) (lf 16174948559) (lf 16174948559)) (node (lf 16175177901) (lf 1004418176765280294) (lf 16175177901) (lf 16175177901))) (node (node (lf 11745222791) (lf 3318163) (lf 9002956955159259398182) (lf 11745222791)) (node (lf 1071961176664260750) (lf 1008885487811166224) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061571222) (lf 981886979388637242) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724936101522781667380) (lf 16376389748) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 14429642887) (lf 837759150552727568) (lf 127557442535506) (lf 14429642887)) (node (lf 35738221912093) (lf 963856087936303132) (lf 35738221912093) (lf 35738221912093)) (node (lf 778327) (lf 1080983764853276756) (lf 778327) (lf 778327)) (node (lf 139105067245805) (lf 1004421477447696454) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8117288054694580748428) (lf 1335348) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12175328519691862294538) (lf 783720898799976492) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7047274535) (lf 801717705861644300) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 81372987424776) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155653) (lf 3178761) (lf 91268592222216) (lf 155653)) (node (lf 270363) (lf 13086916660) (lf 270363) (lf 270363)) (node (lf 14698504331) (lf 11543150636) (lf 14698504331) (lf 14698504331)) (node (lf 16040927463) (lf 882782499154460684) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731907719) (lf 3522875) (lf 6936777493816350752788) (lf 9731907719)) (node (lf 7046766631) (lf 117660831105108) (lf 7046766631) (lf 7046766631)) (node (lf 15101206673) (lf 102258474139700) (lf 15101206673) (lf 15101206673)) (node (lf 1957999) (lf 12819185706) (lf 1957999) (lf 1957999))) (node (node (lf 18143082815497) (lf 3490145) (lf 103365502009386) (lf 18143082815497)) (node (lf 63225878470707) (lf 119856431841296) (lf 63225878470707) (lf 63225878470707)) (node (lf 1549291054346977364) (lf 9298167921729048674362) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16980549861) (lf 882803389875388466) (lf 16980549861) (lf 16980549861))) (node (node (lf 1777815) (lf 89619862028304) (lf 129756868477016) (lf 1777815)) (node (lf 68723570810909) (lf 8265105201110486532124) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827023) (lf 8265123247394833252438) (lf 1827023) (lf 1827023)) (node (lf 139105067049149) (lf 1062958370959122502) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1335435) (lf 3424531) (lf 129751499767816) (lf 1335435)) (node (lf 1269903) (lf 131952334995510) (lf 1269903) (lf 1269903)) (node (lf 15906611409) (lf 9297996777246626889772) (lf 15906611409) (lf 15906611409)) (node (lf 1621353597059760168) (lf 1099000914021089292) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 13624369291) (lf 3211591) (lf 7969885233938512265236) (lf 13624369291)) (node (lf 102816082665643) (lf 1080983768276009050) (lf 102816082665643) (lf 102816082665643)) (node (lf 133605361377491) (lf 14630469684) (lf 133605361377491) (lf 133605361377491)) (node (lf 1974385) (lf 990896932791222314) (lf 1974385) (lf 1974385))) (node (node (lf 936828446616682632) (lf 3244397) (lf 114361155321906) (lf 936828446616682632)) (node (lf 11363716799950764785684) (lf 774704900767809564) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 104576584825608357357961242) (lf 1008926169741606976) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023641) (lf 1098983324385181746) (lf 2023641) (lf 2023641))) (node (node (lf 3959644179) (lf 927831143905607708) (lf 7674728343549600366652) (lf 3959644179)) (node (lf 1564859) (lf 1080958476085461032) (lf 1564859) (lf 1564859)) (node (lf 876645) (lf 666607518017028104) (lf 876645) (lf 876645)) (node (lf 1056891) (lf 1062960569982378058) (lf 1056891) (lf 1056891)))) (node (node (node (lf 9463472261) (lf 3178789) (lf 91268860657676) (lf 9463472261)) (node (lf 10805813393) (lf 10939433024) (lf 10805813393) (lf 10805813393)) (node (lf 100949364644900102929465358) (lf 8855364991469339918380) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726091) (lf 909832138022010900) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731940491) (lf 3178833) (lf 8707628905994274553894) (lf 9731940491)) (node (lf 4094009357) (lf 927820693310341136) (lf 4094009357) (lf 4094009357)) (node (lf 46734814781461) (lf 1135030259721961524) (lf 46734814781461) (lf 46734814781461)) (node (lf 1085498367919587536) (lf 13289119814) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013723795) (lf 3252619) (lf 108864805060676) (lf 12013723795)) (node (lf 138001394393267) (lf 85767544537116) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555817045) (lf 119861129461846) (lf 53332555817045) (lf 53332555817045)) (node (lf 8255332443) (lf 1044940129527726140) (lf 8255332443) (lf 8255332443))) (node (node (lf 33537050976269) (lf 1597480) (lf 7969903274725300846660) (lf 33537050976269)) (node (lf 1459221260487139394) (lf 524328) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1925315) (lf 891787499385962504) (lf 1925315) (lf 1925315)) (node (lf 2056415) (lf 972892974609006674) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13355786375) (lf 3359023) (lf 7231871355800711905300) (lf 13355786375)) (node (lf 1315106070263562244) (lf 14631329882) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 8781650092566125265038) (lf 95661807009838) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429788191944845590572) (lf 1098983322371915796) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5301739535) (lf 3277145) (lf 7453331373773036159014) (lf 5301739535)) (node (lf 61026049810471) (lf 79170474770448) (lf 61026049810471) (lf 61026049810471)) (node (lf 48934106488855) (lf 981886979388473402) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880275) (lf 14765514844) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981059645553156100) (lf 10939293736) (lf 127556905664586) (lf 10182981059645553156100)) (node (lf 35738222026781) (lf 113260167282716) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980353243) (lf 8265105228598277226574) (lf 16980353243) (lf 16980353243)) (node (lf 70926889558109) (lf 1004423676336767044) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 88521223348365) (lf 981879287706239020) (lf 9003002015344788996178) (lf 88521223348365)) (node (lf 1035945575865442498) (lf 123151745450024) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906709733) (lf 1099000913752653832) (lf 15906709733) (lf 15906709733)) (node (lf 17249050865) (lf 1062972122370768988) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 155659) (lf 3440907) (lf 9002758780282980319240) (lf 155659)) (node (lf 221199) (lf 123158389325876) (lf 221199) (lf 221199)) (node (lf 14832771275) (lf 1008900880973856812) (lf 14832771275) (lf 14832771275)) (node (lf 16040911047) (lf 1004413776973873164) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885787659) (lf 3440961) (lf 8560090972305744085012) (lf 2885787659)) (node (lf 1400875) (lf 123158389325908) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 138546787041332) (lf 1728595) (lf 1728595)) (node (lf 7584210991) (lf 846770194809847850) (lf 7584210991) (lf 7584210991))) (node (node (lf 10035389081661512728588) (lf 3228003) (lf 114360618450986) (lf 10035389081661512728588)) (node (lf 133603213598867) (lf 927820693713305616) (lf 133603213598867) (lf 133603213598867)) (node (lf 189122443157588) (lf 14630469696) (lf 189122443157588) (lf 189122443157588)) (node (lf 7986896951) (lf 909832140035276850) (lf 7986896951) (lf 7986896951))) (node (node (lf 1220745) (lf 1008895936393117712) (lf 134155183489116) (lf 1220745)) (node (lf 139100906021021) (lf 9298167905236374257692) (lf 139100906021021) (lf 139100906021021)) (node (lf 106389051217826615441096736) (lf 8855446081551400173658) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 141304224653501) (lf 936859785985917002) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 7158066364012550996100) (lf 3293461) (lf 8117414143935113560072) (lf 7158066364012550996100)) (node (lf 1564823) (lf 927843788759089210) (lf 1564823) (lf 1564823)) (node (lf 14832672909) (lf 981879282807078956) (lf 14832672909) (lf 14832672909)) (node (lf 16175145189) (lf 12819005460) (lf 16175145189) (lf 16175145189))) (node (node (lf 15944059559947) (lf 3342663) (lf 7969939277134040809492) (lf 15944059559947)) (node (lf 129205167038635) (lf 1135030264486920288) (lf 129205167038635) (lf 129205167038635)) (node (lf 981902380672499858) (lf 113255335444532) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13577312605488510992464) (lf 1062942977796333610) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1204243) (lf 3375473) (lf 129754318340146) (lf 1204243)) (node (lf 65424633159703) (lf 94568469331996) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733439131) (lf 1135039055815114816) (lf 121510733439131) (lf 121510733439131)) (node (lf 16443580633) (lf 1004410481660166204) (lf 16443580633) (lf 16443580633))) (node (node (lf 10537361555) (lf 963859940924637212) (lf 9002893916859104002108) (lf 10537361555)) (node (lf 11806492703664705601568) (lf 95663149137960) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942187) (lf 9127321608) (lf 942187) (lf 942187)) (node (lf 1007727) (lf 945870277333106768) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13221601413) (lf 3309861) (lf 97865930522636) (lf 13221601413)) (node (lf 15100813457) (lf 119857706909760) (lf 15100813457) (lf 15100813457)) (node (lf 131405666967755) (lf 1080958476085788716) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250187) (lf 1004417076045676564) (lf 16846250187) (lf 16846250187))) (node (node (lf 95117487743109) (lf 3293521) (lf 108862791794726) (lf 95117487743109)) (node (lf 11068532865973856059404) (lf 1134986279256391696) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 51133264076821) (lf 138546787123254) (lf 51133264076821) (lf 51133264076821)) (node (lf 1990771) (lf 13556768842) (lf 1990771) (lf 1990771))) (node (node (lf 14161436819) (lf 3375485) (lf 120959433146436) (lf 14161436819)) (node (lf 102816351084699) (lf 85767544553500) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398294557) (lf 123159932829786) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599003) (lf 891820491177246788) (lf 16980599003) (lf 16980599003))) (node (node (lf 85835946946058649289785356) (lf 131952334995496) (lf 9002956971651933814852) (lf 85835946946058649289785356)) (node (lf 11953940565910645915652) (lf 131948912050216) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8929278100447367282850) (lf 936823495659749384) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2023615) (lf 1044950569250971730) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13355901063) (lf 3506479) (lf 97866467393556) (lf 13355901063)) (node (lf 30239321546759) (lf 16107724912) (lf 30239321546759) (lf 30239321546759)) (node (lf 53331750412305) (lf 11677384750) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980484331) (lf 14966636582) (lf 16980484331) (lf 16980484331))) (node (node (lf 5301985295) (lf 3490139) (lf 8707709970787567370278) (lf 5301985295)) (node (lf 11142328850567594819598) (lf 79170474786832) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103366625961301253300994070) (lf 12482936890) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16309182643) (lf 15570108511) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 119857706909763) (lf 118761215164496) (lf 1237015)) (node (lf 68723570860085) (lf 123155772080156) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101304989) (lf 9298140911126400680014) (lf 15101304989) (lf 15101304989)) (node (lf 68726792364093) (lf 1098986074036666436) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506840682637) (lf 1080958479508570156) (lf 121506840682637) (lf 121506840682637)) (node (lf 8486466157489704943750) (lf 1008926169741606952) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676933) (lf 860280996711710732) (lf 15906676933) (lf 15906676933)) (node (lf 17248952545) (lf 1099008064269221996) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1204357) (lf 3260685) (lf 107761266884616) (lf 1204357)) (node (lf 778255) (lf 10939269174) (lf 778255) (lf 778255)) (node (lf 15906463941) (lf 11543167020) (lf 15906463941) (lf 15906463941)) (node (lf 15503777959) (lf 1004418175020449804) (lf 15503777959) (lf 15503777959))) (node (node (lf 80396297311661228071944203) (lf 3547567) (lf 7748479269057321205780) (lf 80396297311661228071944203)) (node (lf 32438613270539) (lf 138551552344148) (lf 32438613270539) (lf 32438613270539)) (node (lf 63228026216531) (lf 1135009369000722484) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194319) (lf 909832139498405930) (lf 16175194319) (lf 16175194319))) (node (node (lf 114908697059469) (lf 3506535) (lf 127554758180906) (lf 114908697059469)) (node (lf 1089973376418857106) (lf 981863889644453904) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1843417) (lf 113255335444544) (lf 1843417) (lf 1843417)) (node (lf 2023639) (lf 972882534818578482) (lf 2023639) (lf 2023639))) (node (node (lf 1777825) (lf 774708756574732316) (lf 8117414167024857743410) (lf 1777825)) (node (lf 138551150198940) (lf 837764092583575592) (lf 138551150198940) (lf 138551150198940)) (node (lf 123709890961617) (lf 122607492390962) (lf 123709890961617) (lf 123709890961617)) (node (lf 139104664395965) (lf 1004418179181199434) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 73733) (lf 3473693) (lf 8560226073697495678984) (lf 73733)) (node (lf 8191210140627507527822) (lf 981886984287633466) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 990906280788394124) (lf 11543412780) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 8255283307) (lf 1004400583371014164) (lf 8255283307) (lf 8255283307))) (node (node (lf 80999653353768227677749252) (lf 3260747) (lf 8117540251321749930004) (lf 80999653353768227677749252)) (node (lf 8633913990596238000266) (lf 85771570872336) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51133264076883) (lf 119852807913524) (lf 51133264076883) (lf 51133264076883)) (node (lf 132507192107241) (lf 12819251250) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5570224147) (lf 3506545) (lf 111063291478076) (lf 5570224147)) (node (lf 33539064487979) (lf 9297933718055750565916) (lf 33539064487979) (lf 33539064487979)) (node (lf 120410684874907) (lf 123159127523406) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105577) (lf 1004417078730031164) (lf 2105577) (lf 2105577))) (node (node (lf 12550627475) (lf 1080953531236483100) (lf 7969939299124273365052) (lf 12550627475)) (node (lf 581699) (lf 4295393320) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 860285394489851912) (lf 1990885) (lf 1990885)) (node (lf 115457138689183988937637950) (lf 990906280049344592) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1543577607) (lf 3309863) (lf 115458116829196) (lf 1543577607)) (node (lf 3557138473) (lf 138546787147840) (lf 3557138473) (lf 3557138473)) (node (lf 131405666967695) (lf 8855401020266358947884) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941613) (lf 1004421474092253204) (lf 1941613) (lf 1941613))) (node (node (lf 11611021453) (lf 3227987) (lf 118758396592166) (lf 11611021453)) (node (lf 130304812884109) (lf 7600833256674315042832) (lf 130304812884109) (lf 130304812884109)) (node (lf 64327672045637) (lf 16912449590) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986896979) (lf 13959422032) (lf 7986896979) (lf 7986896979))) (node (node (lf 46732801122323) (lf 3506557) (lf 114362497499206) (lf 46732801122323)) (node (lf 7010609527555859234970) (lf 837755298235498524) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057693) (lf 138553498501216) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 1004413780731969604) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663780156267462668) (lf 837764099630121004) (lf 9003002007648207601732) (lf 85837127663780156267462668)) (node (lf 47834057990151) (lf 14630469672) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047258181) (lf 1004421473286946824) (lf 7047258181) (lf 7047258181)) (node (lf 2105473) (lf 990910671653404760) (lf 2105473) (lf 2105473)))) (node (node (node (lf 22541129293831) (lf 3359031) (lf 111060607123476) (lf 22541129293831)) (node (lf 10847144907794660253702) (lf 113260637093966) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1513262256791076880) (lf 1135002771931004974) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 132507057823917) (lf 909818390569893926) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13892722831) (lf 3277149) (lf 9002893904764476096550) (lf 13892722831)) (node (lf 131403384938639) (lf 9664200720) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116164807) (lf 927843783457488954) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329415221) (lf 15839518828) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1237127) (lf 774708755769425936) (lf 134154378182736) (lf 1237127)) (node (lf 35738221977645) (lf 7896134290838605381660) (lf 35738221977645) (lf 35738221977645)) (node (lf 1826911) (lf 1008923970718318676) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672121417788) (lf 936857586962661446) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121508719730837) (lf 107214061338670) (lf 121508719730837) (lf 121508719730837)) (node (lf 12175328519692063694914) (lf 783720896652492844) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449944167) (lf 9396019212) (lf 7449944167) (lf 7449944167)) (node (lf 3219847) (lf 7231754255613330292744) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 3408145) (lf 115457848393736) (lf 1204359)) (node (lf 1319055) (lf 10939433014) (lf 1319055) (lf 1319055)) (node (lf 15906463885) (lf 102266124582956) (lf 15906463885) (lf 15906463885)) (node (lf 62129454227497) (lf 1044912086343999500) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13624254603) (lf 3260741) (lf 7969876226739257507860) (lf 13624254603)) (node (lf 10994520702001000833034) (lf 1080981569252753494) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 102157552558725185994768402) (lf 123151745286196) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040911055) (lf 945860936517435434) (lf 16040911055) (lf 16040911055))) (node (node (lf 114909770817677) (lf 3309929) (lf 8707709972986590625834) (lf 114909770817677)) (node (lf 64324987412501) (lf 8265123208911926280208) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398278171) (lf 123151745450048) (lf 51133398278171) (lf 51133398278171)) (node (lf 16577896665) (lf 1044932977064927282) (lf 16577896665) (lf 16577896665))) (node (node (lf 1946378259) (lf 837759151358033948) (lf 9002983983354093436978) (lf 1946378259)) (node (lf 532543) (lf 94563637493800) (lf 532543) (lf 532543)) (node (lf 9445746397716005191840) (lf 129755190755423) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 9445872513900345000124) (lf 990902975072010314) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630618117) (lf 3408159) (lf 81373255860236) (lf 4630618117)) (node (lf 4362346513) (lf 1335360) (lf 4362346513) (lf 4362346513)) (node (lf 1062970472298741900) (lf 131952938975276) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 8255266891) (lf 882786897200971796) (lf 8255266891) (lf 8255266891))) (node (node (lf 9887652997285959254020) (lf 3408207) (lf 9003001981259928535060) (lf 9887652997285959254020)) (node (lf 3020251149) (lf 774698303698042896) (lf 3020251149) (lf 3020251149)) (node (lf 51132995625029) (lf 1008923970718318644) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507057856721) (lf 14966816828) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10134659219) (lf 3195253) (lf 120958896275516) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 85765531271196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675162) (lf 14630469716) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 1004421476776607804) (lf 2056315) (lf 2056315))) (node (node (lf 14698373275) (lf 10939187240) (lf 9002983988851651575868) (lf 14698373275)) (node (lf 1630403) (lf 119852807651368) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 882810539452432392) (lf 1990887) (lf 1990887)) (node (lf 2105567) (lf 1062963868517261392) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4765048839) (lf 3244331) (lf 129751768203276) (lf 4765048839)) (node (lf 6778429485) (lf 688195) (lf 6778429485) (lf 6778429485)) (node (lf 131405532684431) (lf 9298140892434703007788) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930605) (lf 1044916484390510612) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 6346382602072256233604) (lf 3424599) (lf 134151559610406) (lf 6346382602072256233604)) (node (lf 1062952877763674252) (lf 8855211853688846254096) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48934106587207) (lf 1008923970718318646) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577896691) (lf 14966997074) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981046450943836164) (lf 3408255) (lf 129755660517446) (lf 10182981046450943836164)) (node (lf 9224227823600260169882) (lf 85767544635420) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12839492374438441861148) (lf 1008919572671791182) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2072701) (lf 1004418178778546244) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230805) (lf 927836092177694764) (lf 9003002014245277368400) (lf 121506572230805)) (node (lf 12027736550504384708614) (lf 113255335444520) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 893029) (lf 1062954524547579912) (lf 893029) (lf 893029)) (node (lf 8657969249) (lf 1062972122102333528) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 9740061023700435124228) (lf 3391803) (lf 120956211920916) (lf 9740061023700435124228)) (node (lf 1035923583015338118) (lf 1008919577168183374) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448465) (lf 123156980039726) (lf 14027448465) (lf 14027448465)) (node (lf 16980484325) (lf 1004421475300212774) (lf 16980484325) (lf 16980484325))) (node (node (lf 13892706439) (lf 3375457) (lf 8560262118987189125158) (lf 13892706439)) (node (lf 1071961176664227982) (lf 1080943082922835984) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061472918) (lf 1008908577555513402) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724904574675183108148) (lf 860290894866645042) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10134659209) (lf 89619861864464) (lf 129756465823826) (lf 10134659209)) (node (lf 68723839311917) (lf 981870486714220572) (lf 68723839311917) (lf 68723839311917)) (node (lf 778319) (lf 1135026961187029076) (lf 778319) (lf 778319)) (node (lf 139105067245789) (lf 990900776048754758) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8117414157133615939732) (lf 1597492) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 99740291233317385788735498) (lf 8264925065921484406828) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986798663) (lf 1004400582834143244) (lf 7986798663) (lf 7986798663)) (node (lf 3293443) (lf 6567707497755597504520) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 548869) (lf 3211529) (lf 6936723444023752441864) (lf 548869)) (node (lf 270351) (lf 117658683621428) (lf 270351) (lf 270351)) (node (lf 129207314800843) (lf 927836086473228332) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577798375) (lf 1004410478438940684) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731907717) (lf 3350935) (lf 7231925398996240449556) (lf 9731907717)) (node (lf 57727112241161) (lf 119857706909780) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174948497) (lf 4295409716) (lf 16174948497) (lf 16174948497)) (node (lf 7584211051) (lf 11409285162) (lf 7584211051) (lf 7584211051))) (node (node (lf 44531361882121) (lf 3514795) (lf 107763548586026) (lf 44531361882121)) (node (lf 11289920815357227335731) (lf 123154966773776) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 1549291054346977364) (lf 13825065024) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 138554908754148) (lf 1004410480989077554) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10805747849) (lf 107212048072720) (lf 134154915053656) (lf 10805747849)) (node (lf 68723570745373) (lf 8265123215508996046876) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843297) (lf 9298140915524447191126) (lf 1843297) (lf 1843297)) (node (lf 141304224719085) (lf 1062972120894373958) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597579) (lf 3490067) (lf 134149546344456) (lf 1597579)) (node (lf 1564827) (lf 138549404860470) (lf 1564827) (lf 1564827)) (node (lf 14832771213) (lf 11543248940) (lf 14832771213) (lf 14832771213)) (node (lf 1621357445551800360) (lf 747678908379611156) (lf 1621357445551800360) (lf 1621357445551800360))) (node (node (lf 13624500363) (lf 3227975) (lf 7969903248337021779988) (lf 13624500363)) (node (lf 96218878664843) (lf 1135026963804553306) (lf 96218878664843) (lf 96218878664843)) (node (lf 120410953375891) (lf 15033172020) (lf 120410953375891) (lf 120410953375891)) (node (lf 62129856946257) (lf 990885382885965866) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 936836693155233932) (lf 3260781) (lf 118759201898546) (lf 936836693155233932)) (node (lf 30239992635415) (lf 10469310492) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357895706) (lf 1135026961187029056) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17248985321) (lf 1099000916571226162) (lf 17248985321) (lf 17248985321))) (node (node (lf 6107127827) (lf 89620667334684) (lf 7748515319844572790844) (lf 6107127827)) (node (lf 1564847) (lf 1135001672419213352) (lf 1564847) (lf 1564847)) (node (lf 942181) (lf 1004384089891045384) (lf 942181) (lf 942181)) (node (lf 1056879) (lf 1062972121162809418) (lf 1056879) (lf 1056879)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 93467883945996) (lf 10000343173)) (node (lf 15100813469) (lf 5637693504) (lf 15100813469) (lf 15100813469)) (node (lf 100949364644900102929432590) (lf 963864884029325356) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726059) (lf 909808494965243924) (lf 15906726059) (lf 15906726059))) (node (node (lf 95118293049483) (lf 3211601) (lf 97867675353126) (lf 95118293049483)) (node (lf 7315365933) (lf 79170474672144) (lf 7315365933) (lf 7315365933)) (node (lf 64327135158293) (lf 102260219002934) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153054011731837136) (lf 13288333382) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14161207443) (lf 3449251) (lf 114362363281476) (lf 14161207443)) (node (lf 103916399583387) (lf 1008892084880834588) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057755) (lf 123159664394326) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255135803) (lf 1044938474623066172) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129237020685) (lf 10939433000) (lf 7969939303522319876164) (lf 51129237020685)) (node (lf 1459212463387459588) (lf 5637668904) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1925283) (lf 909832137216704520) (lf 1925283) (lf 1925283)) (node (lf 2056383) (lf 1004421478253002834) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11208351879) (lf 3408175) (lf 7748380189865518874644) (lf 11208351879)) (node (lf 1315106070263595012) (lf 15033720928) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 8781650092016033906830) (lf 11677368366) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788193594314358828) (lf 1099000914557960212) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 3154239499) (lf 3293529) (lf 7969840207837843128358) (lf 3154239499)) (node (lf 11142112669538808283150) (lf 1008885487811067920) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 65426781003847) (lf 1008908577555349562) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880243) (lf 14764728412) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537312403) (lf 10939293760) (lf 129755928952906) (lf 10537312403)) (node (lf 68723839311931) (lf 10469670940) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832853149) (lf 8855401038958056620110) (lf 14832853149) (lf 14832853149)) (node (lf 68727329366109) (lf 1044942872669577284) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 103914654638229) (lf 981891932693938220) (lf 9003074072938827055186) (lf 103914654638229)) (node (lf 963883583311200390) (lf 131948912214056) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443580645) (lf 860268902083624972) (lf 16443580645) (lf 16443580645)) (node (lf 17249050849) (lf 1099000919389798492) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 9518817189505810874372) (lf 3178765) (lf 93467615510536) (lf 9518817189505810874372)) (node (lf 778267) (lf 131952334995508) (lf 778267) (lf 778267)) (node (lf 15906513099) (lf 1080958476085526572) (lf 15906513099) (lf 15906513099)) (node (lf 16040911015) (lf 936825694683004940) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033271307) (lf 3473729) (lf 9002812830075578630164) (lf 5033271307)) (node (lf 32438747504683) (lf 131952334995540) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033618231379) (lf 12482723892) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449731119) (lf 1004406082405629994) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035389081661512728584) (lf 3309923) (lf 115460130095146) (lf 10035389081661512728584)) (node (lf 102266595197074) (lf 8265069165716397735952) (lf 102266595197074) (lf 102266595197074)) (node (lf 15101272279) (lf 15033172032) (lf 15101272279) (lf 15101272279)) (node (lf 7986667575) (lf 1004413779524010034) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563844233) (lf 1080953530431176720) (lf 129757942218856) (lf 14563844233)) (node (lf 139100905906333) (lf 783720896249823272) (lf 139100905906333) (lf 139100905906333)) (node (lf 106390194929471084095537184) (lf 9298167939321234718810) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 141304224522429) (lf 936859779543466058) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1089541) (lf 3326229) (lf 8560136001704948105224) (lf 1089541)) (node (lf 1826967) (lf 102265520816186) (lf 1826967) (lf 1826967)) (node (lf 15906414733) (lf 1008900880973955116) (lf 15906414733) (lf 15906414733)) (node (lf 131957033582820) (lf 9932890132) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 24740152582155) (lf 3162443) (lf 8117513229723985657876) (lf 24740152582155)) (node (lf 6862972516324592599178) (lf 1135039058432458864) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1089988771729391762) (lf 981897974504865844) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13577380161132323242064) (lf 1062972119015325738) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1812111379) (lf 3408241) (lf 134152364916786) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 774704903452196892) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 138003542139083) (lf 13825114190) (lf 138003542139083) (lf 138003542139083)) (node (lf 2007273) (lf 891817742196850748) (lf 2007273) (lf 2007273))) (node (node (lf 10537361547) (lf 981874339434151964) (lf 7969903270327254335548) (lf 10537361547)) (node (lf 11806492703664705601568) (lf 1135002771930857512) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13060808272824844976194) (lf 12818907144) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 1007711) (lf 1004418179583852624) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13221666949) (lf 3326245) (lf 103363488743436) (lf 13221666949)) (node (lf 1368227) (lf 123156241842240) (lf 1368227) (lf 1368227)) (node (lf 114912858300559) (lf 1135001672419541036) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846250155) (lf 945837291984273428) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731940485) (lf 3342673) (lf 111061815083046) (lf 9731940485)) (node (lf 103915460059277) (lf 774698304234946576) (lf 103915460059277) (lf 103915460059277)) (node (lf 64327403610181) (lf 13825065014) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913395) (lf 14966931530) (lf 7986913395) (lf 7986913395))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 127556503011396) (lf 7748434236364146507923)) (node (lf 138001260109995) (lf 1134992876326273052) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718605853) (lf 131956025983066) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980598971) (lf 891820484734795844) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127537679366701088780) (lf 138549404860456) (lf 8117540277710028996676) (lf 85837127537679366701088780)) (node (lf 15369543813) (lf 13825065000) (lf 15369543813) (lf 15369543813)) (node (lf 1876069) (lf 945830694914506760) (lf 1876069) (lf 1876069)) (node (lf 1958111) (lf 1062964968028889170) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13356032135) (lf 3522863) (lf 103364025614356) (lf 13356032135)) (node (lf 56628540153895) (lf 16912769148) (lf 56628540153895) (lf 56628540153895)) (node (lf 62127843434513) (lf 95663149203502) (lf 62127843434513) (lf 62127843434513)) (node (lf 15906726061) (lf 1004400584578973734) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731956875) (lf 3539291) (lf 9002857875967457067046) (lf 9731956875)) (node (lf 96218744414351) (lf 837748699823554576) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151126) (lf 123157785346106) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9224480056519836713138) (lf 15571083368) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691175955) (lf 131952334995523) (lf 120960238452816) (lf 3691175955)) (node (lf 33539064438813) (lf 131951865233436) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218653) (lf 9298167932724164952142) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658419804) (lf 1099000917779185732) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121508719763613) (lf 1135001675037114412) (lf 121508719763613) (lf 121508719763613)) (node (lf 1663051) (lf 1080983764853276712) (lf 1663051) (lf 1663051)) (node (lf 16443547845) (lf 765688908842614796) (lf 16443547845) (lf 16443547845)) (node (lf 3162371) (lf 1099008066416705644) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 108860778528776) (lf 1335429)) (node (lf 86441664369572614215221262) (lf 1335350) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13624713357) (lf 94563637575724) (lf 13624713357) (lf 13624713357)) (node (lf 9076870068535266164902) (lf 972854491702034444) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597722763) (lf 3178821) (lf 7969840197942238478356) (lf 9597722763)) (node (lf 58827831877675) (lf 981902377450422358) (lf 58827831877675) (lf 58827831877675)) (node (lf 50033618214931) (lf 524340) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194287) (lf 909820589593149482) (lf 16175194287) (lf 16175194287))) (node (node (lf 114908697059465) (lf 3539303) (lf 129753781469226) (lf 114908697059465)) (node (lf 4094074931) (lf 1008885487811330064) (lf 4094074931) (lf 4094074931)) (node (lf 1794139) (lf 1135020364117164096) (lf 1794139) (lf 1794139)) (node (lf 16577880279) (lf 1004421476105519154) (lf 16577880279) (lf 16577880279))) (node (node (lf 1777801) (lf 878296495806578716) (lf 9002857882564526833714) (lf 1777801)) (node (lf 1135011022429847708) (lf 94562295316520) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 123709622460577) (lf 122608163479612) (lf 123709622460577) (lf 123709622460577)) (node (lf 139104127525053) (lf 972888583004946506) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630585349) (lf 3490077) (lf 9002956938666584981512) (lf 4630585349)) (node (lf 2214830097) (lf 1008908582051905594) (lf 2214830097) (lf 2214830097)) (node (lf 1062963874826322060) (lf 117659287601196) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7315742795) (lf 860290892853379092) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887580933094851559428) (lf 3293515) (lf 8560262109091584475156) (lf 9887580933094851559428)) (node (lf 8633913991695749628042) (lf 702640712344371216) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933972369477) (lf 123151745450036) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507192107217) (lf 14966734898) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5570256915) (lf 3539313) (lf 114361826410556) (lf 5570256915)) (node (lf 32439015923739) (lf 783712100559470620) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003407790235) (lf 131955220676686) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105561) (lf 1004418178241675324) (lf 2105561) (lf 2105561))) (node (node (lf 14698111123) (lf 1134996726765027356) (lf 9002956967253887303740) (lf 14698111123)) (node (lf 614467) (lf 426024) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 1004400582565707784) (lf 1876163) (lf 1876163)) (node (lf 2105595) (lf 990906273606893648) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2617319431) (lf 3326247) (lf 118756651761676) (lf 2617319431)) (node (lf 3557105669) (lf 13825761358) (lf 3557105669) (lf 3557105669)) (node (lf 131405532717255) (lf 9298122878036193493036) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727060930667) (lf 990873288258060308) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 95118293049477) (lf 3277139) (lf 120957419880486) (lf 95118293049477)) (node (lf 103365704237196) (lf 774698306382430224) (lf 103365704237196) (lf 103365704237196)) (node (lf 51132995510293) (lf 119852807913526) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986896947) (lf 14966980688) (lf 7986896947) (lf 7986896947))) (node (node (lf 29139004465157) (lf 3539325) (lf 118760544075846) (lf 29139004465157)) (node (lf 9224227824150620029098) (lf 8264979100320919928860) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718556701) (lf 138554572243056) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250171) (lf 936856481008582724) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736230924) (lf 94568939257900) (lf 8707908145663846449220) (lf 85837127663781805736230924)) (node (lf 12027736550504854511682) (lf 15033172008) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 860261) (lf 990866691188293640) (lf 860261) (lf 860261)) (node (lf 8658067569) (lf 1004423677678944344) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 22541129293829) (lf 3424567) (lf 114359142055956) (lf 22541129293829)) (node (lf 10847144912192706764806) (lf 113262784577614) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1513271052884099088) (lf 113261375242286) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16980517101) (lf 1004413778718703654) (lf 16980517101) (lf 16980517101))) (node (node (lf 11745222795) (lf 3293533) (lf 8707773021182350671910) (lf 11745222795)) (node (lf 855780147877691534) (lf 79170474868752) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798002144061571270) (lf 7896134307331279798330) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329169461) (lf 16376127604) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1761431) (lf 89619861766160) (lf 118761349382226) (lf 1761431)) (node (lf 35738221977629) (lf 8043708243428550230044) (lf 35738221977629) (lf 35738221977629)) (node (lf 794719) (lf 1135024762163740756) (lf 794719) (lf 794719)) (node (lf 114852565098911132447113276) (lf 936857580520210502) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 121508719730829) (lf 102265520603188) (lf 121508719730829) (lf 121508719730829)) (node (lf 12175256455500754599946) (lf 783720897457799212) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986815079) (lf 14966423564) (lf 7986815079) (lf 7986815079)) (node (lf 3227907) (lf 7453115184498247565320) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335431) (lf 3457297) (lf 118756383326216) (lf 1335431)) (node (lf 1564833) (lf 13086916662) (lf 1564833) (lf 1564833)) (node (lf 14832771269) (lf 837764094328520748) (lf 14832771269) (lf 14832771269)) (node (lf 1621357445551800420) (lf 1062954524816015372) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 11476787339) (lf 3293509) (lf 8117450179329202356244) (lf 11476787339)) (node (lf 10994736881380318609451) (lf 1135024764781297750) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 102158438002440724053245970) (lf 13825065012) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040911023) (lf 1004418177033715754) (lf 16040911023) (lf 16040911023))) (node (node (lf 114909770817673) (lf 3342697) (lf 103366038880306) (lf 114909770817673)) (node (lf 4094074901) (lf 9298140877041540218896) (lf 4094074901) (lf 4094074901)) (node (lf 67626206978123) (lf 138546787287104) (lf 67626206978123) (lf 67626206978123)) (node (lf 2023669) (lf 1062954527366152242) (lf 2023669) (lf 2023669))) (node (node (lf 1946378251) (lf 89620667170844) (lf 9003001997752602951730) (lf 1946378251)) (node (lf 516155) (lf 963864884028997672) (lf 516155) (lf 516155)) (node (lf 9445746397716005126304) (lf 860264503768612872) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 9445872513899808129212) (lf 1004423676739420234) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 172037) (lf 3473695) (lf 6567707499954620760076) (lf 172037)) (node (lf 6509830161) (lf 548928) (lf 6509830161) (lf 6509830161)) (node (lf 1695823) (lf 138550008840236) (lf 1695823) (lf 1695823)) (node (lf 7181262891) (lf 1004410478975811604) (lf 7181262891) (lf 7181262891))) (node (node (lf 9887652997286160605188) (lf 3457359) (lf 9003056024455457079316) (lf 9887652997286160605188)) (node (lf 7315234859) (lf 79168327188496) (lf 7315234859) (lf 7315234859)) (node (lf 64327672045651) (lf 1008926169741606964) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303419347153) (lf 13154902084) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10403094675) (lf 3277173) (lf 127555966140476) (lf 10403094675)) (node (lf 94905178124558541550600218) (lf 837755296490618908) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029609626) (lf 15033172052) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615731) (lf 990896933999181884) (lf 8389615731) (lf 8389615731))) (node (node (lf 8043618171440365453450) (lf 102265520603176) (lf 8560280145480326545468) (lf 8043618171440365453450)) (node (lf 1663171) (lf 123151745187880) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 882780300131205128) (lf 1892547) (lf 1892547)) (node (lf 2105535) (lf 1062972121565462608) (lf 2105535) (lf 2105535)))) (node (node (node (lf 9597689991) (lf 3309867) (lf 134149814779916) (lf 9597689991)) (node (lf 1315079681447624708) (lf 1597524) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 8781650092566125297862) (lf 8855446056262632734764) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788193594314408036) (lf 1062954525352886292) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1171471) (lf 3178841) (lf 6936777503711955402790) (lf 1171471)) (node (lf 1062952877763674252) (lf 95667175669776) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 65426915254355) (lf 1008926169741606966) (lf 65426915254355) (lf 65426915254355)) (node (lf 16846332147) (lf 14497079384) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981059645553156114) (lf 3473791) (lf 134153707094086) (lf 10182981059645553156114)) (node (lf 1548349) (lf 981870486714056732) (lf 1548349) (lf 1548349)) (node (lf 12839492372788973043740) (lf 1080977167783460942) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68727732084845) (lf 972885278027612228) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 103914386186381) (lf 94568939421740) (lf 8117540285406610391122) (lf 103914386186381)) (node (lf 98531217821735768159698950) (lf 1008919572671741992) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564549) (lf 1062924286098661384) (lf 7852564549) (lf 7852564549)) (node (lf 8657969217) (lf 1099000919121363032) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1188972292462395396) (lf 3440955) (lf 127553281785876) (lf 1188972292462395396)) (node (lf 126455045701766) (lf 1080977171206242382) (lf 126455045701766) (lf 126455045701766)) (node (lf 132506252353743) (lf 138550143057966) (lf 132506252353743) (lf 132506252353743)) (node (lf 15906676909) (lf 1062940778773078054) (lf 15906676909) (lf 15906676909))) (node (node (lf 13892968591) (lf 3408225) (lf 8707854085975643488294) (lf 13892968591)) (node (lf 8781505959233624260750) (lf 1134986279256588304) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798001593970114710) (lf 1135009369000935482) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 112434676543674628493180980) (lf 846774592856358962) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1237141) (lf 10939924496) (lf 134154512400466) (lf 1237141)) (node (lf 68723839311901) (lf 1008892084881096732) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843423) (lf 1080987063388209236) (lf 1843423) (lf 1843423)) (node (lf 139105067245757) (lf 1004423676470984774) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8117414157133615939724) (lf 113260637044788) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14698537163) (lf 94561624293420) (lf 14698537163) (lf 14698537163)) (node (lf 7986798631) (lf 846753702135431180) (lf 7986798631) (lf 7986798631)) (node (lf 3318163) (lf 7231790284410349322248) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p38850 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x134c267909aa1e343c426384c3213943c685684db238d419e3a685690f3912be1e084aea0cb419483384db21e1419626384c320c94cfe1bd855326394cf61d380f324854cee0d081d0a673131c8e45337837603bc11a5335847624240e88839912a20e298ec24126394cce0d58747091e1492998c74f06ad164e2bb859287a301241e8532f8d261a442e6532da146474c25d91cca65742f48ea84c523c94ca63dc87c10f314c9e1d9804102c221741e544af8dda12ba992c1af018e07e287dc7e50cf21e6a834d06921f6131487a53239cce3f4c2628f6ea64342648db84c523594c7e8a99083098a45fa257c14d095d4c762bb87e10b1e4a741d745238346123c291531b877e19442e64359874a0d62430c88710c14c660a184b0a62f4c4498ac06304fd4c4e2c0858309554c46309860f0fa54c3e1528356a61b0f040a184aea6171d3c1ac52938fca4a4a984c3c1095d4c1e2fc80590c4a01fc982c91d101323ec4045303877a18241f45301849e182c13d523581c60e8434687dd08e24a843588865a46a219297fc0e305d91b5e2ff86d7065216bc13b880312210d6e1d2835aa5fb0e943a7835aa5f706c40ff52f98ca2029c15a52f7848a034409342fd874e0bf297ac5d50c490a76046829ca5e70be4978c69f0d361732977c4dd0a110f1e1d983c6a5db0234151485b8586216a975c5d507951136204844d08794b3e31c808d259e0a8c919880ea5d305dc27d52e7874a1b7c371835ca43f0edc31f921f25c14b9601e83cca5c708641118198a5c3024c15143cd8bb60f3242dc5db0c720ecc046803d0546216c1e6489f91f6227a96fc133007e0c8c263925525bb49440b0520791f620b2486c25302ea051413f85bd06252176450882f910e20ba429c615240d207e0ac81d082df11c411f87dd0aee1a341d180e3066623f4481895b126620ec4328959103e24c496d82ed021a043c35786b1051a17ec02b808d006218e42e882a310be217447d89450ffa2434429800f0b5e09dc0b7870d042e1ed40cd873d06b54b6e34692d98746038c175492f929e254449752d781e6049a96ac68d0cba1aba1d6c7db07594b4e2bb87dd08e21642968c3b30bb60f22967c08d24e548be2ec922ea59b48cc42243098da6134c098816106124b2e0958828a5934abc3f187d2a58f0ef42c2858307d94b1639187350fa521c604982a08257252443841258256087409252c3849203d409151db8bc217748ed52c18506432a95fc14d09650cbe1d0832ea57b00dc1e4807b2577201c44c5299873a4a6295cc03707914ade44492b592b62192959c28320c14ac647f883392a220ca957c74b0e921732956c0f302514aae8688283203509f6127827ca40f093c90352a9841a0432953c74d0ad21e7a952c1a30a4d4a8e34686b0a5431a3413582ec88c7161407f8462a53f15dc12092990b224a764488905920e241294dc3a1253309041d852978e8e06ac19e5295874a1d5c949c6910fa54a462c083a50eb21f4a947c6ed029a0c4a101c6dd0e261732100c2010432080a936c5af24da1992946c31d09b604c40b1528b8bae0992944c60100ba0f72943c26300fa4a1642388079296201a941c11b01114a0634b86c6a4ff0c841638266a4fb016403f47f5913201643fa880700fd49ee3f28798a4f3249442452778512098a93ac7670cc949ce0188107017149c63f88896a4df16bc936c9211292242a935c03b0592099a934c2c910571aa431b86608ff722743fd882b02b9499e1a38234a4cb0f243329263913624964a28924a4bf07ac08c80dc90b7497c42d52618ff624fc37f48af915e497e4a48896a4bb22bc4a48844830f00f415e85e304c505f60c3817d0469496e2ef804109b60f3292cc6bb0d6a1f4a92bc4c70266058a92ac5e10646099a929c16324a3212c927c92b1055493605e924b915e252440752498e361c9c3e9524788f6491634a86c6a4871a5c17e52418e9a14f291fc09b01b916862bf85a08e671c8439987d28ccf182c035827e8cc7199c2d28662a47b0624365c17f04691b1636287bb0d9548ee31b8664a47316a4311413d827e04f411a44638d42118a912c3a705f51e8e2c286a108cd1e863d087b70f4547e612991f8800f001c001922490af161423148039006215a455c8fb115548de3da86b112b248d64ad892c9147252445747f18fe2228a919c94910b548c645288b0a44318e4910522f8ed21992916c1770469235e3fd88d6a457001c00085f907b548a6312891b8fea246a913c6250b561be2452c7f51149489631b83f8a44722cc4a288d4a4432484332521f87f21ffc42f521d8cca22de457894912410bde1d382f68fff1ffc45b48519292214290dc3bb07a148660a1816aa42f044490ac903242724cc40f521182f205ec016520f82ea05cc016520d8e9a06cc29e520b81c6043a904c6c70bca1b22903c06f04fd48162c0847b07fe118a901c87b12b625321d7c39d075d48060a08312a3ff02cc08451fda08e0b2488b4ce58592417a610cce506ea0d846108c230a8a307a672d1fd19ca0da46168545185d3396673854519c947f661591fb86d2338a8fcc1410dc60c4a8fbc21d044a07fa140c24f0b7a0a028fac31b223d47ce8a086a9227d47c6033806b046947be025816aa3db12dc26490ae9fe300d401f803b1fe10b0616582c1208d) (ReplayFast.packedGroup 6 0x43029e5d36d0b214aa695481d2a793081419f53c78c1609f29e2c24b0b3d4f0e2b5859ea693091c9a453c1836614fa9dfc68b08894ef60d1854f27771d0429353b987fe14fa9dbc5dd059249ac9dad2790cc94e7e11d939ea76703d40698126a76324d435853af87fe1e9e0de87590a7d1ace3e484fc8d5b1acc3d386aca75b08ec2c853ab84724ea63ef83aea74f208444853a581e648929d1c7e1075d4e860e3907ea73f4b4c95881d2a73b19dc923539b81e64dea9ccc7e1075e4a742c8539781ca11129cac0e526cd4e4e07a9204a72324ac358538fa69a1c029c6c0d508794e2e4498936a7130934242859ea70f4df42c9538580c202229c1c1a30e824e062478524a6ff16449bec90512694dee34b9224a6f31a8491253778d1e0bb29bad0f1263d4dce087930fa61e1ac241ad21310694dc646b889ca6df1d04292492f925e1dd29b6c77526d7245c47f5369a5a64d9e90a810ea6cb034c0fd53498ada167a430c861107d4cde48588fc80c3017c0308234a6671ff441d521788e2485c969532d842e243a98bc10d0d5e4c3e4118936a5ff1a5423252f38bbe4d3a975c6950d814b56072810ea59f130c83852bd9fe64094161900ea57324ac35752a58d2e0be294fc88512114a6e0a686ed06294a4e81285db20294a36008801d02d549d63b985d90ee905be1d2816e85eb0e9c17a444d877e1132932c3b324c9489e2e9922685f7093c17d525f874e4bca92ac24f262d487e1d992bca417093c9a451ffa1e24cb2291c5790a45258e3eb92d492c3176493a495f873a4a7a4aec23723fd256e2c0933692b315e4999495185864b3a4a7c03725d5252e3a592929293024c90f494787464bfa4a2c3a7261d0eb61ce83ac879b0ecc1e6493f87664ae2438c63f10e124e62bc92a4926700fc92a49318fc24a6a483c04524bd23ee020928c91db011494143b1873a0ec2175c3a305d50ff61db83fc912b08f490545918aee16421ebc3b507ad0f761da83dc86630e8419842ed87460bb2173c3a305cd0fe61db83f885d30e8c17443ab873a0eaa1d4c39d07510f261d983c8878b0ecc1e2449f8772127a1ecc3b507b10f6e1da83da87bf0ed41ef449b8772126a251c3b9094512761dc849c8a4f15e429344458afa1112412c8951049224e44a8892910b22544424879912a21e2437c89510dd208e44a8822842f241c10b413b920e04ea41bc907106d230648388c0910f241c4764821920e2082007c887001d213e443884e9033221c40c480b910e202a3fec8fb0ff923de47d88f691cf23ec47348cd91f6233240bc8fb102d24ae4998930917f24cc45f486b926621aa421c947108520064a3880091bb251c46e491792a2253a475c95111d521f64a8887c90e72544439486392a2218a485c95b121520364ad880c91d3256c47448bb92b622ea43dc95b10f521d64ad8874922b24ac49f48f5925623d2472c92b11c923ce4a288f29193251446448b3928a22ca409c945102523864a588e0918f252c46345af929216ba3f7c9490fdd23464a488d08f6b257c3da491392c61ed2488c95d0f69243e4b087b4921725643da46db92721b6a301c9170c05210e48986029083245430145af921616ba41fc9110b5d20ee48785ae842f210410b4827907e085a412c843042d203641d82168277209c09d4801904a04ea04ac80d0129003e400800e8ffb1ff400747f98ff2003a3fbc7f7001d1fce3f9800e8fdf1fbc00753638812112c21e527f8bb249fa19dc39f06750cf61cf833c867f0e7c19f45258af21492275c57b09d513be2bd84ee89db15ec27644438afa110a224c57d0891111e2be844687ef0edc1fb43fb876e0fea1fac3b707e912861dc84a08b1f15dc2c7458d8aee16328f6c4d123d94d0e1209342a6630e9499843d187760f42920c58124814c561279314a5d3160c974531b84a24c6a985c3a526154c661e09318a5a708fc96952998fc24a62970c63f25c14afe37692bea4b70ecc92d526b8bba49aa94bc39f252d4a261da9288a4870e9c92153618bd2486a906c56924190be61d382f885ff0e9c17f44678b0a119a157c251055d0ace12882b28563094415845398b0214e2204c3bf08114806129920088c31614230445f8b0a117a232c58508c912ae1e084aa86bb0e941ae4357874a0d5a1aac3a506a909fe127827e84f7093c13d42b584a20ad2187c253061d0c4e129831289670f0425944ad878212b213cc24f04f10fae1de83ea89ff160c27f44fd8b0613f227dc58309f50c461298310862b094c18a42b784a20ada1f6c3bd07d90fa61de83e887cb0ef41f243e7877a0f9a258c3c1096113de2c184f689f3160c27c459d8afe1672902c695240915062c085408a7b160429e453b8b0214ea29fc5810a7d166e2bf859a8b3315fc2cc459f8afe167a9a3c3bd268d4c4e1e09312a5f3094497c528f84a64a3a333c24f0ccd4d7e34b86c8a6bb04a4033827c85f709e413f860f05f520f641e8216a6b701041e5535982c64d5e42e83ca905b23ec416816090b3251c42c4877928e21da9aac6970d854d4e1248128a6a306c40fc534f8dfa0f2c9a6c89f128141a60989326a0cb4194834534ba40e25029a4c067268a09f217ac7d305ea08d29a3c06f0c2a0fb29a2c0fb01ee00b21e5c3b307954d0e2bb87e10b1d4d0683e913d038a4162878d0f10972)) (q (ReplayFast.packedGroup 6 0xaba928c16124a24a2aabcc5f900b20f72ab6c1332ad955ae01f956aaaef17e497a557589e24c32ab9c4f12ae318241f5556f8db204e424f556d807e1784ab5d2dd04c955a613386fd2acf24544255565874a199405e95638eba07041ca5561809e486aaafc501033155762f783d0aab71b4c37e55598f260e4aaabc5e907a155563709318aaa71efc3e681910e7555461d3954f80c609e2aa6c68d0d5d552e24092feaa930de41d65547873e1d0c48554bf843a0894a5f5545aa8a325c1b38c8eaa8b0db41bc8ce0aa870d9c0b8870f06060cbc1d6887590ea2222aa0c7df2a7f08f49f64b01aa7e2c0469a846f160d2c06238846b160154fe5848d3708da354aa9ec043078a54eea048262aa73094412782f8a8931baca2455378e861dd2a9ac03f04bd54ce11b81d289131fb412684890b3d54c612684890fda1682a97c2230a815136076944caa5b05dc0cc552b8f721f2436154b58a8e1d043ec823b285e0e14a5a55298142025c21b552781a609140ff5525a50a0992a91c057006e01fca90d2bb078d547e0de87590a79547607780f10059546e3f5950caa3306bc0d6945f810e517aa8bc24b27871f9c9e15515a74e0ec2a89c1a10e860cf2a88c56b0fce1a041c5879eaa1f1f642a38590aa1b091c2ce546f847e11b4a37550b8e1e05c4198542b870e0a3ca1555098aaa074aa83c87710fd5416427883ea7bb0dcc9ee550388d62dbaa80c2c920b52cd65988c5d0a922cd2598c5470aaa2cc2a7fd1850592415aa7ec65d0ef153ee3a093ca99cb33948c954f98296051c11a54f783fe4bec0d782b4a9eb153c1fd54f3874a06c411a54f183620d6aa77c1b3080614faa76c6a101fe11929a6d34d0df153ae82782bd2209529e0b894a6a9d30d8c9ecc28f27b1539e19f94e3075d4e8e14783630e8e06ac9d194e5867e538e43e888aa9c3026ca6fc6470565537695b82eaa8b70e34a2d54db84824e8aa0bc565282d50f61c7943ca9b306c498554d7847a4b6c3ef92b511120ec2a6ac1a30a9a207aa4bc747292d5176485945ca55308dc41088372551534ea1794d1a42a0432a35c7dd047e51aa413c8270219533e02280dca98b53140db830ea9531a84a5454c5a51e531418854cd8c9e0ad2a65c20b067d53263a08774a93352640e854c78636409aa62c6eb0a79530e45f8902a983036c1c492faa97f036c0fc54bd86064a5aa5dc303067952ce0b894b2a973050418754b782ee13f2a5ad36b0ee552ce2bd839f0e1e0c0c19794b190f2244a9e5c7d9279552be9a282fca95b0f041df853aa9570c0c88f54a981fe0bf2a4bc28f25b6525c19f54a78e1e0cba202c405037614faa52c3ff293d4c5e3eb82370cba02cc98b54a382e21c3c99654a1836e08d2a4fc7b70f7614fca4ec22510ad526e9ed81d2a93320dc441549790fa219a9eec1a10e864f740e9536d8cba11c43ec92d326da240c3d692b8a92b012c06e5493844a14fa222c447088a17e43ff83faa923185403783eaa91f0a949bcc0ff26f1523605c948b90322282a44c7fd10bd06760a9819ca90f246c44c54858bce486aa13c247284d512e1d2944aa90746f484b84db235152069b5858ea8ff0894094547d86f651c29dcc74d277151ee33c86c6a8f320cc0e9539984824e629efc0ef024d40d615982af0ca24f7a804d035050a4022a3bc24303fd51d647588fea8e74e9c94c5471875e074c41b8890a8df0394086546da8120f2aa35c68b01ca4c5aa34c2c722e5519e89b82c520a551963e193e6a8530684a1452a18d1a4a8443286aea8c706b40d7802ca8c306d411a542986e650a2a2fc0850059209e9098826917b23ac45e545d925a1abaa2dc1b125f9510e34680e3118622ec411886f125a510aa2cc68d01c623f448192b5242624aca21d2db28860432a2bc7b90f821e7aa2ac66528a720644945451851e4412a27c7170fa551363478444a8971d4c1ac94498dce1f4aa23d21b0875511634782eaa87b036ca1e544385861abaa20c625287f246c423543d8d020b82a1dc891120a164a3ffc7ff107550e632782b6a86f1fbc4228266a86b038c3469316a8670dfc1d6543181c60432a17c5550fb21642951c9031256484c47e92b501c61a349518947050e043a9fec37f27f950b614692daa8570684a14c743067d509e3f6859ea84b191c15854238bde486a916c58324594d263f69348a8431f6ca0fc3af0eea507648b888aa83705a40b3802ca73b1f949ce5419851e0cfa408c0bd0c4a246c40854178e9a50560d993b8a70f4e1c35754138caa10ea9b6c7dd26da4b4aa08c91b1245501e0599406a7cb1f7c9f2540f8fce15ac9c4469b85ee0bf434d82b4a81b178ca05c043078a0994a04c84f1141501e071828f021a4b6ca02d2b51035500e125859ca80303b422353ff8cca01fc4058928a7fb08e42aa93f2a7f71d642a0419d833a07429cfc23b08e202cc969939f12060834909810ca7f30334061802ca7ef19ec36253f5849204829f9c47127314e5e3459396a7e3005418953ef81c64fb61d793a702194fae3a981b5061a0d729f4c68d27c94f9e1529224a7cb4eac9f1d38b0d5d4f864748830a7bf06f429f53dd8eea4f6e41c8956a0970b2482553d983561d1c19f53d7856e0b6a9eac21d045606629e9c249024d4f46031827ca79f1a5407a9247024e107442b53cd857e) (q (ReplayFast.packedGroup 6 0xb1c6f695911c3d32166ee8c851d7d36aea368266990b0e946428dab1c660c5c64883351c5136ae1d2831f192232641b183651812036c5a24c85990a38cc26d84d11e4a1cc478a4d9f8c721992642c317190a38a426284db09ae13446cf85e300863a5475082c704ce21244928daa9d3b0d9c6014d9f9b3e3ac474e8ea5168317ac5a04ea19fda1cc47ec4dab8c6e36aa74ace952b9a3ea43988f969d2b3a9420d8e949b5736ac75887311d4136ae332875d1b5616cc2e187071ded38a62f180431c5255ec6cf8dab0572397c31885b30b86099c4248925245e1994ac28e64990b0c5c19a83a5190a001c1d38c6304d62eca7b8c65505b13d3641781609e93050c8f74f29874a3214643836516793a6e3c982d5072537761808ddd0bc617847c44ddd9d7e36e4716959b1bba136c191925b113a245437e86d11db13a4e31c86609cd70f2c93186609bbb3bdc6e5c3a52b11370e011830e9b7b131c09992dc9b730e94a5c4db584e60a6c2d74dab874a0e9cae74d9f874a0e9c32395ce92c30b2413149298c7225820c3c08f0a320fea003c0071d6a574c735402fa4f21982003d22b0bae001c0c3802f1b3e01342118417085a24a46d582631092211c492891b1b6a36e47c68fb524761d9ca118fc09b6b061caf28d9e9253061c6cf8417084610bc01780072456175c73595b51f063dd47b886a90c6e1984494884f04c60a24aa88dc29b3f39acada8dab1b3e3b126d5d22b1cd60a246da4d9fa456367c01780070bae098c422884d1092211c4518817124a246c6dc8d9f005e061c003922b0bae37cc769840b083e3b2c6d58ee49b7317e435486229b5748ec31b94f49b3f3bc46f98e6b2aa2061c210802f000e48ac2eb83a5074e36bc14495bf04c6213440b958b0172367c04595529b3f00bc003922b0bae39acada8ded1d2636ac74d80590512041c943402f805e061a3fac07d260a188a017c3c31cd636e40178d9e830f061c3fa8df31b7339ac15c8f39057a3a123fac0072456175c73595b50fea0a24131884d1012227c49f927d1e991fd60c380072456175c73583a5074e372c13387f5062e09e413d95512bd636e400d85bb1b7a0adc1e48dab1142226c31c808d10322494ab24dcb800e48ac2eb884d113e0f2475f4187830e3afa6e3cf291099061e0c380072456175c6e382892a7624fa6e3ce6b1b6b55446d747f5a456175cae48e6b04ce36d4aa88ddc830f39acaa880071d7e39ac15c8f392456175cada83c9112e228c0c38dc31b560afc6ee841d0852371c6e580930c7e11041fc41879142213c73582b91e72001c91585d72b9256d414487f525163a4c6da82bf030d367e73582b91e7237b415f95d8805f10bc20b8f492bb1001e01a803b008639ac00395512bd610bc6de40079cd6010c01783a7000e018c13e85b124363afa003c0350076010c9158e6b2b6a36f46cf8dc31bba108c20b8dcb000e371aaf5d5511b3d57a604783f8a457572477540078882001c918922aabcf3afcaf2c42f1de1578e2fc8622abc302f4a29923aabbf110431f880f11460fe2aeed23107f1576e42f88172b0d576673582b91e723afc7788e85085e54d615e8df2a50b4a14a9a55d78dc24c22aeac3a5074e5562ae4ce6b074e4c027f5cfeb04c956c62e182b6aab30b8416b95538c8e0ada834c2631fd7213444f83c8907722ac41d4f6d8c7e21849704f45901649f279fd23305453ce61d283a7056256c41574f29901249f2310c91b0c413c26aa68865128d3c0e26d90689c6f010caea82649b6b574c6da8f032bae0c5c7b68f290bd61e4c79c4de38dc24c326dad5d91b6a0c5c18c8de31e1217ac71b8f39874e1c1c797c5bd04f538de02195b50f261e447978e371e7e064479c84c907961fd4aa88db89e13554c7324e8bab920f226f1c3a704f655442d885bd1d163fac1448de29d173a2c7a28efd8f261c1a745c2891b5d36d6ae995b51e4a3c2478d8e8b051255446da4e8b9d16010caea82629d170e9415c95911d160aecaac8efcabb3574c18d8eb4abaf0c6c78155d5908e246cabb55d3874a0e9c188830f0b7a574600e827c9f130e947b695891e053c261d28f092b123e22ae7c09b056d562e04680b89e931f1c1d287d1074e0ae47a485bb0ca609f400d82ae9e930e941d382b9057e0ac474247f5806a1fd20c3c3a52516098c0c38319062e0ae470f8e5f2b163d22ae6c3a5074e572e32880a7056d5726450880b00fd571e01a831b2515571631c85aeab8718fc1fc55c18fde211413255bf820e3b4aacfc5d3063a567aadec8d7115156ee2eb9441251556e69428262ab6f15f40768216a4a304c418c9250ab3f1b4cacf55b5874e56ce30a806f04f956c62dd801b04f956be2ee826724f248eaa7ac08f29ea02f2ad6c845109a21244518817124a0fe405c846f0cc15676047959cab5717e41eb55a98d521982ad3c4f12b4b01941f555a3812618fc1fd55a1811e02f2acfc4d30df9567642688170179566e1d2929aab33013c9b0425f84be565eac180b8ab2b120409455938d9210a4361557b874a0e9cabd5591874a0e9ca12558f82c24d2c37e558d890e049aac5c1f1072156263718310992b0d9464a5587811a02f2ac2c75d0e0d560e4098848ab03013ca11557f845a087c0cc557d83e647ba5a0c6e10f221c1a59fcb41167e0d9c5a4557b8136) (ReplayFast.packedGroup 6 0xf2c44b88a311a223641fd8c630c7e3c647548c6f068232d40ff8f43064a0e045be48d9a5963f2c1db88d91b2b160c69d48d9892e1fbc4128f7f09ba01647eb818f1bb1209602985830b0a0f9a09ac13507aa162e25e8ec287ab4b2c76e413581d24b2c09a85191db904de3238682826b4b2c76e80ab087603a411082290b0204d409b81ff1e5a072c5be41378b02160c6b985851ab617ac04783b70f261c1c01d85bd0dc63c1cb0d813911b2003c02983d5258e3d4209ac5850b02356c2bf8d79015610ec2f5865501d2023c3788221045215d42ea803d0796225c450889d1146234440c88f5030e586c2d6863d094204d409b858b16fa157c05b81ff0eba1f64072823f06be1dc438389550dc6365410b458b81d218fc2bf85811af202ac21d92cb0382072cb0f85552bea1e4c7808e8e81d34b2c0558f951f3e3d542ea803d097a0f2c44b88d128263e9c2f5843501d2318c78786e30e0e1e4cb1081cb1e6503a62348f9f25963e5425e8fa7007a17541e5889701d2110e2bf8d3e81d34b2c7ca8f9f0a3a0ee46cc85830aea16142a385492c4235dc6b0849701d21cc47cd84e109ba162c41288c308855886055822104521a043c981ff1e660b1459754138156504ab0fc57f0b02587c6bc8c490aaa1a046be561f8afe16042a9855718b21a046c7561d8bae00ec133561b8a32318a6cbc91b0c3d31be3718141062921ce8fc8f22864b00ec2eb88971142228c4688819109e31bc13182891b2e023c05e88731e863cdc28c83249b2f3ccc18b8d96864b1bc463183251b2f47e4787432598c6023c1fb80bd07f602e42d6823701ca128409a8137064a21ce0e5818d1bb10c962ba8d97064a21cc41e4f018076175c162961b1e5a3d0c79b8f330a320f2c44b88d118c647e4780561b8572175c32385eb0b021e4c34186a51d863b747678ee90796146444c8ca51236095431456198bc631ba70fc6e31c3d585e161958729160f32b0ac57f0b06351c2358d48ac27017430083daac2315c40fe560f8da24d2c92b560d8a322daab05c5810b0a110428c8b768ff3235c3fc56098fee22cc7015607915e0f32b02c63711aa235c459889d07f6000c1e6524da49a0feab01c4ad2626580600a95ff8b6a486aafec5830b0a3fd2afdd261113957e62358d7a92530b0c49455f78b8612ca7a6cf4d114157d62bf8581170635f42a48d80abe70ccc1ca55f18b021614af7c0a70ca21022af6c7950ae557ae3718314abcb1b047cb40eb80360372074c0e901d61fbaaecc5830b0248aaaeac5830b0216141f283e70b76006c20455cd86820e42ae4c2832a454d2e9a586fea7db11b411f80e527d957060769444ab7f19dc24555b58242122aad6c23b2b534df42c84d199a324e646ba55858b0616042a385511ae555962c185811aee15146c355538a0e23864708898aa93121c36454dd81da1a3ca6e553b8fbe1a2c11e846f2a074e441d854f58fba11c4969937da6fa1ac2409c8130fed51c63ef83aaa7234e44447546d84821f843a0854706f25524a0fd41d0ee54d262c1858124dd4b762618e14a5971b84989526f828612b2915c3c1257d48763cb81f50ae53ff619182649feb01941f34fed8fb21de27ecc7e70ade54327e0c54716f93ed63ed8741283d3ea631b8e6b8bb639aa7d1c48326913e5ea818b649f1b04c4369831d02c24b2c1854f89a90e188a7c1c7eb27110a0614083129eeb182c13f4f29859224ca792c31b06463ff278fc5ad09413c6e04786372b59205692788149e2b0d0497c4f0d86820c3a758c49f00160f72752d26f2b513a863a685389d3716f413f4e95856639962dd827c9cbf50fc1314e5b887e11da722c107017d38ce04780b89c5306540c282349c3f0d0418a4e03811e379a6fcc5f91bdb01641ed4de78c6e0fe26dac63905864bb2663c5f90c4931c696e926a98df010c133480d811e18dc90e83f8860b00ec01a8ff484e704e418b830b04e6099a14bc52926310a5602183c684db09b475f427382562112136c2731bba09b46f9426f901a2222136c26d1c5a135c26d826e84e308e4a38426f9dee36d4772426d84da3a14167957a84db3ad41388e2d060a09b41388ef684db04c42f180430766001c1d283a70da651b44998265057231bc136826f04d631c414a829726650c1618d83191cc909c62f18043074a37e413883cb1142213c6f682b9057e0e4c3c98e5e84e3024c00383a71bce380c18c8131060a31bc63485e300860ecc13582712b8131be1d283a7198e31bc1478c169c070e9474d8f1e9bf337e42f180431e1a391418c8e031f460afc6d54e03874a3a6a6fccdf9083a3bc2182c5e300860ecc15c83049bf3178c02182bf1bce51b46f64c638272318a6f6c5e30086001c13182850e5e396a6f3c2bf0bc6010c1d98de706320c1613383051089379e2f18043000e0f2c450884f04c60a143978f1a9b6b0e940fb8c858f2a0e52631c6d9094109ce1398eb896571e4441fc5eb0e0d0c1600383a5074e322c6488c69060a36d2139cddd043e089c6428e031bf2379c0fc80430bc60c5c70f8267108a2134427920702620ecc7948b2b1c5220fc19a82731bd920fe1d98007074a0e9c63182710fde022caea4273800e0e941d3830506ca31941398271107e1fbc318808b056d38a6098815a96570e946008c0306ca2caa70fc2b90576)))) (q (q (ReplayFast.packedGroup 6 0x3f9c934482589223b0c2ea8731104a494c78b4825904a3a940318ec309221cc473685d500820f2c44c891b112e48cc2c085852bb21b8c7e38133264e0c7c79e827f04f20c4c18885bb2aee0b8c01183410812095475188711f354afe9778edca4d304cc0988f12a4a704c418c93269fcf160c2c086e109653c7e37183129d4b054439896269cf300fc92982649cef55847184bdd97ba2f942358be69cd30c6475b4b199abe35fc2368b18904b209473e8e69032238c2734c8251cfa39b42488e691ce6175402183cb1142202c0cb8da9282649f20c3c5191e3e061a737c7cf0f7a15fc2c284152bca2db2734c8251cfa1cc47378e7b092239b42c28e830ba61b447f38e791cd239dc2208d2e9cd339b41da85f32be2105c7348deb082a3a0416186391d493f9e74185d3104a39f473684231bd600e40cb8da928264c1a737c4911d1e39cc2ea80431d1e39cc2c1858107824afc73792cb26263a0c366831d269d2096736822f0442186428088251ce649a40a88fe7033149a62c1858501d238c46f59349082e39ec73b84dd1a6211042118e78904b39b42f985d5008649a47188825269239ea412c3b509ba12dc1e588970fe2234441285af0da21b6474191f91cdd49a602185d51cda12441e5889d122a239493492ef1cf549a62c1858107824afc9659268a64700041e552699cde567c7414fe7809214043de87cb0c32508c39d44919cda12447f392cb26463d7493484bb032e3d82991d2cb09a213143988fc6a4d300fc2eb962b1b813f9e2488ec3092205442c1858109b64c8c74184ad26263d9600e8e9a892339b493485b5262617bc7f385ed085a104c20f8f65098e1242934c3d1268d12467d58e251fde0b242484f658bae38547ca8faf1fa211047b29268a68f39b42c18581268e10b4b14962d1ba2131c25d8de50e623752b16c1511fe2175cb15c289260d4d1eb1593470e623f9eb168fe7098e3f2ab16c4d909823f4ab15c5830b0258a66ec84ac9bf337e4455884ca68f4d1c96596291fce134c7eb562989b213347ef5347a68e557e26684c11f8d4d1e7e584bb1fad3b2611782212abd39b62c185851d924d1c7365627845e08840cc5625828205aa0adc84d240e056ab09c01d062517ce2fc85f32c2558762c185852c39588e1448264aacf559c1325621831a38c2b0fc03f02c1587678593471cdd3de62c185851cf64d1c7bc56139d92160c2c283e4ab8f0a24ae3485190a22012a09c285051236a27bdc09b0565236646c941308623ba246cce3101d237dc46c8f7b083a3b3a7bdc0e91bee10a47bd5603851236ca7bdc5192c053aa67d98ea91ef5580eb01857f0b02161469e8d4d1a6612f42a88f591aa211ac33b8d4eac0738c42f59560abdb202c45655d59ab615446b64feb80863faaae2c0430791562e2c08585013a1022a43c5851fa23ebc7ca8f790d52110469b541381d237da6f8cdf12be2383290bc23f242d4bd62e895c4a5cb0c4c1ae52c7abb23b7293bcfa70a323f42780c6a90b12354a77ac54f0aaa35e2731c83912253936a4392f498b71d9c37c485b8666216a494c3b309aa24a493192e498ab008c0b540e981d23bbc7268c551cc657c4757803b0bae06346f08f0105123d0c4268809113e01f449f81071ed6102c7df4c559c623bd407495f11c9a3abc77780ab0f9e1ef436182db11b2175c01d8c552baa3b2262ac3b90c7217e462a8ed7081610347618ee924ca0f2425e8767112e216c77d85af066631bc36c8eb698ab0ee42c185810d523a9462a849518b53d5645088192b153bd60748e89abe23a22757c2c9057a3aba726c0e92be2393415e8e889c9b00ec77785d71dea22841e48e4c9deb00ec777884f1e8649dc7184e4d81d2105476140e981d238c4726803b1dde175c7678ef505924b1c31b808f1ea94b1e7a19277831a36ca726c03b1dde175c2158ec307922284427921d1d7a0b1493b961d1df60c5c7268eb6a43b15fc2c0921ca4ef0b14190961c9f0f1104b094f7fa90e0f2a6cbd48b017920ae6cb8898892317447e18491105611047b2c9211146380a7aac57f0b0221344248817124a02f433281c10eba15ca13ac5fb00ae0a1c13a4f438bae49da78cc5d704c53c062c1858500b2015c7c393471d013ac60fa857f0b0257b272cc647056939363718b2a9b3309043f083b1253a4d0a3ffd48b0791188e352848a81d33bbc07486231cb239243ff8e671cb238fc6cc8e671cb238fc26a85811a79366626a85d3007a0f2c44e89150b06160428c8e5107824afc71a86d306361bf23ffce671dde174c7478e510a321b446cc8e4d1c8617e43ff4e4d8b0616141f285f30fff1ffc21086371cc536660558233044216047268ea91c8657f46d381231b313aa62c08585088234ca747c5830b02580a6ecc015243536660838b0491b34d2476e48258b5a16a475846238322188a3ffc3b70ffe061a3fcc3b72c3604e43fc462381d2124e3de87cb0e7512462c185851d064d1c7c54325809e04d62f6921a81d302ac77792cb1c62560407483b7011e04d47e58f650baa00f421d8325096e3f5c0c78dd90792225c45088991146213c48d862307f6124424985af0fde17e44128f7e8c4717ac2d486310512098c31182b9058a1a9434187931e850c960558eef1c62560407481351eca00f42ea92cb1f96023c11082290b02) (q (ReplayFast.packedGroup 6 0x484427e569bac9e0f941f4952d003a466c0ee816aad33144c27e5697836607eab4ac10104695a4e11d8ab2ad23159429f480789fa201c27b568f813e0aca9edc77327b6074241ec87d10795206a409536ad1b0de498e54b18e8652c29aed3d126b95a2e2b493c09027204c05e56899042220ab32c023003a0402277c17109dd410eb32869aa07f410c18d903ea66b4cd42c84ad588e211ac56a4fed922e3fb2b43c06508c152c61d0870f2962542ab42c5610b31201e0bc84b08fe7201c3f9568380220fa2b40c53f0a7206dc984567f8fba164ab2ed66904695496a928078abc70164b2e95e2acfb052411a43df8c020f7a834c1bd036a12c27b6c0571ed921460219068900b0524402427590a209d2a84c46b174549760d1949b29913c967929003063240a20ebd25d07f507560ea820503ad398e2bb8e632a1159ee19184db1b55330e1f480fb05ed32ce00083c895d332cc574846d1985598696b9660958b2b2c562967988d62b22b30d661024d22ae04c88aaacef15943cc5675837a0d72b39c06b04fd59c602b8c30accb03dcb325669844a59a417b480586860c5203ec80500f903ae00880eaacdf0d0475448ab83be037242ac85511564a22a1dc241287559b644688772a1559ae28894b687bb1fc41ee5669868e028c34d5667868e0ad2b32c09b05ed598e1158120acc303d4351565f81e64d4aa1dc7e12876536ab2ed30500f9596e01180dc8967034c1cd40bfa9f212ca05dc0bf000602ea618c037186159660329302988b11b46224c3180fa4aec49f4c2581e60bda60dcc1b06f20d846124c1b98360db461847f9811e1fe2b2bc219044a0482b2ac24503f1594e36992f2aca300dc450880b0105593e03283e8861704ac185564d8da604c4185564b9f120f22b24c45125b9591e31b9264ac8b003405e5643848a0482b09d61304fd4afe17882b09edb00d495f42738db209ca638c03b18e119261db8f6c889b192422652658bb64992734c5451cd1316e2ec8c5aac831754a05563f807a0f22722c0311c8953ee2a394faaa7b178ca9e5251807e4942784c68d1e1138de2ea8e36ac7b54048c754fd8fae53f2a35c46f28d5542611d9508a7d31f7c9f453ef847a4fba9e7c487279d4956aa8925486130c74184563b899e583ab1cc5db07894d3e302934e9f3f08fc7cf4dab8bc636aa706c5491c19588e2eb962292c300ec4b0535b8baa4d6aac2c03d07955596ac29564ac6f176c91d55b7874656dab1ac23d28614fce11f93f2a70715349c145238a9a148aae2c5e32b890a8616182a09e8700d47a1430580860c12a89c3732a2554463a79510a9df159ca775633847250caa17c23b285d4ee62b293b8a82b159ca0a494f8766253a7dcc4791f71538616994e0aa9703d4aa5520d8b024832b18c219044a049ab17d62f2c6228ec1b289b6ac630d9c1bf899cac5f28a45298373133d58b612982512c570e4c1cd81b106b958a62ea893eac4f178c26b8daa96d3131c5b442a1811a18e4150561589a20f2ab07c5df0795583634d82aeac1707d40b5413d827a05aab01c6050c0e1f4aaf2c09b012e4892582cd4d160a11b469955d9836614f2a68c2470b3552863e487c30dde4cbaa3ec75128f9521e111821b03f551f60d984a50ace14f2a09c64908114d3e32085e50b994d1e2b384b0a5bb18341f4519b8fa21f242c1817b09fa42fe03482349cf304c473c5089a1120c64191919aa11342ac18d9088a11b42fc8d08323211942fe18d8319217d4afe1419286a4d3001c1418daea3bb4c448f8827ea153512418a4fe78b0a03d411a4fe591e623525a3c36106ca2d1a7ebd0a9064647727e5c6990b993ee62b083ff294a167c10c821d0a7e3eae3e188569f3f038c23894d125a53e6e11d87e128f9257e3f0895e9d670394237868b088d188e7018637087e188c3304dab808636aa754c09b05693a963dd87c30f313a8e3f1873a92b709244ad945f0b025282737c68b29e939b625d84d309a23dbc9658f5c9c1b068c7064e698a062564a3a858c9c2308ec0e84e0d8476074a6b3d2dd1c0d357e484889325312da601f83232c1d20967d595f11d65124673682210452186439888252596359c5b48e191f8e03a40a884911abe07ec30c80e91fae071c2c08e0d081658347cd4e0d8c323eccb058e6f1f35357e3e787bd0b0a1864209842b083e3e6c7ee86c11abe3eca5b4cd67104a4b2c73687cf0f7a161430c8b691c1a38547e580e9082610ac20f84911f2a3f443608faf1abf11043548d5e9c1b20942f795611cda13742c18e31092234ea5b4ce6d1ace209430c83d5096a13742a1857f0b0608841148e6916d207ec0a880e91d4635d428c85891c1a102c7084e6989ba15fc2c185811a8a15246a34d67904a4b2c736842d1cd2105c3e787bd0b06161430c842f08461b047528fb91f963e7c7f286a9088213746b34ea59d4a1f3c3de86190d820f4c2c18585290e137428c8d312c2a3e42752c5830b023a9426e8d449d4b1f3c3de86190d8215fc2c08fd11f5e1aa42c48d8c9d47160c2c084dd096a35ca734c731104a10b47eb84171f364b2c7e385191cda0f4c20b8f9b08463aa2412c8251d8638c4736818d0baa010c1e488991236580cabb48259d86209473495d90922175402083cb113a239495f8e6c9cd33b0c24885d51d4639a49934ea3825a) (ReplayFast.packedGroup 6 0x4afab1dc0372c75588e01a962292c317744b0568b8e9a5a2aa77c75529dd53661c694d8905b04cc41652a187464a82bacc6b52eb15ec630685ccaf5f197c46389229eab00f47aa83c884bf00ec142825eaf5b5be416f51fdaf1247f415e905caf570a1486d46058c0a17a431757a9aed6133c268908297f7305c1358bfaaf4f046c170504990b22232160c2c105920afc82452dd80ca4b72bd2c183046947fe8ff90f109a212dc85957a3a3060a1486a57a19a3a2d742a48d1aaf3f4be421a579d8c1a115cb27579b80c65de2bccc7c30f9213fc111853caa131564479c8f311353fae2f18feaa71f54245d2531f838e058c00680b6a59f177c02084db271d43ae87592cf263d411682d828520895e5ebc8913eaf2b5e5484184d520e15e5626c84d722a55e4e8b8828521a15e4614290c8af1f1ae409250e784724e2a815c0f30241183e307827a90e3439c141902a90c318fc4308870a6ff1f749bf86aea7174e2c1d8578dad4a30f2825c2bf20955e2e613895f187540e65e2895f17ad402e81c828520155e2615f91fcae83463c144902498e304c46385509aa122e6ab96d72d2e815e1eb318198af0b4e2c9d45783972e50ec5d1538ba7165ccaae1c0932b855e0625d84cd23c942be26984cb097242ba597cc2b165e0d9460f538fa71e0f22999c05d266541961419064aeff094416c5327826613149935409ac325024ae2577d885a1e62bbdc5e12325475e2eb85dd0bc6475abbcc60f04f95dde8c984db210140de2fd9031850a56ea801c03725e540062f085e322a53ffe8188fff2002130c8015031a062136c2629036a06340cc2639030aa4b0a0ca9257758d524092bb9c6d30dfd5dc615f906aaedf444415f9184aedb461c26d907aaed7454c8a584d320e14016bb4900520455da6144828321b15d9e44b88a307f543ae98f84c709b64522802c289050a4012817c6d10dfd401e875902f050a401a875c283051243aabb2c8af07f15d8e8129761857e403abafcd411a5e11ac69f575da03e0a0c86a575ba2e60afc88657598c0a5d5e2f2862eaeab445415d913eaea75ae4a3f81291fce5b8ab9ed01f0512460aad4c3652e7943e63ee95a8a01343e4804565197a22f5c2a98b26a1f30a2414190f8aa4b015c01a9524a3d7594449f51e7a3d612dc26791e6a3d747ac26191e0acfb094cb3e575185924ed2b89c6ed2e2555b6263956c84bf023415e825ea58711f496154558c720b0c046945501715d3e2ed91daae835d045b0574d8592414aba1d7452e855d2e88a82bf231d5d2615f9106ae8f0afc884573fae7e2d6c613836f19c15d1616382bb222d5d0e88282bf22814e463ef939127555d06673836f185d5cfeb9f837b06ca3072b9fcb2d06c62d4ab9ec1a104e15cee3e887cf2e7353e42565737a15e130c84f4a658a322992683cd0f1a0e34421d8c7df07615cd6b88914aae671f7c35752cfa59e41e2683c46b1a0d4e1e3ee9386ae5b5cb45ab836316655cc63ef86ab2e5f4e2c9d4572d86f60d946114123843608ac091572bae560d9c1bf8b56ae5734141b28b8cae531d040d1854f0a494a7ea17929f285159ae12587bb0f921444b35572788d21b12054c223045602a490757258fa21f3c32582b72e0a027c11a572384160cf2b90c46d1a0d5c7e33d96eaae3b094416b427780ba09da901d20328515c6e1b5836d16c55c661c28d04a1570c7c85557178a8e2d7ab8ac2410b2559f6b3e802cae27053425857118bc621421efc05d07bd5c3e12385a0ae1b092c2d0566bacd611442d055b9ab7201fab85c487086d5c261b58ce0a9031554a40567d8fa21f3c0a2967cae0f0aac054570581465be2b81cb6119ce0dcc69557018c1a0fb2a58c57b29615bfe07a8460adfb0cd44a45287806a4a1ab7dccab194e151c65256f98c960adab7bc5490aa634f2b7ac24d0b415bce30683e4acc7086cb3146a38b621a8ab78cb630a92349ab4ed6a92d395bbe1b0837706f22d62b5cc21b2d715bb616d82e107120adab75c25105b531ae06a812485bb0b741ac82b68d4716cc3514c318bb630c259bcb3706fe31aa226c44d08755ba604c809704695b5e02680dcacbb1f443e782f105e65972933c7d10f9e5b5cb479266adcf00440098100adcb05241a1830eadc701a41f456e18c960acab6fc0a304695a0e3dd87c90a2259ac2ce860d2d055b762e584b0a8ff0864a3f56db805600a49f5932eadb309441298a4d2cea28a22b7c56f09115ade10d96b6a407480ca9b5337a66e164ab6bc64b05611a6e00d80fb0d355b563e187bb0f3610c43ce56d386ee5352b68c5152a615b3e4ed89d90b995b36135950aad97230444856c98c0a18bab63c01f07d15b160a0957cad37120c2d05683ad065a6ab61c23f08da164ab46c5512d195b062de85c30d455afe4488837103d5af696e84fead77086c27d56b9845604a2b5bc22b024d5ad62438124ad670ddc61353db8aae4f6ab58d65703f55abe0d0836b103d5ab612280f501a611f409356ab8c821a0aa4cc64b1ef524462bd93830e8223ac48850b1aa260dcc0d094989f971a747e550a1a16212dc850417b89f613dc0bd83e8ad530f041de84f6ad4f094c1e086ed0b995a9661d846b186527ae4f489eb0b995a8e3dd87c902ee144c39d86e109f55a863a381ab0a49589e18c9626ad3f09441278c24ad3b))) (q (ReplayFast.packedGroup 6 0x1ec41078213042a0afc32c80950b5e1fbc09d88409003040c2bd87f10afa0f6445198630b9e00dc9b8884f10160ecc2da87b30f62083c109807f0506210c6cd82b90cb216bc3698801001e022c71392d130d3384c14bc2971c15389e72088531c4d4b460f994949b3b384c6f48e092aea385a6cdc8a330c6173c9b883b30b6a58646cd92d10b5e195c37c81911b394b462d692d0b06f22844278897076618e415f85af2c324b4637a92649f8b136c1918004860f1b4c18d83069e8f173c49f8ddf00864b4278ac89d11ea3c546ef8dd709aa257278ac8970fe216d42e7857d0af600dc9b88f15099e135426d8fd51f92395caba98551ef93c5644e88f51de6257477340af9df202bc0d2c8972b8902be46880af098661ba057c0af1146618c2da85cf034a063c6ce83c51e2a22726cec4cf09aa367278ac8f511ca15ec2bb850712ba36767ea8fc5052e3e624aec5790aee61a20d2c0af306e069402195c51142213c93f889d11ea20bc0398579041e082410a857712ba042440e88331b3619746ce8e2f09b615640e980049b3b0c8c7174d9bab8a228442789331c5d25767948e2e815f01cc2e787b30afa15e410482150f52010c9b898372b8a069444b88a1114620bc42787f11b3617947e78f471b3a398449982b90d5624d4410810912ba02bc15e82c511f60fdc7568f4b1e423c547d24d9d9b3a16e42db857d0af215d40238143005a022c1fb98731f493d1e2be857b00a601941ec8f849b37571444b87f11142213c41788a300e615f42bd8f471cba366c029806507b23e026cdc5cf00864dc47e68143008e366cae28897114616e42db857d0af215d4016808b07ee3e84c39c0a5014205f27a3c7b30afa15e410482150f5224cc15c86ab126a2084084895d057a02bc16288fb1d560fdc7a38f1d06824be47d0537189860f2c9b8986eb0e33f8c710841b1f4961be2bc857b0da2126ac36c57d0aee11d4c1983c4b0d7063c71e4fe58af215ec36884bf30d63f9424d586b8af215dc3b384bf0ab1619e2bc857b09861b44c3383ccb0d31d9c2ac5867a6e2126a24ec57b0aee12ec283849d30cb234446f58638afa15e431b83f4ab5715f42bd95aab0c30124044585f91ca141ac2ec08f07ed616e0e3855a893b15e42bd8133093961661fb9857914623c2c2ac05907b160de2be85772b8a60cc23a41a58afa15dcc1b4091a466024415181a50fdd5f4e2b897d2b0a718dc1fd55ad8d16154c23595acb0a3144c254584f8fba1642c26c47108de32c2c25c7030e0a3f2a30ac06f0c296126125859ab08f18b431585cca3e347c413e508786460c6c84346158c2a0fa2c22d2cd04cd610e18d9010b0831c6427e54cd86925332c1fc697248660e6c1c82f8b07b512418855698bc255a2c1dc01b01ee09fc92146e58dd21b943e944ff8e2e1f4c37484feb07303dc15a5837ab8a60cc2395835a6061824b71806f248560ce464889ab063120c364582f8dbe1b743e9582d846e0e1c05981d2b0571d3c1ae5829847a0df41d752818fd24a02c13c23d06c60ebac12c359029e1d643a984aaa6ef03b49bb58238d1e09ac4a358218e261c442e6581f8d1611bc3575515847a54529b9c23d01ca1f7c345846f26e538ce719924b1c055456a8a810eb0371f74c0d581d8fc61e62c0dc23f08e2164ac0cc48708714ece12284812765605e05587c704da07cc0f8879eb02b1c0c7515813815609b2254c71509f9020e25485408103020c0008080b02301349b0580f8b76170c258801d07d160368c3918d0992454a322c6450811602e1f296f3301318443e95807a43610f2132d54504c9601697181fab0071a2c3468c76b00310e409a8434afff524417e86a12de506be0b48167074e4d1411a81af28355ff6a9c802d268a018c17e42ff849e0bfabfdc017003e0222bfccca915c211bc64f57f7847a5e12bfac3bf077610eabf9c36d06f2338abf8c23d075d0996689836119e5056e01f815b04c95fbe608845eafdb1b8425557eba28e45bc26b9076af531a3448551fba3f65ea46048361183d5ea61ba8363192147ee61591fb19315db62b6951aaed75ea4bb6976aad8f1704b6357e9afce30146138379187d5f9ebf38c9706fa32aabf3c3750706344a4edc9d913b600b2bf2c56d048e5f8e28a87eb0b395f862de96e2afbf5e548a6918d09b641f2beec4d722915f6e2d885bb0d053a76044805f00ca119260dc46f2a8130461f5806910ad300660d8c011d3a3042becc06501115f5e8bd914f098a41fabead14d22f2131483e57d3871e1a043d057d1846e0e1c059925caf9f190c3415723911a222443b887b2e460cbabe6c7c30f6e1b0abe5c0db040147ce8f99136af931f0c3db86c6a9cf18b431592ae840b0d8c14787df0d1a08141758207041a539a102c867256a21f4444833f040a4ea2be3d5c1289a230443654dda9ba536a248c4911ddd5f16125851527c71fac2d041658fbe4f8c1d5415f8fd21b22002c165000a057abe1ccb919322b94a9d8cacaf83182431757bf8c864b12ad6c7dd2b595ec60e381cb20dd4e869d0905aae570ef4bd85703ae565c0abdec2f12f355eee3ee87d91a592d7e2a9854516bd5ee66aa8d0f06fe2db2bdbd05b057a4452bdad20f12b55856019961496d317845b457b38bb658fa9d1c24127455d3e32a974ea8031a3ca0052bf8c96) (q (ReplayFast.packedGroup 6 0x174c40080031ed2084c7ed821509aa136c2618fe31cc23f3c18384f11f0a56ac3f88297112e3e941e4803d1bb50c1e0a1857b0aee12b42b08d46842b174c7b482131fb615ec2bb8469078a225c3f888d12b5661bc7c28fcf09e21ec410a83068007200400188d31d8210742188ecd0afa15dc77c85d311aa0f1444c88c708e61a9444e88f5112e228c04a857908d2373c1fa83fd0c623a1c3418ea70eba156246ac5d308d2135426d84c31f3a395c7e48dcf052e56ac7be95750b7a170cad38e871bae3a9c49f88af07f90a5e2be8579052d000e46988011df2174c2be857908d2235421a8e091d8236746b995ab114e1fc445988970792000c01e83f71c15367677c85d30986384c26d85010afa15dc1e984f11b3a1a9423988c711320f2449f803d1a89367677c85d30986384c26d80951d9a373c6cd8de91b3a050c2e184ad0aca1a0a709ce131b363e4a704c8011d8223544698ef90ba60f1444b87f111a256acc378d731bea15ec6cd8e8d1f2535ce7048d9b1ee5235646988011df2174c46a8e27078a225c3f895ab1d8e3be46fa85d330da041c6d885d3078a225c468986f1ae63b6a713c8011d8135ce2bc857b09e23fd41ff8d7291ab106476085d309aa136c70d8e57007a0f2444c88c7031e23526e9c4d51fa9234e77088011df2174c1098ec0900302544008ef3085e10ac20a88d31c2e3e6405788b1118e389c1e88dd291a7025477c88d31e8e23144518f81015e386c26c8f149f033e7426c95611c8d3d1e04a88d307a23be446a84d91e2a389c6d24f15aac237a246ace1b1c4e375a469c0951df20f4478a986f11a6235446388b31bea389c0578dc89e2b37d41e8857b1e2a02bc7c98dc91c4e23143f895791d1a3dca78ac3d1116a22c447a88c71c4e375c1e885790aee156c0e38da5aac23692713c57d0aee389a755c1c7116a3a5e47a855a9d1b13c469d4e878afa15e47548f7b0f4e118c69948e3809a486a400cef3085e10ac20a80951df215f42bb88010996386c7ce80af1162231c23a810707a2375a400c0950afa15dc40088df11c6228c46484751bea02bc08383d11b9138ae46488a69c4f041c23a4ddb87de61c26e7c5d31b9e0b4c02183c9112e228c1fe8e869b9f174c6fa8d9b807a02bc45783c89a8b384c6ce8e091b4216f46a243fd8afa15e4049863f07f93516ad38e169a6f18dcc3188b70cbd2476c31985712b9233614486a90afa15dc23988cd123a18a2421c57d0aee618c23983cf918e22c204ac09510860f3a698c57d0af615dc6b286950fd21b0243fc7e90e2a1cea421c5e90bda21fc23486c50d52210a43fc5ed1de5210e2be85790aee34dc6a98fb91a9d20062bd85770a09187e2be85770d520b2423988c7119a248c48e86610b52187a1e7c0951df220042f48e1d007617b47f482c90b9e15f42bc857b0aee0f3c42181c110a23f843b3855d11e223e43f88819017a391405d80091bb6040c1ec97d91f0121462bc85770ace15b46a648439c3a00ec7f482c90afa11a442184131f423c6c7198f29020e39740c68dda908738747f4857d0af23f8421c8fe51f9a210c5b283ff16d5210e0e392191cb9200604a85e90bda3fa42e78ef90afa15e42bb804d085a105c7f08fa10ece618c45a88b1114623d446389210aba11d491d81c102060ae415f923f1d55196640686f724d5025604a8ec0827715f42bb86a91fca11cc7ad88c511961fc447a95ab12ba3d3c26c84cb1c7a55d47af40959df2173c04a813b0cb22004020885109aa084c1e2889710862344c3748518b6a173c7f18e571082084c46288c71faa1fc444c95ab078a3df426195751f91200632c85cf26e220041e4884388d2225c44c87f1118e56ac4208fcf1f0a3f6c27887b1060f10cc1ff8306908315f42bb86a908e520062bd8577099e554c1e546598b6a173c2be85790426571444b88a10fe2228c42795ab0cb20fbc05783f707ea000c04580930b5a4dc442088011d8d210615c89332c32367419082d505a63a32400c5cf26e2084c76d8ee10b6a16ccaba84f10f621e9c15a8ea71c56135419192f28f6315e42bd8d448cb33b1c2e782131d9a3b842d5804326e23b6a301c3232c4516ae2bc857b09e20c1c1ff8d44860f15f42bd8d30853f22741e24297914e1fc4459889707ee000c1e442158ac235d2109c57b0aee133caa983c48277025430c85f1027610c46fa413b8b9e010c1e48897114602bc20c8ecc815f15f42bc985c812b3be42da80af1dda17947a3889711423c54451884f012a377cc31804330ce37246e7852908364c646d08f291b49025644c88c70afa15dc779847508e6041c08188971146618c2e7803726e216d404a807510a23fac15c82bf064604ec70982971bd104ee183841b1c8d0256450884f012a0c8c499865d259d02562bd88970fe215f41ec81031146618c2e7803726e2227448a88a1109e202c1d985b5041e084c10a880100fe0a0c14f85ab0da660dc71380950fde04ec42082b930d20c1e968809d01363a5a14fc87f0af61fc42be83d9109e49fc09583b30b9e1ecc3d887af041e084c14f831b2c320afc32c833f0b5e0c1c301887906610a7e43482150f660bb443f857b0fe215f41ec884f24fe228cc3185cf26e248cc1d987af041e084c19e8843108204ec00780950c720a7a420c7b30f6221046cd48438f66) (ReplayFast.packedGroup 6 0x42e48e884c523c1371685084d10976472a6d2d7b1207a07248274d9d846615fc1108585024e2c026c9c107243d362604687ee9ae7160c2c288d49a6f226c4928e92927f523449f4d31aeca5712690c5e12ace40ba250c133098e1b442504d01836e053a66ec5d7197b0a247a1943f198d2e16c0d929d07612a6e2a5895895331534a6a93e112b123ae38a84f691b723ac46d469f874e1a7c3e948f7a65e1b22001c4692f8a000a46ac60907c91ec62b28d6a894b06ec252476f82ee1b761218198860f090c0fd42139e823cac26b8e38839f526c3b94003800615f40a3c5771a69000e0018469060e17ac2f386c50f620ffc36e830711aa11a40a385771aa6000c2f585ef0f621edc37887af041e08243d4949f0a861e2469f82131aaa505421b8fdb0ede3da45b680ab12aa134441b81ce860f11a40a387b1060e000ca5287890e0d23567dc87b188d25f1410a424d849a166a183c1470fd60c1c00186e1028e1ee42bc857b0aee361497486dd828e1ca4001430780061b840a387bb0f6e11a41ff83068ad350741d7430788be34dc42b4147860e051c3d844078c3e1734203853e860f051c2bc8fb91a79080e36f86e12bb1051e18380030de21ebc2bc8575041e08243d4857b0aee181c6c28a9b1532051c5c28cbd02b215a41af93db1b161d34c2587030e0a1e5436e96811bc6101c6c982028dbb1d34c2587030e0a1e549209681044e101c101c2030fa515a6303857b060e15dc0a38b85197a056400185691c7215e42bb857b1b0a33748fc8eff060634040de875906b115a61bb8d20828f181c183857b0aee15d400185791b0a2a6c54c82430ad2362c0d98cbd028e235447b87070dba0de469048f78af615dc37186df06b23374680836d06063bfa46ac3070c0e15dc2bd8575000615e46c28a9b1532090c2b4814706be1b7438386df0aee15ec30383070af250546c246dd800615ec2bb84690bde17ac2f388f71a62362446a8fcf098a3da20a3c2430af215dc2bd8d850366000c2ba84690dc212bc9848707028e16cc2f585e71a62362436e875906b20d74a79838901fe5a3a2b4c1b30e9a612c382968b241a15a42038de3040607f40fd87d30f26105cc0b48f7800615ec2bb84690bde17ac2f38d311b1223547b48e611e96378c0fa8fcf097a3f8a46ac6a91dd91b762bd85771a0232f466e831106063c743548f20860f11a4183821d0dba085428785a0908717ac2f386c08dbb0c1c118857500061b74c17822b0aee11a41ff8fb908be0ef41f085130e2a1f4c27d87550a561a6421985eb14ce1732109c0030bce17bc35482131ecd1b76183822b0f921174b4c46998bde486c00b85cc860f144c183465f8dc24ba2183c3070af215dc234970d1a990c1e23483071a89115ec1786e10dba08b427d4307860e0ffc32f4307800611a422b86e10f925aa434c869d060e173232fc0030bde179c32f82131ea63d9c354884284272354c3182131f41235645181a48cbf000c2f58ef288af1f2447b84fb08ae3672183c5771f72299a001c0030fd611a418380032d0a197a252c1b70059000e2be8577000634d204ac71502f5000e32f8307000602543d9857504121ea42bb846911aa0f046b984a514ce3f2c6d284f507c2187c2e6840708c6215c63e8225046203d429f87d3160e1fa46a988512772343cbdc97312fe219544448653256a50b26d2cfcb08be1194203822b308217326b9c57b0aee351a46ac65f07fe15ec2bb8d730cbe3be446a8d750dee32f26cec22304563eac2a04d738cbe0c1c23488f71ae61f243e184572a5e13ea6b9c4690cbe35cc1158d449ae711a418388f70cbe13ec3e08d371a8b0ffc42b4d37844a11642a048f789f213dc11587c908c923369f187152d7521063f3856b0b3120063f596f48cbf085418384692e1a1fac10a43078af215dc30383070af6144c6c243079082181c18380950af615dc40088cd078223dc69b8d8b1556197a69bc841060e11a469b8565119d34de30388cd0af615dc2788d46924f0924ba948f78af615dc234885708be089427893b91b15233642083070c0e200423488cd0aee15946aa48d588d223342bd85770aca362a400c8010c0e3be42bd85770dee144c65e48d38af615dc65e48cf88be11843e19492919b14e429d87c32939232e78d926a919306f49fd48418c0e15dc2be857b0a263592400c6070f6315dc69f465f894a3f2a30fc7510eaa1732285c69510ad0c1e285830707fe15ec2bb857d1aca181e23497c48a17143c2be8577060e0ffc69a447381ea1192183c5130f6108562bc85771a9904ee30387170b99000e09d800304263b0209dc13b00063be404a83d1085a08542e9861e842b174c4668da0827704ec10a80031df2174c04a83d1119a375a10ac0031df2174c46680951df2085426c83d11b49085677c85d300061aa43b38d371fca0c1c1e982150a0202544ae88f511ee249c4a086630cbe16b437f83d11b92105c19182c91a8904ee00182131ec63be400182131fca3d6c18382150d5215f42bb813b08e616f437688cf2b4e3c1442795c71b7d0c1e00182130d5215f42bb850b060e3d3a285c0030d523be42e980950afa15dc1e88473118a1fc4ad588cd1b890c1ead588a7119211ca10ac0030d523b842be857708e6232c472857b0aee142a109c841118e2264ae240039df2))))) (q (q (q (ReplayFast.packedGroup 6 0xeec00c83bf0f261e5421d92830865009e1dd899723525714450889b109e24945248027078246d41df91af077646a42e4802b0b6e00640b58707212e1d74262963713c21a048dd4027878246d41dd91a90b9216dc0e087070ae246e425e8026949346f4300893313fb063484b499794ca265c4fe8321063e4714ae2889b124a292418f83210b9200ac2db801902d61c1c85d4a49805600641df875d02d642ec85387912c6e42e24cbc9fd14ca29244cb8377148129261dd83bf1492035421d868130ea268a8e2c6010776063484e4a49949218020b7c16f08e24a8a532c60107760efcc3d8a65238a5714450884f2c320c7c0c690a6b0f718041dd83c1238e5714450884f2c320c7c0c690ac94cb29944fe8321063e18042e485b70ae21c1cc3cc18d217529964c38a650c020eec8e795c51142213cb0c831f031a42d2c3bc02b0032582ac3ac38514e561c68788a5eb04f1faca0146018c02407a86ac7950e0d180601085bf138a0a0c13f90d484ef180413b50f187760f0487891d3217613148f157898caa5e228ffc50123fd51d623d83bd077e27d29c1c55504761f64281938328ea163a847c0d505ad4216842908ea66718dc99957f581ba47f241ac8351c1954de32e9536ad53036c1705429a3fa276a9dfc3bf07823a82546d103057a413249cc9390aae15545464939935615444d948bda77e22f449c53dd8e2a5aa2430c4832f891bce0ac86f727b5073e1b981a10e860e7c3eb868b08de03942be855723c24f740e788310cb621ec45d890b0de650a49df8eb30bfa2182bf1c24b0ad65f8aa3bc24b2fc52a4638a850f2d5129de1b995369493008400c808894631a841de83bf01fe119a50fd1df239e130c8f449f58d2a117a4c3c1b32959009e4d59877149251dc013898730e25fd40d98a89036228c44fa8a1f0d022a5250fc7e114622784c138363111221ec50294bd143d27d6120836730e9009e01389e130e251dc0d98a8903620eec1df843b086a1a042348a950a8e28c452483672731009ec38947703662a240d88a31004e171415c82b514920eec1df82410fc20d8c9d189f527362a441d7888f125610ec21a865508d211f4b99868b14ed61c6a3b81b3151206c451882252fca2a34524987b0fc202acc38987914ee11b406d89e106c654fac3cc3bd077e119c35089f5274661e2a02d46f280a5702c38c3bd077e038c0729870b0f7034c4c347a381fe1e8aa3bd477140961d61dd83bf087610d432a846929f561c653b87a313e951dea3b9871152a61d41c1987981b62782c3ad87530ef5f945465875b0e22a54a568a890a8e44f2c38d4ad151217240158a1f06265364518874730e161cea719296b0e30c0c1e0824329162924bf18a8506c22a34387972329b561b62d885bd0c563822c34c6e90955617e42994a8b0bb159c0fd56ef848653ca59fc37f167d325659f96ef19295a5e1219696a68f4d1c0fd5857802a004c0f181beb06f0e5417058178dca12c2bdcd5cb08755ed61c49350af63065cbd1570783725c1abb2c46b179d5cc611d85492669120607a8481024d5c6e04397b4a797155411d93ca9feb11f47fa57018c9e0d2415b56f5884a0b6aa19c69525b93fb62aa943306fe3fb444556df8c82190c3e95695add25a52b6ec5eb2d771b84383508ba1760c6c845546185de518472c5699a63a2b22b46d2f10b9a191c91253a58a5215ca622c6410c8e4e9256ecadd188a317a5f0cbe108da2fc2b42c59b0b3208743dd9224abb7140cb4655a782f2559aac7c6e10961520e38187050b994266a41958f2122133c84c558f89a2134c8d6558da146132c84f55678e2a13eaa97c7e911ed527e323949eaa0f0b44a6f54e580820f22a68c5d50bf6592aa65c7e50d9152963dc87c90d9120b625d882ca93f3964158809f05f9527634a9700a93745d48b684cf228d524e07982fca91b03d434a848110ad522e0bb87150a2613eaa27c6770d8d50b611d85490b21507632382d31d514d5e9ab8004a80f0b1c162905ca7f744bc18c9082a7c33934b1453a7abb636d23f7c75706b912661b68303297a541ca5343b980b20ee43f887ef093255e29bec44b0c294dc631698209153617c45452f384fe4c040339224a5a3112c1f4525d8bde1c1a8cbcf430512371a842c31b06420c8c842508fa11e0c6418f9196a11f426418b908ea483154c4af521fa74e042a8f0c1a106e6074a8e8c54f24b9472e2d985c30e0d2cfe59f96ef2e362d428ccc4d52b0942862949554a10f160ca274fe981e63f9612280d32b193f36237978482231b44099958e8217042c10381109f57133426590829f031f6c0d1854f04e1306e0728c1a9e8f0d949d581a129c93cae23d86c89e431eac19e440388065a0278ec60f26021b2249bc5b10b7a1c1a43cc879126d3c6e1b88743051e3c6c1068211067e541c19842af855e027cb6f4f1b86e20a3c3a182e710d2219c43b887d29960cc278ac68d0fba606c238937c9dff1f74c0d847128b13b6e11b94069d8f14ac25548cb8bba232a05bd48b016d3a9e12882de8c8b10d4322843c9d1b052cb6e94629d0f07d41704e39a10e466418c90a2816b00ec133958301691ffe3ff80ba919700ec16488ca85ff094417f4e278ada5342709d46303f1382699786c29bb700e40e280bc805f177401789609b9f1fa43634dc59b8a) (q (ReplayFast.packedGroup 6 0x214a2f93f927bd429600c812526a603c49fc50958fc254523bcc1b1072608023bbc7790f4a1dda848c60b26293cae27894909b4b0d641aa8b838c9e3dea5bdc68b004d1ca607a95948e3b1c7439487d28d7f1adc35f982e967749c41e44afb9aaa2db42a78d4c952317ec2eb82850c491006020840094e732dc2388ae494db41ec7d5907c94d30a149284a618f921eec39d47fba2d645d496f90768c2f1c4c30b45bf808204cc200c7fb07950eee00c80fd01f208c411582250b0a1fa434a83bb080216f42da85cb0e221b94c1794490dde4abc30f941b2916053c3a9802d108611ec2df86c908261ce4498d3751942126669e8ced1a8634ec24c8cd09087087411281fb03fa035c1c9464392be325a300c7db283e0eaa200c0190c021a543f4847b0d921ce4397862b0c5a16fc2009847002e486c36386770832296c4fd8a6f0dee6032300c3bb0d2a1fa407a8231045608742c2843f0e2a522c28998510fa64a3c22c84530c02005c12885b92ff654b498c921b252214ac3a68707086a07c43218843228644f489d9131202600d42c484cb11c1210eaa28a6e8c874584892910d226e0aecb7e4601803208acc28845329161a5428983bb01ea03f407c821d044a506ca968e9d002a01149a343bb8d2a1fa4118822b0b0a0eec38a948b30a21b9422986010c8600a4258464380321fa42c282310d2a1f4c36498470c861b1a300c01904560eecc28845307c2161434a87e90462522c37287150fa6144c11286010a561d542039847108621fa1ddc47b07751d5e8fa914288ff00643a98757308d0eee34a87e9289e1a543f486c9003211fc49886950fd208c411285850e724b14397862b0c5a16fc20083bb0ea6611c98d825306aa0e6c33d86c694b30c6cab443bb88021a5407f80fd04f20e543ad86e907761b1a520c4cf0972472250cc4cb099212d48e649f38a9a155c2a98d8e877719ec20c841d082a27cc50c818d26ea0eec518cda526812866b9f901293e75cfc89c913b228644c486489c5850612e4a9149818d2a057a23fc47f2f8924c600c860112621d543a898470d2a1fa4795493187fe1a543f482310b0a1f4c38985be90d308ec11c823715f518061ff88690c0121d612982510eb20d72434c029002e03d4115821d0a266144bec816b2a5918062e085be8b9308e411b897c8b7f1a5407e847b077f0fac22f43bb96fe2cec5bd8b4d16522d74b668875126100ae015837906ee2e0a015ccbb06fe2d12013c7df2a05006600c90a5004d00665208019077e4252013c3bb004e17240158313224d0efe1df8a72877b11c4a1a40218fd24d5200cca6d0032271401085bf04fe29041de8a191302552c99e8a5913e603b4347826b05da21a495a88771112542c4988a61152229a200cd09114820eec00c8021020602243008a31214b14545345091a122271284ac3bb1509424601085bf04fe0eec03986010e724012542c7e115093f3616794cc9eff55f416b4f3f8cf60b6277fc0ab05c13a2e24297c49c6f109c0fc4d5f8aa65aba518c981047a0eec53987e10b2632544818a59242628c444a89f2992b039423693672d851e763e1879c967f00dc7454a9b89de236c54d47f38fe601fa277c48f09dd2ab623886ae95431f641be934326d6532254ac24303f12a166af971494e72604236847114b251d45364a5f847e3bfa506c23f26cd28163ec9829253a5b0a49cc37326750eee28093dd127214041dd982714d124e649c8a60936712ec8e449ab8d163f324d1c4b521350efe1de83bf08d211acb7f8a58893f4bbc26e81390db2619424f48e18a1a23841e349398a06297a2dbc7df0d610eee59f83bb14c10f068db84b723590eee1dd8939134617242db83c1135628345028c9514be133c25b8707236d26ae4d985030ae226aa4d9c571136528365568503152928165208379141a140c50249a38ada268a502ca4106f228121ddcb3f12723cfc5398a8503820eec5508a40877700ac1dd80191c6e3dfc0b5909095430dfc2b58aa094e73cfc84a8a4106fe15ac53950959272070464a8a5f1eff00ac00c83c11efd3cfe0e08b3f127200ac00c83c114c23cfc64a8a5f1eff38dc25b816b21293cfe79f8a4106ee281279fc50314820ddc5064e3787760f0425d84d1234d32561dd83bd0782469c26e91a2967f14049ee49399272297a544c28320212996419888b075127f63a087db0ee5279e047803b0bc60af431f83cb1e7e225a4cbc0b304e124e601583bb00320f0449c960b23fd24e62e485b721a9097688882bd20ad096e11487d2804f096c300825d004e281212ec18d21e1096e39780270c020eec2df83bd2296455c8c18e37262a5e8a013c02707760ef412d831704aa097418c831b13fa24e44f398770f2a427485289970e5e42dc7bf957693cf61e430049398632279c1dd83bf0782427485390ad216a146425e893893fb27f43004a49915e380a4f5c1b106a9128e2bd85790945279e0c6860093c300ec0479436930f177431b950504cd24e61df83c115124efca5689870a722a5410c87b70b3a24e24cbc5c90b6e1c1c87845c5967e3252013c02706be17242db85c50b7e0efc4cb8a491fb20e3cb4589eb13ce290498e854513c129262e485b70e0e18040c69870932f172401585b7003205ac4cb870730e1265e00c802b02d661c401386010042) (ReplayFast.packedGroup 6 0x222495a88910746038c11e8947065a085a4dec7db2fe258cc4b8495792ae224cb19429b867a0a6c19f49938b9616e42e385c12d9d23be129911e8657264c1958a5313ae28a4477836d13f123beb8e89c101aa26f2195ca99211e073c1958993049e27bc4778a9a95330cac4c98a9913de23bc54e4a99ae3a26f406d962e937b007c127801721920a0c04490128657264c0e783a304a6093c12889cf137226fc54c87db211e25cc8648ebb220a447c071823d09d20b9419b88911112085caa3832b137923be47789d6953b073c1278a9ba19209ac4e94a99939e0d9c4df4a2381b626724c9c993139e289c129825106aa06c44db81cf04d6294c12790c906ee28424c9c25304a20d540d88a231326267c1bc8998933700f4ac34993839e094c12883550362288c4c9899b04d621d41bf838513ae29342a78a9905ae093c54d843121ad2a6e199824f04a2431487f841b21ee4b849198845085a58648794a9986fe275c1288f70933728541bf899a932727041bf89929447073c5118a9904d62a7c4dc4a2384a609441aa81b106ae1cf443a8a1513a6288c4cd82390a9e2a7254cc24f04a6437c12890c306aa06c41ab873d10ea0ccc54c8a9f15360c6c18c90ef20c61cbc7904a9f84a609441aa81b110ea27044e489930fb608e48e84a9d9f0229e4a104a9b866621d4129825106aa06c412790c30336073c54d899f135e1f6c1d588911112221c95a9377153a25249dd4a9d8a96269a54dc24f04a2430c1998a9b21da2a7487484190856439487192e1259a586254ec24f04a609441aa821906ae1edc43a85430aaa155c2a78aa31b56167c21090e29537093c199887504a609441ab873d06aa06c486190df1ee22a664eb89e5132a153c11c8f810c023ed401d831b0bc261146da4a9781a64942541c2512e8529ee32a83bc94f3195405582de94ef2674059897a8daf16e42e0862e85370a6c36b4a4b8506404a519c2511e7d287606e925093e302ac8ff41cf93e2093c1288c25039d286e50d8a1d13aa0e044ce4a1d86d20dac4ca4a1b93a227dc1b78998942705dcc2849ab8fba1a2c987946e92d70ae40128251002e5fd217fc0db2dd5073e4f882ff039e25ac509848a92d727c450d89ab2d3e25ac50e846d1426263a512c551130926ee2a98984935726ac4f88253049e0944a9c82f70f8608941ae89bf137a26ec1819124943b0bfc1278251254a29fa50dc1cf1356272a19cc339064e0ca49964a13849e094495249ab93e2093c12892a51355281ec158390935b1f6cc1449ab93e20bfcb4f89ab135a25ac4c7846d14fd26b62dc85c1049e18bcbc949ab93e25a7c0e782ff049e29f4554898d12d64aac8688073050a4dcc527498981ca54524b5c1cf13e20bfc4c4896b131926260e789f105fe11c42378a7c92db4fcc9cc896b88d6260a4acc79f087a034c1c8491192222a8c4d8854d1515244648889af0a8a269a488c5490aa62a1a477c36713a9236e46d899506ca275246dc36306f6267241cc9d714a60dc451444ef847a26aa274c3672fe10bfe07f86a105fd073ebf289f12a72094412782f7043a08943e187bb2952172c01480250b8e073c20485610a7a16742889308839f27c4b4f897f13e254e43dd8251049e0bdc10e81cf0f8608942ce85010a7e094c1ae84e91342285c3878a6314b628ac277854d11b62562274c9f12a72093ca548251254a0bdc06f821d0b72005c3dd81cf0b3e1f0c112921b003e08ac2ce85cb005214fc25893410a02094c1ae868514f22a0c4d68a970a9a20e4274843b0d02278c0599058907327c41278251254a2a7417b846901be5a7c01280170156037421482d906be550452541cf93e25a7ca9c824f2952094495282f701be087412982250f860d7411587bb0d0a172c014801f004a005c2a1933b0a0216549e1856109624d04503898909d202ac06e843105720b641af883915062a7c519896b135a073c54e483993e254e41278251254a0bdc12982250f860d743428839146a24444ce4839857215f44f8824f04a24a9417b80df073e20e44db8aaf144e08dc0d0846f02e2209a41cc39f0afa27c4a9c8251049e0bdc06f8685254a1d0c41c8a87151e269c50e81ab0fae08dca51483993e2093c12892a5107225b44d78aa5039f08dc0e7483992b22a6c0d588ef133620e4a994989932225e44bd898b130a2a6c4c44a079502286c53a8a79145a2a6c53d44e9940e13a44cd899d135e269c54d89b689d313a451a8911942628bc51c8a3b07421c3c3eb891089d316e42e382512686195434182d706be13a45128aa5155e2a6c54744e9846e13a45498aa715322842274c1a1073e08dc2be87430fae29dc4aa894d1182085c48584e91d654d0e12891fd2dd627944f789d313be2a6e3878a9a940f2a0c54f8a33135a2a7454b874106e61f5c0d082370de6281a9a0c7c92d794cee2d084270b9616e42e385c104a210948fe96eb2d9d4c6e345846b2e654a762a39420a5070c640e6525184a253aa8e8c25105b20b5c32a80ab23a147fe32a96ea9d4f036c33d8ea6a3930344b8f51c584a646ee8e1831b232946de129825107164cc28d7c0db2e39468e05596eaa1e30344b8e50bb84a21a0416c50b9849e4322847c251211d3c860c69006865f3c8419750b78fae54da43ac1bd10e9429e2dc85cb0e0d429600c8249214a))) (q (ReplayFast.packedGroup 6 0x89c12d486584762192274c7db09d129ee11d8d5e9483132c52045b78d1a16da53cc03d078d29de1bf8f8088af160c22b4a3984822e1251ad65d1071218e1258862946758b41024a2d8dd23b1a515c74d2d2123362ef91988a1f08f41d841b78a1e2332041c1b70105289e388981494471f84bdd4a1d81363f3250dc0031c95282e0018ed493ef000c7ab49ef800637324f6c0031f7527ae0018fb693c7000c70749d380063ef24e8c0031f1d26be0018fac929b000c7bb48ef80063ec246dc01905c6073c9a2488180724c7a435c23b266921963ec948090c759acb4148398c96499a2b7c4d32f010da611c96d286730944bad432b863244a2138c271239220e2138c24504e208141af8339239227bc1b494db06550da60e789d304d6001c4488889110e4ad49bb89dd01ea52341f79393245a27940cd854727750ce6102835f039e0caca6d888d10ee47244f196cd13a50cae8e489d684e308141c785cb0b72171c2e096cf039e094ca6c8271064f0a3c51542e584a20a4e33b91fc84e3007c1278251002e09c486082830112403a138c25329b208141c7835f039e15bc9d9829304e2275ca6e89dc84e315bc9d9825504e10a4e102835f039e28dc5278a7d2b82219c95a887d11120eac1d487a5279109c6102835f039e282c4fc94dd13fd08160e7825105260da4a2882e506d20a4c13881cf07463a9c43288630af206ac195897501c608fc19c80ab040a2774347846d28de209c40d92b510f6251c94b832713a50816172939d04090ce610282710ae20b943f28677254e16e401285c7002e0ce4204847b300d0ce617282050cee21aa195c20505ca1f941388677254e15c401285c72766034c204981885cb0da4149827105ca43c419c888113ae274c19589e929b6222443d952703662794a5e89d086570cac172488185260b9454b8270867309c42b88204866f073c5438a4515164e8c4ef43298356525a172c25105ca0a4c477832906d2073c1d1824f04a225d44f689d701c61a3411e87df220a432475d83370672274a194c3690526073c128945085270ca4149899290d709c410285710b72005ca23429386d2073c147829304e2094406982c5208d0da61298251040a4cc45154329a11e0a4e149832906d20d8c1b08a3313a1219610287e504e23a9c33b92a713c90da619482931466275c1b489f890c709c475388399f4627a2194c25304a2081499882930652275433b97428eef0aec823432984e207041298251040a4cc433c8a2305bd0a4e194883904a609441029331039e0a4c4bd8a3913ee28dc11e868d06ea11c44ea8a7907610a4e41c81cf04a20d8c1b08a0b12ee274450782930eed20e6138825304a208149988a2913f20da48d789d68eef0904b8e82d9015629ea293c15913090caea07820484e309c4194d7e304090b9616c868104090b36a6d92b705d90a4e3ee8a0e852328a40d0899e84e309c410286812efe09c61298251040a4cc413889d5052223bc4e9830313a10a461298251040a4cc450d427184e2094c12882052662073c1478a3704a609441029331039e0a3c148829314360944ba18253040a4cc4928841d085e19dc2149135226228e489b846b1a6109c6166825304a2081499882e504e2275a172d0bb04090b3615c825304a208149988a1b05990b0634687dd25b62194556427191b64412102c025002e0cac15c883904e2287410285431f0609c410282e5144e0cac0e782c1133a155451b42cd84a24412138c1cf065609c4160c28f04a220e4882427186560b945138205057216e42e383290d063e8c51b8551145d0816195825115520b941388a29040a20e4513913d0ada159c51b8a3504823ed2138c8390656073c12889ae840b0b9441c832b039e094410294511339081610282e51072289c19581cf04e228a414781a12856220c440887b106e21ac4a6982d216e25f452893932b82290a138ca270656073cb19888911164ad443d8863285609c415f832b039e289cb198889111621eca1589170a4e20e451387770de20b948e289f684e30814172883906560ae40e785b90b8e094488d95c1145a09c488e82cd0d064e4c53b427185ca289c19582b9004a094400b865d058228e406e841b291908161728839144e0cac0e7820515060cac513883905ca08140e7825104e228a44d7c28f2236149e4f58431065108160e7899f135e26743a0828f29d206ac1028883110221ec4da888710d6222429395c1137a0fbca4689a49507293451a87db051e480c16495a884e3068c41c8a2706561f6c11c827105923ed2172ca9d04a609441ab87b706aa06c443a8a2705ca150c9c48a3b9506155451d42e584a609441aa81b1065627ac0558a9d05ca289c3ed819b06ae1cf441c8271153e2aa632a9742953f50841208e8b13612a76195825304a20d540d888390572009400b8a1c950726bc2a389b09477153c55142e593d60b94194ca8306550b96129825106aa06c4055899f144e21d4526854f142a08640cd83570f6e1cf441c81cf0746093c21884290b3e465488d90e9149e0ca417287d91cc527ae41c9251065520e6513832b0572094c128837d070e20e44f5899e944f0cac129825114a6289c1b1837b147627ac4db4a27839e273c85c826b144d29e6447892b112220840e782512e6629e4b1a4a9b8e7a1d043a196d89533) (q (ReplayFast.packedGroup 6 0x1f5c43a8333039e1a34102835f015a055c0718237262e0b940d187410de6277a0abc7d7040a0d7c0e7898b12ea1d042a7865d125e258a056c05b0fae21d419981cf0d1a08141af83a3057217240568983131625f42be80ed03461d042a78fb5075e22f432d88911112221c46092b512164dbca0095c10bfa055a056c875015a153c53140ad8fae21d4199820506be02b45268a9b03461bcc52241578daa1922056c1cf01c61f5c346820506be5fdcaa097f10cae02b40588891111220dc41088c1256a067444a92db05da015c976885f0ffa0ed4759896880b71b3c13b805b02ae074c533829105fe08141af8a43145221d48db8a4d14a626640d187d905310bfe102835f273215542a48553145e21d48db8aa6852308141af899d153e21d44db899f14764e620e9c15700b609dc36781d3134208fc102835f039e0a4417280b32862484c481888f285e536c5298a290e9e5b62148c20506be1524148939913ad074e0e7820506be27a451b89b1016621d411b9431154620740d188331222074a172c9d510ea279214cd4b506465cc2148c23f040a0d7c0e780b3106a50c20abc05b04ee1b3c4b8898d12f621d44c58549040a0d7c9cc897c80b709dc367820506be016c4b8898d12fa26ec9cc405b84ee016caf9820480b70bfc11f8577039e038c172833304ee29ac102835f074619e44338291133e259c52189f92dd602ac0868827280a206c40e8299256a22ec4199377289a0734706805b02ae054c3ba4867839e08141af87e123464fba17fc6cf14cd0b9613b8a6b040a0ccc1cc8025002e037417289d884ef29ac367820506be073c13b8983131a25f4a6d939911222304a2683ef052628944c84293840a073c1c6838f2d1625ec4ba93a3131509de10281cf05fe200c13b8aab14fa0e341c78a3713d20a3cbe395c107de219cb45887d29d22a8a13bc1cf040a0d7c12887e127de02ac13b8a81071e0a4c4ee4277839e08141af87e127de536c4488821112a00c444492b511824e64a1d81c10d1e5134a0095c126ee023c456851f0fee09da456c059076e08141af94db11261f842bb81cf0746244c2719289115a229c00788b32b46069c54c8a16900708141af81cf1486294c1c6838f1452275c14797c72b820fbc433968b10fa4f6452642ff85fe299c51e87d9038208141af81cf29b64e649f78891111215442a3882111824ad444a8a7504ef00c403980ab039e093c128944d280257049bb80932b4622e4401881904ee02f4bb492ab0d7a47f217fc20506be073c17f8a4f14fa1f6cbf88889256a608c4e542ff839e08141af87d905fe536c9cc93ef112222242a885471042230495a8895006229d43fbd44d28025704c1195a31e8a22e217fc23f040a0d7c0e78a4305fe28a41c4887513ae2934a8794fb11fa240c95a92132b820b0ca3742ff86661d7410283930cf60bfa367d7e510c229fcbf186ce8eeb1fdc45995a28d9f283c557898f136a08dc0e7868f0afa25bc102835f07460e5452888750fb626f455293ef1122222444587410a9e02b40588837110e230495a891712161dcc3ba819d24ea4ef4a0093770bfe1b3c9994a09a50641324ccc1cf0d1e15f44cc8237142208141af83a307360e544fc82b9066621d43ed963314122244444888b0e82153c7da888711824ad448589170ee617649de94012b8217f43678648a4175f944c65203840a0d7c0e7897d149a0ca451451ff9552066277ec5eb1df943de2b381b321ed47462f38706a393328c65385031941471641f873b1ee246be2f28682a17f01b485f51998a9e5f428cac7dd27594476059953ea2373e3c0fd50ff814e194415950f7848a4d92108c20d04220cba879c24303f943c607e802ca1df0dec9cc50ed8b02159492493290fa543960699654a1c341a498550dfab66118c30a50c588e208fc9b450c388de59e238bc4f70e2e0c4a85dc0010016058241dc83b07b542e61a58394a16f1d343cd48558a0650ea314c85504ed189e31485a30c4d423e019807ea0c71834c044019803254ba7e6c0192e353f2e00c968c9f7b0064a414fbb803261b27dbc019295d3ec600c93709d1b0064746469980321a62203c019080d187e00c861e8277006409d4e0980323822252c0190949384e00c8e1291ef006447b4fad80325ff27c7c01928c53e0e00c94e69f030064c1041af803206ba7bbc01930953dc600c98469eaf0064b3e40a9803202a279fc0191f95256e00c895a9e430064a504ed580324d3a763c01928bd3aee00c95189d4f0064a8e4e8b8032506a731c01925e1392e00c93f89c1f00649054dcd80324cba6afc01924bd34c600c92c8970b00649574aa98032483a49dc019242100b600c802c8b9b00642e6432f911a222443b887b065d0c26184830b849e4014185818d15510c2e1279005031a4182184c24f200a5ec454b8aad039e094c185826b007e0a14895830923210c2e0e78253049e094486c90c72182437401f86d30262567c52c893b051e0c2a54bc151155a094c54b828521192ab61279005032e5e8c0c68205214e1e545c28aa904a60a148958aad23112e16129824f218e435c8308aad863213345004aa9850a41fa54fc205236e0e3c4ce4a9d807e29663698a58952f094c127832306324382543c6f70aa21dca138c27104aa27ea541c7c30d910cde19b8a2e84b7) (ReplayFast.packedGroup 6 0x25ac3ca80ad005216e400b802502d6486c0ce891110ea09dcb7580ed132a154c4f44277840a1e2c3bf87930f2a016c2c285cb015609b41ff84332d021c543e9845114250676129832b20f90096102879528ed007e102878b0f261e54056801f0a2a543200fca6b052608141c6838f0382016c1af81cf0052007c0128251002e09dc3ee941705da06749f742eda406275a149c205071e09444c6897d12ea0a4c19c841123f90b9685a91ed213d0b3611f810c85371f7435840ed839e2a3c4c28a2f134e3b6c4ef40ad88d203b40564299a00a270a076c5cb0b721c1c3988840815b02b407681578e5e2ab2076c9cd12e611c44e540ad88d2016c34a87e90e5e1b2202dc05b14790246a63901080bb431c18d90dc80b70174535809100b625fc7d18a5708da299a048c091134227ec02d867b14b611a4014801702b205ac129906d0d8a0c6c39793fa812327ec4bf805b08d20814129802504a2005c1cd839101ba60ac10c8091134a11b49e189b081230944129820507360e44c158219033600942e38875081211a40148017278619dc21c85430f2a05ac04889e9151602cc0ac903e812308141af846d0fc2265c4ee405d80b625fc2378a5680b708141af81cf00b61a34056805d01da038c14880912fee5504a6d82cd112222244478821256a24ac44a92db0b6e00c402b86390586055a148c23f01c61f7434688c31176510c4378823125a4b6c176810f021a55343588057006218e40abc5d1050e4ffa048c05b00ba03b452180ad047e073c3ee85770d1a4e5c759815705fe02449bf93870a3e14841724091839e0c9c1f883f3076e038c14892d3218a3e7c73788fd006201642e885f911d2199493689210e8a02441dc85248523073c193823f0a92147c2a28521053251bc1489213120659fa14cc3b7047e073c07187dd0aee1a34102835f07460a6478a967f192a174447e92a30062016495a887b12164e9c14d82ec85330f4c3ee8577039e1a341d18501065a1ac491b8935125a1c2427195b7256a05b414c82ec865b18642e885f9061248ec9148922864f0fcc11f80e30fba1a3496d940510da4ad44828821125a50b4087954d0d6200c42e895e085ff02b4076823f00b61f742c385770d4a073c1288a5f28b2164428f85450a420a4405582e50916412a172c50107a6073c34683a31e121abca2e89350e12138cadb816d05330cb427e8a20852308fc0e780e30fba15dc34683a328de26ac413881b0c32139495a890b06120bb4196862882af03b402d805d14864e5c05681cf0fba1a340ab886d126a4b6caa686b10ba20afc0e1cd9f116e568a0abc1cf148608fc0718821021a043c3ee89050b22606c2bb83a3272e3acc047815709ca140c10b81c30abe23c445198532b460b020abc0e30d1a055c49692b525b60bb4ad192312511055e346954d0d62614c918957881db25f402e8991130602b40e7805b0d1a08141af896d29b60904bc288911112223c46092b512565134ae085b707de1744149897102ae15244bd95a3051e228c910405d80b602b4102835f00ba25f4512896c80bb016c05687dd039e1a34102835f01c608fc076805d0d5e0ef4a7d8935125a208446092b5021e00c40e78a430fee285202ec05d0cba19540e785551f3e02ac11f87dd285e4a8cb7589b880bb073c34680e30fba290c14893b1039e038c346823f052221b417692db0cae196c32e87dd0aee01744618823021e0434143805712ca0a6202ec1cf01c61a34148886d05da4b6c32b865b0cba1f742bb83a3272e3acc1db809300ba0b94143829928de3e7c40d85470ec6242c222870d0e1618a2172c1cf10da4b6c9cb80e30d1a0bb42fd86190cb643142a885470612568c91488b08533220c102835f039e0e8c0188287274e561c3a1880f121e024414d42918cae197411f890510422304a87810f021a00c49cb808f2499073632d865d0d1a08fc07188911112208495a810f021a4b6c1768031050e02342fd881081db073c02d868d015a038c3ee8577040a0d7c1d193fd2fee55044b694db059a197432d876311222224447890b10424ad449585ff112a4b6c2db8031050e023440840ad839e016c346820506be03b407181cd015a293c55597f72a82195432e80ab2dd627a2056c0ad2fca268213bc1cf01c61a34102835f04a2293c4d897f72a820e3c32a80ab23fa27a20e6c0ed015a26843ae81cf01c6016c346820506be00a400f802504a2005c1c788032fee550432a819d815650a2076c0ad241625c2056c1cf00b61a34056819d130625ec0e689910fae06840e780ed0afa08141af85c912fa0ebc44888892b6e4ad4aa382ed065a25e20e6c1a1039e1a34102835f0eba17244be897727221f7c9f483af0a4e17444488889106e4ad40e695c1007651520cec05b015a067411b81cf01c609dc086881b256a4b6c0e78327132509de014801f004a005c05989da833b016c51e81cf01c61a34102835f0339074e841831b20d90676bfb89f12a8102b6056819d236e29ba0cec029003e009400b89db00b602b40ab8237039e038c43a820506be02cca189541103a20cc0ce8aa714225354549419d804a070400b80dd040a0d7c12982513056066c50489f882af0704102835f039e0094128801713220e2c06e897512fa5e249f440ad815a25dc056875d038226644ff40ad80b6)))) (q (q (ReplayFast.packedGroup 6 0x34c05585c90b9615fc2c2851f0a4218a432b8c9904aa2f1a32bc35f0fc2195c65693ed15c9195e1af831929b62244444882110f64a5c32b946f16360e3457946579ac20e3467a462986be2c5c65b8d8106320e3467e8d1d067a08f4a7183a88a4f17242bf851d196e09545f2451d8b9216042a38cb504aa2f8a271c35f0b0216146ad8b1501ca11b468d84e18fc254fa26fc2071c61112601f9030877b081c13784d90982135c7e98e8f1edd09be73384bf09aa39447478e3e84671b3436886d326263c4a103c5cb03e209bc2e585c9040e07c422483bd0d5e559428185cb0b92081c0f882330afe08842c284df1dc6138c33584e1031e56d2271c5c90b9607c415c84df0a3a081a1dec5c90b9607c415c82070892137c1de84e30a3b1a0c35e84e089c7112426f85bb0cd618ba270c2330442049c3248ed689bf150c8fe95f12ac210ea1dec5cb0b92081c9a481f106be16042c286550cee137c6ad8d1b0c520ef46bd44df9dba37dc28c82bd1d123b3a224c5430bca17a421d95f123f9081e10381911dc5081e2bf8657040e3472137c54309c5081e2bf85810cae35e42e585c9269211246c087410b0635d42c28d5d06be08cc2ba87db040e35fc76e851d09c209bc7f28b1684df0e7407289ad047a09ba103c39d0aea1a2c10344498b0615fc32b8d750b0235e42c28d5d2692172c0f885c90a861f143de838d196e33f468e87470a4e1e6433b8d7f0d161f7ca598cd8840f3b7428c84dd09be242c3da8889117e0ebc10384488a4f1e4c2934657a692172c0f881510cae1abc0748e15096a064470c46af8b9607c42e486af096a12fc25e87092b321cb47b747099c323f7c3c982c91fb91abe9a485cb03e2172470a86af1f8e132c7e9879305923f42357d3490e11195e9a485cb03e2054435786571c2a1dd407447098e5a56647e984d51eb91abe2e581f10b0215fc2a58cbf0dee4d240a8876302a2064470c87171fbd17263fe85c90e1a152c35785cb06be150c3e787c50f7a15fc11082290b0a07ec05580d901a6036c56d8c4318c21c246178c1b18be19dc3cc92cb1ca2135c7ae8423290a532a3fec6af0b964d243fe838f0e123b723fed3490b921c342a586af0cae3b723bac7750fef06447e3477589961cbc7e9470d8d5e17242e585430afe0884114858118b2036ca60838f03f616042bf8cbf1b1e1bdc9a481510e1a1d8e25a8e151fa61c5e39780e88e1b16042bf8cbf1a060644a5c8cdf06063c5a357c5c90b9616042a885450e1a1abc693838f18591c362c185811b0e0e3c62846af8b9215142e586af071e160461c46af8b92140c2a285510b960d7c2c08c5d287608cc23492f70c9117262c08d3d0b960d7c2a1857f0b060884357870d0e2e313c6bb94c119fe32ec68f874704821f842e48cda8e2f172c1c7835f1856160c6238c090afe1abc38687e1071a307c3a382410b92305a386cc4b071e3602357c547088517f678984dd1e15172e2a18221045216040ff80db0b9617f435786cf0dab313c2a38c488d9f15442a28c5c8d5f08a42a1822103fe07f42e586af0bfa1b3c36a85510a8a160466083751a4d1b561148543044207fc0fe85cb0d5e17f436786d50a8e32ec1ba8d1e8dab16046be838319691b3e9a485811e6e3cd421184111e5a3ccc25e85191a7917f635782290a8608840ff80db0afe160436787090daa3cd421184111e5a17f479947098afe160c2c08c5318b2123c62546d58b961b3c32b857f07061b542a58cb68dab15fc2c08cbe8d9f1abc2e58543044208a40fe934903fe036c2bf8f371f5e1c24208842924ee1db41638c608d5f172c2a18221045207f49a481ff01b6549c2bf86490d5e3cdc38486d518961b3c6c047098afe160462c8d8f070632fa36ac57f0a963552357c5cb0452150ca9386490afe1abc69f46cf870632da357c6490cae15fc2c085850a962c1232bc57f0b0616046c58d8f091e3602324c5850c9215142a38d6108da2c6a324c5810b0a17fc23695d48bff2c542a88b1e8b97150c110822903fa4d240ff80ab2a4e1f143de857f0b0a1e7c32a8429083a19dc21785cb160217fa314c5810b0a57e46ad45ff8b0216147c88f591f5e146425e8d5b1af651ac58a45cb8452150c11081ff0f8a1ef43cf842f083a10a40fe93490afe16042e58f911eb23ebc2fec519097a35e22e5c2290a86549c3e287bd0f3e19dc2bf85851601172638783032e460eba293c5270b9257c475745c9859249da2e3cf331e1e07c418c8e488a4f388c70a82bf0a3237c2272c83d2831138e110822903f637dc0a880e8888b006c04443f186463f4a1d1c3a31cce0c6c71a43bd8d160ee6120978487470c8c18c8f2686730394a22432d8dee155c3b9432b8fca51ea193c66b0ce61732185c66d0cfa3e0217fc0a303265e92176c46d08de35fa149c041078d09de2ef84d50ece57ec1e641798e2e05e427c41cda51e23220cec19b2771055e447892b0fae1a3423893fd2a9a0734358401f803e27ea012c0b329a5007e00f80251386073c1358a1681db093c14c40ad8e9a59da02eca970615016e892831b22e900a6826831b20bd0096129824f00b9007e0ab805b003e25cc4e086f1040a0d7c01289cf0fd21f6cbf8888b122e491c32a87710e821d0c4e48875137d009610287930f16491a00fc5cb0b721c1c1028793003e) (q (ReplayFast.packedGroup 6 0x9bc248857f0b0215cc3ae810d040e08cc0a0957d02d6004422180e9099e0f72074cf8b01d238921eec3dd0da23744ae48f788887381c7a880e98aea03a21eec5e1269a5712119c3bd07e209bc24885cb1e4e3c4c28f8f07138a5872103c5c900aa3ba40fa81510b96013c216816b028237f47858d7301d104362e480551dd208bc11083f1033207d41de826f0922172c2c1858507a60434209804f083e05ac0a08f271e2617f410384b91ab1043624884930b920154774822f044206640fa810d0b0215fc02a8ee90ae61d7424885cb1e4e3c4c28f8f07046612e42f0934d2c7504362c0857f0b920154774822f044206640fa85730eba487424881412afa05ac0088f75021a0f741648e251b46359c6f595c91c0d0f766f08f6b23ce5724740410d8922172c1ee810d1bc23dac2708e8087bb0c141ee84431b46385470384e185061bfa1eece831b5239ec73980592c76137493288970b520f72221c4431b823d7435795ed07e5110eae28625112e0a0c3f88442877b0fc42e485cb00aa3ba478b84e11caa07d40a0921d2afa05ac7ee8e190022013c16480e91eea0ef21f8c18d1c6209bc248858507e2138431496590d9a13741918f8a8d9b124413783f109763652314c4910925138624883231fbd124624884e10b92015477487951d621cc42e585ef0e0e1b8c7648f1689231cbc39886cd1dde124427082850c511896164971089c31c2476185c900aa3ba4398872f1dde124414285d70be61e5475892cb0b9617bcafe87070c4a1b8c48c8f131e2e13843f883f28e131cc477183c30e5e124477785d70d9a00fc73683cb1132246c54846cd8b9201547748eb11c6117262e48ebd063e58822e4c6cd0b96015477485c91b7636dc18f8da7028255f438b8da28b931c242e485cb00aa3ba438680e91c62064478b96c51c311c36366831f0e623cf22e4c7091dde1b3424882870be6172c2eb8ec902a2172446c8625123e213c7a182c710e51c2639786cc8dff12dca9e46cd9df60c8475e46af806a015c141807e84df1234965934904dd195e0a0960a8c93008c15a45cb862e0c642e546299dde36cc7618ee300ae1754b0a92bb211d172e75e8e31063601547748eb11df5172671d81911e7a015477493491e6e03a42488e01085a3cb425b818d2b9236ea2e3c31d1e05061e45188d1030d0a4e7a682928b170afc6cf45758b0616141f6c60907d9149e26e83f32b7a55ba290c2e105b60ab41ca451f9bca0c6c6db451d8c1618ba271d5f70811138672183191e15137e0209356888737546d48dd107e7137494443bd9ec239f46ea82832e210e8e083893e85db178418d940a84df16042c183a324560fc472842298bc20c6cbb94155826255aa086c5830b023c8c9158fd082131bfc2d6922e80ab0154084810d09220a14777410d8e5e042202ac10d00aa15fc2c08154842f0bb46ae415596522f942a48be2821b04240aa85ef021a130473b42079e1e3c442208f0a82ab162c086c109259604347ae84d709921fdc728410d82124b2c2f7810d2ac23942086c10925961cc4aaf41098f7a1f142a1810d02121e62086c05502aa0434afa41558afe16044f981550a8a152c5c641558b0215fc4f98b890aa22e1a084c0550afe16040848155040e085c4f985530cee363210bc58116d5081e2a2854b0a9a2e3433b8b8a82ab04242bf858102aa15342a98d4c82ab04240aa80550afe081c2358b6c840f15fc2c0858516f215145bb4155842e05549a4820709b209ba103ce671f86135c1034217897e12f47e1820788423dba0aacfd31f5e13542108f5c821b01542bf8581021a3f045bf410d8afe160477a410988861604b7b8b6700ab01547678109077a015426f85430452088410381fb0b920704af8841d2b16105c2e19313021a05540998e9f057e3f420aac0410bc60f14450882f02c60c8c41282bf1fdd04367b78f5d1ed61d9c5b4410980aa137c2a182290442081c0fd92cb0212130426b8f95082e3d72084c5430452088410381fb0b960154069835f0afe0424214841d0f2620fc7c886e30c92171c65b41098a8608a4110820703f6172c96584df01a602ac2e4858502120434271865702aa49dc2088fbf15ee11b468a41558156138c2c282bf1a3e0d7c1c68ce315ee34543a381ab067e5a24a37410d89be150c1148221040e07ec06985cb0afe16046bc8d81071a33f43a381ab0c5104262a182290442081c0fd85cb00aa172415c835f0afe1d748e5958b1f4e147415f8cb71d3259bc2e340558b9215fc2c0851f00aa15442a58cbf04aa2fb202ac4df0a3e150c1148221040e07ec06980ab0b92172c27080550afe327412a8bca80ab15fc02a852706be08f408480e5021a484c44783a882130d7c2bf85810b0a042202ac35f0afe16042c286af047a0154084cd6b1ade32c41c6831919f261cc1d440558afe16042c28b0501ca0edc2bf85750a420fcc653823d073a00fc12a8155075222444108217021201543f946af8afe149e57382551591138626f851f099a150c1148221040e07ec06985cb06be15fc2c085850a8a138457c8b05287513862a285810b0a34cc2a182290442081c0fd80ab0b960d7c072846d09c215142e48581193609545e4451f8a8608a4110820703f6034c05585cb0afe160428f84e31af1147e29384df0a8608a4110820703f6) (ReplayFast.packedGroup 6 0x2aae02a83ea954f008c0804aa5907a09e2551c24503f52a86ae883128f1f1e143c74a9b9e72087454d4a9fad0212aa54dd68f0b761c2254cc3a705f248940338a7e952f019c13f49d78036275a549c05507cd2a3e02286fe95172f14a1d8bd695031a5c17181cf074e1fa47c083d494ff161413f4179a51e05e253ec4d7102129d640884db265529ce3a985cc93af00444eb4719a10e1c642e64a6b8a8e2a82532c5c3056917fe2ff85450a8e2c6a531c7ed3061296e9f5835d0eb212aa52bcb0d08d62c5a529c7e30159294629495ee949f15ac2454a4d8b964c223c7c78f07a929160fb923e94874e9421b4a3d89b613648e74a3b89a2134c26691d4946f1fcc1f44a2f955208d234fc7e305c6073c38f869f1f7928a638f872b07a92896a4f82f885e30b8c0e783a70c8e0bc44ee4a21868e0e4250ac3471423028c72c4a0f8f061e341ea4a098e4a1cdc1ea49ff843e08c409449f9825208c4ba949f3813e04020b1d34b02c527c669f96f716cd062e0598b5a830306040c5823493d3107c36249e5acae59524efc61304fd27764db868293b71f8c3cd49d9836a08d24ebc01d1f592756112821d03f926d64ea89b516b527561be837b16e1172610280f31f961a5c9cd947f0b9250724e6c4d12c2a1004450800b1016423a4e2ca7319711f3e34b95e5008a3eb41d3941d0f9e06d40a2909106b21edc36449bf89a2100223ace2b08ed0f1e2c484c908ea60cc1e3488189ae22024dec4db13770c8ca0649b9848648b245fd63b117e22624b5c96b236526de7c0857e936b0e1c68949b18baa592a4d5c19303061cca4d3d4df05ff027c17f49a58326267e0c18234933b17547c4963e87cb11ec1f247f580ae17ec3fa4999ad823b524cac0631cca3dea456c8ad0c29256645696588f57161413e44ed828200b200cc4870ce619ac7b8801889d7089410c8487024e026434a947f0d8a555c21994132cb214d4bcc84890d2e52647f286a509d613b439c87aa91bb1d9c3b6914289db13b48869113221e256488444ed91ba45348c59179096e13b246ec8dd099213b48b9915d22fa25662c484dd18a523768a391450b12314c26e91488f5745dc8889181230a452c25e84ed8bc634dc1e244eb837a5d0c24383990f861eec4ac420b920223f446e88e909d613b43d5820b0a49264e02f9686932317bcb5d498f8fc626365c287989317170c188497192e22b4a4c2d74d22e5260e10f8231024d25fe30f853892fb481cb0f497b872a55624bcc2db068e0b824b8c971186525de19193fa92eb5d1c8ae4973a2260afc8c5497188da30ea4b7c5e1007e3ff20ebc63703ad081e348820692db537c15996e10b76373c317496b8646424a4b4c5fd062514de29b864d8c9a10224b3caf119d611b46774965958611b45e7496395d611b4667486f84d621ba4a5d72115e924fe5858d3908da355240ac08f038e00e405e8815000924d630f853e86a70d4c15b492f874a11fc1ea492da0f60c6489348298266071c01c81871052058a491c31f0642420a48fd08b06460c648ce49199952327c2358ca69223049cb18814f1d4d243e2aa854716d523ee0da802c91b31a54b6448c3a50209ba45fc91b0c4d22f60d98e8c916f491c456c41d2919221e07c80ef091521f612285f290e70924079823490df0a2c824929888e711cc74e486d97b22b0c5eb84732ec9219e2f297c090bf0d0494d485d89ea14ac29683d500aa59222cec7e70ad6167241ec06b00ce08d241ac28928190e8e01b83a2904f178c929482589b623ec42e960e904704f440ec1d904690ef61d383bd000d2046408881d2166135484d481d897a12fc8514811ae6e42f2407c69508f6215c231968e9007028c11a47fda3220a2481347f7890e19ec9c6405580aa42fa3f9c05520c50bfe02a82fe8d7f015435f471d80aa1c723e9c05530791f3e02a94608f970154b4a47c580aa5b7a3dec055302d1ed602a96ee8eeb015471442af80aa0aba34fc0550d3d1d8e02a973889ff015427f474780aa42a20d7c055035d1cce02a96e88dcb0154372471780aa60ba386c05530151c2602a91f08dff01549c246cd80aa5efa09ec055027905f602a817c8d9701548ee462980aa580a2fec055289117ce02a94f28b970154a7c45c980aa512a030c05500c10bd602a82f48b8f01544a5458580aa4c422c1c05524a9160602a92c48aff0154698457580aa492228fc05524b1138602a929489270154399449180aa48f21eec0550d950f5602a87d2846b015411a423384720ddc5328368817f015437280be8443015485f83e881d316a41fc40558466063471880e900aa01041108133098a0a4a110c22107aa3bea110c221258e3adc1178054844301542ef822084df018c9e3410d86fe4e6202ac0551dd23b0c2158ec3021a1f3c3de86c700aa3ba4761826f085a04346ce426f9d860f740868fb31d8608cc13795571ddd09be280826f0f7a1f2c30c873a816b071416280b4888711c45ef43f18b7a16d431743bd99a609ac63e426f87ba0ef41378f6087bb065c11943bdaaba08ce1de8db3006a03a439c8232877b3b8c137c0e90afe160c8e442339dde17cc14495ba845f177c2e3422181d24c9a103c66b0d8d03a60748191040e0c8c718420789223bea086c055083e3ba2074c5c900aa3ba4117822107e206640fa8151077a))) (q (ReplayFast.packedGroup 6 0x314c60c8c230fb609aca5844758a9631621e7c7b70f861b0208cc4750cee122425984750a6204642e494e12fce0f3a2e4c6bb0bca1af499e860b0b910f3e2598119091211d429886bd226e1a940819105079e27fc30489268f9f0a0c86441198a62122425982050232044c3e7888119fa034c0628b51010a22b602289d9005922063e7939b04de122423a86bd0966220420e87f4910311d44ac84888feb441489b90c92266024c89a4531891211d43fa853129c25f9c99e8489096611d43528103115a2652298c7f509661a94081939b2eaa5f9c80989950bae00d4ad9853121911fd624487f501a626d23fac48908ea1f3c21784b32736044c10286a51d7244c43fa80632ef2298c06980c508623f34487913c8feb273cbaa47cf8912046c08c84b308ea0ae4a7087cf26790f3e20e9133079e44d2244d6b512da5f9c23a867708ea12cc3bb8647040a0ae433984890d761ad48488d87293d122615c84b30eee11d43238a15090e58c489b86a5020644fc54187f52266220489884150856122489e853f121d22062fc904f007657144d888a1113209544178819118e11dc0c6844120de44d420c888122791fd625982b90eee11d43238a15090e1a94081943314c644fc89b87f52262105421590df227a5e5c4e547f5ab8a1fd444c90c9118e396c30a4a159fd25a3c7f249cf8fea4322487cafb121e2dc42a48d50837706ec76349cb97b62f5c2aa8b26939340b414491be938f2d7cbd04829898220a205bc03d016e29e21adcbdb06fa2f12091c12303310d461a8814906290d5e1ad81b512d20d5a0ddc1bb03721d6a184c309138d27062aa8b66916f5adc4884875a1ae45bc889916301264562259c4750cee5b44259835f08ea195415c839b072628cc13888750e7a272c4e789c11392090494e44b3916e11d4339866b0fd2121c9af867705720e6c1c981b109663e041248197030647142998a1525cd12ce23a8677090e0ae42594d7f862658aa674c1971d4512ce259812489ff13fcc2085cc94df1a5cbcd4a179eae00b42e58f209343417c15e9118916f0d7c23a865505721a9408186bd0bca1aec35a8d7f024a51fc20e80d3086219dc33588b7073212246c38251049e094c0e796c706ba1cf453389c3142e268453793cb04d633a26bfc2b91afe25b42594d879f0224ba6bfc47512da1af44c196b72c6218ac35a86bb0bca0ae49e9808501de0e6c6bf8e8b1af935fe13889c29afb19ac7c083271d8e0f5437586e9029d35de8a9831b224133a686790cd079e4302618c3a504692f2e960901492eb414415e910692db19dc23ac48708ea1b12461c5132de520e6025813c8feb010c2fd8285136114f64da81b11a3914c614387f489d71024298843c894b0294252840888eb121c9408839020611d427595b31186105c29e979d1af9230e275862d291a4c0c008921b09d65234b2c8487250256cc23a81031af914f62438dce89d711d44ba896d09d6552c243862d0c561fa415c88390d4a040cbe4915d2e8a445c363914128fe1a4406980c5079e459ca09841b1afe14f2275c7e9057220e424381190226230c88b8ef122ba436c363809309d6459a4b6c487250218b415c8839013625b24bac475090e45ca23ac487250220e408184750fd24914981801b00a60044b2c95b3057e18b415c8bcb201e4304141921b1862441a23ac48725024c0408182b910720afc23a8975082e4cf487f8ce905724cf487f976092eb0afc2ee87e9057220e424386a502061b1c940949912ea5d6cba1910b0c6e11040698d770eba0e6a23ac7e9057220e424386a50206046408988c30d8e4a043e8949912ea4304bad8475221613ae20d84eb133d35feb538af9072135f68a8902521b635ee2f182832ce10f3e2208477079e570a6bcc87326b911d67c3844108e918fe1478bc2812718fc0494d77af5e11da049c093088257747c34ce9857e43046b08057050630c25acc64f05612d466748b5916a20dc45b14d758c9e0f5241cc48705725adc8fe8cef0fd24a043638249107135ce5e28a8517ad2f4e653931d192d1c363f4873b0f9a1c3243fcbd317a2140c5eb470d8fd21cec43f870c9acf37cc1648ef08e1b1f043864d61ae9245424cad13f20260a244ca4d37a27e0a248094d31b0760ac25acc36306fa2d62674c37b070e0dbc6744d1d9a3a344c1b88ce09a3b0df41b18cf29a0741bc1919142932b44fc80991330bae00d4af147cf8f9e265267ec2bb1d0933d615d910c8eef53ac162877699d70ae4ac88cea99df501c82782c9228133aea9a8e8499bf17542e8915099b71774bbd4cd9a8ee1094be24ccf8bfa3dc2660c17b0456215a65fc22b0cce0bf264dc6670331325631687e90c561c8c2bf892f07253176051966698a30ad4c1f860b3075311e521843c98730d0418885c31d5113d627a83d4985b1fb4125969a8ca7194c2e64c1781460ad25f6caaf0b012f7e2e693eb1d4d2f2e7bd85b312d92f2651d90bc97131824c204b85874a0f54539c4e114e528be3a9835c93b32aa44ec40c1822604640228ebb018228ba50ad4df142a564407782348a673e0439d434b869614ccc2b4b698aaa5c5a58fc7930bd61f143414af18c9e2bc257cc7592ce92bce3e2875a8d7f17ac35f870695e30d241584aeb8dca4c22564c195032207ea557c21f04620482541c7b71505) (q (ReplayFast.packedGroup 6 0x5dac359ca9d03a725dc0e944ff8d6613fa741c7ad284127664ec8c269d0308742334e7db0be53b273dd30926e939de1a695b106290d2e1a5843a9ce74de497c87a29cdf16ec2d9862e9cdb0f54a4997009ccf154c2a88b7090db11a44364e65836230da54ecdab1539396e3d383969cab41dc26c91749ca30194b244e498f821edc39d4c4d989611c46264e43a28641bc26d91309c7f2e8c55e8471174938ee87f91fc94a310dc528843c9c6b12f48f14e318bda0f42715cf9716d938a683090cb098a434a712d80d1c4a452c26a918084e31f8c1384e25899e132c8a64e23a0c212ec8694e199f5629b4269918c9c2b3a1476280931d95384e6758a0f0eed378686b828523112f862da8682958b37848a74443958a2f8456290c30885383679f84649c0f398c17e4e01a0a200e48384dfda812451a6fbd05b058a44fa6f8c471174537ae7f591309bcb50248984de1850a432a6ead55100c6553c07982fa9ba346f484b84d92371373e83f8319225520ae2ea882b07953706ac380bd011e442a6ddc21b03f124be3f4892e816b0c7c05a4db786f64472196c385065916fe26285be950f1f645434db3840a384a0d7c243035d28f62698a3c948b0b3c5224c39859e30e254dc2ef1535266635a8998904b0104412458b8bba162a148c471052136a6a9c8fb69abf00f4b0b4bf99b46357a103c6eb040d21ce1d38872864f2fe41934da788de4e5a1a8c6eb06a1020e3a8808297f32fe400f4da3ad3e007a2c2c2690b0927861db89e08de70e143794111898e04426cec1b53049365600c9660932f0dec4cb4d8f84763fb2017c2c9005d361e12198048d9b19043664d7da0d60af481e44498bf611226bcd15105924142680d081059240f25e4c4c9179128ee6808a3b2b190a4e02082929a03473c8e984d92139333e83883192241194e00c801f0ca52f262678bc89993454c1919070953b454c8908a9d20e113ae275843697db1fb4b864445802611122e2c5c517d931461028e8b15292fb6aa28d1297bf0b6c5a382b694fb130453e91cc968f0b6c1a082e095f7256c9a94af38fd2094c35a8cce942f347c1c28b5c8a834c342a0497b8dca13ea3fbc38b056d19e60a482348a53272c5eb93991789121e5938bdb06fe2f12240c02303724b92195c32b090232741b58ce689032d1c1bb8c9286572d845a38b568033314400c8481090e285c00c80d50032120424386792dd63e0c195978f17d90cae2408487003219e4b758249071654c4195909103064cf416d972518a6292a243c019090219e45fc8c4489032bec00c8bf909022f7c06a82e10031120600c80d5090e092400c848119922f7c5799091267a06340c193d3214a03bc00c955705b61fdcb85897b2bde14a41a08d0099932f7c5799091267a060c12495310656006406883891d760b6cb9287e90d8e045c11a8c53877a2f5a628c19715f5311e49d84fa8ca73734329432b86562bea50bc2051f061cbc87d432b8032035400c8a170cf20b8450b80190cf25bac0cb87e506be3eec98a933d065611a4622872f0c5a1c8c7c186b90f3215fc2a1800727322f14639826b199131163f28fbb0d861a447de8a60865700641c586792dd6429419580232df20b6a61bc0a3056d308e810828321ad29d69958a752672204250bca1717f3006406a971e942f285c57dc48715f5285e2438af321224cf40c68183010e0214316872f0fd209242c38019214a008c5ef86c70fa2285caab811305b60b84b7c83410712311c4884bdf8cf60062579c48715e52cc65a18c9706fe32aa597d70105b52bee635801895e74fdc00c4a6f86f22e9a08fc11f022e08d2440cc2715e6220238cc71907a9292e7c1858082331fa47dd4019803204645cc497782a225da432c37310c928ce1348007049251fc6bc4987949643224accbdf04a60d72394cc3b150a309a244c6970c1d006600c848715f5006699e96d1049200643948119130e309a00cc08500323dd4244468fb026260a244c0192da24cf430c80730232256200cc0190fca065caa486910d262fe453042719f0214cc3bd83d48033006453780851eea308a103c3450621006608c96d1003250cc509868f1809006624387e90d8e28cc055842f00320634136401982325b4499e87e904924f3c611862b010a0fa45098c3f040e1b1c5198431018a034c21781130c5a021c13882050032361c7e68aa91d8e1c5c3728235027e065c244937516622fec59790e894671fa43638c230c5618b412489832d6e58c409380ef040e09c4102818d1af909c631687e904e20e4c5198d8698471fa4aa44c19850a418260acdab22612ffe1a2874684e30e4c1cd827108fd281e0d98a0690fb0e6c43e839297f32ab47de4b5f84d62ffa57dc7e9049e3c749cd8697250231149af92091b0e3142579cb2d06ee30124c3cc3b17f23054619929904d6261a531c7c30f3d28568058289050643f2503c22704b606c457949d9987e0dfc59649cf89b6131c8d349b18b9612c24cac1b51d8d261e95b937692db281c1cd4959984e2e645fc8c3b10de305242acc27187630dc42a8c34924f547c2578af8918f09a413d8585800e1612440cc27287630ea360c7f315551a3e61f8c27187630dcaed8c348b930edc4c345318d824baca09448997fa310c347848889672be4b6d84ac891331846178bfd1746) (ReplayFast.packedGroup 6 0x3b40bf81890572195488e8f5d200a5cd489a816702d2076c0fa919f1e26389411a8be517ce2f1c76190bd0482320289acb29226a467eb6e919da91621fa89ace25084a430ca4d4b2997d22f945f38ac7178e4ff45944f5d84d209e40038f5ca23b0b5c1af8655222f4de4888cfbb09162c04887d1710512406a7aecf5d2519440620784250f4e243cb88914ca1fb46241449020a0773a9c9fa500da01a0c8481d8283220140361908289050a403287dcc9f15c2325c2778ca8a1e356cc13c860f00ce119a874c26529822cc2861cac317b211c45eb5009a012121a85fc05101512726598890f139142f607c90f096a70d845a9479d8f761e72054c0a9033142ce23c8ec8a157329c6548ae1192e11c44af50a995c211c4653408381060c3a851cb010f954276bda826483d307a40ee823489eb4c6429584f5143d33fe67f8c7899034e2c346868b190128e669f8d091a8228e45814c9d993a4272375d4b924021baca78509f8e9a61a2814c5e30bc2175c8ec4e35862e0c848148289234133fe6a08d0916ce1a348734ce79a862d9c2a78d3c943f1b9498649c9939254f48d5496b92d6287a50cd7f31a3e0d8467f496b9432339c26a896a99cf286471a91d2942f285c673837906c23412843c5471a79327664e84c9099646b264ed1bd09aa46a2520c17709f61ee48434a17942e327250fca1f1482475425b91e4a13b46e48e184cf2355426e0d9853a84f7574c13d50978e9e1f4a845cbe5150a2f1a843c7c10f921c627e8d201062605cc0cc4c31891619122c2c23f25450d4661891ba84f709ec55283510b092e3625596c11f8d06ee11a85cb03760f525abcc97194e2d0c6c78caa86db2e341b68b5698630c8418b919e964730c4189496b897e471a3e5cb2312d507b6134800703da078441e81ed03c21f2a330cfd10cc1418e0508e8a8d83089411886c09f2b006c72c452996da11b45b24487890e14a2012c23f0049062e0c593991f293ede7db8b98940b2f145ed8bd715862e645028bcea0970074ab850498aa62cb281fc055046a088407c802ca063015411a809f005940b68279137020e404a575c3a515d62322805c5531b31200e04f88029ffb0054b2d4fef8c6e4eda7f6c0d901922aa27f4c733292934760a0874698032be487f88c893b3347460049b5936a2762537c35b172229bc5cb4e379c6e07f20c5c18b15e93ece1a78fb28ca71c4c3294fe597462a145cb4fdf965a30761b98c1c9fbb450c8a0876722793f4e80782bd1fe520d680d9171106a451a560d69915812cc64d98b309aeb55ec6ba8ea89cd718e4735494b9296343a7e8d26307913f363a783909f972f1c6cc8be492f72f5c5e28b2717aa15244af413b9712173409d897a9f8f1b942554fc3a37a46a426191b49b531a5c6d44fc1960634fc2368d2e9823304446a4fbf886261227ddcac3178a2f3c2778bd89f6f2b0c0598b269f67193c3ad4faf8cba350a32fc5850e1113fe0bb871909fe1f2432f972a9f57013c09e496592ca2f5a7d3c177308209fa7d1c48b2eb53e7e5d18b9f0a062e727b0d711228d1c461288f608ca71f0438886529f2f18245554f95960e3e460598b6c9f17182c9794f89aac210da149c00b05253e1e2f4851c9ef300dc03d4701ace613f237dc7010b4e1bea7b7c5472a1e431447e820d11d24dba7b5c5fb27c13d163898f4490f31b8c40246ab8d1a09ac355887906613d86393871b0afe1c5c8e84f5d83b620f27acc6df0efa47427abc01915c113de42984f709f2184cb394f518bd25f027a2c711064d0c560a283149e730c4c94795a6942f324c1b38cc4805700ac50b8c9893673d14689838516b5268e79c8d3e85cb47b417284cd13450b968f689b305c93ba6a8f8ee897932f2451d452f887a10dc297864c97c3170c5f04f4d97b62f141b38bc29e8b0de41bb8b709e7b344c68785471a193cd669f8d411a123cd46974f399b323422673cce706da34aa132d54504ca32aa79bc5450aa23542591c32121550986142826096232c8c5888b2108de35ba588c46b08e22c4279ac46b12bd3cce615895f18953cb626784b9234d281e50381f88a6314c421b4dbb844636ea0f7c1ef03c608d2793c42d0b3d3c8ebb58f2183a6328278ed3cd21b53c5e35490809e2b0c7cb0c4f138f9a1efc39d4e4b83d6077c11a4d71862a5b043a34b23964636442368d7094fb54f48384679840a392a0a2c1450cf129d683791312286209488f481194ea204426c8a7c9e2317ac3e2877b0d053c3e2eb944104c53a7e16d8e9f05c13c2e5da8a85177d3c266538a85192d3c1e83884bd20f13c0e6ea8c249df741cc191915e9deb3c7c3718c318292051461883109dc70c7c7714a49949229e2777d1fd068233ba774d5d907293b8e18c911e9dbb54f48984edb89a212dc83c4ed78d020b6c170838b2b953b5637187069d9f3ef42b94ec9ad821c5a5c0cb81156e11c45bf4ec397ca2f9c2388ac69c770ae471d4e019c02010401e903c95d328b40a74ae786324492571cae9309a2b8c2358ae6848b0914bda4e5f9522175c72f4ebda1d612bc0e94eb7850a4372758c77f1c913abe3be8e489d3f0a941ca4a5994b2431a74ec5e50a393a6652c91249d1f448c18d91689d1b41dc1919174989b193c3258a2895af313456b4e89850a418418c90c6953b41fc191919092ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10242688cd920122c044f3467f80a211140c9818d03761a0433f895905ae036c20e842916621fd24acc655130652a415282652f2e3eea33fc0510326063434082b900c6394404480450c2e42745984617a0de447c18c8de4893301440cb8f1314823a6c1688ec9184a064c0c1818d03761a0415c976b18ce19fc3378617072a4a6c87b88eb0932190230bc087068a0d0c11a895914c2185a633d76b03a6465c6338bb704d63222764ce9b05a229046ea80509d3701445208085010e065c0c9818d0d020ae474d80d51b662cc484c88fa9d370144340818d0326065c5208085010e035416b8db31662426433c8f5c948301440cb818d0d020ae452089771ca20b441af976b1d363b24bf28d091a82350c5818c791a7e055ca384ec9aed633640544e9b94c20be2728c06301120054549ce9b062529060288197032606340dd868114820ae4bb588fb1662099406d97b49483065c0c680631f4e4c5404485bd002a0c4c984908526ea32824c1c28d05a6191c15b90a32f6a2cc4bcb48fbaf2e3b7233cc085010e554413c97bd05de05141538fac8c835dac8cb8dab217d1836764883e85ef10942f58395074a0bdc859910085ef2fe417b8225145d129eb928466853b41ac14e903c837701440cb81ba88af0e9418741bb80a201940dd87c90fa2394422b92dd217203d40c992e927a6172c16a867888af01440dd860d0c821f443e187bb0f92007c85c818d25d219fc27f96a71e4506ee34080510caa115c0c68183032606ec33f866f01aa4f4cb18898301be03cc07780f515265b1c52090a5094e19145a0976b1a8635046688c7917a234bc3eb92a108d65f1469f41bb80a2115c04381930306063403286810236045c7fa91170cde1094207847d2c9e5b1c2de861111f6446c974872b072a171475c81baa22f014422b8ff5031a046c08b80870326019415c976b081e11f4b2796c70b7a23ec18886b284bf0c6412f445780a20194340818d222e1cac22b4f61a1863d8288bc2b92ed65f6400a86b3251e0c4ca4585bd2b4943a68a7907f232208bc8954457926e20fc22b83eaa17f453c22490709e9b0e541d28f4c91f70e94b8388fb245942e630695a495273f9c5494079806a01e2661ccc32b653d3611a90b907a9330e9bc8cc29d3b5ffc07d80ff07cd330e89a86150b62330a028ccd900a1167e86e8283204d01c610e859e80a30144340807118a30b5416985e50852107406d8b3110ce14743fa4887ab86403a0e6c1cd062101c602887390d0201442f286550e5e01c409296632cae09249fa8469084a221c0cc887301e243a431785c11c4a3a2c88e407180e20b4474e801f00a21c8c39a872f0d02179430c83f12eb22fe462890bf1c4a33445e88d3f1a822c0c91a8c7898a30e5405492910ae63892038ce9d00a21c8c39a872f0d0239bc4339759003e0ae43e782d704ca2cc40d882a505564a441218c51222e07fc008801d02ea01c421290bd1602469a3e7d0130f9e3d3274ece9d00a142fe121841903ea42fa8d4d137234f0c848ba51a391b60bda8d0d1a1162d0db61b6836b2e314686590854b1639330666084faa33f44d4ad951979b56432a028ccd900a13cb637b8bda87833cb41e04aa7a51a04f4553816a89eb1b9427a5157a2ae460c66e901ea1671fac41f8731216616628a4d0eb251e074a88ecb671a1231e49f48d40a2231fac2994f4da262450c76e84cf227507fe0ff92fb186d33fe8a49153097e4532172d7d509825f72035c2e52faa45dc25e914a80a3014416882d300d6595c09293f50492027c07880f518a21a0423482b91d86185467f842521d101ae02882d11e9a1a0414690a3057201aa71ace350ead01ae802919704f20994598806700d61ed2851cbc517b22b0ca6b8baa9e9b014415286810caa3d341328e7d22213d3602882a50d0219547a688532011421e8438d429e9b4014a548f4d22214026245840f0f4532768a7828920292eb65da8abf29ae2ea2563cbad178e2f9ca6b8ac69393035c01640c7818e035c64e405180a2036c4e44c9d84863a2c8ff49c980a21a0421480d51392401486190089393014406a84290d020b5415c865513922cc43988191193a10fc9bc911c993b428c87d49c980a2035420e843108521a0416a82b90caa2cc44e4866f0cfe1a0415c96dd04d2001c1028a41292233fa4e4cb31193a272488893792b66233a647cc8f192e0d945a15197ab6633fa88ed5b3223933fe809803519fd447689f9013226637e47a14cffa27e404c8cb913294733264671836b16b901460288731223a28e4b31965710e604942348655084a2a8cbef8cfe947328e43988050a157118422f80fd2ef128e60288501223a467c2a185012156074c51c928f21d5467ebef8a389bfb016c6fe5135a6f218545fc97e105ed44760c880509ed744fc80991311ed643224f3d14720a644344f39160a22f5bec8554f5d9c02450c84291312ca6447a412cffb202a404441290269903089410e81f8896b12d48a44b29a8763422054cb671606350c69f8d4127fa3422028c2d706be320402893d527ea4b8c34080ed1eba4014054839516525dac9738efc8153090c6c3841901513d7632a91170caa214c307911121e2103c2324c8199024fd4077868101da03c474581252cae06248158aaf08d206245528ec3a00a121a640c2d70d02) (q (ReplayFast.packedGroup 6 0x1a8e124812901ea4ab400c8103085e238c2d885b30d4628cc4fc968f200a21b4bad50ed8e72092428a812101e203cc09284690a0209e485fd0051ae542e687589a2a1672edc5e28b2717a208cc5ea50ab8bc6476a5eecbdd211542a620e96d510ad428eb3683aaa13b2d0c6028c97194e4cfc650509992da0d52832c6a32d91411e688943b1aa541066aa943b1a253f363cc8fcd0f4140265d38b9d17462c945cf938317413ffe3a696809ebb312ca1d8c2a94cb2db4a1d8b5a90d7154c435434d81460d34532831493872e644e18b2717ae2f144ad8f5d1f350cae784832b150a3fd6b848b5a92030d344df47cb8f9624027c7cf8f2d662cb27efd131130e50327ddd73f261626d27d6d06f2262209c88f40cf818a033c5544f8f86ea0e045ad4f79806e54847bc446b88d62f5a788cca7192e32946028b430a923e6a0a5cb511fbe30fa052c14b0149138e3e087b71e210296052853509c53d86724981d0729262e5a3898b17bd2fe64af8d1284eb09d40404145846a05145fc4dd5840a0b8416c88ad2b9d29a60038eb51c5a29a47754b35aa9e4c546ea88730b76305a4bec97d128122b608987331159295e59a8a56932b06e44ca4f5d97aa1524593414f8456053c85e4f2396ae0aba117d0111ff608bc81347d98fb2164a764cba11746151c5d34b6996d25bc274dcbe1107d365e8a38d9722d93a662f185d7229d1b263f486c899fb33f475c4e89862e41b273ccffb0646409a728c1d31ca139de64c895f196d2ffe771906e92d3007c0168bff01b9115e22b89689cab461c18d91269ca350348388e79224138d68b4918d0a3245fa70ccbbf176a5e546cc4e1589aa12f48bf4e079806366460642c5993a38d416294089bef4dec54b82f88d935274364425daeba0974b9a47cf8eee1f3a6e0d0651ffd368e0038e151da5365e26890768ff3414c8b090770ff245ba6b2c5770af615f46b24d67884233d633d805099d744dc18f907684bf097c89d4c67a2f2130c8c64c5185de27ca536ca6d2c7d3096404800b00fd2ffe7c7814e9667151c5994bc98a022f22130c5d704c12fe60518e769633368c7034a5b8f6e2c622ffc4af14b5091603385fe81a303441224b5799d6359a54dc225153504662e081189563192c5584537814a14da276c25309d905be3ee816e915b0e9445645418c3e15025a4c7e321d920ee1da883a946759cc51944b3895e12ca4d3d591134d208e025882296670df498e4b198f862ffa52dc14b14b52b7634386890b5d295e6308c590a9e2cca10bcb19042e295a202c7a70e9a101472c4ad595ba2b5456d846f18850b165a482c51bed085e2388216858b0a247f982c520252d267f59131058a414257cccf5226d19e633c90dc82930c4c188814925f92ac6179968e955b398c9124a6d807a365a503c23f2d2526fe0a2830e8f9721dca53407188be11843dd80708d8308c43e888568d570874360466f80a219bc21097c48cff215c230869d07d50536376814d0d5519be02885270cfe1a0455682b905aa0b4420a84210cde26fc2f6921b002a0c3c580843f05720ccc1c487a7121e1f2a337c66f22de41dc8ba9053038e3704ac18932937f074c4a4866f14d925268548ca88f97444c4a491628cff2ab4a3b80510d0210545568527084210bcbe58a310cfe2cc450389be8cff1f2c33f9136955b10ac0284a6da2ea23ec74c4a41850e4182503cb01132661824f3c06330c126fe816914320de0c8c55849839c3229b48c384d92301244642987a321e119fe33f8b4891f739548b7482988c656cc85547f9905245aa355d0bd1e7e215a33fd1750ed645ba33cc32320c1112683b917522e2434419184488cdf00fc01d90408c2f403c8238107221918368bc907d098e463214ed0b523d2131c8ef41bb853a4622054c0a9037517fe17782788a4f0c9402844998bfe468217bc31b22550a768108cdd22b1097e89990c92272149c88f41bba03645548b7912522c2414c8b5803500b21fe2054d17522de12fc8b5405180a206ec2f297c1031a060c0cb80a909521cbcbac85e50a3a524cbb586190caa2f446848d411a76334463c87df0e1e05c435540a983761cbc02881bb032e06342f282b901521cd41f8862f2ed61acc1038311074a18a2054c0510376065c0c9818d0e6a1c8c340976b07e25d6466c8c51140e02a20ddc0510d0212640dd829d05ee0b5416880870326060c0c6825f0dc620fa12fc61702063364395860d000e09b47168e851d6a097c7754617955a270a306cc250c2e5ab430646178de219541ca8b5715f2373c30b9631024e24447f380ef1682191230bc4691d12121a17bc2d11ba90a7602881bb010a021c0cb8193031a1a0415c80d505ae36cc598913120de44ec30b84d10cf223ea0ddc49900a2065c0c9818d03761a0415c84450cfe0b54168866f053a0bdc6e586e3100a4fc437f42f786be195466c82f7038225645618bd921862eac5e2868d2fed256670097a3158a41142f183c911422064ac380bd20d600344df42f78de219545ab8dcf05ee3a247b042f79b9e3a2417b429d85a217ac5fc86e3053919be33f8051088a065c0c681bb0d023944aa7829d85aa3804168835f057219549bc90fb199e24b42f183c9112e22849198819053a0e540e097e520122c04829958722190a769bc82e30cde0ae41998af9053a) (ReplayFast.packedGroup 6 0x30c02e80cf02ce05a4076903a819f0924bc3805d13ca1454289805d0492061439b87312d62140402e82490032150c0f188731fce43dc20f8b8d217103163dd87c30f35030e069805c816b081c574405d818a030c02e9557016a063434740c5818604a402e80b5031a3c4caae868e818702d44ff805d80ba033c00c80c305c6073c73780c5030621cc4ca8c171e05033e06180b52cbd031606180b50492035496b40c380ba031400c8129016a200436b83f10186555c124818d03061cbcbb580cf01ea3f9c0938afb1646066c05581d31e21033e0398619019e0caa062c05d018618fc05a8129049200640bf928d024a1ccc8f7804b107213b40a1813f01ea4c0c4758e6f278e3dec400909912da11cc195973f10e1030e02e80b50252092406185e92aae566447181228187030c00c80510189033e69f8c7919a221bc68440c580ba006439a8723030609bc05a86d71cde021412490a51baa008c06a8019024e0b6c07a835280bb033c062818300ba0b8c0798873039e26541f58b352085028e0518c4d056911cebc68b2887d703cc05a93d280bb03140678183010a02d4094824907d602ac089899f03362004aa789c300ba0814bcb88ad2e7d0fae0628019019e060c05a812904922004aa796311fce0cacbc9978d04aa2462067c0c5049202d429b80d525ae0064043813507a216cc2f785b90b6a16c40c680850252200453087cf033608944ca8b23019e290461b83eb05be11cc7b0854310da4724844975f1c56341c11c96bf075121b648f8bd28f9f02d40628537010e04d406a83d104924b5c0948801003216c49e885ef030606340428fe7046a0fa419580ef14265e8c4c587cd83a6472229bc0d5016a58c429b46a38be214ca29bc0c5049202d496b801900a2060c0c680871fce08d4077898b05b65bac52888b6818b030c05a812904921f3410287cf0a6e013421788e3082e10b406285b10bde09343d091ff1f5647bc11280f301ea5b8c0a1853b0e121a8c475900520111f3e29b87cd020618fc02591ef2c4a04fc3e79131227e404c74c828923d51f360618249016a04941c8863f251a012c8f788392c4a050c079827918024014859463f816a04a412496b9033114de05a812488d71774ba8896086572f645e7846b0a6d09d600c810310da40e2061cc6b016b18fc08d80c300320e9c1958df3074a09d473782b11d0a0234aab8ebf0bc6040c0c68e2d072202d475c463f84ea04a40618edf000e55fcacc8ebf0e5e3bdc6d784cf2b9109d619580c304ea046c7758007031a38b45ab8285173a2c940ac8b9084eb0cac0618007074a1f443df87cd02062abc9348daf1dd635d42eb82751eda18fc742432b8252030c19588810e5e555c75f80191cde046c15c83a5074e040c0c6805104da0b6c855803d056e022c05c881911425dac1e5432b9102021c09480c30656486c2f78f128657220408d80c3045a1f4411887bf0f9a0e9c0948249003201441708f131e9a1e5419548818186035455740cf82ee26c4ab340c38252092406180cf2aae17a421195612f0d033e06181290492033c043811b022e06340c183d1084208d420f85b50b7217bc4ca895b11020c547b090851809256e09480cf01860f442dc8183022e092411a89950bde107c2108f612f4d1f3e598930b1481048679282892119030e09482490032030c090811b022e06340c1811f0f9e0fc43978b2303a65dac5008c09132a0e444fd47cf8186048408b8183023e060c02e820512b62654b9f8b350f9d27ee6778a110eed1f3ebcb90b280bb0e444ca81bd216601744fd412182520064067824907e23f44061872f1cde29949468f750f9e20e4090487190e209548e44b2998765e2c8248c348f9f089407981152d1e25b47dd87ce94cb54b49ea8a4d26ea328461a825517a126ce3f983ea8b97289c7e845c19a12257c69f40cf890a170408a8249107204a42e084690492066429b9005049e033a2e0c4850492598cb2b887308d214dc55290048a6f594481c434b8a863cca14cd3750d65030e24280c30032014408d96eb022e09240c18235132a5e9c1ca82db01463b1c2e5812912b6063423482990f2a01ac066429988d24dd4066cd3f13e226ca061c129049200641a581150186033441c91ff0b82093c2dc862f05310d2e594824914ca40ac961801902fe0144832858105c20924597813d046a14dc1a54b2f81de2cba594c48527ea2994124902b0032014423480ef01ea0b6c170835f2e024a340bf812904f2401459484a9146e1f8c2434b2990fe2a2a532c24902525e1a520cc8f1fea0ddc5a949b392be34221a9d0651cd90cae3408ed7087504a6094819718d611a439887390a2a06440cb81290a02092400c80d52056595c5578aa506a601446b98f09148229941af832b13661d3c4ed4a6594ca05645944a41a0fe29047fd435388d2065c280842105c240141af8a8a84b7028c12d864f06a52f76797831296532ca469f4a33826a486c8fe85b32d1d26c6124895b136104a60cb812893f32e5c5ce8ba3173e2e545d082411cd12206210921b23fa33bc2d98c5c825343b44408249025203d4a3f92ad13fe14542898501003206443988739154a401451986a313f12206876842308d21454289850103221cc44408bdd04aa42725eed08b1d7a3c2a519d38f1fc927e65ee8ebd1c31))) (q (ReplayFast.packedGroup 6 0xe7e18d903686e30e841ce8c12851f00ec164959712c106de1428e5e82f751944a2415b802660020a5c67b0032052c0bd866b036e1aec35a801f1ee22bcc3728717031a4dd4790414b8cd6006400f8f7102f619ac1cf86b50ea6052c1b88a2482970ef40bd866b073e1d4c35a86bb0e2e17f437281b70d7a056c33b801916b2052cb87828f26ea25ac20c81f513ea1ddc4b88dfc8297052c1cc87770f9d0a3e6768c35160631e41478616877b05ec335839f0ea21ad435d87170dca06dc35e815b0cee00647df841d086227d44b58fc11a8634fc69e854722dd0e7e00c801f1f62147a1b8cf751f2a3e2a0dbc0192aae19ec215866b085e05ec35a85e5003e160423f921b064a004c15a8d8710e223720bdc67b0d7a3b4c35d821f0b423b7c35a80190c5605ec0db86c118a6162420c8ee4836f593c0ad417b9da65644118846512ca0ef40bd85891dc905ee20c8da282b7182433d87230d7a1aec35a817b02b610bc27b84150dca3304608417b8c120c9a0adc6090d6a006400f867b0e4624bc35d85c302b60ac4437817b24d22e645e18bab051e3a120bdc5c30d6a006400f8723125e1cbc35e86bb0bca160452586e502761cf430f817b036e05b41158857083225ac69f8d4319da31e45818c351a7a15dc11f837103560e7a437c6b50d76056c3048019003e19ec391892f0e5e1af4608841d09ee292c372841912d6350c6688ced18f230d45e88d3b04d61c3c78d44f796ae49a45cc415b874e21bc74e86e509ed002e005815a955f17bc4714aa3899a07240024aa18bd65f3cb558a289513041c6bd4a6980ba5f62224c06f089129960318a63808a0222519c06301110a4e1498f789423134426f462192c200bc42385a90c41281602288ab088a241c37f4a0183e206240bf8fe893ff248c681438fa43e143a184c0db06125604be94309871e0c224f2c05705060cda4e1c7031c1126c600c801f13473e0cbe6499f9d5231740fd4995aaaa4c643a4879891e723cc1e5496d99fe3854633495b9866309c5698c1b18790d4e01d959d06a5256601d80351fe524d6a668ab107a92206ac394531b3d1ee67b88e48858b220433e839b08521ee40c682c491bb1ddc5188b2c8f7317ac2f6976b110210a41cd89b5084a41bc518914306462d1227ec4fd09f21ee43e0853f0f7922b6984896a910301742148425115a2204112821d031a07ea440c8ad0cfa1094214818d0306220410048bd8486361c06794f6916f17048438d3e915b19cc2f6840f0cfa109421485eb0bca16c47898e25058a0e4c0d887a7116e22b4b3988bd21fa5f9424596fb11ba074c0f3870891bb11e407f96fb0be6079c0e948bd9c4a2f4245bce2510fa22b68028bd0858b19f42f285ed2fd20b1489f887d2f223daa162c5ed0bd6179433e97e9058a1d5c5db48818f6a0e4a160c28f058121f62da85b12c251986354866090e74a3ca8f94c490e3006400f8c9490df52a4c1a486d9512431a42acbcb2002074c41284df256520e60bf8dba900319bcbe747ff83464e023e7d02d15a51e6e44b83ca82c71b4c09881628daf11e4be24649a3fa3bbc324830e8d9b2fd45af8b90854718e4151468f8d9a46ba2dbd72f0b6d18fe16881368b7354f48a945378f76298a272ca2b1cb50e7e1cf80e309c913be00c8ac288e7006c009808980ba0222224c60925a10fae224818d07d511260c6973522965d743979409230e3b7c1908e5522763dd40a096e5002220f40f3816a87d75cf4b9a43dd83e2012c04d82cf01bb017406e43538076098a19bc0352b7109461288aa9056a0acc46d87b4863b0c74b26432b9346370450243098ae2080213acc3d15a611c461d426f9a5e11bc5814249802a0074044422d80be040209fd12b05124042094cd411a1234bc2778b02824f3fcc144905a82472f6c5e8854b17a9047e5e68d9917e1046ebbb9150822f15c43d041138c9e0aca07ac2051d46392418589da81e71f8c062909713b503c6217977c81df16c42da8aa081db17b402840d198764c7461340c38d5230f2060ca2b2fb624d205ac76b11ba464a043d18b0ed24632035c5fd1f660f5202ec05d031a021a02ec06b044e0174872805d01a601ac11680b500ba089c55182310ae221f205ac06b045a092405a81991dbe03046e5955d0e5e3afc53484d11c590306035822d0492066415c805d038200640818f132aae3afc1368051007a42ac3ff40b5832e021e02e80d3155e01ae02e80d300ba006403586d701823aec0438249031a060c54a8aa3046a21cc7f38ea720ca59642c08a130169030600c806b0dae017406080c32c85033e0ed83dc8187017407780f11d164f52060c73900d50216bc6885480d7030c02e818300d6044c0608e4b040901ae02e80c3032e01ac713818d010e092400c81272c6203bc07980f5154602141e8955d085616c42d993d1019e28ccbc68448819f03449eb408580ba030c0c6806b2c622a8c2a18249024e03d407980ef010a021c6d981971c4e070400c80cf01da1e5449b91cb1d36553c6ca968f23fa2564110827481db5dac79a40cf810a092402e818d010e36cc0cb801901a20e3c0288f352ed6472c9eb406b8186060c0c68197010e021402e82490236045c08f8db30f6a07bc0d98ebb117a16e41e8806b214e2044184406b80ba0e3c7ec806b066d030e02e80d3024a) (q (ReplayFast.packedGroup 6 0x7f6a6c83a514de0dc45c98b97173e2af45c88ba7174a1c3c11e857b17fe1f6c1d4888903fa1a143e1890b0e822e84aeb85671dd107f651482fd0e7a5ea45c74123810a06c4724835907122e6208fc11f0fd20ae4a6c808501521b740b9876f27aa490c09190ff10c209740fe8be317d22f945e38bb928da1bc40e941fd810a02a43b786dd02e61fa415c90ff04ba06c41d2824303fa07ec4c18c4d1ef509764648aeb2bae29820fec2b9010a02a43b786dd27aa06c41d2824300ba007c3b18fed152a0d2412e8c4d1452203c0fe86b7085625946cb425d8fd229849ba842b0d85047ea6c835b010a02a43b7805d023e2f9c5e08acb17e62f345f581d30dee576c4d6872b17e2222ca868563122e150c4fe8bee823f0ae404280a90dba1dbc9ea81b1074a048c08f82fd0f921eec3e18a6106b22c7c12e948729fe15b443f425d810a02a436e81ed80ba007c7f641238572536404280a90dba06c402e801f06ba28bc3f787c10f6e47147f691fc823f017415c94d901520e941468bad03a631347bd83a50de20a3402e82b906b6021405486dd03622a54a438af10a8628a4342811f28e22f1208fc88911164ad448b94fd175e4b6456640a9810a06c41d2824300ba007c0b38169031a05fc3da88db154a02a404f90310952047c091968f21fe044ca6f85bb0b66170c8028541240253641ac81f103ea51dc0f681fd90fe53fa091c11f010a06c41c4812329b20d643a98e49107e5aa20a7c87f1ae5048e0c6824300ba3f448fc86e70e761fa406d814e823f05fc3da80a9013e05a40b388db010a06c41d2805d003e1cbc08f8389055a048c0f9814f029611fc5ef82dc829f19bc1704123874a05fc3da816902ce236c054811f0486530208fc09f1562044c2c040a984860e940d8816902ce05fc3da88db154a017400f90bd031a0214a2d811f071207c40fa947702463a2c03484a9124e12b40a792011afe1fbc3e087b70c9a47148fe81ed0e5e02a20f6d0050655053e08f81f5124e0e240f8945b03620e9400f85bd0b8616d49738a2f029e40140f68a6106561fa44ee8648829f1d4c1d281fd0b01048e08f81f528ee05a40b3817f0f6a236c02e838903e2516c12183a503622a9400f90bd031a021400d80a10f4e053ca4581230e5e1cd41f680a9145e17f40fed6c10d721912054c01f240235fc23f8b01091602a2091c01f02461fa40f692011afe1fbc3e091c52f9907b62e185b525ce14ca0a7d3192e2628ba091d0050886048c19291fd1f3e3f92091d00510fe097208fc1b10dd60d5207cc45f15621182042c1b1010a0e943ba4085832217c4289851503620e94121805d003e21bc04280ff03da1ce40cb87370e622a9407c811f08b60ffc87f8a091f8e516c19381fb03fa03641a2814e823f21bc0d8845f0f862ac4a0a945b29e20d741af84af023e07dc802812310e90cae76481ba823f1404564854300ba40147e5811f158243ac21591fd1be21fea07cc0ff10de017407c850103620e94121801f15561aac2d8874f0eb2044c4009869200a29bc1958ac9152a47f42a1834503a6381a195c1b101b2238c0a783451ed50c9e20990eb1a8630d41c18d4083db02142f8805d003e1a5435d8980810b064443785f10a2614540d883a50486017404281fb03fa03240f687e90e7252940af8a830d8a0cac49a869306ba10bc19384af0dc620447e0432b874a064443781b1048602140fd81fd03da1ce42f887e9071a03242898515294a057c54186c5126a1a4c2178673124e0d7419384b30dc61b020f6c243032206c404281fd071a0d7c43785f10a2a140402e8b01065623ec0d88191048602140fd8aaf03d90cae5808f5d1602411c7d7812883db145402e8b01048606440d8808503fa0e341af81fb015621bc2f8850112b6411c820865d2fd604a2042c1ed03ee0d7c0c8886f0be2144c28a805d065610ac1be8b01130a02121bec7390d890cae2f8819110de07b40fb85710ace144c1959869095612b42ff85c30b6a1c845288a810c7d0cae0f681f706be15c42b38543032221bc2f885150a020e9402e801f06560df43398f450b421f0c5588dcd2c561b8c85c437d8fd254a421b852f0a62504c249432b8a261454280805d16020214823904106fa19748b98e9b21d507b62b88543032221bc11585f10a2606c412181f9015610b421880d903da236c6ce84af2502145402e8b010a025fa4849895b234a46c48239041098a0df20f6c243032206c40fc80c9085a15c42a1886f0456144c28a850100ba07b46d2822d095e1cc4195486f871252fa322c38903e207d4c0080a121fe249c20486450f9f16ccab04721895617fc2e1968e8be306c41d287750be211a4289851503620e9402e801f01f203f422a8e8b0e4a1cdc3988a0925221d3cc3486c10846107c56446c1a1d622da2f8c1910be2109412181b10a2a017424587e908d214041d281970e724d5436046bb8e4224ba2f8c51500ba122c35d846903620e94121801f03f607f4a6087a7084603640648fed08521ed450287e90a26145428083a500ba1c9439c873109c217c4360869701f62a047e3834512d11b0655290be8d7706c4208840d159116863f4892f0d8610940af43838a860df628a805d06fa2c0c9b68d3e86fb0df41c18c9889ef320c6c08d8314be2c6a1decc6904d6322a1d0c5fd1645) (ReplayFast.packedGroup 6 0x1f32411c27701e22d5cb888ebe903b03c4136481180560214ac4480189e2575a3ffc6ed24011fee82e810722e51fe6371925c8fef59140ae47ef887a10ec23d95ee8adf273c99044ab895615bc26c84c123c51f5651d8a3d1792135c8f441098ed2176408447d19ba2134c26691c28f9b3afc2688ede8f8f04b401647bf875a057a3dbc1c51d7101ee08380311016206403d800924e51d66234805d2f8a25223a9c829160101f602c807c8e4301245194711803a005404446ef8dc64352375c03f12de55ac612884c8dcf213401f832310590f6e0788822846317741ed409f8462027a367c0f1140115362a687fe880b1a042024113822640d2365c06718a119d63e38a5a81db19d4076424f84fe16f412785b1155a09e2360c1e501e2207235dc24100ba281a0b7c23f02dd1aae2388f6e86af0e941ab466f9c2647f2333c74d169110162b28404829b094c0a6464586be3b8a31fc0f11fd118462f387108bff017455e45fd9f7a60722f8cca7193e24642368f568567200c15945cf85c226d22e5c8a11f1a213c8968f2920990e8e6c980090745168602792188aff13f4602415b8c8e538415990ff02b5152e125854a8ac72c0c69e8c351a8646645b3454b8b3a04dc16293e28a835074bcf44f99c863052173d2b505cd0fa627d84f90c220fa229bd07715ce1fe2297cd0f08e2344227ecae101662d0a26ec2e10fee0b6a261c5890d522e2a25ac9d508623202259d0051731126610b8b110aa2152c24c8d6b08de3632255c56f053911d601c83c9114220bc23a8a6c892700e46ed81c508eb00340ae43ed850e2cfa1edc08f12c2075c31b82c906a6153c235407d811e00c408380e900f90eb639c814a805f175c3549239005d0e864eb80888707137469d437d8bae27920e6c107250d020e2b98413251e0734464808286e3080446e435d84022cb2074c8a30fe2016422080e907b50d6e0438ba6816b00b402a893b233613f2043cfdd016a021a19ad13d22520cd4889434b869612d48a5434b897a13248bb433983e61e82195cf8b0d2e4c02186d4570a6e15fa176cef709863b62078c2ed01e23afc17d830d1dee130c76c832783e63d22186c2fb1dee03c46ee8eb501e23afc18d827728190bb60788ddd1d7e0bec13b8ef71d6a3b9426a82ec84ef063493440f180ba0c3413b82fb082e3bdc1e187c70fa208c43df80f1084610b4af38ed310ae3b943b38b10861b1efc10f84231e4d09de3e887bf2b2606440a582fb1dee1f443df86c71de2108c75f8ddd00863ad4369831b04ee109c77242fb800e1cbc0c68eeb1b5e2a4498286ae85bb4164164918a82f31b3c23a8c6082eb01049ac412382f212ba06bc2f305b502fe8c184bb22f502a605484d709a24602054d07b099241f2042c24300ba0e940d880850152031c09180bf03321ed403087230e6a035c02e824303620e94030986104921bfc1f8804506262a54bda94d9013e1a3c8fe897681af007c49786950d2e111408040bf8246031c04282430152017400f822b02ee035c3918735017e052c316847f125e1a5427086b91b9a389c7f694870ace5cec377864912e21fea05fc0a901ae02140c180c70cce1cd4391817302ee08ac091824303620e940e083f1062653640e9868f05ba160494880bf19424dd40ba85e911c60d2454a42ddad9218142e7976b10aa39420bac05d26ea260c20f842d2fca47f44a487fa82471cbc06340d78486017400f83892f6a4c9406b8aa8818f021412180a903620e940e080c700c2060c3da82dd024639241ae824500ba618481481d32ed639448748ac509be3062091c2fb05ba090c05480c703061ed409181b1074a1c7c395830d152a027c1ae8a2f24ba05d477e97cc813f027c49a4175874a017412180850152031c09182fb154206c418682dd00c228bc8fe8249268e017412181fb0a865f9449b827f02ea5e2a186c0c700ba090c0d883a5151d0bee05480c7030621bc3da42dd80ba090c04280a9018e060c3da812303620e94030801f05ba170c2da830d0dc6444429987e905f60e24bda932513910bee2da824300c2170c02e868330c2017437185c3251e090c9ba82fb008a192461a42fb80c2007c01690bd1356085c0fd864906950b76063825d80ba07f6124831282eb2b5c7148dc52fae1aa41428ba4824706c41c69610818f021412180c70b965362063c123010a02a436e80c702ea24dc13f90048247031c04280a90dba1dbc12181b1074a3924802973d0d9624343f587cc823f2c5c9cc8af6818f021405480c70dba05cc0ba93d504860e9402e801f03fa298408f8fd115260e842de85c30b6a289c3ea87e90fd6277453782fd02462e5c55e8ba7174a2e8c5c781570755048e02e801f1fda192208fc08503fa392405480c70ede090c0d883a529b2048c537811f04d21b2c0e987d517622ed48518bba83fb021405480c70dba05cc0d883a500ba1bc478f94d914de07f412e8b97157a2e9c11e87db075a222444592b5122e0b741ae8a29051a1a5c34a8b8f06722e6a16ecba70e7a1d643b9854328ee3b2212ec08501521b740b98f1f29b209720fec08501521b740b98f1f29b207f412ec11f126e59ca0fec05d010a02a406382430dba05cc78f94d914de1cac0ba876f27aa06c41d28b9103fa2ffc365834905f5031e36e81750486017400f80c72f69)))) (q (q (ReplayFast.packedGroup 6 0x1cfc15186db110a0cf20bdc28521810516003900500ba26aca6782d52f560ae474c81972f462b141f680410796227447292650cc25e4c28684270aaa378206fc007200a01744d583ed01be2b1474c84df0382533c15c8daa81bf001c802805d1356065cbd1819301be0704b6b842305aa10b4bc9859b2f5604263628f011bc1037e003900500ba26ac0cb97a30326037cb6b842305aa10b4bc9859b2f561b142618de081bf001c802805d008a064c0ef86fe817f001c802805d028a042405f817b2f2102fe05f81b50212174c80281972f46051402283ed09a6037c02e8217158a4b3c26f876903825eac169923e842f02fc0da9005032e5e8c084814507da134c06f842f2f561da437d8941240e2a8c0dec42d1bc104260a280df037a5e5c084918f29c210a4a54979303fb181c2f841bd800e40140a2805d02f70b3c502410987da00fc80281972f4602fc0da84d301be0b1c93f884b109224544928108828b001c8229005017e0bfc0a2817b037a0e84a8341bda00a065cbd183ed017e06d426980df037a463c638912a837b00e426997ab050a0b2452c41b59d6e46420bdc007208a401417f83ed03260634bcb81c502f60b846778b2d19024d44b06417b82f641141f69797038a037c05f9005032e06345629029094d05ee7189004828b411406f83ed200a0514bcb81c5032606340bd9351168505ee02e8249061d0516003900505fe217c1a0814505a239620a2c3ed208a00e406f80bf19b605148c8917b2c7a4b7a0a2c28521ba044486940df817e40140c68a9d050a19e2063c04914d102fe00380df035a5e5c802805d05fe0fb40cb97a30306064c62682b3056e0ae419980c7017e08940bd86452616051486c90c7007e175c133813104e621348699207132205842688ac482f71b8c0fe41458c8a4c2c1aa826b05e502fe003900500ba0bfc06f8c4d056e031c38f872b035a5e5c1f681972f46060c0c9818d003e26940a2825b036a06f4322817b0e0a289c870972b042e0ef414280be842f388c10b42f3966e319210bd0cd218e127c869417b87da40140cb97a3031a00acac780bf050a388a06fc007035a5e5c1f69005032652a462680df0f861a5c179869f134a2404322817b018e06ccbf28a1712325bec32140df800e1caca5481ad14520bf438b80de82f717140bd89b481bf4014395979707da065cbd180df0a863abc92e8b2b158a5f342688217102200ac23486452fca39da06fc0df200a5e5c1f681972f46063402e80731bc251dc4ea81c9099a2dfc5ae8ab70b12425210bd005032e0174bc9970d042d06b6003900505fe060c0c9872b0e3e31340d682b3146a24d417e41ad800e401402e82ff0e561c7c2358c4d0326065c0c682d1087226944808347186e52a401082fd0f861a7c1ca81e3036606b4a8d8de10812563c24c848b0a6d10e600382d1200a017417f872b0e3e11ac6268197003e131c26e822d2e020adcb768a290d3a116c22a970d08723b3c4648991086d131e003822505fe1cac38f846b189a064c0c682a505e61c5c514877f0eb661741ca446b800e017402282cf115624d44d243a1a00a01741248f0d208a40140c681d308d6131c15c9005032e13f40248a61074113f6802818d03a6065c32044c7a00a017457083ed0306064c0cb818d0d36301451a949f30c202cc66d8ac5094f5dac26f446b80ba0a9460280c709f90fb6802818d183241fa1dad5cb094d0e9e0e3847481f353b487f80f8874b0b64ba18970805f00bca1f8960873f135484143859f1e301464b837b16850ace00382b286ab0d541c28c8706fe32321c2c38506ee33321aacb4b167a0de45a742fb88de3502176c05d04dd0b2e01d85dd110109de0038051154109b602e8b0082f70a941aa822502f505d62ee85d7231d055619186ea81e30edc0479608800f055477b872f01e238b40aa8ef71b963ad418c803f000e40dc775415581e238b401f8175000e178419181551dd617ec142928b109624541368ed92b363ad436986fd09b23b94215842d1de22d5c2e484131d9509b600381551dd60a140788e2d064655b20aac0f11c5a0c8c2f0827702aa3ad4acd8ed9026609b20aac0f11c5a09dc19185e10262055476c826d898e55aa0aac00702aa3b7c0cb8daf00ae03c4716827712de21140ba85e90646178401f83a5074e604490d8df316ae00444f095731d963b14ae583b51b123a120aac0f11c5a0c8c2f084d304da3bac13b896f0dce3b64acd81551d6909de0ba955724d109b60788e2d064600fc00382852516212c37389151db2567cacd8eb481e30bec77b80f104da3bac6f9803b1b723ad41cf800684db56640bac26d031a05d413b8b571d7e001c142953d1c5a59ec3e687311ded09de055881c84db001c0ba8ebf0baa36bc02b83ec844f33d416d421f80ba293c21b41f980ba122a0bac1f902ea3afc1d2821f044e0e9c75c8e852b963b2c13694252af60ac47788df30c62176c16587b705960e9413b8353183a11aa136c26d01e20b5e67a82e084db33d477f826c83f3208c1468175043e089c1368cfd015607e416b82ec90470a340ba8ebf04ee33f4b8847b783f20bb659687b71c5905d64118eeb04da02ac716882d1d7e0e94acd8dcb1db20bb477b81330bbe496c44e8915064605d4ab1902e905b3afc75a8b57063259ec6d58ef70e5a) (q (ReplayFast.packedGroup 6 0x3c618c8ca0817f012cb1290112c363d2480e40bd816e409405381c1038e3fec05f80bd202a102cac0804f2032409cb12803b0592610cad740bf8a861554a3b8d3e817b02ac05b8a791136249481285db017a0a3405381cb202602fc05980c380ba2c0a05fcd43186a198c332838b0c6a34247a38cec817b409495e8d9f201d02de05381c10caa10842128429081e40548108ff3203229e40e58897114602dc69f89f10aaa15246a195a3080a403a05bc485090611e409440a7814e108405e9014814f2d9cbf2902516ce11a469f80a72042107c213840d0ace15c480a92931fe6406469e8d43078a023c44b80b7114608fc70193952a1d029e69f8b67014e151c6a180bf204a0b1c684901329b60e344448ced194221eca5e8cd0817f350ca1e8c34814f2d9c69e80a71a86157c07888f5202a4a4c14f40a7a9de029ca3e85431a7e4094234875d0eda1d9c8099027017e350432e8c3501b63fcc684893723a250ec34c871505b6140480a843b0c4a06b49be8700817f34fc234801908f62c0c697823f25aa484c44794db1a1102f65b38429081e3fcc80c803d14f2023c44b88a1016e228c40c8103017a02fc06183fb07ee16a421f848b0d4a1af44159022818734fc2148ff3081e406404784252042195423485170a8e14646a1901d2b7e19dcb89843f1a123504a6c83f919da18ec1b183b8817f5f945b340a78186350c05f8b670ae240840789015014e103c80c968b1a7a146480e97ed095e49bc11740a7800e030c6a180bf16ce03c480a8d3f1a121f842b8902104860174581823f08d24a4c1e2889d11ea157c28b80a71fe6042c20892132032240c28c8593203a14043b1926f27a9029e00380c31a8602fc5b38571204203c480a9293078a227447a855f0a2e225c8128d3f1a121f84121805d160608fc2348a5d1a7636c46d680ab1abe10ec8078651014e57bc3f79363089e350480b8763203a125428d838309ce2b7499b40f18842108c18490251fe60b2461a40bf8186350c02e8b031a7e037c81096f7017e40542108423081640947f990191ffe3a8431b93b70dda1b8404840bf8186350c69f805d1606037c81096f70e9a03c4208840f07fe3fcc24581c714f249ec7fd88971bc6234405f40f19a863ffc75086ed0dc2404481385df078a227448a822881bf107c213840d084a40547f99019204a00f40599646818734fc02e8b03047e11a40618555285e4084481841f084e10342129213202a3fcc80c902525aa2922061cd3f00ba2c0c11f8d3b16ce030c2458d41087e037c69e85470d56408490b90c5092e107c206842501c2405480c9025007a03c206fc05d16ce030c245856701be50541ff84230ea2426c986969681bf001c5b3805d0486030c245941507fe1d4484d8a4d095e4c349ea87311049030e69f805d160608fc234847b1a5e342496a9213010a223c2748cec817f407428b951f18c631bc8084093800e02fc00680c32e960fb480281972f46064c0c6805d01262b14268967b1b5646446e7831f0dc65e5c40280df151e0b6a06fc00707da003405f80c32e96024c5629005032e5e8c2688dab063e5e5c0c68dcf2cf646448c7911500ba092450295eb10b64112049c007001a02fc061974b222a43641f69005032e5e8c0c9818d00ba012453486ff0212024cbc9841f0846102c6f08371208a45942668815153a21e46e74093a2b6017423486c5012609d406f916482134014024800d14d2456c06180bf222a436416d841708464594049979281bf104cc2440c3817e003488a90d9200a030c8a7804914d210848ad9793012610548b240c3a00a017406180df1bc2042400382d5140904262f19005032e5e8c1f684d1001a00fc1e588a1103202fc88a818d208a5edc9d0899a81bf001c802805d0786030c12481972f460fb4268800d017e063400f84310f2e5edcb3d8dab2322373c2f582770cea1b8c6e68a28818740140cb97a307da134400680bf2f2e5d5418f8daa801b042406183ed017e003482280df158a3a640bd8de1057a0e9a084c0bf001a41140bd82bd0186401403981972f460fb405f800d208a037c5628e99021200e41e588a1109e20644178897246605ec23a849303825e440978933036904be3cb82770d4a20ac64285a906664bb2084c0390796226c492889d11ca228440c8897246605ec04691fd2f560e9c1508e930172038c862850c81870fb40069045007202fc0bd9005018637840e3810923fa5eac2e888810ece55740da4109801a41141f680c31bc2071c802804914d202fc0bd808d00721084bc98415057a0a14ac390cd2bbe433a061c42b083e003405f82db2f5647f4bc986c50185037e1f69005032e5e8c26984d1036a5574562400d87da40140cb97a3001a134426681bd1589003605f817b001a5e5c15d800d01be3a6456283ed00820f2c450884f1e2a5e5a06fc42f000e40140228a6900ba26ac05f818d05b2533c216841708465f944ea979308c20e92006d005032e5e8c0c9800d085e5eac211842d2f26166c084400d800e401402e89ab008a0fb40c1801f158a3a6400681c11c96100402f87c6801b001c74c9005032e5e8c56283ed00820f2c44d8925113a239444b92330766037c1af805d135602fc0bd94cf05720b54bd586391cd6367c0a2861b0b7e100428492f5001a04bc098870b0dea) (ReplayFast.packedGroup 6 0x47442f387270dbe23640d644998ce219a41384497882e14e224ac5711d49124e2ee93b504c511d6306847520f212fc841429d853a12ac857908289232cb411c823715a112165708c9f192e54ec654429d89560a7484184bf21591206b1180351b8d11d630684c109b245fa236cae51972326460d8cac800f001c4d5446b800e269205ac00701690c36003830c88c7001c4014461800e1a3a221c00710e110e60038a0481e7001c0794409800e26ca202c0070f55033e00380ce869b001c1a6406b800e01aa1fdc007137d0fe6003870887ab001c50f43bd800e13d20f4c00703d10ee60038aa6874f001c68e413b800e04ea1d2c0071f8d0e86003903e873f001c32f4387800e3e5a1b8c0070c2107be00381ee86df001c2714363800e35c21aec00714950d660038a0e86ab001c35f433d800e1c62138c00704e10cee003878e8303001c0c04335800e28da194c00714fd0c560038a288613001c50442ff800e2a9217dc00713710bce003885c85bb001c4db42d5800e20f2110c00704410b2e003866680ab001c02a42bb800e1fca159c00705fd0ac6003871c855f001c3e942a3800e1f1214fc0070ee909ee00382ae84e7001c3b1426f800e1d1a135c0070e65096e00386e4846b001c38b422f800e1bfa09ec0070279085e003922c82fb001c0be41cb800e18a2030c00700c106f600385c68377001c2ba41b9800e147a0dac007092106b600383d482f7001c11a415b8fda120c2b093c480cb019453141498aaa08eca1792b123c1051626b839e822b045461e412f8322074a094d07320fe3fec0ba8cbc823b001c40182b6822b02cc5b740f7960635046768d3d065231e2051c7e301463a8c28081910a2a03dc02e89ff12923c2207bc05d032214040ca80f70126045423487591602074c73e827a822b3c2412a872881ef430c1af85011515028e00387e300ba007c38287030e62028c3e18f771cc6231c04980f7051a313415896e1293213fc0428013004606e40b58f1f06b20d7c58f879528ee110c08e94ff05ba34042668ac681ef001c02e87e301461f0c3828703003e398c46380931eee1cc407b8085090204541af8b1f0f2a51dc22181293056088c83484fb023a47f436794cf25c504a600f8f1f251e00547fe8c4723fa04765ce97831746140c5cf411582924cc207bc00700ba1f8c05187c30e0a1c0c00f8e63118e024c7bb86850e6203dc3e28cd909fe110c0a740f7ab1201743ae80bd06be1e541c894770382110c7d18b97157a2e945c781650fbe535c16593ee817b5d0c5cb8b9517222e4c1b094aa8147001c398870314521dec3a6874f1d623abcac4947701462d64ba180bd01262e745d18ba1172a151419a40bda8ee09e4429954f003a284c8ab9309017a21fa051c0070e6228a475794771d621d2c3a7874d0ef6017438187050fc604344298a131ce6427c05192252e8603dc56a89f9017a063406989d5299d02f60dd80bd184234da051c0070e622a6c0518d75056a269445e80d300263152086d839163104261cd8103810a0e4a07ec2c7231d03c6003858081bf1f0453940d58aaa0432069ccef14620d7205fc007189902f66048c0d0aa61514596920d181502de3cc874d1329029e003902701220c8c68e8ffa80e301c481280b7017901c603880191606029c80d867b0cd630d405f8431085610647f99015203202cc53c8b67112e15b44518d3f1f8211b44078886817f01c433d8c350cee350c00c8b03204202fc5b38ce701660e1c7f99013083a396a05fd0210032029c80d94271a7e3f042c485470d2a407c69e8d4507fe4f0484d88cf01fa55cc5414071814e406c6a080bf1fe60494581826f08e234fc7dc80712032106481097e516ce339c0598681186901c6053901b1a8202fc0928b0304de11c469f8fb90caa0fbc03884350ad615b46a187d700a2158a038c3ef014e406c6a080bf024a2c0c13784711a7e3ee469e8ff3026a0c9421580151ff6408403881c70a322d9c80e8e2709e212b205fc42f202a02fc4518897052902fe02e80a7085e014420e90190862350480d8b0304de0bec23195c302b6403a05bc0a701a6350c80d902501aa350405f80b71a7d0356053801920361fa492380b71f8102fe238865d1606035461a40bd814e04945818655203602dc69f8fc108e235043f49244816f029c303901a814f02f46a180a7016e070481280bf1a7e1554810841f084e10342b990151fe6406428b8a79011e18dcbb340bf814e02f46a18469090a11e45818d2f046e4b54909888f2c66342205ec00708d21d7405380b70382409405f8587090a120c23c87e70ad62c0c6a08d2f204208dc96a80bd10363fcc45d84231b4e4054b1c889d113623d449285592c6e145c28c82b9203a3ff4ac78ea50f7902fe05b9025014e07043ae8d3f01be3fcc2118411084e4054949901920420f144f88549113628ac3d39605124a066c676963706de404c05f80f11ff5037e053875d017a408406f80c281a7406c0848b672fca034c0814109a036545c0e080ab1a7e040c00c80d528fe5d7c61a93b91a7a27c40d18f9b1a11040e69f8b031f8211c46a086770fca4912078c00706be02dc8128ff30822406431b842325264054b1c889b124a199415c84692ec6162c04d80f120220d0467682b50676170c441882102162c0c08a811d0629))) (q (ReplayFast.packedGroup 6 0x1274477885113d600dcaae89ef094623c447c88a3109e13cc4e984fd09ab1cb44f644a3806e15e42bb855d0ab61d7426084a2893b286c01b84d513d612744d785711321135626a89ef2aba00da26ac5010a8601cc6c344a3932226ba1fec57d0af6139c1ec8dbf00a6011c04443e59d82063eac0803683031b6409c84a2811717541e540378302282c01b83e50116107c70d408b83020f940c78de90116388401b8a0b1df2136448e840b1c15063e0c780370302022c1f28e2114163be420f840b1c362474705418f806e06041f28a0b1df20ff46d0841f1c36132c0c78e1687fb06041f280371416566470e804f0116388477c85790aee102c20f8e0b1c36618c3b388b9116a213c47a95c70aba37ec0e0962487cb00dc2118a0a814b15ec2bb88a909cd00de77c84ff006e02947b184cb09b23d7c0c88e3c8393618c7a940a5806e13fc77c84f503220f9201bc4ff09aa072401b857500ba0294505808b08220ff47f1851f1f390ff677c85df0796227447a88971146022c2bc85770ae615647d2876b07fa3d2c75682cf0d9d029627f84d5039200dc2ba8a0b01163be427d85bf0abe165c468851930de1044052925b0ac63f3c4508f2b109e39fc141896e8b7f13540e480371df2177c3cd451981163be47be85731f0913ee0458ef91cae15cc73044d589fe282c0c0808b1df238147b484fb1ec5072627f8a0b0302022c77c81c91c0a3da47b184d509f724742088f5289ab07246df84ff1ec63be426584d930d63d7a0e4c4ff1df2072426a84f50a320f920e4c5c709fe282c04581c91fc6010c28f85be8393022c77c81c9008215cc6ef8ef9008215cc04584fb032e3f6a0e4c1c901163be402185731cc2377c0c78fda83933be402181c88b8f3be427f81811c36135402185748b7f10447ce45738bbe15ca2cbc4e724e2496a052cef90bbe0f2c44e88f51416147c4ae8fc91f3a3df40528fd48b0310446e445759df2177c0c0808b1c42386c2b9c8f312b913a604e809b09d104de2be857b0aee141c46f88e50fe2227409b456381163be47ed8e531f32010426d851e8abf136c2bd85772aa658ea28fd60730c513fe5058181084e37d20c0ca0b0302112e2be85771a7e11e469743df8afa15dc6ae418188963be42be851f03020f7c1f28f63081613fc7ce43df8302112c77c83df083e157c2068f528abf15f427fce031172213c2ec82c90cb10f7e2ec84cf081a366c7cc418189fe3b042af85631df2112c2ec803d30ce136c1ef81811c5d0f7e2ca857307be15c42be85790aee103423e85651f262c745c380b310190f7e2ca85771aa90f562be857b07bd06062af85630b2a15cc0c085950af615dc2ba418187aa11540c045758a261f8c6c54181830214b4289926e8ae715f42bc85770f6235ba2b1c51f1dcd157e27f851f1df2112c2ec80ab0116157c7b184f5007a619c7e48f63087602947be818f1bae2cec273455f9df2144c2ca86f711a513fe28f844b1df2157c37b841f0afa49ac42288a31c0613fa2afc44b1df2176428f857d083e102c29b8f9c8a3f3be422585d90afa1d9c26a84bf09b2157c28f8f5b081614dc7c9455f899613543b385d90afa3d7c20585371f31147e2258ef90ece150c2ec80ab0afa147c2b185730816157a2b9c57d081655842da95750a6e3dca2b1c08b1e9e029421d451f8ece1764760840b0afa147c2afce470a6f0b24406451fab3215f4164880d1f42063c6e48df909f91416047857d0af26164095444b81163bca052c4f108960f9c6b280a50b2e015227fc40b1f3913f61648f4289f7133c0e444f3882a02bc4e844e99d220ff47a943d584b60f5498c84f30a5606b2045c55f1d82022c77c85df1b3613a46fa43e5899e374a18ec57d0af622c445188a5112e04de99183d88117022c2af853709fa13a477c8e0b13a23d4c7238137084a3e7209bc8cd09aa225c3f881371ee6139c6e4818f0a0904de28f84d5119a225c468986f1f261d7401e89d1026e07247cc4137aaea13c42de83e517c1022e2af853709fa13a477c85790aee15cc04581371ea6136c2ba41c98af615dc27f41379df213a427e85370abe022c09b85d30ae6158c2e381370ba6022c2b185810ae504ae2bc857730b5022e2b9857d0af215dc7028e0b09b6109492d8e1b112e227409588a311ea0ff41fb83f50ab637bc045863103920ad46ff833306820c746fd41378ae617242df8e051c1638742f286bd084a496c70d8897113a228c47a83fd09f637bc3ae81368b7f17242bc85770b7e3d4c2bac42524b63e742ba889c8b93136c2e3c4d9084a3d8a2dfc5810bbe146a2c0c5790aee10940578eab1ec515d60e38e968ae7278c4e889f70bbe158e26d851a8abf14dc2748ef9084217b44f189d10abe10ac4f5455f8af215dc05788b511ea558450d84d930b514de2078a0a8a3f15e42bb88cd09aa542228dc0af115e5612282c57b0aee177c01e83cb112e227445188e5015e14147cc4519831e375a284d2712b5513feaa9960e89fb359c50544fb8af215dc2ac44f589aa136c72b44e98852282a273c57d0af66152271c51125d252dc12587eb28ee0bccbe242298ece132c11444c78fa241ba1b3ca19193232441b38cba8987143cb658eb2894f017400f88db054e129a255c09301790ed63d183b483c301140f0822e894f2aa40bd449f8e36) (q (ReplayFast.packedGroup 6 0x30405780030afa15e42bd8429086210744fb88ef13d6274426481a50b4a168c1fa923107ad06962be85790af60a5c18e83d900120fda0a9c0350506098a0a3c57d0af6176cc31829711460f6444b8cb28257000c214841103923da2060c12b018202bc0018037085210447b48f5330c622c445295ab0e5a3d9a095c12b0afa15e42bd84e707b20f5c004800100a6168c1e4889711460fdc0a380c10b02000a0a3ca63000504ae3f881a4818304ac3f88897018104ae01b95ab09a9030605795c513ed02be01b85ef11c6000a01ece3d0846286a007c5a70795000e0018a0b081a003c2258a0a801f003c05780c109ae13147ea8fc902563df40a3803d1fc1051e00780c109ae02bc1048fd4818302bc102800f1cae394c25e8e4f0256390401e80c11cb904ae2d58002807b003c2ea8df5007a14241e440c1806e0814057872d1ca502be102812b001d000e102800f00060304057812b89a2132472b40af9bea04ac05788a3112e0a54007412b818214040018205001e37d42bc85771f3a391c0a981c70ab623d444e82948183000c1028df5001e00dc2bc857701823e747238f99038e135c2ad88f5113a4d6c3968fa08183000c6fa8037015e22d447a80c1028e1cb40078df50a3617541028fe1025639720a3cdf5015e228c44b8205001e051c1048e5d0baa366a104c72d006d051e001800f006e135c0a3872d1fc1051e00785d529c90306102800f1bea3f5472984d70255000e00185610182000c505857d0af211e46ad40c18182051a0a9c205001e085472341478006282c2be857908f215b45bb40c18006282c01b87af0afa15e410782090f5203043ca84791ada1bcc65740c19416000c2ca8205001e37d40608e47015e228c21288972f663982060c00f1bea07142688f3a800715e42bb8d4d067a054c2bb8d3f000615943d7820f04121ea42bb8d550de6329a001c0030afa282c23d814680070cf4505800f078600dc00182b906da4ebc1ff847d0876007c2f5836f018214e411286e11e7e119c15d8b51072e084a15dc5eb0f0e19b415d85cc86db000c19e8df50afa15dc5bc80b300ba2c3a001c05d0005084e102800f078637d4798906f042614147a04003867a003c1e180030f6615f42bb836d1886317c6178adb275e0ffcb96843b0caa5fda1b6ca0b06da0ffc245436d867a003c1e180370de21ebc3d4857708761e9c32a86812e060db41b98d911a52255c3b8437380061ecc9f280370de2000c3d987af0f5215dc69587712572254a1b6c0030f6615dc55c8b8b2fee2d8219eca0b1bea003c01e803703820cf423e847b003e0db42f5840f084a0dcc0d980c1057213cc766437386da0814505842504020d7c32a833d08f611f400187b30af215dc6c68b1d2fee34921b6c851067a003c1e185790aee10ec1ff8d4c867b0cf42bc85770afa35ac1028a0b081a5a5a19ec5790aee15f46b581b3001e0f0c01b968b0ace0dcc29d421589a23e62102c4e3042a282c00783c3006e0db4370930d067a081421d852b1426114418a4205806e0db410296dc867b081401b836d093a085400783c30afa15dc6b7833d06e75b7421d433d8aee12742be8d5d09c61ebc10782090f52159c5bc86f31961091e2bb857d1aba00dc37086f10f5e083c10487a9036641a45bc840719f1081601b836d0dc24c34271849d042a003c1e1857d0aee1d342b2843b0bd6091c3c3866d040a0cf479f8d3486db0854271800f078600dc1b68ea10a7210ec36f883e86db138c10a88c90ace054c27185650a8612740a88a0b1bea00dc37887af0afa083c10487a90aee0db40e88831106e21ec4aa87731ade341423e833f16420a3405996f518c10db627185670aca12742bb836d1926127427185670aee15941b683731989138e24e85790aee15ec6c280372aaa522a251d2230301127601b857d0af215ec271849d2aaa522c6b1449d806e127437084a32619127610a84e302a2158446497e51d4214e424e87c10a224ba2271c4791415128e38a84e2893b00dc37887af0afa083c10487a90af635645ba8d69080e33da10ac215093a51da19ad7e525190856505821500ba122c27a85790aee15f46b58d5d094600dc3d7820f04121ea465883351ade24dc3798513012a5b8c5bc853505f50cd63f2874d05760cd4b71928d036606d227aca13094508561ff8214894715e42bd85771aca0ffc6c2449d881a282a203c37327b50f9639391d11eb2072c7de42478dc23bf2007c3e5080e38f46fa8247001e128c7b1400f801e15f42bc849d08f21584699449d848e15dc20383e51c7a2db469f8159194d091e428800f07ca15f42bc849d048e07ec0d984fa893b0f942bc85772d2e3532203c00f07ca00dc2be85790af615dc2f7849d09ea150c20584ff1a9a34d46a38a67040606cc2038f3f03f60f8474044ff893a091c0fd81b30afa15e427dc4791a6513d61f2800f083e12740e08df51cae00e4210840b1fc63e7416484f3815e492cad0449d9bea107c24e8153038e3b9a24ec41f081610842be8e571cc2391c0a9844b0aae177429b40a5899a0292007c3e51bea27dc50d849d001e27ac251c1c702a715f42bc857716ca2db47dc8b6a801f286c01c80370afa104c21589d113a60edc04780af11722064427955d13de0b2493589612b4238cc0a98075001d12760e08df51436) (ReplayFast.packedGroup 6 0x73c731400da87a027400681e500ba007c3978731188a028a0f2c71f0019077e3978092813b50f4006871f0e5e027405141c9a1020b1c83741b982fe06ba0c7d12d06324202000c00128b90606000891282c71e2c3bf81ac822f47f40f89742821b010c01f9070816f090c2318250813f2ffc3228e88801b0174bf2943d001a027c05b810d03e219dc2148c0504ea46a2086d43d001a027c08680b700ba007cbf285710cee47dc1c6878d0f06059c0b490bd2b7e0874112801f11b642f41b1839f15aa434402d86cc821b003405b809f287a090c0bf8191019e07a42f9810d181247eca5c8756821b0c9471240f583b206c44fd40b7813e50f4006805d003e02dc3e487bb0f8603d40f381db021a08ac558811702ce05a40c890bd23462664751411785ea0e7a086c00d01ef079c06740f5816e15c43ce40b7801a027ca1e805d003e059c0bf8191016e045c33e866d05ba15c407a87e3010a16f45c4860b2b32419c08688ad23f603da08bc677013d02de04f835900ba007c185409fa87a00340c08117071a079c04f91fd019e059c0b4817f11b63c8a04fc00d022e079c1af943d00ba007cbf2809f173a312c61594db11124ad4067816702d2236c85e8c7918822fec9bb409f801a045c0fa943d00ba4ca400f87e3303a02dc4d1896d2b32028a006d43d02c600340c7838d00ba090c0dc87e30e461ce40e4809f03324f543b781df07f6074a0efd7e503be4724bb741dfac1a026c2b89486813f10e422291fd013e58320e4d091193506e63c1975901e1058e3f1943d03721f240e48163001e028a0b1d43d0392063c3cb81b90f8600341c6875d0382077c0f2858306524afc7f8801d13425edc6be830f0ba613640e9816315190796006818f071a50f4bf28093048607ec0d996e52cd208220efd48720b20af488982431469072624a81b9801a063c1c6943d00ba007cbf282af037207240f287850e9a1d2c0ef8093040a0be4104c1d3176a2efc5d98bbd27462ea2102c7c115e2027c17e41df801a063c1c6943d03be47f4121899e83bf50f40c7838d001a074c02e97e503d6077c75482ff26f22b8c7d141e5afca0174a1e818f071a003400f81b9039215c43cc41c9855e19543c1835903a607240498a25177e2afc5e08bb305822ea20e4c8c70c2609fc7ca8a9883731b0c0d2c3590cd219c47c0400d801a06e4a1e97e5034a312a0dcc18f071a06e494d81d2837315c423a41a5a87a30aca1e800d031e0d7ca6d888910f6074c1c68c1f06be0c0494d9297241a3122006d43d031e300c02e8acf2fca30341c6801f001a1f8ca1e818f06be300c02e8acf0ae25f9460694db11222414120801f0f321d344d18c0b181e11c4c278545181100363f1835f29b6223c49587e1172219543c181a5181e11c4aa6931b0d5a2fd46038619001a39cc0378328834b1f8c334867115023e0446381b90125063e0c7943d13fe30120c7d43d022e090c0c78dbb0eee4d4432384630569063ea1e811713fe017400f97e50ae219dc2178fed085212d485487b515c6150457c418b85ca3c1cbea418183e20ce20a2cbc914761f540a290b4829f017456d414792e20064bc6402590d2062c8778d1315ea50bc01288ff041a51e209bcd55160e2db46878c3b0fb636dc1068996825703046aa8b6d0aae34fa060ce671382350a057c3e907cd02960bf818907b5026600787e90e0a006400f89c2801f003c04e867b013102763f4871f05461cbc39885eb0032007c3818dcd04e1026621487e9001e1cc438f82a30bd610c42cc841d003210bc397801f1506057c47b898115021a4c37086e32fd252644bf962b226244ec01b803d896e44e2007c429001d00de7e088b6801f0eb43f4815f0d2e00645308a831302231c04985130a2a25940a740038bce08d42e6400180023b84398803680030004776872f006d0006000800309a201042bd85772aa6022a001c0af1d810006001800f007a062400780010a02000c02e801f013202740ec80551d150276007805d003e000c025850101322aa400080370c7e0ae404e818f13ee0294208812b08521b849869555028603047a988a31ed202d401689210bba48ec1f18246814b000c02589f71eb604ac45a88d703025894782409d800610b421389f68133000c01b8097013a026410b91f91bc6029421684e91eb6128c78240a58afa15e42bd85770a76358c6c284790b35000600080031e9e108c4a6400f800600dc00786e11c5e4c34052824b018205dc13540c18006012c02e801f02860cd401640a58006050c06080a503ca47ba060c00300ba007c0a1804b0002025c85e802d07be01a4264894d084e3df2052c003014a088c1ed40a5806e1b8410b930c80db01b400e804b03b207941d0400f8086000c00789af0182132405240c18af615dc060400f8af615dc25b85070af215ec46f88e511a22274007849a8183554c14a40a5884e3f22000c0c1015e000c09b842700023d7c7b1812b116222941ea83fd1ce238f40528a651b7d000600181370822109c0d280c100021fc444b81c9028e3e620e4c8a7116615f42bc82970b4a0fd20a3cfa51f3a176c26483c48003000c09b84110afa15e42bd84e707aa0f641eb80090002168c1e4889711460fdc6e48a651ce904de0d280c1015e000c4fb88ef13a6176c0a389d1083627ac2648136834b))))) (q (q (q (ReplayFast.packedGroup 6 0x4027833d0bae589402e818d04a2406c66e837d066e45548688053037256ca045d5810003086c19e81d7228e54f400094692eb626141ee9136800309dc8b7914703ae086c0b082951132246c44e891500860cf48b88ed10caa0cac8ba808b0bea17dc91386270eca1d84000432b84ee075c8a3821b067a50348fc9125062e44dc3c9820284ef086c8b8833d02c2451c0eb82951132246c021953d05720cac54890d1281a2284405916d031a406c93e915504ee45d402d91a9117e050418987970d4a2f8213bc79104ee01acad9433d831a443a195d14703ae54f4a34975b130a44dc025832780ba29120ebc21b02c245b419391472936132425b916f22d642840a195550a2e0cac0c6957d221e075a195c161064e526c8b69147096e45ac2648b4122dd075e8b0917320a6258404781d6864f0c9c0c6901a864f086c8b8816122da0a24ac09175099612e48b7916b08264584215821b22e2175c19385a120a626140e08352843705848b6833d22d60cac25b821a86571cbc0c69599228e0d6480d805b23525724868826110fa0cac28e406f80de3dd21acd599067a45ac39791750da2063480d9003228d0cf639781612b32526c65087ff00b5086eacc914682c31ce40b0836d22e2064483b833d09e212bc892835922ea23ec26d86d3228e3cac215842d082643448b98985043645821acc197203645c483b836d09e212bc89283192c462134400801528460d6219ec191067a1cc4746433d832e406c8b89623109a202401a910f067905860b0819120ed05861b68197203600cc1b1924f02a21cc4746816102624a3c892436386c61cc48ba436390960d8a1b6d16b032e406c3989175006a064483b8e8d1b7a064483b873122ea0d8e0cb896f0e72443a1adc33d2035022e3789147293639340454359a2e2227c8a3962920350cf693e915485eb19ec31f420385ea017400f81913092195419e86f10bd60d645db8bd7178a2f6ca368d8f0f7e2f5459382031b990d660c882f50296024c1a8c7bf00d6183a19ec2f50322052c53087be85eb149c17a433981261d4c88742f580ba3a6c5f0819130920c949008e251a8234fc5818ca108e2016a16fc68d17ed0a6618d912c8427007c731821284df5f1458041e78d820b7c0ed81e702f5034e17080d280ff00fc942807e815f114c057425b835a0d14137417982f21b5462541af8f420d6a0ccc8d908bd057e40b9207038e1fda07dc73900d5033e199810d1dde35e46808ce50b960f2a035c15f02964a04001862d0c561fa434b8019003e32fc1ae87230e5e03c4497861f1bee193c0358f71048e096c15c9837048606640d780fb019e0b820ccc243197e0664aab829882bf1fa434b93550cd6006400f82f502be1fa433983550a650cd63908092863b017400f430b867610ea17ec4d1104d0bd624c8c4485cb11842f296c906b10b8e38f81630e061c1473142dd93fe562404f42c18efa1e240d642bb8fce500a130c1411e1905562e9828902a9086e31b83b70ba617ec2d7926d108a1bdc13041bd9cfa09e209dc05d218503661419024819330bc2db8bfc80db23ac37088068007032400180d900da02642418427001e1fa49aa86c3293204ec04984b317ae2f6c5e8855112e504ee3f484890d8503660368003001e1fa400c93550d86526421c8a652e86032e0498b98819301b4241842708d21fa400786c31d4a1fa4007952b0e7614049aa86c30156065c0648489200903262778bab17ae2f6c071823f059a48543ec406d80061fa400c801f0d7201b406492a501e21c8c23f8d748193003c31580f10f822a5c09d406d801e1fa42138019003e18b431580030d721cbc4c68483084601b4234873901e21c8c23f861f01960364064969d074a25ac45b40cb803e03c430f8b83131a3ff407588ed04fa09bc1cc974314ae0d446118b908007003c3f48019003e036c08c821b0d72032c00183710e361fa427081bd001e0b72065c2bb04361ae406580db090610442138423001e0b0439187e90032007c3168119131a06b4497943905bb0e5416c42c1801e04641608df70032007c00781190c5a1fa40d6861f131a0b3c154806b1ee21ba44b5890f06a23282160c62d0032007c7d882a90ca50aee39c821b8032007c00781190fd21b0c34884272f9a17f401080db090611a43078093090d04ee3f48019003e1a5c9aa9225125e35d204bc0a920e213348a54095812e0292036c00f0fd211ec036873911861b0a036c411012a1cbc04c801900ca007c036842708f6120c09d86150e5e02640328a151396460209dc0650a0211ec30a84830822006400f8469012a1cbc04c8ec300db090c7f680c9033224dc0368e8a812b11ec3f48019003e1c34315862d0d72235410d8095027603c43aa980e848f34c415a422385b60e240fa97b8844327fc1ca8b470735086e111821b0456091c11042a3a3260afc88c4297909616b493040df8032007c1c980df2c5509c601f896f109a481c42288d106463484250854f24ad09468b982b9058e2614367913680b3016459f8d79066d091e23d850a842b026ca6742139e7e08b2104c7050f2a1dfc3c986e30626005490d887300ba0824011844d0629083e2948ab484131b8c006958907163ff41894205ae22454401a84928397179c0e5862e83cb4854c0d41cf8032007c6e6409d85c6) (q (ReplayFast.packedGroup 6 0x1b1207ac23d160d02f639789fe816f17cc1fd4087810e05a405b8103010e02f406d816702d2017407b801f217a1b2c07a40b7810e02f406d816702d202dc192921b0b62383c07bc0f705c102de0bf8087017a036c05b824300ba007c33d843b02260b5483181b4822719ec11281b30fde079a05ec087022619ec04380bd01e9044e05e808701ea05a40438103826a014207ac2d903e20b6a05ec0b7010e059c0b497e50486017405e84a7054e07640ed81b305c236a4a548135186102f605b80bd03e2021c16880f5010a090c0bf87cf023903d604297b8817b021c06d8243010e02dc17082d30c8e07fa05bc085010e059c0b482432afa07740fa80b7017a191c2538839023902f604381f502ce3dfa05bc08702ce55f474340b5801a0e4a043c18d016e05fc0b381690486003404381dd03ea07a446d808504f62764a5c82ff130e02f2043c08700ba007c0b3816902fe090cbf280f5049205ea043c16702d205fc12197e501ea05ec46d800d016e021c49b91cb010a1cbc12383f9072657ac255408782ce05a40bf82432fca03d40bd88db016e044c0438117010a09ea043c16702d205fc12197e501ea05ec006818d032202dc02e8103003e236c00681af23ee021c04a82ff082e318462780b52eba140c62b40f583b603d40bc41138322389405b817f02ce05a4bf2824300ba007c0bd90bd001a30d408b8463022600da05bc17f02ce05a4bf2824300ba007c05b81f303ea076c0bd90bd001a094c0c88203058a1084341840f06aa0e4c71287a7006d094ebf280b703e6059c0b4817f0486076c0bd805d003e42f43358046816f05fc0b381690c8e02da0f9c1f302ce05a4bf2805d003e00340bc81b5217a094c2a181472f15094e101842923ed05e600681dd036206cc4ec8179227907ce006877703e610a410141bf806206fa124d0bd008d088e1bb83751659033e26d80ce843f0c848fa41d786d6075a10cc4bf04e102fe11280be840b006412941cb857219220dfc2c3110105f602e8438817f08641a640ad9d065e12053c09b2dad01ae1c9800d072101661a59179230212dc8a640478916011a00bd19322a6417c3fe8624802b013c67a804b002a092400b40479602000200bc01500960b8416d804f00260044b808047002e0cdc07882b712f201740bf8189036a0b2c22d8455086d005e00b804780960b840278222802f011c0278191017e012c17080150572005c00881510a420e5435189790fd201740bf8189036a0bfc16583ed02fa114c02c4015832202fc02582e105b60e2c0a880110026013c02380a70552005c3f186a300d61f8c0068015002602b4078874d0c9a06fc07f81b4815b1a84056941280d7005c02780bf0fc6012c16d81510022004c02382e1014e0aa4351806b03963a94350821e83971c8c18540a785c20e2c3f1875d05b60ae426e97012df218c419b840507da08140538bb6817f06240bf8169009e012c00b80130022054467a872f00ba0b8416d80bf067a5c0408e84dd062a25e4165817b08aa11740e5433d85c20b8c74f43378c96193c07842f390da0c6c2cf4059ae2240548a891450bba0162165c2db072a3a7c1a389f302f509260b48e9e8397017413c817d07764bfa0bed7c507da430c000414586be173a01dc7350e72037c1f88e6f00ba0924aab801f02fa51dc1f2818d00760514189805d2aae18642c384792f86247c4708e3882fb037c02e848b07e239bc22282492aae007c17985e70396127c1f296c90ef61dfc3a7800d059610ec0df844f02fa034a179c0df00ba0fc412482f3031a0c4c79042f380ba037c39c83f10492555c0c681459cf64dd40a28a130962064c17940df8e72037a116c3bb0a15037e02e814b031a11141249557003e01ac06f86950d221ae411684eb08d5037e39787230c5a18ac3f480f106ba2e1422b943923fa0b6c06f89d9210a13e2195c6e1153d0a167e6839a80b726d41cd805a807700fc01d903c84ef35546cc8d1284bb5f7c51690ea84a71a5c34a966480c3006c008890700ba22ac03040d5987e30ec06a8c2684a31f6c2b489fc84372b5441480931c7d075e0d094ba838b0c647fd4161ab66183c23240fd81fa44fa088c5dd0c41022e210800080b7065c0c68049026a5574aab805b0f42131c4ff807f810e32ea02dc41f085a27fc8f986c519de0b84607400b8ece136465d400180b645d408885ef07a2075c045805b22ea04442f7800120ee05848b6910f001645bc2668bb9037233aa005c08b22e2406c0009077221e075c2eb805b22ea04442f786ef085a44dc675946720a601fc0e2800a83af022c8b8800120ee449418c821b21a2075c80d910f0902214c8aa421ba24a000483b8319011645c401f82852516213440481d70d5e406a0ebc05b22ea557408841b98dc60824383415584121fe2088c1610002365c8a390770222209c89241118222016c8ba86e304b904460009077228e01040b08d9700b645d48b6901b011645c44a785d5106a443c45089cd2b92209c675953d10160704868912504120ae41ad83990682330a045c05b0e5e45d202dc16122da000483b85e1064600fc269811122d64a3c892813112fa556a029c4d302a9000600083250002086c19e81d722e2175c045917500a6449402d955b128624f4427891b2c46331c80d80c722a9014e10d825322e2) (ReplayFast.packedGroup 6 0x19fc12a40d580ba021c06a40f181d2003c4f440e9801e017439c87350e5e17a420f970d085a558407888d90c0a1a4434b80e90396091c4c582db0556370a137c24305f60e1a078c0f104de107c00797c884df1ce4aab85e92ac24f5420f805d003e0fc47a88e0d04a9099e20f800084ab0744000424d80ba188a125c56f20dd0746234826e833f07440ea819f24e501f61af807d13b501b638a806c845b089446d82fe8407013c32b408d82620234a4482a083e7369ca6192d283d7261c76e41bd801202e20ddc23d04722aea0d2c019003e3e0c0dd4181a4f2099a0bdc6b90032007c1ae414b9eee058a09ad48f008d04963d287ad0d6103b60b1839481d300040e985f081171e9c9e0839080ab021c2d0405193fe13b43ab400f99b2003a01dcd371bd50096144907e801f009402e80470076003c000840f122100ee0128055084200ec0288093001e14046b94055801e0002012c67b001e017402a818d0326000433b82c50049014600780510d7a0002028c00f0e72022c01d8000801f014402e80ed01d201540cb867708d2003c20c8203082a025c0f9403192c6334a007c0ed0ce619ac028846915062a0407680e9001e269c02a400f801e017409280e912e203b433b803108620e6c3bb403180a201740928965012603a44b880ed0062299402a400f824a0174028896501d225c4076800f026a047409a809308d201740a5843513ce01520a5c1eb05fd00c6234809300ba10d44f38031024d04d633586771cca06c403580930eee299429e8d36801f03a402e897101da19ac218800f1cca078c3bb400f81da03a409a867708d6003a09ac05d043a5b9c1178054824b11a4028898101db01740748275218609544a4405181d211a402e85e501da2c0439c82c3082a0142076c14b032e0152074c0ed08d2017467a867b082a2c0486188290586024a03ed73f0e9e26d2028ccf508d20144303805d21862c0413a809300fa10fc4148419024a04dc0744125960211a403181bc81d30c140938c9d2e7a43f41e385891f2101f60498469083a10c403e80e9049a389c420854b01d65f6cb42827c81d311a402e833880a333d4234846100a2219c420805d01f22c0203ec19714c6064c02e8a65083a10a421889930b36024c4b2800080a31794bac83ad10ce39bc28e87392eae01448d78713007603c4420800d0f061d3c3c080012e7e44f43fa913b083a16243378c3a80633f4c15e8031024a000430b807d12ea2a2456190c1051244542f281350a3901f600082bd082a442c047817b222a0604884844101d201f4462828308ee43043528f8683030eb47a8417b85122b0a018c421057a3f4c018897502f6060435e97b7051253444ce8673218217e48cf910882f71a9402e817b2f6e0a247db800d1d360a9c4d0418197b20954654417b88421ce401d417382ee07fa0adc46f25a904de0438d8681eb1a9c3af818081a3092c288952c80ab19dc0074025936a04ac09b978b004a257c5ad400f80aa034400789b5073634da068c00f034a01745938bc517b63edc53b8bd502b6121c4b289cb17ae48146cc850127a90156007839b0179003e33d97e5034a19dc00792e3036206cc280839313b208b439889fe801f06940b984b506be4f54280805d048619ec33b82c500020154bf28655001e150c20c856701a209dc4fa8b0512963ed459980f4801f0694121800f03f505ce02e81a5048619ec33b82c500025f9400f821702f60a7c16581731fda521c0a589650856159c01b8c9d2e7a12b476d40558cf6090c0d28677058a0eb433d8243034a0b4402a86c90a2654b2168c6730cd619dcbf2865525c606c40d98c170a02467c04984b3178a2f6c5eb8a6b17a90b2e285817b08321074a4342c5885210943bc81fa845b5bec5e941a58cf608b435b805d0322052c0c4808702fe0bd400f8385058a06941cd42c5a09e34dc7db413da51a04f40b58143015d08b633b82030a8606445f6814b010e017459882c50cf60e6c8038419207208b44b242c583220d420b0c27900ce05820b2c159164d00ee0b2840f08520174162803b05950b1602e8cf5058a059416884610a3a1c8c172800d070a261a168c165081e0b2e0498cd91222122a0b2ccf5058a2f642348655178a0b2c5e7868b21ce0594593800d14dd0b2e5ec840f08d2195423c8bd704824e2c3468bab0f464de4a548e9d07c20bc2161c86703310ade57180008153017402340978152025c8a642af92920002154c4650822119a153cbb71e5a2f4213dcffb06324042102c205055d09c6bba9022849302141324205861e08141fd40d583120ee205ec019003e1ce40a581f5049202f43f2924712e2000435c835c817b092405e8739029607d4596801901aa0004be489710d2a03c206ac46901a9094e00c801f0e4624ba124c7391859001e00394ce817b1ce405e424792e2000205ec019003e02f47f68838817b07fc04380bd2fca052c06f87e9000649142f8800083ff021c36e41f5ae8633bc15c81f501f63dea0fac3372e8507ce4c08fc083e3017491f41e987823f0a01ed13b007a44c20f3c3f10625077621f95e883b71a34bc241d9962e2adc2a48b1482f30504043816a82d3218c1de4167850e0cc209ac6b50f7d047604390f2822f01740c4817f0c7d044ebf28d0e816b021405a4103891a522a07bc00f0006))) (q (ReplayFast.packedGroup 6 0xd3c042800f0fd2008416d97050d850d460f681fe869f0214043824300d6036c0fd817181be1ce4971416782e2059a166c0f70401079623881e505990d36a6a8b5a869717ac3c98ed4868b11c4506981a867b0a8435d8b6c867714bc11a4339802a05e219bc2431c6d0c96192907e832b06540114331861e3d941884119801e04641b882da864b3c5c0004181821a441c6678180863b5c448a843139ff641841be907e833702647ba8a9c812b0c740cd405d80ba02520a5c31d02950c3602e896686170174bfc41d180ba0742184c05d127d06ee02e81ba80630174018413580ba04d215bc05d056d001e02e800683b301740ec430180ba15fa053c05d014d085602e821485c70c7417142fb80ba121217ac05d09210bc602e846c806f017401b41e180ba0782172c05d1295047e02e811e85ab017427b42d380ba5b5a168c31d06190b2e02e86ce858b0c743dc42c3863a263a160c05d1ff90afe02e8fc0857b01744b242b5863a1292075c05d01d50abe18e8c44855701744e242a7863a47fa150c05d10d10a7e18e8f80845f0174117429d80ba5b9a13bc31d1e7d09d602e8b0484ab0174a67410180ba0402128c05d15c900b618e802c848f0174568423780ba2bba11ac05d15e9089602e8b0a8443017456f421b80ba2c32109c05d156d083e02e8af683ab017457e41cd80ba2b620dec05d156506be02e8afe83030afc0c0858a83371fa4704404180820574927889d26b60f348c7403d807a3b720b0c6a900a1007e01a8107037a073200cc01f0ad6003400f87e50032003c2138565248e00042f8894b1f82083c1198b048133167c73c83232565007e007809924f65f34007809924f6006400f8f8281331cbc007800301320f3cc0e41158002000c2c3895f022a06bc4af4095812a2c2a08ac543016e04aa089c00f2489025600780190fd2025400097c5248e24fa04ac46908f6120c6aa80951a962a142818d42812b34e40bb85131a8605844af807303fe399a02dc23f0226016a028cca900a22dbc08a80951aa5014608a8d531a224a644488837048201441af800f1a8207042a9900b2482140c2348d4900ba522c5808ca90466056453d881f1a9e0754678819b275e4ee405580131485045668897e516de3504a3b8ca9046615846a7405180a22dbcbf28d531952025668892991116245c10997e51aa635041bc8a870e8602146784051995201441bb8d1080a30704007805d1612014405582e1022901460e08d41195205648378191251a086c8278015012a47bc0288143284600f210dc117209d084e0068d5683bf436c86e876721ad072e8c791910ece462203ec07d136906be79b9086830b0f0c0c2818d032e41bc89d84d12f6622744728fad251e214c89c92ef2265061689f90132c52228442784fc82c308fca3992d4819f0ae48fe8d791a02339406782b4828b003c36340f58ace02da079c23906ca0eba074c00f0d89035e02e8ae0816f021cb4b405b846e08f45ad404986263ce482540478312008e0119599001e004c0119581008e1e8402a8191031a021ca3b805d1c92016c21184970092000202dc00f0f420b840a28cef1a6e06ba023c023010e004c00795810322011c724981d00aa3ba40c6947700ba0124000848b08162444049897a8093430c48790fc808f5664011402b8c0a2982011c01328ee0174023848b0816008c39c8f510c0a072c233402380ba004ca3b80470916008c20589110056024c5db840b1222024c009947700ba007c0e987310e3e24b40a589912339011e011801328ee01740248001055e011c86181d302c2077a024c01328ee017473e80468057003c011801328ee01740698423013e0aba011c121002651dc06b80230056003c39c81970e6e0614439804900b6243c04280b7108657fc188405b8f32081c3d04049802651dc02e82af1fae43f4861402b8e62008e02e802b0bde1b8c0078f1f1dea56247e88023010a084c18a874f068a0d3c16c805a8057035c009805d001e4a3c14e8049002651dc02e8d3f1a821f74947948b10e6007c59183fb0b7a16d4042898f0d76243c0158001170211c458a8b1b15ee2bb45898fb504a258cc1ce870f112603d206bc301002651dc02e801f08d2035c0748ef5001e2c8c1fd8873251e16f42da808529160a744c78d411a7e00ac48793990d76613c68c87cb199503a600984210846035c14f96e501a5035e02e801328ee072c245845508461084184820701a5004e20f801301ae021418796010621035ebe280f1002603a4007805d0106035c5138311082610b45a38eef0436000206bd7c501e2004c090800f00ba10b415787f90441020e078801301d210b404187250e62003c07980a306765b941c5829f061e0c4406b80230b861372090c04f02f1004e02e801f0026089409087e9001e03a436142258e3e1cac2f782c1046a472c49b85cc8243107c09041cb80ba012611293d5009208ba090c01300ba048404380012ac2015494681d1082616c4a4583be82430174be282af0242004c84481d10826117c42b80c727a90486074805d0a2a06440cb8120802703a40098a61032e064428a80f100ba048620f82af2112048486140138bde486c20f84130bde10b439880f10f9203a400780110026013c02492e327aa072c513879501464c2c04e97ac839703a402e925d2d46) (q (ReplayFast.packedGroup 6 0x6e00184890125000e010862d0006037c02e88610d72000415e85f10e5e1a4434b8619001e122400d819b1f1238ec0508147002a0ad40da401b90c2000415e85f10d221a5c04c801d0036004400088610006003c7c48e3b028e5bb40b5405d80ba110c05e405d8e7204040bd800301be003c02e82e104a604741ca405d80060462010c7e9015d0066070810e80070064001800100ba03dcaab97c5032e0634397802080bb0064022808900be019200cc00301ee1ce400c4021aed60afa00cc01901f603da00cc019260203da00ccbed000203dc00c82bd0e6a044a00cc01900ba04ec07b872f001e167c010842d1846077c3b380d8804303dc397859f2eba006400786a521562f2c02183c9099e228444d880b124a00841cd82b9059e03143b38fa91d26308c20d910a80bb0174689413b81ee03c400c8b312026003c0fa9141219217744f241018fd20512050c0a10201047e1cd89b5202503ceaab833481ab1d9c19184d90275031681286af21b5028ea3b87eb095205a4ab3409d80da294a04ac501001a003c041835f00da1f8c5e98b43194e150c2a487990e9a3292041c0950a2a0254280800d00da1f8c00790b713b61e843a7815f0a86020c2898191067a1cf412e8d411a7e1f742c788fd121221ec449809d01e6326204ec3b103ad02563f1806d001e276c062874f0e9239243a582c5216e003404a928d2b320e9c98c948b1eea55c452081e904bd025600787a1012a5dac4ff8ca0812b107c2f48f512fc6104c0cc89ff056d01b63f18705013a047c051872d001e02543cf82d10e9a1824036909f00b25664c0880d281471cc4051811f013a1c1400780d50efe034c471809681ab047c00787e30f3e025606a80950e3e07b206ac11f28ed028e04a811f013a1f8c023800f0e621c7c05180d50f3e1d344ca805881ab1c7c171814b002a03520d2c1930045047e3818705023e073c13b81d1000215ac0fc411f8efa0c5204ec1fb062a047c2a194770e0a1c0c13b800f03f61f8c08f85430f3e0d7c04e81cf1a8231e4342800d0eba0cf4baf8d3f0fba06940d683af03b616dc109889111121744071954110424ad408781bf05d506b61af87dd0a8615249d5939127d2224444485d111824ad40d681d904365134ae083ef03860ae404541ada756222495a889110424e440718db7112a0df44a341a58e061c140e78d411a7e047c2a1809d18f209dc006875d041e271c68a82911b4e3acc1f783d314263ffa08fc7030e0a02740e78d4118f209dc342800d0eba06940d697e3067a5d7c69f9399023e0a443ee94f5232a4dfc9cf8d151b4e3acc2e892a30c6e331ca088664835b00345b341a58e061c140e78d41013a31e413b81a5001a0d7c0d6821313522d745b9823d03fe1f7c1ba822308de05bca888b7e82df05bc2c841ad86be1c0c382809d039e350463c8277034a00341bb83811472291c1078d15185611bca8882011a7d06960fd87030e0a00343f18b45193206941af837b06ca302464881ad001e1e7c2a19511040906b60d68357055a0a7a102ccb71406094413b809d039e246463c8d41040305bc8ca41a5993200345a2823904a207ec38187050fc61d74bf1800f196e02546a082ab27e64eac2a1854911222224447879f196a230495a892b034a06b40a58685013a32b41789785053631e46d380b30ba2070c96d41a58e2a100c14f40958e061c140e781a5012907ee3be81fb040251dc65b420183f632640068b450e9e32441b2874d196a09442a493f302be35020fdc74f001a07ec0ff8a3883f70034100833d03f621ec4448883120a1d340af8d411a7e4ea410789c725a508063be947683f71d343a7873d001a07ec0ebca3919c6075c66541fb801a1df4a3b833d0e9a1dec3a7877f0e7a1cbc0af8d411a7e1f741d888911112241443d81fb168a0aaca168cb483f70cf40fd81ff86c20ddc5aa41fb8fba44fc0fd85910d5247020fdc7dd03b211c40fd81d719ae15245a641fb96aa50b467d41d783ae52f45be41ed829602a2079cb4501e6324204ac00f0129078e10e822c80d308ac03441ab83da08520b8c00f055d016e11e805a822f021c08b415f801e26c2057c00f248d00e601c815e80d301a4057416d896e0e0a09dc5dd24d60a5c9db411d8486021c9ea876f026e15c42b38273010a004c49840f1804200343978243010e070439c8085004603c4132976b14ea01ac15c86b281e30214121808707f60c3c38893d4816b09b44148093027500de4a8911880630c0c1084021816a00dc0fb81e3001e090c01880df08d608bc01083bb053900c605a8567016a03c42a180872fca0474397873900625dac2e04031823a1ce40ff816d006e0034042835f2fca11a40fd85f105ca0c2413a830d00621f6c18181ab065e0eaa08ec00f2e4e02d401b81e304865f94007802105fe150c08e4037816a150c04397e5006e11a40018a9502e20804244811c84031fa40f0c00f0d8500de05a80f10fd2003c1218087006e078406f8473152a06cc2984037800202d400685432fca07ec2f882e50612159c1bc82750e82180437b803683f71fa4007808707761a5497584650e724b8c137411d812640e205ac087016a275408e8201010a5f9412180030fd2000410281fb0e5e1ce484292e30be2019603292fe83f7021c16680b5810e090c05a80db03f6) (ReplayFast.packedGroup 6 0x1f4450884f1e8501a6ac0803d010e47bc0a180a500be003c0c8800300a201a402c843300021164176405f8006003c01e8057010e0644397842d084e106c8eb928d031a000400383eb00a2013c13889e5229e436486f807c807b56040c6805f0e5e0c1401e8089024e01aa044c72f001e475c043818d032201bc003928d2f6622841f5884f00fa13f403884b71e3240740498fa71bc501f68ad971101263e9c6f1816d22f500f6397800f23ae063402f8007007a0004027905b20460e8c8a7403d8e5e0644043818d02fe062402f800f027a005425994910c2a4df42298217087600f42969554807b0054043818d00be0644397806d070a0e6c69b803c80f3003c8eb80932a7a40544f290ca80df453c80a8cbd2289017e043871f02fe062402f406bae22414202fc00f057247f46778a3502c60e6a02ac13300aa416426085ef02a2003c00383d101a606e42ee904d06321cbc093956a80ab000c02a841f0e5a0004044905a80ab000c007800720ae12ec6a082670d521cbc82d404f8006058201fc41322c900e6024905b2322003c003806b230600e4027803f06420c6c02a913f225645ec0a082030da212e48c4805f12c2024c198834303c606d202fc00f000e212c48a8c5a807f013c024905b2322003c003926b00be212c48a841302f24624114912a807301ac8c18049001e001ca80905b232241fc54e8f2909a6017c4268039007d01ae024905b2322003c003819120fe2a7402f80d5007d017e7f791648093000c2118001082e181c05a40098646002201fc413231100de3548006805f0b8403e808713fd006ebd9889b124a228440c8897246617644948f551b6a561c6cf81052161005e00181d30e22079a004c01b232200240e989ff002e00bc0cb87fc805f000c007800722a62f6431286a920be000421384112fbe16e415c82a3143a02fc42f853f1c6a2f8a00bc0090036003c4ff81d322a65dac01780170ffa00dca9e402f8012006c0e98711005e024c0318a92805f5dac5e8401b8e72003c4ff81d3001200bc813801b19ca00de61c82a2805f5dac8a9909121ba0a5444b87f1005e000c1f88048805f461c8af83f3024645fa00dc0092ed6461c0e9900122a6420c03996152a7a227404c88e500de4a3c8af92ef22fd00260179557001e017c00d80010012604482f400993fe074c8138107001202641988333068200da004c961051e2134004880900f1006e00195571f0e108c20f840b0b3e006c82f402fa322074c007800700d6339482f802f007e0002017c00f005d00fe0078007232201ac82f8cdb007e409c0798961108e246c66380c71df500fe0078007232201ac82f8ce5210600fc1448f4319ba0df44228f0f1df619e445185a9081618540ee91688113003c0b08006805f000c354802f187a024c040cb47066101ae001842302c2000202ec10d0302499431c906b2226589c8814053800607e201ac003015100ce10f8757003f0c5c897401ba2d208c48c64007803640940c680068037020482e805302ea00d40399741231e006c0198f4319ba06dc7878845109a457486d85a91146205c00f80010816459c0ee86148067014c8c7805d2326001c00d804f0102417402a917d00d6102c8b3841f0066462a035c05d2326001c0408cef23fa1fec130829901ad017602e801b8102014c0399741000e0c7415c8cef23fa006c86d806b068e2a6c0da406b80a601ccba08081063a33bc15c806a8037014c03997410036463a040c0070322014c0399741000e020402b831c81034614003805308460004216918b0b12463c02b8f43109a239c02e91930996143202ed581000d014e003872f2326014c15c805720ba017414c80870601017602b8cef05720172029c00300a64544ae288a1109e1cbc85591932c32054c14c90db10fa147202bc08700960ae416581f12e85014eacc8006806700cc0bc912c806712fcae38139030e2112003c033231e014c397811b2326454400390252102015c82e925b114220bcb3d8323052602cc7e240578066463c00390252102014c8a8872f232626f414190db2cf60ae419190ab00ae2844032c1c101d63dd202bc033231e1ce48c2403380a6337c003915121024094a7288a1109e00cc30191928067001c30c974100a6337c003915121025394450884f0c324094019971125160ae40c786e300ca4a3c78f917d00ae0b0426281c100810196777831080af04cc098805680a742040298323063e063c8c981552281014e003805f2e82463c840902500664a2c42692071012014c8c2908f010242ec266918b085a107c3fd405380a61cc48c940538006001c02f9081204a463c02981952309017e00190810e5e464c1918cdb0bd2001c812805f2316107c28e842d21b61feca92405f80064204397919309b20c8c66d85e9000e409428e90db050625bc10c956b109a45f40989207225a00140e3905d0846013420b8001029a0c2a02bd12d251e45f2003c007032e4612003c00300ae11cc01091510bc6420402f872f01e239bc8c9967b0572001c067405f89a21c440498063104e2a4c8964057804245448408197230a134402b918f2c820c7c0c7953d22820ae40be805d9dde01aa02bc72f1376464a010c0030349006e02b8cdf167e4542001c7e90006078400180e908d2218400d8bc517ae2a1428081710229)))) (q (q (ReplayFast.packedGroup 6 0x325c0268543008a010c0278b45287a00da027c04300a2329c00793fd0a9232ec04e8cb4806f00dcb7d404d994e014464b93f306be020c1af80450086003c16c82a506cd011602180051811010e0228005180a329c2a88043006250f45a1404580fa190c6534043994e08ec028807d0aa6613c48488932532325a00cc0750031010615282d8807718d43a0874524d900e6247820a806f036c05b403582b221aa016c005006e0262005c087060d001604a802d006a002c00285130081001615c800f000e00e4054865d005a001401d8a1d0136002c28090ff1ef65b8403885bb0b66144cbf782b1084e0b0a020c0ff0d423a741544039805a00ec010800b000a031c15c80392fbe43ac213832700820044ab980f9006900e6010800b018e1cb4020818b0a26002c3968041000a00ec50e832b082200e2020c043001500ee0058515001600ec396800f0042358406380072ee2010426b89730087109c01c404180161404054808b018634fc52f8c788077003c01d974b018e001cbb880211ac20a8c005925b1142213c0cb86032ec500ee39c800a805b14540054021809a4d84024400b80860ae4002803b008a031c0c1819304d603740fb8021012e031c002804300760ae40228183032609ac06e800d0042010450e81f7001e001c0169071229a013c004800b22a5013e00282b9146a0c52016c005057200ec0c98183008228d40218a1d008a0184135802d025a03740fb81c1001e001c06383c30bb604341e588a1113a20bc48a815d062a41ec83e9083045230e48364041808600ec02282b9000a01840c1819304d600b409680dd03ee07040078007018e5dbc4b99771099a010415180c90bb210046b040418572010c007976f000a00ec0228183032609ac06e81f712e6031c0039771099a0184016812d03821cbc02080211ac100ee15c8043001e001c01d80c7009e1cbcba5800500ca0d4497180570822109c272809712e602a432e89f1057602ca032c043009e1cbc00984170846612405a8000809f00ec15c8043000a0d4406392e3001e013c20b8423085a25ccc2484e5018a243a027c03b0572010c00780c727aa0d4407597631ac25dac12795c91e3900ee01d80c7057200140218c3903a60d44053976b194100ee021800506a20ae405382c1018e387c397803b229e41fc89582fd230500ee00280c700860d4497182b9014e003c00380570822109c272809708d2030415d80cc800b00ec0008005001e001c397804f01f900ee0078cef2e86026c06382b9007606ac12a80450822090cbf284271c6e27540d8803514d20ed201dc07f018e4b8c19b800f19de0ae42118005018e1cbc00382c100763c7c04f403b858e00ea002c07f001e33bcba1809b018e0ae40028065009a0b4c12182a680cb003c00382c7018e01fcbb5800f000e5d3c00289ff039233bc15c913100763f7c03284de800b031c4ff807f001e33bcba1809b0392001c15c825503820324086976b000a493c44e83cd058e44c2064d557009101fe03f800f0182001a03fc07f018e0ae4006951700da27fc280909c80ff020c0078cef084e003c6778423018e1cc44ff97df00fd031e15c8117012b003c04a806d018d025602182b9018e00340418515012a0e440218eef025d031e67782b90211010e15c80c90212032406382b9001e010c6bc80c5801e00343f180130509010e064800f000e031c67285d923fa53fc006875d0572133c02183cb113a245437c86d32b9a0312063c0c70193003c677405580aa4152063c2b900da0422062c2c920990306059865d00a1028e28a817701460342059cd13044a01442878891106e00c46aa97e516e251dc65585611a860da46a8408ba6f200d2018c031044a0144238823f0a0259fc48488932532344a018c22500a211c4018808b1a2609249cc408b844a031403980510062485c5b880b3011500c6062807319aa01443ee822508e203046898cab010a4a64a8a8cf304ca00c2062c0c5018e0d4406040c7818a150c2c3813702550316112805108e22fe2045cc3f00a21f741128471047e161c5388d1327320d7c2e280a502de31fa01fc7312ed9006e007811723fa063401e8151007e047c1cd89b5220a450c023801a807f003c08b91fd05ea2cb404c818d0c320544602803f018a088c04596a516f631049208c428117026406283b1112220dc9bc80c708d230d411980c9029e316481685650e9a0ffc04540c9813211c42a98e11033a0732063c0990b6e03249208c78818b02646178247185656b42388553185243e49bc82de807f06240c8859c8037256482780072262379418d801a8073003c0038001009e00e40c880c5229e00fc7f58853012503160078039000e000402886a9229e0314a0482b92e9603e40fe40c5801e001c00080510d52064401fc731153900e600780070002014402486a920b606443988039153a072c465803e8007000c0ca40bd80060cea05ac0030169014600180508057000c01540478006011a011c003004502be00181ba8153000c6a040a5800604d2050c00317b102660018c3c8113000c17d407d80061d62038c00305a901be001851c80d7000c1f840698006288a02fc00303a901660018d2c80af013c000403d80be003c01e80570096021c0c8872f251a06348f7814300d2508c8eb83eb00b201bc03880430792) (q (ReplayFast.packedGroup 6 0x145cc800f00121cbc8eb803d006e004400a804106620092004c009004600dc00a800d003634dc19087fc803700145cc8015006e27fc043814123de0b5a008c015001e00dc00d8011000e1774017872f003a27fa017c037001e001c2ee801500360044012803d003b05e4025802f00390096002800d003a0c7c189401d800a003480989e52191006e01b801500361cbc9808005001a007419091530b3e54f200ec005001a07aa00dc037001e001c2ee8005002a00740a0803d17ba009400d401d800a00dc00a800d13fe01e413c801d1e3d0096190800d201a54f4012401b801a404c803953d0035004601b928f01de00d4022814102f20044140403581063b52012d03313ca43d200dc9e521c500560128087006a0094a5c83412dca47e40a0803b0022005454982f90322006c530403b91b606d201ac025010e009401d94b9068200d400d8005019500ee90085bd2dca09f403381b4806b0ce4012c00500121cbc01280370dc60d2c006872b1e3e56241038f39003a0ca420484b3012601e4094838902c900963988009800a00dc0068cc91cf20024b888025006e00340048e79256621f4037401985ee4642006c18d0019005e0368990801b0064aae80190056012400c8e31005600dc0068007153a002481e8111064a102c20f8017046241f200cc019031a00dc01a8cce803306340028037001a1c4478f8018806b00140069710803300248a48a7c802f41d48b180d522d1003600b8035001e00ec00680f3000e177401b800f03060b84bde806313be06347008197009a333c496804307922274472824503de025c00c850c809b003c0404043801e0b840e980ed06920c5201dc063001a0acc0c68e95007600dc177846b144202fc04f400d831a003c005800501e600d403982270132001c2ee8037001a088ca38888d10b2005c134828b0c32010c026839b0eba1e54104805c809b003c0039131030a413a021c06313be0634006803713fe33a41cd403b831a003601b800d010a042416e4039875251c4057403594ca005e049818d0e5e005c01b403184420144018800b175631f4bf18c7f006a01ccbf28b392c660dfc44688772f8a1b5c0518469300631ec63693910e1e059a01ac03118fa5f8c63f800b047a014401a8b392c662244410815b0dae31da01ac0312fca31f2018c051001631e4018924108e20882018c00b18f22ce400692991122088463f89050aa24b4a015c72f2b3200dc4ff80310e461cd439c85e90056376412d4031806e56640e9402380d6480200cc0a901861404005801900460214006800b048234ec0188ced19a2550c01b402388e205cc039895f071e34f42a180ab016d0066006803108e2002c2a3895e801734240268235003200d400580510a8a140c96988fd11d2008c0598b5b1a16040cb944023809a08d400c800b00a2151496988fd11d2140c04280232d423382011c48d2916342a005c051000a00e40118c2b0016346a011c0391a1a090c0118087003214042b380968073013401a8031009a08d401a8bc5007223fc4818917242624ac6848b5b08e208fc034803700ae0cb410681250512043a01cc47125a650bc2a88b5c806b013402180050106003401c8247037a0e2c01b8237034202f402f87dd01060d7c01a820e807300e4006804d0086145c19e89c71a1200dc041835f00a24b4c47f88330699006602180bd00860064041800d067a013401d8b5b0a9216341af88ff106600dca6a8d088077006401cc00f013a343200cc23500b60134034804300a60cf40308b690b1e23f445d8bc5000a013c02c8a5516c601946938d1f0032348c50983d31d66214ca548d168033240c9098019125623f4474854d0a4600e409287450c7a187430d803b1075013e0308d0d00a62d6c3a0804d00d2010c029833d00c22da42c788ff122e013a02dc0430179014e02180bd038201840268069178a001411a8051147e016c61380311e7a3434c0d874111fa240c951887b242631cc00c800100a61a8407f807500e2022c9f3828d19c2099419f4075846a0144c0d88fd11d2016c0f2820d26de1234042948b19c234247348d0a80e308340d481a7068a01dc4094061809a010c5e2800500c208d4613800b047e01a405e80510b264a8c63988ff106623f443d8031147e01d403b8b5b00e2029467040718aaa219449c929f2a2602340a4406580d201640d78c75303611c42c2406180c22d6c02180bd00ca0134034823f0b26240c909810b015603d2032c061000a091c0de800b8366036c2b3800a80c308d402180bd00860a8402680690b26240c909810f041a342402bc1c100d200dc5988034809f34241968036809b010c687403b891e151496989032426006449588fd11d21f7496a946f03e6607c03b808f0076153429281a71025010e0288d0928ee5f8c05987d72fca2d6c11a805b0ac234343a081a300850116491824a80871bcc01bcc97006e5f8c65580d700a201f4021823d2fca51dc5a18b310a8658cc05688910cb6208446092a90dae02c464f868b01ca056c22393072721010e021804500a207f406b80370fbe143c4468c9f10ee262403982870146328ca858c88808b1b5c01b4043806e1b5c04440378086094401b8c97194e010c0288c79008a32ec0ab850e808b325c022804300a2329c041943d06be2d1402793f2806f) (ReplayFast.packedGroup 4 0x9fa00fc009001a0bca00ac2db051a004c01e8009006e00a40018257001a02441448019005635dc12c83c911362494450881905060d7c002800b003e0e2415280390062222400a82e6803f002c01e8009006e00a40068091003200ac0038151000a03c41af8039072a22443ae97e3106e198c332833d0c66009c2348e45087a150c0cf40138006004601b801f0e5e00240068035027e0a240e240038006002401b802f0049000e0018037002200dc00280092e22333a008c03d0075000e0108047006e0034008801f0026000c09b806d1d3d00460068ff1006e0b6c146802b06be0284018800702ea00d435480130002102c001813700160014131884d102e211445180a10d1a0034a6b803911124ad417582e92b8200540738f6d002100ee00280092e2235da01ac00903a61cbc6e7401980120062017c03d00650096004809e804758a4667401d8c32003c0028099064a175c003903d081600741269074803f00240e9401dafc600fc1cd401b80120c8400f400980360084004401b8012008c00e803700360022011c00902aa00240908037000a0024015800d1cf22a741be8679009a0314084401d8bde00d200dc12113fd005607180e7017100467fc8de71fed00260068015000a00dc0078009007a1cbc00880931a6e214c18f81288023))) (q (ReplayFast.packedGroup 3 0x49946f68e8f0dea11248af40018006001c002801100260054015803d001200dc6bb81170052003404897b3114201ec0004015807a0024006813f0ffa0c6c01b4013802200f4009803b006d004e02380118022000c0028009001a00dc01a827b005a3d0c000884d0846227c0114011802200140068ff10006001c2ee8263109a227c0048037004a00d413d802d2c520004667840b001200dc0e98017000a00347f885dd04c62134404827b006a49f44248925108a228c2ff809900160074261831900aa380c8914003802600f40018009006600da001c0030026005401b803d0012003404882890032007c06d860b251a) (q (ReplayFast.packedGroup 1 0x6c00f8d772f66228440c800108d200340059391004e08f405d400d805600246bb800d01225ecc44b88a30fe20ecc2ee80050d161a1c3448add1c06) (ReplayFast.packedGroup 0 0x3c0018005002202640038013002a00ac30c803d001200dc08b82570052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38850 : (runProg 6 (evenMask 217) (s38850,get4 s38850 0) p38850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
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
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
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
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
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
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h18 h24 h36 h76 h82 h88 h90 h92 h100 h102 h106 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u28 := (R u92 Z1394 92)
  have u91 := (R u124 (R u92 (R u76 Z1430 76) 92) 124)
  have u96 := (R u124 (R u92 (R u76 Z1439 76) 92) 124)
  have u84 := (R u124 (R u92 (R u76 Z1440 76) 92) 124)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s38850 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3327,Z6742,(R u1 Z3 1)⟩,⟨Z722,(R (R Z4394 u90 90) u106 106),Z722,Z722⟩,⟨(R u102 Z1900 102),(R Z5328 u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2610 49),Z6060,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R Z166 u12 12) u36 36),Z3594,(R (R Z7093 u24 24) u88 88),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z969 u91 91),Z4646,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2066,(R Z5481 u106 106),Z2066,Z2066⟩,⟨(R u102 Z2799 102),Z6288,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z349,Z3760,Z7396,Z349⟩,⟨Z1235,(R (R Z4860 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2242,Z5694,Z2242,Z2242⟩,⟨(R Z2991 u60 60),Z6408,(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4012 u36 36) u100 100),(R (R Z7557 u24 24) u88 88),(R u76 Z595 76)⟩,⟨Z1517,(R Z5175 u106 106),Z1517,Z1517⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5849 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3211,Z6591,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3397,(R (R Z6802 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u79 Z746 79),(R Z4446 u91 91),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1962 102),Z5358,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2669 u60 60),Z6095,(R Z2669 u60 60),(R Z2669 u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3641,Z7135,(R u65 Z233 65)⟩,⟨(R Z1046 u17 17),Z4692,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2108,(R (R (R (R Z5544 u36 36) u90 90) u100 100) u106 106),Z2108,Z2108⟩,⟨(R u127 Z2852 127),Z6330,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3810,(R (R Z7491 u24 24) u88 88),(R Z400 u88 88)⟩,⟨(R u18 Z1306 18),Z4900,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2304,(R Z5739 u96 96),Z2304,Z2304⟩,⟨(R u124 Z3105 124),Z6443,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4150 u36 36) u100 100),Z7631,(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5203 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2505,Z5955,Z2505,Z2505⟩,⟨Z3228,Z6619,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,Z6894,(R u1 Z44 1)⟩,⟨(R u15 Z768 15),(R (R (R Z4516 u36 36) u96 96) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1978,(R Z5390 u106 106),Z1978,Z1978⟩,⟨(R u113 Z2727 113),Z6135,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z275,Z3686,(R (R Z7293 u24 24) u88 88),Z275⟩,⟨Z1085,(R (R Z4773 u84 84) u96 96),Z1085,Z1085⟩,⟨Z2143,(R Z5580 u90 90),Z2143,Z2143⟩,⟨Z2906,(R (R Z6363 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨(R u65 Z440 65),Z3848,(R (R Z7520 u24 24) u88 88),(R u65 Z440 65)⟩,⟨Z1478,(R (R Z5104 u90 90) u96 96),Z1478,Z1478⟩,⟨Z2347,(R (R (R Z5771 u36 36) u100 100) u106 106),Z2347,Z2347⟩,⟨(R u63 Z3127 63),Z6519,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z671,(R (R Z4210 u84 84) u96 96),Z7728,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5232 u84 84) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2533 113),Z5992,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3253 127),Z6650,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3525,(R (R Z7054 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R u18 (R Z886 u17 17) 18),(R (R Z4568 u36 36) u100 100),(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨Z2025,Z5414,Z2025,Z2025⟩,⟨(R Z2776 u38 38),Z6163,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u15 Z305 15),Z3726,Z7331,(R u15 Z305 15)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R (R Z4816 u36 36) u90 90) u100 100),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2193,(R (R (R Z5653 u36 36) u96 96) u100 100),Z2193,Z2193⟩,⟨(R u113 Z2946 113),(R (R Z6383 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3885,(R (R Z7539 u24 24) u88 88),(R Z483 u12 12)⟩,⟨Z1501,(R Z5144 u96 96),Z1501,Z1501⟩,⟨(R u102 Z2376 102),(R Z5822 u106 106),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3183,Z6552,Z3183,Z3183⟩⟩,⟨⟨Z706,(R Z4288 u106 106),Z7835,Z706⟩,⟨Z1808,(R Z5289 u84 84),Z1808,Z1808⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6024,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u63 Z3274 63),Z6691,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3357,Z6772,(R u1 Z8 1)⟩,⟨(R u15 Z730 15),(R Z4402 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1923,(R (R Z5333 u90 90) u106 106),Z1923,Z1923⟩,⟨(R u113 Z2623 113),Z6067,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3614,Z7100,(R (R Z190 u84 84) u100 100)⟩,⟨(R u18 Z986 18),(R Z4656 u106 106),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2076,(R (R (R (R Z5511 u36 36) u90 90) u91 91) u100 100),Z2076,Z2076⟩,⟨(R u63 Z2811 63),(R (R Z6296 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z374 u24 24),Z3764,(R (R Z7402 u24 24) u88 88),(R Z374 u24 24)⟩,⟨(R Z1259 u17 17),(R (R Z4865 u36 36) u100 100),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u60 60),(R (R (R (R Z5710 u36 36) u96 96) u100 100) u106 106),(R (R (R Z2266 u12 12) u36 36) u60 60),(R (R (R Z2266 u12 12) u36 36) u60 60)⟩,⟨Z3018,Z6414,Z3018,Z3018⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4026,(R (R Z7561 u24 24) u88 88),(R u92 (R u76 Z603 76) 92)⟩,⟨Z1534,Z5186,Z1534,Z1534⟩,⟨Z2465,Z5857,Z2465,Z2465⟩,⟨Z3215,Z6598,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3412,Z6817,(R u65 Z31 65)⟩,⟨(R u79 Z750 79),(R Z4470 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1966 102),(R Z5365 u96 96),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R Z2673 u36 36) u60 60),Z6110,(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩⟩,⟨⟨Z244,Z3647,Z7154,Z244⟩,⟨Z1053,Z4710,Z1053,Z1053⟩,⟨Z2128,(R (R (R Z5548 u36 36) u90 90) u100 100),Z2128,Z2128⟩,⟨Z2871,Z6336,Z2871,Z2871⟩⟩,⟨⟨(R Z404 u88 88),Z3817,(R (R Z7497 u24 24) u88 88),(R Z404 u88 88)⟩,⟨Z1356,(R (R Z5066 u84 84) u106 106),Z1356,Z1356⟩,⟨Z2326,(R Z5747 u96 96),Z2326,Z2326⟩,⟨(R u124 Z3109 124),Z6494,(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4163 u106 106),Z7692,(R u15 Z633 15)⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R Z5208 u84 84) u90 90),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u49 Z2514 49),Z5968,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3235 63),Z6626,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,Z6935,(R u65 Z65 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R (R Z4528 u96 96) u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2003,(R Z5398 u106 106),Z2003,Z2003⟩,⟨(R u113 Z2738 113),Z6140,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3691,(R (R Z7309 u24 24) u88 88),(R u102 Z282 102)⟩,⟨(R u18 Z1095 18),(R Z4780 u84 84),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2147,(R (R (R (R Z5598 u36 36) u91 91) u96 96) u100 100),Z2147,Z2147⟩,⟨(R Z2910 u88 88),(R (R Z6368 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z449 65),Z3866,(R (R Z7525 u24 24) u88 88),(R u65 Z449 65)⟩,⟨Z1482,(R Z5114 u90 90),Z1482,Z1482⟩,⟨Z2352,(R (R Z5776 u36 36) u100 100),Z2352,Z2352⟩,⟨(R u127 Z3151 127),Z6526,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z690,(R Z4234 u84 84),Z7755,Z690⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5263 u84 84) u96 96),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2537 113),Z5999,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3257 127),Z6659,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3539,Z7067,(R u65 Z127 65)⟩,⟨Z917,(R (R Z4576 u36 36) u100 100),Z917,Z917⟩,⟨Z2030,(R (R Z5424 u90 90) u106 106),Z2030,Z2030⟩,⟨Z2781,Z6236,Z2781,Z2781⟩⟩,⟨⟨(R u15 Z315 15),Z3733,Z7349,(R u15 Z315 15)⟩,⟨(R Z1151 u24 24),(R Z4823 u90 90),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2209,(R Z5662 u96 96),Z2209,Z2209⟩,⟨(R u113 Z2955 113),(R (R Z6388 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z496 76),Z3943,(R (R Z7545 u24 24) u88 88),(R u76 Z496 76)⟩,⟨Z1505,(R (R Z5151 u36 36) u100 100),Z1505,Z1505⟩,⟨Z2384,Z5827,Z2384,Z2384⟩,⟨Z3195,Z6563,Z3195,Z3195⟩⟩,⟨⟨Z710,Z4298,Z7845,Z710⟩,⟨(R Z1814 u100 100),(R (R Z5297 u84 84) u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2570 113),Z6031,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 (R u124 Z3295 124) 127),Z6703,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3373,(R (R Z6793 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z735 15),(R Z4418 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1954 102),(R Z5339 u90 90),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u113 Z2634 113),Z6076,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3618,Z7118,(R u1 Z211 1)⟩,⟨Z1026,(R Z4664 u106 106),Z1026,Z1026⟩,⟨Z2089,(R (R Z5525 u90 90) u106 106),Z2089,Z2089⟩,⟨(R u127 Z2834 127),Z6311,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z379 u24 24),Z3774,(R (R Z7406 u24 24) u88 88),(R Z379 u24 24)⟩,⟨(R (R Z1283 u90 90) u91 91),Z4882,(R (R Z1283 u90 90) u91 91),(R (R Z1283 u90 90) u91 91)⟩,⟨(R u76 Z2275 76),(R (R (R Z5714 u36 36) u96 96) u100 100),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6424,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4046,(R (R Z7565 u24 24) u88 88),(R u92 (R u76 Z607 76) 92)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5194 u84 84) u90 90),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2478,Z5870,Z2478,Z2478⟩,⟨Z3220,Z6604,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3451,Z6842,(R u1 Z36 1)⟩,⟨(R u79 Z754 79),(R Z4488 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1970 102),(R Z5372 u96 96),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2700,(R (R Z6116 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨Z258,Z3663,Z7161,Z258⟩,⟨Z1071,(R Z4754 u90 90),Z1071,Z1071⟩,⟨(R Z2134 u106 106),(R Z5562 u90 90),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2884 u24 24),Z6346,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u1 Z414 1),Z3829,(R (R Z7512 u24 24) u88 88),(R u1 Z414 1)⟩,⟨(R Z1366 u28 28),Z5083,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2330,(R (R Z5762 u36 36) u100 100),Z2330,Z2330⟩,⟨(R u124 (R u92 Z3113 92) 124),Z6503,(R u124 (R u92 Z3113 92) 124),(R u124 (R u92 Z3113 92) 124)⟩⟩,⟨⟨(R u79 Z647 79),Z4174,Z7712,(R u79 Z647 79)⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R (R Z5222 u84 84) u90 90) u91 91),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2525 113),(R (R Z5975 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3242 63),Z6635,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3498,(R (R Z6949 u24 24) u88 88),(R Z87 u82 82)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4542 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2009,Z5403,Z2009,Z2009⟩,⟨(R u113 Z2745 113),Z6148,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z287,Z3697,(R (R Z7313 u24 24) u88 88),Z287⟩,⟨Z1111,(R Z4788 u96 96),Z1111,Z1111⟩,⟨Z2151,(R (R (R (R Z5610 u36 36) u91 91) u100 100) u106 106),Z2151,Z2151⟩,⟨(R u49 Z2920 49),(R (R Z6373 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z459,Z3875,(R (R Z7529 u24 24) u88 88),Z459⟩,⟨Z1492,(R Z5127 u96 96),Z1492,Z1492⟩,⟨Z2360,(R (R Z5782 u36 36) u100 100),Z2360,Z2360⟩,⟨(R u127 Z3162 127),Z6536,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z694,(R Z4258 u90 90),Z7761,Z694⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2542 49),Z6008,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3261 127),Z6668,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z139,Z3553,(R (R Z7085 u24 24) u88 88),Z139⟩,⟨Z934,(R (R Z4587 u36 36) u100 100),Z934,Z934⟩,⟨Z2050,(R Z5447 u106 106),Z2050,Z2050⟩,⟨Z2790,Z6255,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z331 79),Z3742,Z7356,(R u79 Z331 79)⟩,⟨Z1168,(R (R Z4839 u36 36) u100 100),Z1168,Z1168⟩,⟨Z2217,(R (R Z5669 u36 36) u100 100),Z2217,Z2217⟩,⟨Z2965,(R (R Z6394 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z531 15),Z3978,(R (R Z7549 u24 24) u88 88),(R u15 Z531 15)⟩,⟨Z1509,(R (R Z5156 u36 36) u100 100),Z1509,Z1509⟩,⟨(R u102 Z2394 102),Z5836,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3199,Z6570,Z3199,Z3199⟩⟩,⟨⟨Z714,(R (R Z4330 u36 36) u100 100),Z714,Z714⟩,⟨Z1885,(R Z5307 u84 84),Z1885,Z1885⟩,⟨(R Z2593 u82 82),Z6044,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3318,Z6713,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,(R (R Z6798 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z742 79),(R (R (R Z4432 u36 36) u91 91) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1958 102),(R Z5348 u91 91),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2647,Z6084,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z225 65),Z3633,Z7127,(R u65 Z225 65)⟩,⟨Z1037,Z4678,Z1037,Z1037⟩,⟨Z2099,(R (R (R Z5535 u90 90) u96 96) u106 106),Z2099,Z2099⟩,⟨(R u127 Z2846 127),Z6320,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z390,Z3793,(R (R Z7410 u24 24) u88 88),Z390⟩,⟨(R u18 Z1296 18),(R Z4886 u106 106),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2300,(R (R Z5732 u96 96) u106 106),Z2300,Z2300⟩,⟨(R u127 Z3061 127),Z6436,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z613 76),(R Z4134 u90 90),Z7596,(R u76 Z613 76)⟩,⟨(R Z1551 u90 90),(R (R (R Z5198 u36 36) u84 84) u100 100),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2501,Z5922,Z2501,Z2501⟩,⟨Z3224,Z6611,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3458,Z6875,(R u1 Z40 1)⟩,⟨(R u15 Z761 15),Z4502,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1974 102),(R (R Z5377 u36 36) u100 100),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u49 Z2707 49),Z6127,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3670,Z7165,(R Z270 u38 38)⟩,⟨Z1076,Z4764,Z1076,Z1076⟩,⟨Z2139,(R (R Z5569 u90 90) u106 106),Z2139,Z2139⟩,⟨Z2891,(R (R Z6358 u24 24) u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u1 Z426 1),Z3841,(R (R Z7516 u24 24) u88 88),(R u1 Z426 1)⟩,⟨Z1465,(R (R Z5092 u36 36) u100 100),Z1465,Z1465⟩,⟨Z2342,(R (R Z5767 u36 36) u100 100),Z2342,Z2342⟩,⟨(R u124 (R u92 Z3117 92) 124),Z6514,(R u124 (R u92 Z3117 92) 124),(R u124 (R u92 Z3117 92) 124)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4190 u84 84),Z7723,(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5228 u84 84) u90 90) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2529 113),Z5986,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3249 127),Z6640,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3510,(R (R Z6955 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R u18 Z879 18),(R (R Z4560 u36 36) u100 100),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨Z2016,Z5408,Z2016,Z2016⟩,⟨Z2757,Z6156,Z2757,Z2757⟩⟩,⟨⟨(R u102 Z291 102),Z3706,(R (R Z7317 u24 24) u88 88),(R u102 Z291 102)⟩,⟨(R (R Z1124 u82 82) u88 88),Z4794,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2155,(R (R Z5634 u91 91) u106 106),Z2155,Z2155⟩,⟨(R u49 Z2932 49),(R (R Z6378 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z478,Z3880,(R (R Z7535 u24 24) u88 88),Z478⟩,⟨Z1496,Z5137,Z1496,Z1496⟩,⟨(R Z2369 u38 38),(R Z5817 u106 106),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3166 127),Z6544,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z702,(R (R Z4274 u36 36) u100 100),Z7767,Z702⟩,⟨(R Z1787 u36 36),(R (R (R Z5274 u36 36) u84 84) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2546 49),Z6016,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3267 63),Z6682,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3579,(R (R Z7089 u24 24) u88 88),(R Z162 u12 12)⟩,⟨(R (R Z964 u84 84) u91 91),Z4626,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u102 Z2058 102),(R (R (R Z5466 u36 36) u100 100) u106 106),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2794,Z6268,Z2794,Z2794⟩⟩,⟨⟨(R u79 Z341 79),Z3749,Z7380,(R u79 Z341 79)⟩,⟨(R Z1177 u88 88),(R Z4854 u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2237,Z5683,Z2237,Z2237⟩,⟨(R Z2986 u60 60),(R (R Z6399 u24 24) u88 88),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u79 Z551 79),(R Z3998 u91 91),(R (R Z7553 u24 24) u88 88),(R u79 Z551 79)⟩,⟨Z1513,Z5168,Z1513,Z1513⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5843 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3203,Z6580,Z3203,Z3203⟩⟩,⟨⟨Z718,(R (R Z4378 u90 90) u96 96),Z718,Z718⟩,⟨(R Z1894 u38 38),(R (R Z5317 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2597 49),Z6050,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3323,Z6729,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3328,Z6747,(R u1 Z4 1)⟩,⟨Z723,(R (R Z4395 u90 90) u106 106),Z723,Z723⟩,⟨(R u102 Z1905 102),(R (R Z5329 u90 90) u96 96),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2619,Z6062,Z2619,Z2619⟩⟩,⟨⟨(R (R Z167 u12 12) u36 36),Z3595,(R (R Z7094 u24 24) u88 88),(R (R Z167 u12 12) u36 36)⟩,⟨(R u18 Z973 18),(R Z4650 u106 106),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u102 Z2070 102),(R Z5493 u106 106),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2801,Z6292,Z2801,Z2801⟩⟩,⟨⟨Z353,Z3761,(R (R Z7398 u24 24) u88 88),Z353⟩,⟨Z1236,(R (R (R Z4861 u36 36) u100 100) u106 106),Z1236,Z1236⟩,⟨Z2243,Z5698,Z2243,Z2243⟩,⟨(R u124 Z2992 124),Z6410,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4018,(R (R Z7558 u24 24) u88 88),(R u92 (R u76 Z599 76) 92)⟩,⟨Z1518,(R Z5177 u106 106),Z1518,Z1518⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5851 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3212,Z6594,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3399,(R (R Z6803 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z747 79),(R Z4450 u91 91),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1963 102),Z5359,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2670 u36 36),Z6096,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3642,Z7136,(R u65 Z237 65)⟩,⟨(R Z1048 u17 17),Z4694,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2109,(R (R (R Z5545 u36 36) u90 90) u100 100),Z2109,Z2109⟩,⟨Z2855,Z6332,Z2855,Z2855⟩⟩,⟨⟨Z401,Z3811,(R (R Z7493 u24 24) u88 88),Z401⟩,⟨(R u18 Z1308 18),Z4902,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2317,(R Z5742 u96 96),Z2317,Z2317⟩,⟨(R u124 (R u92 Z3106 92) 124),Z6444,(R u124 (R u92 Z3106 92) 124),(R u124 (R u92 Z3106 92) 124)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4152 u36 36) u100 100),Z7688,(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5204 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2509 49),Z5956,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3229,Z6622,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3467,Z6900,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z4522 u96 96),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1999,Z5393,Z1999,Z1999⟩,⟨(R u113 Z2731 113),Z6136,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z276,Z3688,Z7296,Z276⟩,⟨Z1086,(R (R (R Z4774 u36 36) u84 84) u100 100),Z1086,Z1086⟩,⟨Z2144,(R Z5581 u90 90),Z2144,Z2144⟩,⟨(R Z2907 u88 88),(R (R Z6364 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z441 65),Z3849,(R (R Z7521 u24 24) u88 88),(R u65 Z441 65)⟩,⟨Z1479,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1479,Z1479⟩,⟨Z2348,(R (R (R Z5773 u36 36) u100 100) u106 106),Z2348,Z2348⟩,⟨(R u63 Z3128 63),Z6520,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z680,(R (R (R Z4214 u36 36) u84 84) u100 100),Z7729,Z680⟩,⟨Z1712,(R (R (R Z5248 u36 36) u84 84) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2534 113),Z5994,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3254 127),Z6652,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3528,Z7057,(R u65 Z117 65)⟩,⟨(R u18 (R Z887 u17 17) 18),(R (R Z4570 u36 36) u100 100),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨Z2027,(R Z5419 u90 90),Z2027,Z2027⟩,⟨(R Z2777 u38 38),Z6164,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u15 Z308 15),Z3727,Z7343,(R u15 Z308 15)⟩,⟨Z1129,(R Z4818 u90 90),Z1129,Z1129⟩,⟨Z2197,(R (R Z5656 u96 96) u106 106),Z2197,Z2197⟩,⟨(R u113 Z2947 113),(R (R Z6384 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z484,Z3886,(R (R Z7542 u24 24) u88 88),Z484⟩,⟨Z1502,(R Z5147 u96 96),Z1502,Z1502⟩,⟨Z2378,Z5823,Z2378,Z2378⟩,⟨Z3185,Z6555,Z3185,Z3185⟩⟩,⟨⟨Z707,Z4290,Z7836,Z707⟩,⟨Z1809,(R (R Z5293 u84 84) u106 106),Z1809,Z1809⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6026,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u127 (R u124 Z3291 124) 127),Z6695,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3359,Z6774,(R u1 Z9 1)⟩,⟨(R u15 Z731 15),(R Z4406 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1951 102),(R Z5335 u90 90),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2624 113),Z6071,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z194,Z3615,Z7102,Z194⟩,⟨(R (R Z995 u24 24) u28 28),(R Z4658 u106 106),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R Z2081 u100 100),(R (R (R Z5514 u90 90) u91 91) u106 106),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z2814 63),Z6298,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z376 u24 24),Z3765,(R (R Z7403 u24 24) u88 88),(R Z376 u24 24)⟩,⟨(R Z1260 u17 17),(R (R Z4867 u36 36) u100 100),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R (R (R Z2267 u12 12) u36 36) u60 60),(R (R (R Z5711 u36 36) u96 96) u100 100),(R (R (R Z2267 u12 12) u36 36) u60 60),(R (R (R Z2267 u12 12) u36 36) u60 60)⟩,⟨(R u63 Z3030 63),Z6416,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u76 Z604 76),Z4030,(R (R Z7562 u24 24) u88 88),(R u76 Z604 76)⟩,⟨Z1535,Z5187,Z1535,Z1535⟩,⟨Z2467,Z5859,Z2467,Z2467⟩,⟨Z3216,Z6600,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3417,Z6834,(R u65 Z32 65)⟩,⟨(R u79 Z751 79),(R (R Z4474 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1967 102),(R (R Z5366 u96 96) u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u124 Z2678 124),Z6111,(R u124 Z2678 124),(R u124 Z2678 124)⟩⟩,⟨⟨Z247,Z3649,Z7157,Z247⟩,⟨Z1057,Z4718,Z1057,Z1057⟩,⟨(R Z2130 u106 106),(R (R (R Z5550 u36 36) u90 90) u100 100),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2881 u24 24),Z6339,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z405 u88 88),Z3823,(R (R Z7498 u24 24) u88 88),(R Z405 u88 88)⟩,⟨Z1357,(R Z5074 u90 90),Z1357,Z1357⟩,⟨Z2327,(R Z5749 u96 96),Z2327,Z2327⟩,⟨(R u124 (R u92 Z3110 92) 124),Z6495,(R u124 (R u92 Z3110 92) 124),(R u124 (R u92 Z3110 92) 124)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4164 u106 106),Z7693,(R u15 Z634 15)⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R (R Z5212 u36 36) u84 84) u100 100),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u49 Z2515 49),Z5970,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3237 63),Z6628,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3493,Z6939,(R u65 Z66 65)⟩,⟨(R u79 (R u76 Z791 76) 79),(R Z4530 u96 96),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2004,(R Z5399 u106 106),Z2004,Z2004⟩,⟨(R u113 Z2739 113),Z6143,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3692,(R (R Z7310 u24 24) u88 88),(R u102 Z283 102)⟩,⟨Z1096,(R Z4781 u84 84),Z1096,Z1096⟩,⟨Z2148,(R (R (R Z5601 u91 91) u96 96) u106 106),Z2148,Z2148⟩,⟨(R Z2911 u88 88),(R (R Z6370 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u65 Z450 65),Z3868,(R (R Z7526 u24 24) u88 88),(R u65 Z450 65)⟩,⟨Z1483,(R (R Z5116 u91 91) u96 96),Z1483,Z1483⟩,⟨Z2354,(R (R Z5778 u36 36) u100 100),Z2354,Z2354⟩,⟨(R u127 Z3152 127),Z6527,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z691,(R Z4238 u84 84),Z7757,Z691⟩,⟨(R Z1736 u36 36),(R (R Z5264 u84 84) u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2538 113),Z6002,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3258 127),Z6660,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3540,(R (R Z7068 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z922,(R (R Z4578 u36 36) u100 100),Z922,Z922⟩,⟨Z2038,(R Z5430 u90 90),Z2038,Z2038⟩,⟨(R u102 Z2782 102),(R (R Z6238 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3735,Z7350,(R u15 Z318 15)⟩,⟨(R Z1153 u24 24),(R (R (R Z4828 u36 36) u91 91) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2210,(R (R Z5664 u36 36) u100 100),Z2210,Z2210⟩,⟨(R u113 Z2956 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3951,(R (R Z7546 u24 24) u88 88),(R (R Z510 u90 90) u106 106)⟩,⟨Z1506,(R (R Z5152 u36 36) u100 100),Z1506,Z1506⟩,⟨(R u102 Z2388 102),Z5828,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3196,Z6564,Z3196,Z3196⟩⟩,⟨⟨Z711,Z4300,Z7848,Z711⟩,⟨(R Z1815 u100 100),(R Z5300 u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2572 113),Z6040,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 (R u124 Z3296 124) 127),Z6706,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,(R (R Z6795 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z737 15),(R Z4422 u91 91),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1955 102),(R (R Z5341 u91 91) u96 96),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2635 113),Z6079,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3619,Z7121,(R u1 Z213 1)⟩,⟨Z1027,(R Z4670 u106 106),Z1027,Z1027⟩,⟨Z2090,(R Z5528 u90 90),Z2090,Z2090⟩,⟨(R u127 Z2837 127),Z6314,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z380,Z3787,(R (R Z7407 u24 24) u88 88),Z380⟩,⟨(R (R Z1285 u90 90) u91 91),(R Z4883 u106 106),(R (R Z1285 u90 90) u91 91),(R (R Z1285 u90 90) u91 91)⟩,⟨(R u124 (R u76 Z2278 76) 124),(R (R (R Z5716 u36 36) u96 96) u100 100),(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6428,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R Z4122 u84 84),(R (R Z7566 u24 24) u88 88),(R u92 (R u76 Z608 76) 92)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5195 u84 84) u91 91),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2479,Z5883,Z2479,Z2479⟩,⟨Z3221,Z6607,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3452,Z6847,(R u1 Z37 1)⟩,⟨(R u79 Z755 79),Z4490,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1971 102),(R (R Z5374 u36 36) u100 100),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u49 Z2701 49),Z6118,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z261,Z3665,Z7162,Z261⟩,⟨Z1072,(R Z4757 u96 96),Z1072,Z1072⟩,⟨Z2135,(R Z5563 u90 90),Z2135,Z2135⟩,⟨(R Z2885 u24 24),Z6348,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u1 Z415 1),Z3830,(R (R Z7513 u24 24) u88 88),(R u1 Z415 1)⟩,⟨Z1447,Z5084,Z1447,Z1447⟩,⟨Z2331,(R (R Z5763 u36 36) u100 100),Z2331,Z2331⟩,⟨(R u124 Z3114 124),Z6504,(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨(R u79 Z648 79),Z4176,Z7717,(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5223 u84 84) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2526 113),(R (R Z5976 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3244 63),Z6636,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨Z88,Z3501,(R (R Z6952 u24 24) u88 88),Z88⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4550 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2010,Z5404,Z2010,Z2010⟩,⟨Z2750,Z6151,Z2750,Z2750⟩⟩,⟨⟨(R u102 Z288 102),Z3699,(R (R Z7314 u24 24) u88 88),(R u102 Z288 102)⟩,⟨Z1112,(R (R Z4789 u36 36) u100 100),Z1112,Z1112⟩,⟨Z2152,(R (R (R Z5613 u36 36) u91 91) u100 100),Z2152,Z2152⟩,⟨(R u49 Z2921 49),(R (R Z6374 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z465,Z3877,(R (R Z7530 u24 24) u88 88),Z465⟩,⟨Z1493,(R (R Z5128 u36 36) u100 100),Z1493,Z1493⟩,⟨Z2361,(R (R Z5783 u36 36) u100 100),Z2361,Z2361⟩,⟨(R u127 Z3163 127),Z6539,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z695,(R Z4262 u91 91),Z7762,Z695⟩,⟨Z1765,(R (R (R Z5271 u36 36) u84 84) u100 100),Z1765,Z1765⟩,⟨(R u49 Z2543 49),Z6011,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3263 127),Z6672,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z141,Z3564,(R (R Z7086 u24 24) u88 88),Z141⟩,⟨Z935,(R (R Z4588 u36 36) u100 100),Z935,Z935⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R Z5454 u36 36) u96 96) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u102 Z2791 102),Z6256,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3745,Z7360,(R u79 Z334 79)⟩,⟨Z1171,(R Z4842 u106 106),Z1171,Z1171⟩,⟨Z2218,(R (R Z5671 u36 36) u100 100),Z2218,Z2218⟩,⟨Z2971,(R (R Z6395 u24 24) u88 88),Z2971,Z2971⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z3982 u84 84),(R (R Z7550 u24 24) u88 88),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1510,(R Z5165 u106 106),Z1510,Z1510⟩,⟨(R Z2397 u106 106),(R Z5838 u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3200,Z6571,Z3200,Z3200⟩⟩,⟨⟨Z715,(R (R Z4332 u36 36) u100 100),Z715,Z715⟩,⟨Z1886,(R Z5311 u84 84),Z1886,Z1886⟩,⟨Z2594,(R (R Z6046 u24 24) u88 88),Z2594,Z2594⟩,⟨Z3319,(R (R Z6717 u24 24) u88 88),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3392,(R (R Z6799 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z743 79),(R Z4438 u91 91),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1959 102),(R Z5352 u96 96),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2654,Z6087,Z2654,Z2654⟩⟩,⟨⟨(R u65 Z226 65),Z3635,Z7131,(R u65 Z226 65)⟩,⟨Z1038,Z4680,Z1038,Z1038⟩,⟨Z2104,(R (R Z5537 u90 90) u96 96),Z2104,Z2104⟩,⟨(R u127 Z2847 127),Z6322,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z392,Z3794,Z7440,Z392⟩,⟨(R u18 Z1297 18),(R Z4888 u106 106),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2301,(R (R Z5733 u96 96) u106 106),Z2301,Z2301⟩,⟨(R u124 Z3099 124),Z6438,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z618,(R Z4138 u91 91),Z7617,Z618⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5200 u84 84),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2502,Z5943,Z2502,Z2502⟩,⟨Z3225,Z6612,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3460,Z6882,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u15 Z762 15),Z4510,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1975 102),(R (R Z5378 u36 36) u100 100),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2712 49),Z6128,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z271 u38 38),Z3680,Z7166,(R Z271 u38 38)⟩,⟨(R u18 Z1081 18),Z4765,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2140,(R (R Z5571 u90 90) u106 106),Z2140,Z2140⟩,⟨Z2896,(R (R Z6359 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨Z429,Z3842,(R (R Z7517 u24 24) u88 88),Z429⟩,⟨Z1468,(R Z5095 u106 106),Z1468,Z1468⟩,⟨Z2343,(R (R (R Z5768 u36 36) u100 100) u106 106),Z2343,Z2343⟩,⟨(R u124 Z3118 124),Z6515,(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4198 u84 84) u90 90),Z7725,(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5229 u84 84) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2530 113),Z5988,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3250 127),Z6643,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3517,(R (R Z6956 u24 24) u88 88),(R u1 Z102 1)⟩,⟨(R u18 Z881 18),(R (R (R Z4562 u36 36) u100 100) u106 106),(R u18 Z881 18),(R u18 Z881 18)⟩,⟨Z2019,Z5409,Z2019,Z2019⟩,⟨Z2764,Z6158,Z2764,Z2764⟩⟩,⟨⟨(R u102 Z293 102),Z3718,(R (R Z7318 u24 24) u88 88),(R u102 Z293 102)⟩,⟨(R (R Z1125 u82 82) u88 88),Z4795,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2156,(R (R Z5637 u91 91) u106 106),Z2156,Z2156⟩,⟨Z2935,(R (R Z6379 u24 24) u88 88),Z2935,Z2935⟩⟩,⟨⟨(R Z480 u12 12),Z3881,(R (R Z7536 u24 24) u88 88),(R Z480 u12 12)⟩,⟨Z1497,(R (R (R Z5138 u36 36) u96 96) u100 100),Z1497,Z1497⟩,⟨(R Z2370 u38 38),(R Z5818 u106 106),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3175,Z6547,Z3175,Z3175⟩⟩,⟨⟨Z703,(R (R Z4276 u36 36) u100 100),Z7768,Z703⟩,⟨(R Z1788 u36 36),(R (R (R Z5276 u36 36) u84 84) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2547 49),Z6019,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3268 63),Z6683,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3589,(R (R Z7090 u24 24) u88 88),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z965 u84 84) u91 91),Z4630,(R (R Z965 u84 84) u91 91),(R (R Z965 u84 84) u91 91)⟩,⟨(R u102 Z2059 102),(R (R Z5467 u36 36) u100 100),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u102 Z2795 102),Z6272,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3756,Z7387,(R u79 Z343 79)⟩,⟨(R Z1179 u88 88),(R Z4855 u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2238,(R Z5688 u106 106),Z2238,Z2238⟩,⟨(R Z2988 u60 60),(R (R Z6400 u24 24) u88 88),(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨(R u79 Z556 79),Z4002,(R (R Z7554 u24 24) u88 88),(R u79 Z556 79)⟩,⟨Z1514,(R Z5172 u106 106),Z1514,Z1514⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5844 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3208,Z6584,Z3208,Z3208⟩⟩,⟨⟨Z719,(R (R (R Z4382 u36 36) u90 90) u100 100),Z719,Z719⟩,⟨(R Z1896 u38 38),(R Z5320 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2598 49),Z6051,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3324,(R (R Z6734 u24 24) u88 88),Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3351,(R (R Z6765 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z726 15),(R (R Z4396 u90 90) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1906 102),(R (R (R Z5330 u36 36) u90 90) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2621 113),Z6063,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3596,Z7096,(R u76 Z172 76)⟩,⟨(R u18 Z974 18),(R Z4652 u106 106),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u102 Z2071 102),(R (R Z5509 u90 90) u91 91),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2806,(R (R Z6294 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨Z364,Z3762,(R (R Z7400 u24 24) u88 88),Z364⟩,⟨Z1248,(R (R Z4863 u36 36) u100 100),Z1248,Z1248⟩,⟨(R (R Z2263 u36 36) u60 60),Z5704,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u124 Z3002 124),Z6411,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u92 (R u76 Z601 76) 92),(R Z4022 u106 106),(R (R Z7559 u24 24) u88 88),(R u92 (R u76 Z601 76) 92)⟩,⟨Z1519,Z5179,Z1519,Z1519⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5853,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3213,Z6595,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3405,(R (R Z6804 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R u79 Z748 79),(R Z4458 u91 91),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1964 102),Z5362,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R (R Z2671 u36 36) u60 60),Z6100,(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩⟩,⟨⟨(R u65 Z238 65),Z3644,Z7140,(R u65 Z238 65)⟩,⟨Z1051,Z4698,Z1051,Z1051⟩,⟨Z2121,(R (R (R Z5546 u36 36) u90 90) u100 100),Z2121,Z2121⟩,⟨Z2859,Z6334,Z2859,Z2859⟩⟩,⟨⟨(R Z402 u88 88),Z3813,(R (R Z7494 u24 24) u88 88),(R Z402 u88 88)⟩,⟨(R Z1311 u28 28),(R Z5057 u84 84),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2318,(R Z5743 u96 96),Z2318,Z2318⟩,⟨(R u124 (R u92 Z3107 92) 124),Z6446,(R u124 (R u92 Z3107 92) 124),(R u124 (R u92 Z3107 92) 124)⟩⟩,⟨⟨(R u15 Z630 15),Z4158,Z7690,(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5205 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2510 49),Z5959,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3232 63),Z6623,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3488,(R (R Z6918 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R u79 Z786 79),(R (R Z4526 u96 96) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2001,Z5394,Z2001,Z2001⟩,⟨(R u113 Z2732 113),Z6138,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3689,Z7305,(R u102 Z277 102)⟩,⟨(R u18 Z1093 18),(R Z4776 u84 84),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2145,(R Z5583 u90 90),Z2145,Z2145⟩,⟨(R Z2908 u88 88),(R (R Z6366 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u65 Z446 65),Z3854,(R (R Z7522 u24 24) u88 88),(R u65 Z446 65)⟩,⟨Z1480,(R (R Z5108 u90 90) u106 106),Z1480,Z1480⟩,⟨Z2349,(R (R Z5774 u36 36) u100 100),Z2349,Z2349⟩,⟨(R u63 Z3136 63),Z6522,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z688,(R (R (R Z4216 u36 36) u84 84) u100 100),Z7743,Z688⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R (R Z5258 u36 36) u84 84) u96 96) u100 100),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2535 113),Z5995,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3255 127),Z6655,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3536,Z7058,(R u65 Z118 65)⟩,⟨(R u18 (R Z888 u17 17) 18),(R (R Z4572 u36 36) u100 100),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z2028,(R (R Z5420 u90 90) u96 96),Z2028,Z2028⟩,⟨(R Z2778 u38 38),Z6166,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3729,Z7345,(R u15 Z309 15)⟩,⟨Z1142,(R (R Z4819 u90 90) u106 106),Z1142,Z1142⟩,⟨Z2198,(R Z5658 u96 96),Z2198,Z2198⟩,⟨(R u113 Z2952 113),(R (R Z6386 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z485 u12 12),(R Z3907 u84 84),(R (R Z7543 u24 24) u88 88),(R Z485 u12 12)⟩,⟨Z1503,(R (R Z5149 u36 36) u100 100),Z1503,Z1503⟩,⟨(R u102 Z2382 102),Z5824,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3189,Z6556,Z3189,Z3189⟩⟩,⟨⟨Z708,Z4294,Z7839,Z708⟩,⟨(R Z1812 u100 100),(R (R Z5294 u84 84) u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2568 113),Z6028,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3292 127),Z6696,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3365,Z6778,(R u1 Z12 1)⟩,⟨(R u15 Z732 15),(R Z4408 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1952 102),(R Z5336 u90 90),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u113 Z2632 113),Z6072,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3616,Z7104,(R u1 Z200 1)⟩,⟨Z1023,(R Z4660 u106 106),Z1023,Z1023⟩,⟨Z2083,(R (R Z5520 u90 90) u91 91),Z2083,Z2083⟩,⟨(R u63 Z2815 63),Z6307,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z377 u24 24),Z3769,(R (R Z7404 u24 24) u88 88),(R Z377 u24 24)⟩,⟨Z1280,(R Z4876 u106 106),Z1280,Z1280⟩,⟨(R (R (R Z2268 u12 12) u36 36) u60 60),(R (R (R Z5712 u36 36) u96 96) u100 100),(R (R (R Z2268 u12 12) u36 36) u60 60),(R (R (R Z2268 u12 12) u36 36) u60 60)⟩,⟨(R u63 Z3031 63),Z6418,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4034,(R (R Z7563 u24 24) u88 88),(R u92 (R u76 Z605 76) 92)⟩,⟨Z1536,Z5189,Z1536,Z1536⟩,⟨Z2476,Z5863,Z2476,Z2476⟩,⟨Z3218,Z6602,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3418,Z6835,(R u65 Z34 65)⟩,⟨(R u79 Z752 79),Z4482,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1968 102),(R Z5368 u96 96),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u124 Z2684 124),(R (R Z6114 u24 24) u88 88),(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨Z249,Z3651,Z7158,Z249⟩,⟨Z1058,Z4720,Z1058,Z1058⟩,⟨(R Z2131 u106 106),(R (R Z5559 u90 90) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2882 u24 24),Z6343,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z406,Z3826,(R (R Z7499 u24 24) u88 88),Z406⟩,⟨Z1361,(R (R Z5078 u36 36) u100 100),Z1361,Z1361⟩,⟨Z2328,(R Z5751 u96 96),Z2328,Z2328⟩,⟨(R u124 Z3111 124),Z6496,(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨(R u79 Z645 79),Z4166,Z7696,(R u79 Z645 79)⟩,⟨(R Z1629 u28 28),(R (R Z5215 u84 84) u106 106),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2518 49),(R (R Z5973 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3238 63),Z6631,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3495,(R (R Z6946 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R u79 Z793 79),(R Z4534 u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2006,(R Z5400 u106 106),Z2006,Z2006⟩,⟨(R u113 Z2743 113),Z6144,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z285,Z3694,(R (R Z7311 u24 24) u88 88),Z285⟩,⟨(R Z1100 u24 24),(R Z4783 u84 84),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2149,(R (R Z5607 u91 91) u96 96),Z2149,Z2149⟩,⟨Z2912,(R (R Z6371 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z452 65),Z3873,(R (R Z7527 u24 24) u88 88),(R u65 Z452 65)⟩,⟨Z1490,(R (R Z5120 u91 91) u106 106),Z1490,Z1490⟩,⟨Z2355,(R (R Z5779 u36 36) u100 100),Z2355,Z2355⟩,⟨(R u127 Z3153 127),Z6534,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z692,(R Z4242 u84 84),Z7758,Z692⟩,⟨(R Z1737 u38 38),(R (R Z5265 u84 84) u96 96),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2540 113),Z6003,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3259 127),Z6663,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3542,(R (R Z7082 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z925,(R (R Z4580 u36 36) u100 100),Z925,Z925⟩,⟨Z2039,(R (R (R Z5433 u36 36) u91 91) u100 100),Z2039,Z2039⟩,⟨(R u102 Z2787 102),(R (R Z6240 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3739,Z7351,(R u15 Z320 15)⟩,⟨(R Z1154 u24 24),(R (R Z4831 u91 91) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2211,(R (R (R Z5665 u36 36) u100 100) u106 106),Z2211,Z2211⟩,⟨(R u113 Z2958 113),(R (R Z6391 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z512,Z3955,(R (R Z7547 u24 24) u88 88),Z512⟩,⟨Z1507,(R (R Z5153 u36 36) u100 100),Z1507,Z1507⟩,⟨(R u102 Z2389 102),Z5831,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3197,Z6566,Z3197,Z3197⟩⟩,⟨⟨Z712,Z4302,Z712,Z712⟩,⟨Z1817,(R Z5303 u84 84),Z1817,Z1817⟩,⟨(R u113 Z2573 113),Z6042,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3298 127),Z6710,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3376,(R (R Z6796 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z739 15),(R (R Z4426 u91 91) u96 96),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u102 Z1956 102),(R (R (R Z5342 u36 36) u91 91) u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2636 113),Z6080,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z218,Z3620,Z7122,Z218⟩,⟨Z1031,(R Z4672 u106 106),Z1031,Z1031⟩,⟨Z2095,(R Z5531 u90 90),Z2095,Z2095⟩,⟨(R u127 Z2840 127),Z6318,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z383,Z3791,(R (R Z7408 u24 24) u88 88),Z383⟩,⟨(R Z1286 u90 90),(R Z4884 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u124 (R u76 Z2287 76) 124),(R (R Z5725 u96 96) u106 106),(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6430,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z4126,Z7584,(R u92 (R u76 Z610 76) 92)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5196 u84 84),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2491,Z5902,Z2491,Z2491⟩,⟨Z3222,Z6608,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3455,Z6866,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u79 Z757 79),Z4494,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1972 102),(R (R (R Z5375 u36 36) u100 100) u106 106),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u49 Z2705 49),Z6120,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z268,Z3666,Z7163,Z268⟩,⟨Z1074,(R (R Z4758 u36 36) u100 100),Z1074,Z1074⟩,⟨Z2137,(R (R Z5567 u90 90) u106 106),Z2137,Z2137⟩,⟨Z2886,(R (R Z6350 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u1 Z421 1),Z3831,(R (R Z7514 u24 24) u88 88),(R u1 Z421 1)⟩,⟨Z1452,Z5087,Z1452,Z1452⟩,⟨Z2339,(R (R Z5764 u36 36) u100 100),Z2339,Z2339⟩,⟨(R u124 (R u92 Z3115 92) 124),Z6508,(R u124 (R u92 Z3115 92) 124),(R u124 (R u92 Z3115 92) 124)⟩⟩,⟨⟨(R u79 Z656 79),Z4178,Z7718,(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5224 u84 84) u90 90) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2527 113),Z5978,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3247 63),Z6638,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3505,(R (R Z6953 u24 24) u88 88),(R u1 Z90 1)⟩,⟨(R u18 Z875 18),(R Z4551 u96 96),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨Z2013,Z5405,Z2013,Z2013⟩,⟨Z2753,Z6152,Z2753,Z2753⟩⟩,⟨⟨(R u102 Z289 102),Z3701,(R (R Z7315 u24 24) u88 88),(R u102 Z289 102)⟩,⟨Z1122,Z4791,Z1122,Z1122⟩,⟨Z2153,(R (R (R Z5616 u36 36) u91 91) u100 100),Z2153,Z2153⟩,⟨(R u49 Z2926 49),(R (R Z6375 u24 24) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z469,Z3878,(R (R Z7532 u24 24) u88 88),Z469⟩,⟨Z1494,(R Z5131 u106 106),Z1494,Z1494⟩,⟨Z2364,(R (R Z5785 u36 36) u100 100),Z2364,Z2364⟩,⟨(R u127 Z3164 127),Z6540,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z696,Z4266,Z7765,Z696⟩,⟨Z1783,(R (R (R Z5272 u36 36) u84 84) u100 100),Z1783,Z1783⟩,⟨(R u49 Z2544 49),Z6012,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3264,Z6675,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z147,Z3572,(R (R Z7087 u24 24) u88 88),Z147⟩,⟨(R Z940 u17 17),(R Z4622 u106 106),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5463 u96 96),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2792,Z6263,Z2792,Z2792⟩⟩,⟨⟨(R u79 Z335 79),Z3746,Z7361,(R u79 Z335 79)⟩,⟨Z1174,(R (R (R Z4849 u36 36) u96 96) u100 100),Z1174,Z1174⟩,⟨Z2229,(R Z5680 u106 106),Z2229,Z2229⟩,⟨Z2972,(R (R Z6396 u24 24) u88 88),Z2972,Z2972⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3986,(R (R Z7551 u24 24) u88 88),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1511,Z5166,Z1511,Z1511⟩,⟨Z2401,(R Z5839 u106 106),Z2401,Z2401⟩,⟨Z3201,Z6574,Z3201,Z3201⟩⟩,⟨⟨Z716,(R Z4344 u106 106),Z716,Z716⟩,⟨(R Z1892 u38 38),(R Z5313 u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2595 49),(R (R Z6047 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3320,Z6721,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3393,(R (R Z6800 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z744 79),(R (R Z4442 u91 91) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1960 102),(R (R Z5353 u36 36) u100 100),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2660,Z6091,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z227 65),Z3637,Z7132,(R u65 Z227 65)⟩,⟨(R Z1044 u17 17),Z4682,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z2105,(R (R Z5538 u90 90) u96 96),Z2105,Z2105⟩,⟨(R u127 Z2849 127),Z6326,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z394,Z3799,Z7442,Z394⟩,⟨Z1298,Z4894,Z1298,Z1298⟩,⟨Z2302,(R (R Z5734 u96 96) u106 106),Z2302,Z2302⟩,⟨(R u124 Z3100 124),Z6439,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u15 Z619 15),Z4142,Z7626,(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5201 u84 84) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2503,Z5947,Z2503,Z2503⟩,⟨Z3226,Z6615,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3462,(R (R Z6887 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u15 Z766 15),(R (R (R Z4514 u36 36) u96 96) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1976 102),(R (R Z5379 u36 36) u100 100),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u49 Z2717 49),Z6131,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3682,Z7169,(R Z272 u38 38)⟩,⟨(R u18 Z1082 18),(R Z4768 u84 84),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2141,(R Z5573 u90 90),Z2141,Z2141⟩,⟨Z2897,(R (R Z6360 u24 24) u88 88),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z434 65),Z3843,(R (R Z7518 u24 24) u88 88),(R u65 Z434 65)⟩,⟨Z1470,(R (R Z5102 u90 90) u91 91),Z1470,Z1470⟩,⟨Z2344,(R (R (R Z5769 u36 36) u100 100) u106 106),Z2344,Z2344⟩,⟨Z3124,Z6516,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4202 u84 84) u91 91),Z7726,(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5230 u84 84) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2531 113),Z5990,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3251 127),Z6647,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3521,(R (R Z6957 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R u18 Z882 18),(R (R (R Z4563 u36 36) u100 100) u106 106),(R u18 Z882 18),(R u18 Z882 18)⟩,⟨Z2022,Z5411,Z2022,Z2022⟩,⟨Z2768,Z6159,Z2768,Z2768⟩⟩,⟨⟨Z294,Z3719,(R (R Z7319 u24 24) u88 88),Z294⟩,⟨(R Z1126 u88 88),Z4796,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2191,(R Z5639 u91 91),Z2191,Z2191⟩,⟨(R u113 Z2940 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3882,(R (R Z7537 u24 24) u88 88),(R Z481 u12 12)⟩,⟨Z1499,(R (R Z5141 u96 96) u106 106),Z1499,Z1499⟩,⟨(R Z2372 u38 38),(R Z5819 u106 106),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3177,Z6548,Z3177,Z3177⟩⟩,⟨⟨Z704,Z4282,Z7829,Z704⟩,⟨(R Z1789 u36 36),(R (R Z5285 u84 84) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6022,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u63 Z3272 63),Z6684,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3591,(R (R Z7091 u24 24) u88 88),(R Z164 u36 36)⟩,⟨(R Z966 u84 84),Z4634,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z2060 102),(R (R Z5469 u36 36) u100 100),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u102 Z2796 102),Z6276,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3758,Z7389,(R u79 Z344 79)⟩,⟨(R Z1180 u88 88),(R Z4856 u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2240,(R Z5689 u106 106),Z2240,Z2240⟩,⟨(R Z2989 u60 60),Z6406,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4006 u96 96),(R (R Z7555 u24 24) u88 88),(R u76 Z593 76)⟩,⟨Z1515,(R Z5173 u106 106),Z1515,Z1515⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5846 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3209,Z6587,Z3209,Z3209⟩⟩,⟨⟨Z720,(R (R (R Z4384 u36 36) u90 90) u100 100),Z720,Z720⟩,⟨Z1897,Z5323,Z1897,Z1897⟩,⟨(R u49 Z2608 49),Z6052,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3325,Z6735,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3352,Z6768,(R u1 Z7 1)⟩,⟨(R u15 Z728 15),(R Z4398 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1911,(R Z5332 u90 90),Z1911,Z1911⟩,⟨(R u113 Z2622 113),Z6064,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3613,Z7097,(R u76 Z178 76)⟩,⟨Z980,(R Z4654 u106 106),Z980,Z980⟩,⟨(R u102 Z2072 102),(R (R (R Z5510 u90 90) u91 91) u96 96),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u63 Z2808 63),(R (R Z6295 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z366,Z3763,(R (R Z7401 u24 24) u88 88),Z366⟩,⟨(R Z1257 u17 17),(R (R Z4864 u36 36) u100 100),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R (R Z2264 u12 12) u36 36),(R (R (R Z5709 u36 36) u96 96) u100 100),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6412,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4024 u106 106),(R (R Z7560 u24 24) u88 88),(R u76 Z602 76)⟩,⟨Z1520,Z5183,Z1520,Z1520⟩,⟨Z2454,Z5856,Z2454,Z2454⟩,⟨Z3214,Z6596,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3408,(R (R Z6805 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u79 Z749 79),(R Z4466 u91 91),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1965 102),(R (R (R Z5363 u36 36) u96 96) u100 100),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R (R Z2672 u36 36) u60 60),Z6107,(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩⟩,⟨⟨(R u65 Z239 65),Z3645,Z7147,(R u65 Z239 65)⟩,⟨Z1052,Z4706,Z1052,Z1052⟩,⟨Z2122,(R (R (R Z5547 u36 36) u90 90) u100 100),Z2122,Z2122⟩,⟨Z2862,Z6335,Z2862,Z2862⟩⟩,⟨⟨(R Z403 u88 88),Z3814,(R (R Z7496 u24 24) u88 88),(R Z403 u88 88)⟩,⟨Z1355,(R (R (R Z5063 u36 36) u84 84) u100 100),Z1355,Z1355⟩,⟨Z2319,(R Z5746 u96 96),Z2319,Z2319⟩,⟨(R u124 Z3108 124),Z6448,(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4162 u106 106),Z7691,(R u15 Z631 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5207 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2511 49),Z5960,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3234 63),Z6624,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,(R (R Z6932 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R u79 Z788 79),(R (R Z4527 u96 96) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2002,(R Z5397 u106 106),Z2002,Z2002⟩,⟨(R u113 Z2733 113),Z6139,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z281,Z3690,(R (R Z7307 u24 24) u88 88),Z281⟩,⟨(R u18 Z1094 18),(R (R Z4777 u84 84) u106 106),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2146,(R (R Z5591 u91 91) u106 106),Z2146,Z2146⟩,⟨(R Z2909 u88 88),(R (R Z6367 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u65 Z447 65),Z3861,(R (R Z7524 u24 24) u88 88),(R u65 Z447 65)⟩,⟨Z1481,(R Z5111 u90 90),Z1481,Z1481⟩,⟨Z2351,(R (R Z5775 u36 36) u100 100),Z2351,Z2351⟩,⟨(R u63 Z3140 63),Z6523,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z689,(R (R Z4226 u84 84) u106 106),Z7754,Z689⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z5261 u84 84) u96 96) u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2536 113),Z5998,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3256 127),Z6656,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3538,Z7062,(R u65 Z126 65)⟩,⟨(R u18 (R Z889 u17 17) 18),(R (R Z4574 u36 36) u100 100),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z2029,(R (R (R Z5421 u36 36) u90 90) u100 100),Z2029,Z2029⟩,⟨(R Z2779 u38 38),Z6168,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u15 Z314 15),Z3730,Z7348,(R u15 Z314 15)⟩,⟨(R Z1150 u24 24),(R Z4822 u90 90),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2203,(R Z5659 u96 96),Z2203,Z2203⟩,⟨(R u113 Z2953 113),(R (R Z6387 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z486 76),(R Z3931 u96 96),(R (R Z7544 u24 24) u88 88),(R u76 Z486 76)⟩,⟨Z1504,(R (R (R Z5150 u36 36) u100 100) u106 106),Z1504,Z1504⟩,⟨(R u102 Z2383 102),Z5825,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3194,Z6559,Z3194,Z3194⟩⟩,⟨⟨Z709,Z4296,Z7842,Z709⟩,⟨(R Z1813 u100 100),(R (R Z5295 u84 84) u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2569 113),Z6030,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3293 127),Z6700,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3372,(R (R Z6779 u24 24) u88 88),(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z734 15),(R Z4410 u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1953 102),(R Z5337 u90 90),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u113 Z2633 113),Z6075,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3617,Z7106,(R u1 Z201 1)⟩,⟨Z1025,(R Z4662 u106 106),Z1025,Z1025⟩,⟨Z2084,(R (R (R Z5522 u36 36) u90 90) u100 100),Z2084,Z2084⟩,⟨(R u63 Z2826 63),Z6308,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z378 u24 24),Z3773,(R (R Z7405 u24 24) u88 88),(R Z378 u24 24)⟩,⟨(R (R Z1282 u90 90) u91 91),Z4879,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u124 Z2274 124),(R (R (R Z5713 u36 36) u96 96) u100 100),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u63 Z3037 63),Z6420,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z606 76),Z4038,(R (R Z7564 u24 24) u88 88),(R u76 Z606 76)⟩,⟨Z1546,(R Z5193 u84 84),Z1546,Z1546⟩,⟨Z2477,Z5865,Z2477,Z2477⟩,⟨Z3219,Z6603,Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z35,Z3420,Z6836,Z35⟩,⟨(R u79 Z753 79),(R Z4486 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1969 102),(R Z5369 u96 96),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z6115 u24 24) u88 88),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨Z250,Z3661,Z7159,Z250⟩,⟨Z1070,Z4726,Z1070,Z1070⟩,⟨(R Z2133 u106 106),(R Z5561 u90 90),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2883 u24 24),Z6344,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u1 Z411 1),Z3827,(R (R Z7500 u24 24) u88 88),(R u1 Z411 1)⟩,⟨(R Z1364 u28 28),(R Z5081 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2329,(R (R (R Z5761 u36 36) u100 100) u106 106),Z2329,Z2329⟩,⟨(R u124 (R u92 Z3112 92) 124),Z6498,(R u124 (R u92 Z3112 92) 124),(R u124 (R u92 Z3112 92) 124)⟩⟩,⟨⟨(R u79 Z646 79),Z4170,Z7707,(R u79 Z646 79)⟩,⟨(R Z1630 u24 24),(R Z5221 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z5974 u24 24) u88 88),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3239 63),Z6632,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3496,(R (R Z6948 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4538 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2007,(R Z5402 u106 106),Z2007,Z2007⟩,⟨(R u113 Z2744 113),Z6147,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3696,(R (R Z7312 u24 24) u88 88),(R u102 Z286 102)⟩,⟨Z1110,(R Z4785 u90 90),Z1110,Z1110⟩,⟨Z2150,(R (R (R Z5609 u36 36) u91 91) u100 100),Z2150,Z2150⟩,⟨(R u49 Z2914 49),(R (R Z6372 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z455,Z3874,(R (R Z7528 u24 24) u88 88),Z455⟩,⟨Z1491,(R Z5126 u91 91),Z1491,Z1491⟩,⟨Z2358,(R (R Z5780 u36 36) u100 100),Z2358,Z2358⟩,⟨(R u127 Z3154 127),Z6535,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z693,(R Z4250 u84 84),Z7759,Z693⟩,⟨(R u102 Z1757 102),(R (R (R Z5269 u36 36) u84 84) u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2541,Z6007,Z2541,Z2541⟩,⟨(R u127 Z3260 127),Z6667,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3543,(R (R Z7084 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z926,(R (R Z4586 u36 36) u100 100),Z926,Z926⟩,⟨Z2040,(R (R Z5436 u91 91) u106 106),Z2040,Z2040⟩,⟨(R u102 Z2789 102),Z6244,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3741,Z7352,(R u79 Z328 79)⟩,⟨Z1167,(R Z4838 u96 96),Z1167,Z1167⟩,⟨Z2212,(R (R Z5668 u36 36) u100 100),Z2212,Z2212⟩,⟨Z2961,(R (R Z6392 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z524 15),Z3963,(R (R Z7548 u24 24) u88 88),(R u15 Z524 15)⟩,⟨Z1508,(R (R Z5154 u36 36) u100 100),Z1508,Z1508⟩,⟨Z2390,Z5834,Z2390,Z2390⟩,⟨Z3198,Z6568,Z3198,Z3198⟩⟩,⟨⟨Z713,Z4310,Z713,Z713⟩,⟨Z1871,(R Z5304 u84 84),Z1871,Z1871⟩,⟨(R u113 Z2575 113),Z6043,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3317,Z6712,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,(R (R Z6797 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u15 Z741 15),(R (R (R Z4430 u36 36) u91 91) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1957 102),(R (R Z5345 u91 91) u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2645,Z6083,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z221 65),Z3632,Z7123,(R u65 Z221 65)⟩,⟨Z1032,Z4674,Z1032,Z1032⟩,⟨Z2096,(R (R (R (R Z5532 u36 36) u90 90) u96 96) u100 100),Z2096,Z2096⟩,⟨(R u127 Z2841 127),Z6319,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z386,Z3792,(R (R Z7409 u24 24) u88 88),Z386⟩,⟨(R u18 Z1293 18),(R Z4885 u106 106),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2295,(R Z5731 u96 96),Z2295,Z2295⟩,⟨(R u127 Z3056 127),Z6432,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4128,Z7587,(R u92 (R u76 Z611 76) 92)⟩,⟨(R Z1550 u96 96),(R (R Z5197 u84 84) u96 96),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2498,Z5910,Z2498,Z2498⟩,⟨Z3223,Z6610,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3456,Z6873,(R u1 Z39 1)⟩,⟨(R u15 Z760 15),Z4498,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1973 102),(R (R Z5376 u36 36) u100 100),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u49 Z2706 49),Z6126,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3668,Z7164,(R Z269 u38 38)⟩,⟨Z1075,(R Z4761 u106 106),Z1075,Z1075⟩,⟨Z2138,(R (R Z5568 u90 90) u106 106),Z2138,Z2138⟩,⟨Z2888,(R (R Z6352 u24 24) u88 88),Z2888,Z2888⟩⟩,⟨⟨(R u1 Z424 1),Z3832,(R (R Z7515 u24 24) u88 88),(R u1 Z424 1)⟩,⟨Z1464,(R Z5088 u90 90),Z1464,Z1464⟩,⟨Z2341,(R (R Z5765 u36 36) u100 100),Z2341,Z2341⟩,⟨(R u124 (R u92 Z3116 92) 124),Z6512,(R u124 (R u92 Z3116 92) 124),(R u124 (R u92 Z3116 92) 124)⟩⟩,⟨⟨(R u79 Z657 79),Z4186,Z7722,(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R (R Z5225 u36 36) u84 84) u90 90) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2528 113),Z5980,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3248 127),Z6639,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3506,(R (R Z6954 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R u18 Z878 18),(R (R Z4558 u36 36) u100 100),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨Z2015,Z5407,Z2015,Z2015⟩,⟨Z2755,Z6155,Z2755,Z2755⟩⟩,⟨⟨Z290,Z3703,(R (R Z7316 u24 24) u88 88),Z290⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4792 u106 106),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2154,(R (R Z5633 u91 91) u106 106),Z2154,Z2154⟩,⟨(R u49 Z2927 49),(R (R Z6376 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z476,Z3879,(R (R Z7534 u24 24) u88 88),Z476⟩,⟨Z1495,Z5134,Z1495,Z1495⟩,⟨Z2367,(R (R Z5787 u36 36) u100 100),Z2367,Z2367⟩,⟨(R u127 Z3165 127),Z6543,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z697,(R Z4270 u96 96),Z7766,Z697⟩,⟨(R Z1786 u36 36),(R (R (R Z5273 u36 36) u84 84) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6015,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u63 Z3266 63),Z6676,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z153,Z3575,(R (R Z7088 u24 24) u88 88),Z153⟩,⟨(R Z941 u17 17),(R Z4624 u106 106),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5465 u36 36) u100 100),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u102 Z2793 102),Z6264,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3747,Z7375,(R u79 Z340 79)⟩,⟨(R Z1176 u88 88),(R (R Z4852 u96 96) u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2236,Z5681,Z2236,Z2236⟩,⟨Z2984,(R (R Z6398 u24 24) u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z3994 u90 90),(R (R Z7552 u24 24) u88 88),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1512,Z5167,Z1512,Z1512⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5842 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3202,Z6575,Z3202,Z3202⟩⟩,⟨⟨Z717,(R Z4374 u90 90),Z717,Z717⟩,⟨(R Z1893 u38 38),(R Z5316 u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2596 49),(R (R Z6048 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3321,Z6723,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3395,(R (R Z6801 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u79 Z745 79),(R (R Z4444 u91 91) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1961 102),(R Z5356 u106 106),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R Z2668 u36 36) u60 60),Z6094,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3639,Z7133,(R u65 Z232 65)⟩,⟨(R Z1045 u17 17),Z4690,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z2107,(R (R (R Z5543 u36 36) u90 90) u100 100),Z2107,Z2107⟩,⟨(R u127 Z2850 127),Z6328,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z397,Z3800,(R (R Z7490 u24 24) u88 88),Z397⟩,⟨(R u18 Z1305 18),Z4897,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2303,(R (R Z5737 u96 96) u106 106),Z2303,Z2303⟩,⟨(R u124 (R u92 Z3101 92) 124),Z6442,(R u124 (R u92 Z3101 92) 124),(R u124 (R u92 Z3101 92) 124)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4146 u96 96),Z7629,(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5202 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2504,Z5954,Z2504,Z2504⟩,⟨Z3227,Z6616,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3464,Z6888,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u15 Z767 15),(R (R (R Z4515 u36 36) u96 96) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1977,(R (R Z5381 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u49 Z2719 49),Z6132,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3684,Z7171,(R Z273 u38 38)⟩,⟨(R u18 Z1083 18),(R (R Z4770 u84 84) u90 90),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2142,(R Z5577 u90 90),Z2142,Z2142⟩,⟨Z2899,(R (R Z6362 u24 24) u88 88),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z437 65),Z3847,(R (R Z7519 u24 24) u88 88),(R u65 Z437 65)⟩,⟨Z1471,(R Z5103 u90 90),Z1471,Z1471⟩,⟨Z2345,(R (R (R Z5770 u36 36) u100 100) u106 106),Z2345,Z2345⟩,⟨(R u63 Z3125 63),Z6518,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z669,(R Z4206 u84 84),Z7727,Z669⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5231 u84 84) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2532 113),Z5991,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3252 127),Z6648,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3524,(R (R Z6958 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R u18 (R Z885 u17 17) 18),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨Z2024,Z5412,Z2024,Z2024⟩,⟨(R Z2774 u38 38),Z6162,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z300,Z3725,Z7321,Z300⟩,⟨(R Z1127 u82 82),(R (R Z4803 u36 36) u100 100),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2192,(R Z5643 u91 91),Z2192,Z2192⟩,⟨(R u113 Z2943 113),(R (R Z6382 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z482 u12 12),Z3884,(R (R Z7538 u24 24) u88 88),(R Z482 u12 12)⟩,⟨Z1500,(R Z5143 u96 96),Z1500,Z1500⟩,⟨(R Z2373 u38 38),(R Z5820 u106 106),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3182,Z6551,Z3182,Z3182⟩⟩,⟨⟨Z705,(R Z4286 u106 106),Z7833,Z705⟩,⟨Z1791,(R Z5288 u84 84),Z1791,Z1791⟩,⟨(R u49 Z2549 49),Z6023,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3273 63),Z6688,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3593,(R (R Z7092 u24 24) u88 88),(R (R Z165 u12 12) u36 36)⟩,⟨(R (R Z967 u84 84) u91 91),Z4638,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2064,(R (R Z5472 u36 36) u100 100),Z2064,Z2064⟩,⟨(R u102 Z2798 102),Z6287,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3759,Z7393,(R u79 Z346 79)⟩,⟨Z1181,(R Z4858 u96 96),Z1181,Z1181⟩,⟨Z2241,(R Z5692 u106 106),Z2241,Z2241⟩,⟨Z2990,Z6407,Z2990,Z2990⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R (R Z4010 u36 36) u100 100),(R (R Z7556 u24 24) u88 88),(R u92 (R u76 Z594 76) 92)⟩,⟨Z1516,(R Z5174 u106 106),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5847 u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3210,Z6588,Z3210,Z3210⟩⟩,⟨⟨Z721,(R Z4390 u90 90),Z721,Z721⟩,⟨(R u102 Z1899 102),(R (R Z5327 u90 90) u91 91),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2609 49),Z6059,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3326,Z6738,Z3326,Z3326⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38850 ok38850)
