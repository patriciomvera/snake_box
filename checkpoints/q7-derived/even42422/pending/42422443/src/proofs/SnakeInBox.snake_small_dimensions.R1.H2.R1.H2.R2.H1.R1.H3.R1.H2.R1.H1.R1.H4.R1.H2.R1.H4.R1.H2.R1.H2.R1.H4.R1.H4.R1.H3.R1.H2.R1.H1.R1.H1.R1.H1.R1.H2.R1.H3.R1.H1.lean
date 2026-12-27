import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s32373 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211529) (lf 7231952416195958210572) (lf 90117)) (node (lf 1564815) (lf 113262784528436) (lf 120958627840056) (lf 1564815)) (node (lf 33539064504349) (lf 900812289283194920) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876131) (lf 860288693293219852) (lf 1876131) (lf 1876131))) (node (node (lf 40134926082057) (lf 3506491) (lf 9002947938064399990804) (lf 40134926082057)) (node (lf 31339370061863) (lf 1008885487810838544) (lf 31339370061863) (lf 31339370061863)) (node (lf 7896134315035445444742) (lf 119852807749676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846250187) (lf 1004413778718703654) (lf 16846250187) (lf 16846250187))) (node (node (lf 44533509398537) (lf 3309933) (lf 134151425392676) (lf 44533509398537)) (node (lf 131403384971431) (lf 819747494782369816) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605092925651) (lf 100059853537332) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664461525) (lf 1098983325056270396) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10330428900450345598984) (lf 89620667007004) (lf 891813885987192880) (lf 10330428900450345598984)) (node (lf 101717107957927) (lf 954848888547016732) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 14630469696) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180253) (lf 828737101985349640) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1204363) (lf 3375385) (lf 8707800028486463782924) (lf 1204363)) (node (lf 15100813457) (lf 1135009371618508858) (lf 115461874925636) (lf 15100813457)) (node (lf 139100906021021) (lf 117659019165736) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852564549) (lf 1004392886789505044) (lf 7852564549) (lf 7852564549))) (node (node (lf 1138699) (lf 3342661) (lf 6936741473815424745508) (lf 1138699)) (node (lf 11342749833) (lf 79168327221264) (lf 11342749833) (lf 11342749833)) (node (lf 14027399365) (lf 15033172012) (lf 14027399365) (lf 14027399365)) (node (lf 1958123) (lf 122607492284464) (lf 1958123) (lf 1958123))) (node (node (lf 1204243) (lf 3219847) (lf 6936804525309719674918) (lf 1204243)) (node (lf 35737416572945) (lf 116553870049304) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327135158341) (lf 13422362676) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130743) (lf 945870283775557712) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286173) (lf 783718705078321192) (lf 990899676335603760) (lf 1286173)) (node (lf 31339772813337) (lf 9150422815860589019164) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709890978005) (lf 9150539933640156676168) (lf 123709890978005) (lf 123709890978005)) (node (lf 9445872513899808129212) (lf 7748515291257270468616) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4630814725) (lf 3260709) (lf 91269397528596) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 1117002669690388552) (lf 120960372670546) (lf 88255274378863047984037892)) (node (lf 70922862567473) (lf 1135002771930857516) (lf 70922862567473) (lf 70922862567473)) (node (lf 1958119) (lf 12819005460) (lf 1958119) (lf 1958119))) (node (node (lf 1155085) (lf 3244369) (lf 990882084149395492) (lf 1155085)) (node (lf 1053944579064422562) (lf 900799095143563280) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 44535523139655) (lf 1135043453861691436) (lf 44535523139655) (lf 44535523139655)) (node (lf 140753462198480) (lf 1004403883919212594) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 29139004497941) (lf 89619861864464) (lf 846770192460939306) (lf 29139004497941)) (node (lf 1089971177395601554) (lf 117653515960344) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134705007206549) (lf 954863182198341686) (lf 134705007206549) (lf 134705007206549)) (node (lf 17249018101) (lf 1099008066416705644) (lf 17249018101) (lf 17249018101))) (node (node (lf 88521223348365) (lf 10939170860) (lf 1098999263142838320) (lf 88521223348365)) (node (lf 66524279021593) (lf 138548935098396) (lf 66524279021593) (lf 66524279021593)) (node (lf 1826911) (lf 123159932829786) (lf 1826911) (lf 1826911)) (node (lf 2056415) (lf 738667307924226060) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9597689991) (lf 3506479) (lf 6936804515414115024916) (lf 9597689991)) (node (lf 88859811084653856798556166) (lf 1135024766928781398) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953940565910847266882) (lf 1008906378532012076) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16711983273) (lf 882810541331480612) (lf 16711983273) (lf 16711983273))) (node (node (lf 5301723147) (lf 3178845) (lf 7674692301558441803812) (lf 5301723147)) (node (lf 59926672416805) (lf 1116971880478670864) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750363153) (lf 1008901980485582894) (lf 53331750363153) (lf 53331750363153)) (node (lf 9224480056519836713138) (lf 860290895269298232) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 116558702747780) (lf 13086654488) (lf 9002857878166480322602) (lf 116558702747780)) (node (lf 31339638464533) (lf 1008916274136809496) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951382) (lf 123157785346106) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250171) (lf 9002677715489687502856) (lf 16846250171) (lf 16846250171))) (node (node (lf 221207) (lf 119859854393388) (lf 103366441533496) (lf 221207)) (node (lf 138001394393267) (lf 7379481348182792060968) (lf 138001394393267) (lf 138001394393267)) (node (lf 1013431976714698912) (lf 1004406080123928584) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 17249050873) (lf 7305676342096147333132) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 155655) (lf 3244301) (lf 8707691942095406694412) (lf 155655)) (node (lf 2214830105) (lf 123156241842228) (lf 8707746011679214305340) (lf 2214830105)) (node (lf 68723570860061) (lf 963862685005905960) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892515) (lf 891817738975625228) (lf 1892515) (lf 1892515))) (node (node (lf 79791760605869320014209028) (lf 3375425) (lf 120956211920916) (lf 79791760605869320014209028)) (node (lf 26940786647049) (lf 6420223621556246741008) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 13422362668) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 1099000915765919782) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059469) (lf 3178869) (lf 6936741474914936373286) (lf 114908697059469)) (node (lf 1071961176664260774) (lf 954855485616750616) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605361377491) (lf 1135007169977434164) (lf 133605361377491) (lf 133605361377491)) (node (lf 1117027414004498644) (lf 1062957277017636932) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 6107144219) (lf 89620667170844) (lf 12348489776) (lf 6107144219)) (node (lf 135802102669463) (lf 1134992876326191132) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332555817045) (lf 1117005965339246656) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224719069) (lf 990866690986606600) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1597587) (lf 3375389) (lf 134149814779916) (lf 1597587)) (node (lf 352291) (lf 113260637044800) (lf 9003074065242245660740) (lf 352291)) (node (lf 138551150198940) (lf 8265069178910537269288) (lf 138551150198940) (lf 138551150198940)) (node (lf 2007269) (lf 122605479002132) (lf 2007269) (lf 2007269))) (node (node (lf 2885804043) (lf 3293511) (lf 7674611236765148987428) (lf 2885804043)) (node (lf 32438747504683) (lf 900799095143497744) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663051) (lf 1117005965339246636) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 122608163455024) (lf 16040943823) (lf 16040943823))) (node (node (lf 10134659219) (lf 3359103) (lf 7305757421183091310630) (lf 10134659219)) (node (lf 32439150206995) (lf 138546786959384) (lf 32439150206995) (lf 32439150206995)) (node (lf 51132995510293) (lf 1135017065582231604) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 990907379560972370) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129237020685) (lf 107213658521640) (lf 1062958370958917680) (lf 51129237020685)) (node (lf 66524816023607) (lf 954848888547180572) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733455517) (lf 116562057658446) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056887) (lf 111059801817096) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13221568645) (lf 3211559) (lf 846758097833033748) (lf 13221568645)) (node (lf 1026913085091496068) (lf 14631067738) (lf 134156257230956) (lf 1026913085091496068)) (node (lf 96718788228421268288176160) (lf 109955995041836) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040911047) (lf 1098983322371915796) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887652997285959254020) (lf 3277139) (lf 6936777502612443775012) (lf 9887652997285959254020)) (node (lf 26941055131685) (lf 7379517363785671557136) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912858300559) (lf 11677368366) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852679219) (lf 891817741525762098) (lf 7852679219) (lf 7852679219))) (node (node (lf 46732801187861) (lf 963877532305375248) (lf 936842186350526506) (lf 46732801187861)) (node (lf 31339638579237) (lf 900819985864507416) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653364884) (lf 138550679928886) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153058410315284664) (lf 630578717843881992) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506840682637) (lf 102265520603180) (lf 9002839868166017318962) (lf 121506840682637)) (node (lf 16644513974) (lf 837761893560320040) (lf 16644513974) (lf 16644513974)) (node (lf 778319) (lf 138553498501216) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 7305649320498383061004) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11208351879) (lf 3162419) (lf 101165002326036) (lf 11208351879)) (node (lf 100616656707719) (lf 1117015863829921888) (lf 100616656707719) (lf 100616656707719)) (node (lf 11953940565910645915652) (lf 900822184887795756) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16711753897) (lf 909832139095752740) (lf 16711753897) (lf 16711753897))) (node (node (lf 9731956871) (lf 3408225) (lf 107763145932836) (lf 9731956871)) (node (lf 33538124849165) (lf 113259361976336) (lf 33538124849165) (lf 33538124849165)) (node (lf 15101206735) (lf 9150485876150976970798) (lf 15101206735) (lf 15101206735)) (node (lf 66528305913909) (lf 1004418177973239864) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5838675991) (lf 109962102112280) (lf 8707800044979138199594) (lf 5838675991)) (node (lf 64325524299813) (lf 16643981336) (lf 64325524299813) (lf 64325524299813)) (node (lf 51133398278219) (lf 8043735281518988918842) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732019261) (lf 6936714436824497684488) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1319067) (lf 138549404860460) (lf 7748515317645549535288) (lf 1319067)) (node (lf 138001260044443) (lf 7895990182247599030312) (lf 138001260044443) (lf 138001260044443)) (node (lf 843877) (lf 12818907144) (lf 843877) (lf 843877)) (node (lf 17249018081) (lf 9002776796880513089548) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1138821) (lf 3375377) (lf 103363488743436) (lf 1138821)) (node (lf 2214797329) (lf 138551552344116) (lf 114361826410556) (lf 2214797329)) (node (lf 35738221912093) (lf 1134999473396121640) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990851) (lf 1004418175020449804) (lf 1990851) (lf 1990851))) (node (node (lf 110510650499205) (lf 3506497) (lf 747687701318516772) (lf 110510650499205)) (node (lf 101716168335525) (lf 7379454313390888255504) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535120437257) (lf 981894675969933356) (lf 44535120437257) (lf 44535120437257)) (node (lf 1639378441399517228) (lf 882810541734133802) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 114909770817677) (lf 3252619) (lf 846767993437683750) (lf 114909770817677)) (node (lf 35737416622125) (lf 95660598984728) (lf 35737416622125) (lf 35737416622125)) (node (lf 8043744303020015894674) (lf 1135009369000722484) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147507) (lf 14966898758) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537361547) (lf 954870333855924252) (lf 891816085010481200) (lf 10537361547)) (node (lf 7010591510958326464662) (lf 837755296490618908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398294557) (lf 116561655005256) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224522429) (lf 9002812823478508863496) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1409359877) (lf 3522845) (lf 6567779561946705330196) (lf 1409359877)) (node (lf 1400995) (lf 123156241842240) (lf 129755660517446) (lf 1400995)) (node (lf 532543) (lf 95661806960684) (lf 532543) (lf 532543)) (node (lf 15906676933) (lf 882810540257738772) (lf 15906676933) (lf 15906676933))) (node (node (lf 10403029131) (lf 3195211) (lf 801730896981262372) (lf 10403029131)) (node (lf 58827831894059) (lf 981863889644126224) (lf 58827831894059) (lf 58827831894059)) (node (lf 129207314800843) (lf 1117009263874179116) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040714415) (lf 122609103093808) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013723795) (lf 89619861536784) (lf 107763280150566) (lf 12013723795)) (node (lf 92487031301390908245950482) (lf 11677319192) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510330785989) (lf 14630469684) (lf 121510330785989) (lf 121510330785989)) (node (lf 1693423836756623476) (lf 1099000918718709842) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 85837127537679366701088780) (lf 963877533915988008) (lf 1062963868517138480) (lf 85837127537679366701088780)) (node (lf 35737953542185) (lf 109961632350236) (lf 35737953542185) (lf 35737953542185)) (node (lf 139103322218653) (lf 136353267253326) (lf 139103322218653) (lf 139103322218653)) (node (lf 115457138689183988937637950) (lf 129751499767816) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 11074183301) (lf 3162411) (lf 1062930883168043028) (lf 11074183301)) (node (lf 30239321546759) (lf 16644333688) (lf 30239321546759) (lf 30239321546759)) (node (lf 581699) (lf 123151745187884) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 1004396186398179364) (lf 15503777959) (lf 15503777959))) (node (node (lf 702640716170477700) (lf 3408215) (lf 9002812838871671652388) (lf 702640716170477700)) (node (lf 33538124898341) (lf 102264245534736) (lf 33538124898341) (lf 33538124898341)) (node (lf 8191291231262545068174) (lf 7822239238048180518958) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846332147) (lf 1004417078058942514) (lf 16846332147) (lf 16846332147))) (node (node (lf 83418980840616371656237060) (lf 1116982327450206224) (lf 6936777505910978658346) (lf 83418980840616371656237060)) (node (lf 33538661834773) (lf 12482723864) (lf 33538661834773) (lf 33538661834773)) (node (lf 12617996332616565440534) (lf 981886979388473402) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8255135803) (lf 76974940848136) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719730837) (lf 1335340) (lf 108863597101106) (lf 121508719730837)) (node (lf 1531963) (lf 927833887449907240) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 1826879) (lf 1827023) (lf 1827023)) (node (lf 9445859000902036996286) (lf 8707601870102859120652) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13356032135) (lf 3326259) (lf 7748515297854340235284) (lf 13356032135)) (node (lf 8486322024707362447522) (lf 1135043456478969976) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8412670170696942895236) (lf 1008908577555300396) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742763) (lf 12819136548) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892706443) (lf 3514795) (lf 9002902910864219226148) (lf 13892706443)) (node (lf 90673421238059478307651596) (lf 136349106503696) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15101206673) (lf 119858445107246) (lf 15101206673) (lf 15101206673)) (node (lf 112434676543674628493180980) (lf 1099000916973879352) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12282159239) (lf 117658683621400) (lf 846774590507466800) (lf 12282159239)) (node (lf 93091568025198314593222676) (lf 7379454319987958022172) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 67626072694811) (lf 954873077803057216) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727329235005) (lf 747672308155727880) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1826977) (lf 981891932828155950) (lf 7674737348549831868472) (lf 1826977)) (node (lf 9224227824150619963546) (lf 92363272126504) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876647) (lf 860277698176778252) (lf 876647) (lf 876647)) (node (lf 3219847) (lf 882782497342357516) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 3195157) (lf 108861046964236) (lf 1138823)) (node (lf 6509830161) (lf 102265520652346) (lf 134153036005436) (lf 6509830161)) (node (lf 68723570810925) (lf 9150485872852442087464) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 1062972117002059788) (lf 1876069) (lf 1876069))) (node (node (lf 7379454313395251101828) (lf 3195205) (lf 8117315080136474017828) (lf 7379454313395251101828)) (node (lf 12416524455) (lf 7895963147455695224848) (lf 12416524455) (lf 12416524455)) (node (lf 114912455614661) (lf 13825065004) (lf 114912455614661) (lf 114912455614661)) (node (lf 16980484325) (lf 990896932791222314) (lf 16980484325) (lf 16980484325))) (node (node (lf 936828446616682632) (lf 3473785) (lf 1062940778772693030) (lf 936828446616682632)) (node (lf 35737416622097) (lf 4295327768) (lf 35737416622097) (lf 35737416622097)) (node (lf 1744981) (lf 116553870213172) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 14966931530) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111123) (lf 1134996726765027356) (lf 1062952873400696880) (lf 14698111123)) (node (lf 9076653868811560468630) (lf 1134992876326256668) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057693) (lf 138551887888456) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104127525053) (lf 8707691939896383438856) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 2483134469) (lf 3522847) (lf 7674584206371291693076) (lf 2483134469)) (node (lf 29140078338053) (lf 13423108168) (lf 115462680232016) (lf 29140078338053)) (node (lf 1564859) (lf 954858784151683116) (lf 1564859) (lf 1564859)) (node (lf 15369543845) (lf 909832138022010900) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 3440975) (lf 891802890870849572) (lf 13624270987)) (node (lf 102816082649227) (lf 95667175669776) (lf 102816082649227) (lf 102816082649227)) (node (lf 1053955576127045770) (lf 1117010363385823276) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2105581) (lf 1826864) (lf 2105581) (lf 2105581))) (node (node (lf 14161436819) (lf 878294295977984016) (lf 129753513033766) (lf 14161436819)) (node (lf 133603213631667) (lf 109955995041816) (lf 133603213631667) (lf 133603213631667)) (node (lf 117112149942421) (lf 837769590544482358) (lf 117112149942421) (lf 117112149942421)) (node (lf 1693423836756607032) (lf 15839518828) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 121506572230805) (lf 1116999921246863400) (lf 14764703792) (lf 121506572230805)) (node (lf 66524279119897) (lf 116558702215196) (lf 66524279119897) (lf 66524279119897)) (node (lf 9298167940976811344028) (lf 138552693194836) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2105567) (lf 6936642381429482881036) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2617319431) (lf 3457325) (lf 7305712375291212873748) (lf 2617319431)) (node (lf 56628003266567) (lf 1008919577168183374) (lf 56628003266567) (lf 56628003266567)) (node (lf 1630403) (lf 900819985864507436) (lf 1630403) (lf 1630403)) (node (lf 16711999657) (lf 860288694903832612) (lf 16711999657) (lf 16711999657))) (node (node (lf 85771571798148) (lf 3391835) (lf 8707691955289546227748) (lf 85771571798148)) (node (lf 59927477723179) (lf 954842291477413904) (lf 59927477723179) (lf 59927477723179)) (node (lf 1712209) (lf 11677466670) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 1062954527366152242) (lf 16577880243) (lf 16577880243))) (node (node (lf 954848892909928580) (lf 92369915805720) (lf 9002839863767970807850) (lf 954848892909928580)) (node (lf 64324987412501) (lf 123151745286168) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211661586583) (lf 9150485882748046737466) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980598971) (lf 6567707497755597504520) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117414157133615939732) (lf 116561319460908) (lf 129754318340146) (lf 8117414157133615939732)) (node (lf 94905178124558541550665754) (lf 1008898681950535720) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450695200) (lf 860277697908342792) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067521) (lf 765688905688498188) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 40133852209157) (lf 3424567) (lf 108861583835156) (lf 40133852209157)) (node (lf 1384489) (lf 79168327057424) (lf 1384489) (lf 1384489)) (node (lf 47834057990151) (lf 524332) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906726091) (lf 1098983323445657636) (lf 15906726091) (lf 15906726091))) (node (node (lf 1187857) (lf 3309923) (lf 9002947946860493013028) (lf 1187857)) (node (lf 61026049810471) (lf 1008892084880637976) (lf 61026049810471) (lf 61026049810471)) (node (lf 50033618214931) (lf 9150512897748741242926) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104664576213) (lf 945860937725395004) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 31337759285257) (lf 136350381572120) (lf 11945787440) (lf 31337759285257)) (node (lf 65424633258007) (lf 837755296490553372) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003542139091) (lf 1135017065582231616) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672121417788) (lf 765686706665242632) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1826971) (lf 13086752820) (lf 114361557975096) (lf 1826971)) (node (lf 35738222026797) (lf 7379517376979811090472) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892581) (lf 105012756086796) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 990868890009862156) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3293449) (lf 7305739392490930634764) (lf 155653)) (node (lf 1826959) (lf 116561319460916) (lf 129754720993336) (lf 1826959)) (node (lf 68723570860085) (lf 11274813480) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925351) (lf 860290892316508172) (lf 1925351) (lf 1925351))) (node (node (lf 79790579942186610048679940) (lf 3522875) (lf 115458653700116) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 1116971880478343184) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486430125394151096454) (lf 123151745286188) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250155) (lf 1004418176765280294) (lf 16846250155) (lf 16846250155))) (node (node (lf 82209907429036952849072140) (lf 3342701) (lf 8707854084876131860516) (lf 82209907429036952849072140)) (node (lf 131403384971407) (lf 92363272028184) (lf 131403384971407) (lf 131403384971407)) (node (lf 118211795902611) (lf 954863182198259764) (lf 118211795902611) (lf 118211795902611)) (node (lf 9298276040563618513108) (lf 945863686705791044) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10330428900450345582600) (lf 107212853051420) (lf 909828284765110320) (lf 10330428900450345582600)) (node (lf 135802102669491) (lf 963856087935975452) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 15033172032) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067180221) (lf 846751500763267080) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1335435) (lf 3408153) (lf 115458116829196) (lf 1335435)) (node (lf 123156108116112) (lf 109962102112320) (lf 120959433146436) (lf 123156108116112)) (node (lf 12685099164) (lf 119858042454056) (lf 12685099164) (lf 12685099164)) (node (lf 7852564517) (lf 1004393986301149204) (lf 7852564517) (lf 7852564517))) (node (node (lf 1006739467) (lf 3162439) (lf 7231889378995314442276) (lf 1006739467)) (node (lf 12416524425) (lf 819734300642869264) (lf 12416524425) (lf 12416524425)) (node (lf 13490495625) (lf 16643981356) (lf 13490495625) (lf 13490495625)) (node (lf 1958119) (lf 105015708942384) (lf 1958119) (lf 1958119))) (node (node (lf 3422724115) (lf 3375485) (lf 7674674288259443916838) (lf 3422724115)) (node (lf 11215841098488869093392) (lf 117653515894808) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 46734814781461) (lf 954873077803057204) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 14966980688) (lf 16577880279) (lf 16577880279))) (node (node (lf 15944730714125) (lf 107213658423336) (lf 1062957271447273520) (lf 15944730714125)) (node (lf 66524279136309) (lf 9297996768450533867548) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103322218715) (lf 9298113886230101524552) (lf 139103322218715) (lf 139103322218715)) (node (lf 9335178535360133824700) (lf 107761266884616) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 9463472261) (lf 3309861) (lf 93468420816916) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 13825761358) (lf 129756465823826) (lf 88255274414891845003001860)) (node (lf 96716463925156082222497824) (lf 100059182432300) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 2023655) (lf 14966489108) (lf 2023655) (lf 2023655))) (node (node (lf 24740957921293) (lf 3342673) (lf 1062939679261065252) (lf 24740957921293)) (node (lf 1053937981793255562) (lf 9664102416) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 100949364644900102929465358) (lf 819750793317351470) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1990771) (lf 860290894866645042) (lf 1990771) (lf 1990771))) (node (node (lf 46731190542357) (lf 10939924496) (lf 882798990016774186) (lf 46731190542357)) (node (lf 1089973376418857106) (lf 119852807651352) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134704470204565) (lf 1116992771199598646) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303956283577) (lf 5460866824533992112136) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 103914654638229) (lf 13086654508) (lf 1099008059235991600) (lf 103914654638229)) (node (lf 136901614297257) (lf 783718697226567720) (lf 136901614297257) (lf 136901614297257)) (node (lf 794719) (lf 136354072559706) (lf 794719) (lf 794719)) (node (lf 2056383) (lf 6789140486433576091660) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10134560903) (lf 3211569) (lf 7231952420594004721684) (lf 10134560903)) (node (lf 88859811120682653817520134) (lf 1008926174237950042) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953868501719538221060) (lf 1116992771199516716) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2040009) (lf 1004410480049553444) (lf 2040009) (lf 2040009))) (node (node (lf 5301723143) (lf 3244381) (lf 103365099356196) (lf 5301723143)) (node (lf 33538393350157) (lf 109960827043856) (lf 33538393350157) (lf 33538393350157)) (node (lf 1513254010252492816) (lf 1116988373153087534) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2007157) (lf 1004406083345154104) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 107214597963800) (lf 107763548586026) (lf 1237015)) (node (lf 64325255864357) (lf 13825064984) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553853078) (lf 136351925076026) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846119099) (lf 6272631650169745866760) (lf 16846119099) (lf 16846119099))) (node (node (lf 221199) (lf 123156241842220) (lf 8707709980683172020280) (lf 221199)) (node (lf 103916399583387) (lf 95668786282536) (lf 103916399583387) (lf 103916399583387)) (node (lf 1153045214564941984) (lf 882810539452432392) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105597) (lf 7674611223571009454092) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 155659) (lf 3260685) (lf 7231970430594467725324) (lf 155659)) (node (lf 2214830097) (lf 123158389325876) (lf 108864268189756) (lf 2214830097)) (node (lf 35738221977645) (lf 981877083783823400) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990891) (lf 1004411577950584844) (lf 1990891) (lf 1990891))) (node (node (lf 92918464454791) (lf 3408193) (lf 129752305074196) (lf 92918464454791)) (node (lf 31338833158153) (lf 756683905725431824) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453701) (lf 927851479636181036) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792478765) (lf 105014769352746) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 114908697059465) (lf 3277173) (lf 93469628776486) (lf 114908697059465)) (node (lf 1071961176664260750) (lf 1008898681950502936) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120410953375891) (lf 102258876825652) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135041812513980628) (lf 1098986074036666436) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6107127827) (lf 10940022812) (lf 1062950674377408560) (lf 6107127827)) (node (lf 135801968418983) (lf 783712100559470620) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 1117015860944044096) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719037) (lf 1062924286098276360) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 9003074034455920082956) (lf 7158066364012550996100)) (node (lf 417827) (lf 117658683621440) (lf 111063962566726) (lf 417827)) (node (lf 138551150198940) (lf 95661001654316) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876165) (lf 860285395295158292) (lf 1876165) (lf 1876165))) (node (node (lf 5033287691) (lf 3424585) (lf 93469494558756) (lf 5033287691)) (node (lf 32438613270539) (lf 9664036880) (lf 32438613270539) (lf 32438613270539)) (node (lf 50033081278475) (lf 1135020364117164076) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943791) (lf 107764957872176) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403094675) (lf 3383707) (lf 103365233573926) (lf 10403094675)) (node (lf 63225878454323) (lf 819750793317302296) (lf 63225878454323) (lf 63225878454323)) (node (lf 64327672045589) (lf 13825065012) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577650871) (lf 1062964973599031378) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569877) (lf 900812295390167080) (lf 13556596784) (lf 51131384569877)) (node (lf 31339772715033) (lf 1008892084880932892) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103053766813) (lf 117661569302606) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056879) (lf 114358336749576) (lf 1056879) (lf 1056879)))) (node (node (node (lf 10000375941) (lf 3309863) (lf 882786895388868628) (lf 10000375941)) (node (lf 125355399856260) (lf 15033172003) (lf 125355399856260) (lf 125355399856260)) (node (lf 96718788228421268019740704) (lf 426028) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040911015) (lf 1099000914557960212) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321394720907) (lf 3342675) (lf 7305712384087305895972) (lf 86321394720907)) (node (lf 33538393350187) (lf 100065222246416) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912858267791) (lf 954858784151732270) (lf 114912858267791) (lf 114912858267791)) (node (lf 8255332403) (lf 1004411580500721714) (lf 8255332403) (lf 8255332403))) (node (node (lf 83418980840616371656237074) (lf 981874338628845584) (lf 11408900138) (lf 83418980840616371656237074)) (node (lf 31339638579221) (lf 12214255640) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098995421161226388) (lf 900822184887844922) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056315) (lf 6567671468958578475016) (lf 2056315) (lf 2056315))) (node (node (lf 121508719763613) (lf 10939269164) (lf 103366038880306) (lf 121508719763613)) (node (lf 136351858475176) (lf 92363272060968) (lf 136351858475176) (lf 136351858475176)) (node (lf 1843423) (lf 138555109113976) (lf 1843423) (lf 1843423)) (node (lf 1958111) (lf 7674584201973245181964) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13355835527) (lf 3195187) (lf 9002839851673342902292) (lf 13355835527)) (node (lf 127005875314855) (lf 1117015865977405536) (lf 127005875314855) (lf 127005875314855)) (node (lf 1026937276696404162) (lf 12482723884) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1117019166727536808) (lf 1004413778584485924) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 11745239183) (lf 3440993) (lf 8707745998485074772004) (lf 11745239183)) (node (lf 59927477723173) (lf 116557896908816) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027448465) (lf 113261375242286) (lf 14027448465) (lf 14027448465)) (node (lf 68727329169461) (lf 12819300408) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5838921751) (lf 1335320) (lf 129753781469226) (lf 5838921751)) (node (lf 64325524299797) (lf 16912449560) (lf 64325524299797) (lf 64325524299797)) (node (lf 67626206978123) (lf 9150593969139103825978) (lf 67626206978123) (lf 67626206978123)) (node (lf 70926889558125) (lf 90169080578056) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1319063) (lf 138551552344108) (lf 107764488110136) (lf 1319063)) (node (lf 7010609527555859234970) (lf 8264925063722461151272) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876645) (lf 14966390792) (lf 876645) (lf 876645)) (node (lf 2105569) (lf 801717702841729036) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 8707709956493916209164) (lf 1204357)) (node (lf 4362346521) (lf 100066497396790) (lf 115461338054716) (lf 4362346521)) (node (lf 68723839311917) (lf 109962437656616) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990819) (lf 12818939916) (lf 1990819) (lf 1990819))) (node (node (lf 110512261177481) (lf 3522881) (lf 6789149506826970382372) (lf 110512261177481)) (node (lf 92919941079177) (lf 92368640737296) (lf 92919941079177) (lf 92919941079177)) (node (lf 1477224663142154308) (lf 1008916274136809516) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 13429788191944845590572) (lf 945860936517435434) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 114909770817673) (lf 3375481) (lf 936839987327270950) (lf 114909770817673)) (node (lf 26941189365777) (lf 3490021400) (lf 26941189365777) (lf 26941189365777)) (node (lf 8929188018558074372242) (lf 109955995140148) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147495) (lf 1098987173548294214) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550643867) (lf 1008895937198424092) (lf 909830483788398640) (lf 12550643867)) (node (lf 9076653869361651925158) (lf 85766202359836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605853) (lf 119860189937736) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664527069) (lf 6936804508817045258248) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2483101701) (lf 3408159) (lf 6789140490831622602772) (lf 2483101701)) (node (lf 1466531) (lf 136350381572160) (lf 134153707094086) (lf 1466531)) (node (lf 516155) (lf 900815587817930796) (lf 516155) (lf 516155)) (node (lf 15906676901) (lf 1004410478975811604) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476770955) (lf 3244363) (lf 828752495148138532) (lf 11476770955)) (node (lf 90067113590792198824411146) (lf 1008885487811002384) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206509461643) (lf 1135023662652096556) (lf 129206509461643) (lf 129206509461643)) (node (lf 1958125) (lf 115461539381296) (lf 1958125) (lf 1958125))) (node (node (lf 14161207443) (lf 107212047581200) (lf 108862791794726) (lf 14161207443)) (node (lf 92487031319405306755432466) (lf 1116988373152940056) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134705007206611) (lf 15033172020) (lf 134705007206611) (lf 134705007206611)) (node (lf 13872528070710259515448) (lf 14765514844) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 85837127663781805736280084) (lf 1008898686447255592) (lf 14093533232) (lf 85837127663781805736280084)) (node (lf 35737953542169) (lf 7822320292945868685340) (lf 35737953542169) (lf 35737953542169)) (node (lf 139103053717661) (lf 138552290541646) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105595) (lf 134149546344456) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13221666949) (lf 3195179) (lf 1098959680723877908) (lf 13221666949)) (node (lf 56628540153895) (lf 16644595832) (lf 56628540153895) (lf 56628540153895)) (node (lf 614467) (lf 138546787024940) (lf 614467) (lf 614467)) (node (lf 2040039) (lf 105014366699556) (lf 2040039) (lf 2040039))) (node (node (lf 79174300680324) (lf 3424599) (lf 6936804524210208047140) (lf 79174300680324)) (node (lf 24741897609229) (lf 900799095143661584) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297806) (lf 9150404811357684154414) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662547) (lf 1004418177570586674) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525670547) (lf 1116999919636250640) (lf 6936804527508742930474) (lf 117108525670547)) (node (lf 64325524299827) (lf 109955995140120) (lf 64325524299827) (lf 64325524299827)) (node (lf 12618104422856248672278) (lf 1008908577555349562) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599027) (lf 8707493781512778776584) (lf 16980599027) (lf 16980599027))) (node (node (lf 121508719730829) (lf 1597484) (lf 9002902918560800620594) (lf 121508719730829)) (node (lf 33539064487979) (lf 954855485616783400) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843297) (lf 1564767) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 9002749775282748817420) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7305658333200028598407) (lf 3391797) (lf 107762072190996) (lf 7305658333200028598407)) (node (lf 8486285992611741450374) (lf 1135043458626453624) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026937276495052932) (lf 1116994970222805036) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7181262891) (lf 14966620196) (lf 7181262891) (lf 7181262891))) (node (node (lf 11745222791) (lf 3539297) (lf 111061680865316) (lf 11745222791)) (node (lf 1433647) (lf 85764859985944) (lf 1433647) (lf 1433647)) (node (lf 1008921229322158224) (lf 123156980039726) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 112434676557187076642734132) (lf 882810542942093372) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14429642887) (lf 117660831105048) (lf 882803388063301680) (lf 14429642887)) (node (lf 1499191) (lf 783712100156801052) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 963880277192015936) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68726792364093) (lf 6789149491433807593480) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269911) (lf 107214597963828) (lf 108863999754296) (lf 1269911)) (node (lf 9224227823600260169882) (lf 11274715176) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942183) (lf 1004392886252634124) (lf 942183) (lf 942183)) (node (lf 3252619) (lf 891789696731316236) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 8707754992490189996044) (lf 1204359)) (node (lf 6510092321) (lf 107214866481210) (lf 108864805060676) (lf 6510092321)) (node (lf 68723570810909) (lf 9298059825442386935848) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852630117) (lf 1098983321835044876) (lf 7852630117) (lf 7852630117))) (node (node (lf 900812293645844612) (lf 3227973) (lf 765702099828031524) (lf 900812293645844612)) (node (lf 11342766217) (lf 8264898028930557345808) (lf 11342766217) (lf 11342766217)) (node (lf 13490512069) (lf 14227767340) (lf 13490512069) (lf 13490512069)) (node (lf 138554371817700) (lf 1062972119015325738) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 936836693155233932) (lf 3506553) (lf 1098969576328527910) (lf 936836693155233932)) (node (lf 35737416605737) (lf 109955994976280) (lf 35737416605737) (lf 35737416605737)) (node (lf 51132995625029) (lf 117653516058676) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130803) (lf 1062960575552520266) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550627467) (lf 1135014318951071772) (lf 1098981670956531760) (lf 12550627467)) (node (lf 1515577) (lf 100066027552796) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 7896161336625625464904) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345131228) (lf 7674692286165279014920) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630618117) (lf 3178789) (lf 90169885884436) (lf 4630618117)) (node (lf 55528894341157) (lf 13423370312) (lf 120960238452816) (lf 55528894341157)) (node (lf 1564855) (lf 963865983540641836) (lf 1564855) (lf 1564855)) (node (lf 7449927719) (lf 1004413777510744084) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476885643) (lf 3457359) (lf 909817289648767012) (lf 11476885643)) (node (lf 129205167055019) (lf 7822203192758487072784) (lf 129205167055019) (lf 129205167055019)) (node (lf 1053962173196812426) (lf 1135024762163740716) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1941713) (lf 129755190755376) (lf 1941713) (lf 1941713))) (node (node (lf 7748434236364146507923) (lf 89619861700624) (lf 134151559610406) (lf 7748434236364146507923)) (node (lf 133603213598867) (lf 426008) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704470319253) (lf 7822257256844736544822) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130805) (lf 16376127604) (lf 16712130805) (lf 16712130805))) (node (node (lf 103914386186381) (lf 1134999476013858856) (lf 15838576688) (lf 103914386186381)) (node (lf 35737953443865) (lf 117658213859356) (lf 35737953443865) (lf 35737953443865)) (node (lf 1135030266232520860) (lf 119861129461846) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105535) (lf 81373255860236) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4764803079) (lf 3359023) (lf 7674647256766074994708) (lf 4764803079)) (node (lf 56628540137479) (lf 981901280086278228) (lf 56628540137479) (lf 56628540137479)) (node (lf 1663171) (lf 12214255660) (lf 1663171) (lf 1663171)) (node (lf 2040037) (lf 1004403882979688484) (lf 2040037) (lf 2040037))) (node (node (lf 1171471) (lf 3440987) (lf 9002839860469435924516) (lf 1171471)) (node (lf 59926403964941) (lf 963849490866372624) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750412361) (lf 927837185984954414) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846315731) (lf 1062972119552196658) (lf 16846315731) (lf 16846315731))) (node (node (lf 116558702747794) (lf 107213658325016) (lf 7674692304856976687146) (lf 116558702747794)) (node (lf 33538930286629) (lf 136347495432216) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804116066455) (lf 9298059835337991585850) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315739) (lf 7231790284410349322248) (lf 16846315739) (lf 16846315739))) (node (node (lf 8117414157133615939724) (lf 117658683621420) (lf 134152364916786) (lf 8117414157133615939724)) (node (lf 94905178124558541550600218) (lf 1116985074618040360) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106390194929471084095471648) (lf 860285394489851912) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034785) (lf 6789167508031340363788) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 22541666230281) (lf 3522871) (lf 9002902902068126203924) (lf 22541666230281)) (node (lf 26940786663461) (lf 819734300642705424) (lf 26940786663461) (lf 26940786663461)) (node (lf 98531217785703672605851654) (lf 113254932676652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726059) (lf 1099000915631702052) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175837705) (lf 3342691) (lf 115459727441956) (lf 26939175837705)) (node (lf 91277957943850287122169870) (lf 92361929850904) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102158438002440724053245970) (lf 8043735274921919152174) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028069) (lf 1004418178241675324) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10330320810210796666888) (lf 136352529055768) (lf 1098976173398310960) (lf 10330320810210796666888)) (node (lf 65424633159703) (lf 85766202294300) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733373595) (lf 13825065024) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245805) (lf 7231889363602151653384) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1237135) (lf 1335348) (lf 9002947957855609290808) (lf 1237135)) (node (lf 35738222026781) (lf 100066832859176) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925349) (lf 122604942131212) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 1062926485121531916) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 286725) (lf 3326217) (lf 7674674273965792755724) (lf 286725)) (node (lf 8191210140627507527822) (lf 117660831105076) (lf 134152767569976) (lf 8191210140627507527822)) (node (lf 33539064438813) (lf 927833887450071080) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990887) (lf 1004406080392364044) (lf 1990887) (lf 1990887))) (node (node (lf 79791760605864921497911300) (lf 3277117) (lf 8117513229723985657876) (lf 79791760605864921497911300)) (node (lf 31338833174537) (lf 85771570872336) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466154191170060422) (lf 136347495432236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15772246187) (lf 12819152934) (lf 15772246187) (lf 15772246187))) (node (node (lf 82209907429036952849072136) (lf 3285391) (lf 9003074047650059616292) (lf 82209907429036952849072136)) (node (lf 131403384938639) (lf 900812289282998296) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605361361107) (lf 963870381587218484) (lf 133605361361107) (lf 133605361361107)) (node (lf 1135043461982863588) (lf 13154902084) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1269787) (lf 89620667072540) (lf 936849882931986480) (lf 1269787)) (node (lf 101717107859607) (lf 1008892084880769052) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 16643981376) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067049149) (lf 936823494652854280) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1597579) (lf 3424537) (lf 120955675049996) (lf 1597579)) (node (lf 303139) (lf 1335360) (lf 129755526299716) (lf 303139)) (node (lf 16912982202) (lf 123156577386536) (lf 16912982202) (lf 16912982202)) (node (lf 6778560549) (lf 860280997248581652) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885787659) (lf 3211591) (lf 7305676355290286866468) (lf 2885787659)) (node (lf 828755251310133384) (lf 837748699420786704) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14027399305) (lf 16912449580) (lf 14027399305) (lf 14027399305)) (node (lf 1958095) (lf 105015977410608) (lf 1958095) (lf 1958095))) (node (node (lf 5570207763) (lf 3391869) (lf 101166210285606) (lf 5570207763)) (node (lf 1466419) (lf 123151745122328) (lf 1466419) (lf 1466419)) (node (lf 64327135158293) (lf 963880277192015924) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 14094426194) (lf 16577880247) (lf 16577880247))) (node (node (lf 18143888187405) (lf 878301994170105896) (lf 1098986069003108400) (lf 18143888187405)) (node (lf 35737953558569) (lf 900805692213428252) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709890977949) (lf 8265123239698251857992) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872510601273245884) (lf 9002893888271801679880) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 10000343173) (lf 3326245) (lf 801722100888240148) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 14228414548) (lf 134154512400466) (lf 88255274414894044026257412)) (node (lf 96718788228421268288241712) (lf 102258474123308) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892551) (lf 1062954525352886292) (lf 1892551) (lf 1892551))) (node (node (lf 9887580933094851559428) (lf 3162451) (lf 1098968476816900132) (lf 9887580933094851559428)) (node (lf 1053944578863022218) (lf 954842291477315600) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100949364644900102929432590) (lf 837765192095268910) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255348851) (lf 1004406082942500914) (lf 8255348851) (lf 8255348851))) (node (node (lf 29138736029701) (lf 927831143100301328) (lf 891806189405732906) (lf 29138736029701)) (node (lf 8929061901273685835922) (lf 136347495333912) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098999269653364932) (lf 9150485880549023481910) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712114361) (lf 6051162634893771505672) (lf 16712114361) (lf 16712114361))) (node (node (lf 121506840682645) (lf 100066497314860) (lf 6936804531906789441586) (lf 121506840682645)) (node (lf 12416630952) (lf 92362466754600) (lf 12416630952) (lf 12416630952)) (node (lf 778331) (lf 138553095848026) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 6936714439023520940044) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208302727) (lf 3244337) (lf 7674674278363839266836) (lf 11208302727)) (node (lf 100617059377319) (lf 1117012567442522202) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953940559313576148996) (lf 1135007169977434156) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2039977) (lf 891817740586237988) (lf 2039977) (lf 2039977))) (node (node (lf 5301985295) (lf 3318163) (lf 8707709969688055742500) (lf 5301985295)) (node (lf 59927477755949) (lf 7822320286348798918672) (lf 59927477755949) (lf 59927477755949)) (node (lf 14027448521) (lf 1135002771931004974) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867093) (lf 882810542673657912) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1677910035) (lf 10939269144) (lf 108863060230186) (lf 1677910035)) (node (lf 64325255864341) (lf 14630469656) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 138550948364346) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 738665108900970504) (lf 2072701) (lf 2072701))) (node (node (lf 188431) (lf 136350381572140) (lf 9002857885863061717048) (lf 188431)) (node (lf 138001394393259) (lf 7600842277067709333544) (lf 138001394393259) (lf 138001394393259)) (node (lf 9445746397716005126304) (lf 1004410478170505224) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17249050849) (lf 93467883945996) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293453) (lf 7305757406889440149516) (lf 77978150488493595035746308)) (node (lf 4362346525) (lf 138549404860468) (lf 8707755018878469062716) (lf 4362346525)) (node (lf 35738221977629) (lf 1008898681950699560) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925315) (lf 1004413776973873164) (lf 1925315) (lf 1925315))) (node (node (lf 110510650499207) (lf 3440961) (lf 134150351650836) (lf 110510650499207)) (node (lf 31339370061833) (lf 6715371526736136437776) (lf 31339370061833) (lf 31339370061833)) (node (lf 40136939708425) (lf 954873077803057196) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429788191944845590572) (lf 860285396771553322) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 88520417976457) (lf 3309941) (lf 801731996492890150) (lf 88520417976457)) (node (lf 1071961176664227982) (lf 1116985074618007576) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605092909203) (lf 12482723892) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982748884) (lf 1004418178912763974) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 6107389979) (lf 13087506460) (lf 1098979471933243440) (lf 6107389979)) (node (lf 135801968418967) (lf 95667980976156) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332555816989) (lf 1135030259721961536) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224653533) (lf 1098953083654111240) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1089541) (lf 3473693) (lf 6272631656766815633428) (lf 1089541)) (node (lf 1351843) (lf 119857706909760) (lf 114362497499206) (lf 1351843)) (node (lf 16912982172) (lf 819750793317302316) (lf 16912982172) (lf 16912982172)) (node (lf 1876133) (lf 860288693830090772) (lf 1876133) (lf 1876133))) (node (node (lf 5033517067) (lf 3457353) (lf 8707628904894762926116) (lf 5033517067)) (node (lf 58827831877675) (lf 927820693310373904) (lf 58827831877675) (lf 58827831877675)) (node (lf 12175328513094792527882) (lf 981901273039798316) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911055) (lf 108864469516336) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 3473791) (lf 8707709970787567370278) (lf 12013707411)) (node (lf 32439284424723) (lf 95661806960664) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327135043605) (lf 14227767348) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150697582724241866934) (lf 1062972121699680338) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51131384569869) (lf 11275624488) (lf 1062960569982206000) (lf 51131384569869)) (node (lf 66524279136297) (lf 1116978477548437532) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103322218709) (lf 119860592590926) (lf 139103322218709) (lf 139103322218709)) (node (lf 1007735) (lf 115457848393736) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11074117765) (lf 3326247) (lf 9932505108) (lf 11074117765)) (node (lf 1368103) (lf 15033720928) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 113254932578348) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 1004393987374891044) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321394720901) (lf 3424597) (lf 7674647265562168016932) (lf 86321394720901)) (node (lf 26941055131661) (lf 9150404794865009737744) (lf 26941055131661) (lf 26941055131661)) (node (lf 113813078204559) (lf 1135002771930906670) (lf 113813078204559) (lf 113813078204559)) (node (lf 7718199347) (lf 909832140035276850) (lf 7718199347) (lf 7718199347))) (node (node (lf 83418980840614172431630340) (lf 1008895936393117712) (lf 1062942977795948586) (lf 83418980840614172431630340)) (node (lf 64325255864371) (lf 954863182198259736) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002017000365523092) (lf 12482773050) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389615707) (lf 6789032397843495747592) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914386137229) (lf 13086752812) (lf 9002857882564526833714) (lf 103914386137229)) (node (lf 136351858475176) (lf 900812289283031080) (lf 136351858475176) (lf 136351858475176)) (node (lf 1827035) (lf 8265123247394833252438) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 90169349013516) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208417415) (lf 3277107) (lf 103364025614356) (lf 11208417415)) (node (lf 100617059360903) (lf 1135030262339436640) (lf 100617059360903) (lf 100617059360903)) (node (lf 954873085387358340) (lf 954865381221548076) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1925227) (lf 945860936114782244) (lf 1925227) (lf 1925227))) (node (node (lf 13892722831) (lf 3473761) (lf 9002893903664964468772) (lf 13892722831)) (node (lf 59926403915789) (lf 117657408552976) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206729) (lf 116559910174766) (lf 15101206729) (lf 15101206729)) (node (lf 112434676557187077582258228) (lf 14966784056) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 12282159251) (lf 1597464) (lf 134151828045866) (lf 12282159251)) (node (lf 64324987297813) (lf 756690502258327580) (lf 64324987297813) (lf 64324987297813)) (node (lf 51133398212635) (lf 13422362688) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727329366109) (lf 8117306057544056471560) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319055) (lf 11678277678) (lf 8707746009480191049784) (lf 1319055)) (node (lf 9224227824150620029098) (lf 9150368779262130241576) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942181) (lf 860268902083624972) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 828739301008605196) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3490065) (lf 107761535320076) (lf 1335429)) (node (lf 6509830169) (lf 1135007172595253302) (lf 120958896275516) (lf 6509830169)) (node (lf 68723839311901) (lf 7822320299542938452008) (lf 68723839311901) (lf 68723839311901)) (node (lf 1597603) (lf 14966423564) (lf 1597603) (lf 1597603))) (node (node (lf 756683911430455428) (lf 3547567) (lf 6936723459416915230756) (lf 756683911430455428)) (node (lf 11342766245) (lf 7600815242275805528080) (lf 11342766245) (lf 11342766245)) (node (lf 12101424440460528091144) (lf 1117002666804314156) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1639378441399468076) (lf 1004418177033715754) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 720655664502898824) (lf 3424633) (lf 11140464678) (lf 720655664502898824)) (node (lf 35737416622121) (lf 100059182366744) (lf 35737416622121) (lf 35737416622121)) (node (lf 8929206032956583854226) (lf 524340) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147479) (lf 1004418179181199434) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698127515) (lf 1008913529384468508) (lf 936852081955274800) (lf 14698127515)) (node (lf 9076653869361651925142) (lf 10469408796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057749) (lf 123158724870216) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664527037) (lf 7674674271766769500168) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 6936714443421567451156) (lf 4630585349)) (node (lf 1351717) (lf 136352529055808) (lf 114362765934666) (lf 1351717)) (node (lf 516151) (lf 11677319212) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 891817739512496148) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624254603) (lf 3342667) (lf 846766893926055972) (lf 13624254603)) (node (lf 90068884478223274941366282) (lf 1116971880478507024) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053962173398212802) (lf 981902372551442476) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040960209) (lf 122609640030256) (lf 16040960209) (lf 16040960209))) (node (node (lf 12013756563) (lf 734172510832263184) (lf 114360350015526) (lf 12013756563)) (node (lf 92487031319406406267060242) (lf 100059182432280) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 121510330785941) (lf 16643981364) (lf 121510330785941) (lf 121510330785941)) (node (lf 1693419988264583224) (lf 14967079004) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 85837127663781805736280076) (lf 1008913530189774888) (lf 990907372917112880) (lf 85837127663781805736280076)) (node (lf 66524816023605) (lf 9298059818845317169180) (lf 66524816023605) (lf 66524816023605)) (node (lf 1135030266232520916) (lf 119860995244116) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105591) (lf 6051198665889813790732) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221798021) (lf 3309867) (lf 6789203541226405904404) (lf 13221798021)) (node (lf 30239724199943) (lf 16912769148) (lf 30239724199943) (lf 30239724199943)) (node (lf 680003) (lf 837769590141796396) (lf 680003) (lf 680003)) (node (lf 1892553) (lf 860285396368900132) (lf 1892553) (lf 1892553))) (node (node (lf 85771571798154) (lf 3490135) (lf 7674674287159932289060) (lf 85771571798154)) (node (lf 59926403964965) (lf 9664200720) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125265038) (lf 7822257252446690033710) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662515) (lf 12819251250) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108525670533) (lf 1134996725959720976) (lf 101166478721066) (lf 117108525670533)) (node (lf 29140480991253) (lf 524312) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856248573974) (lf 1116994970222854202) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599019) (lf 9002641686692668473352) (lf 16980599019) (lf 16980599019))) (node (node (lf 6936696433977169445004) (lf 113260637044780) (lf 114361155321906) (lf 6936696433977169445004)) (node (lf 32439015923739) (lf 963862685005742120) (lf 32439015923739) (lf 32439015923739)) (node (lf 12987084341976450695248) (lf 860268901815189512) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658067577) (lf 6936723446222775697420) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1122313) (lf 3424565) (lf 8117450179329202356244) (lf 1122313)) (node (lf 8486322021408760414342) (lf 756683904919994384) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 1135009369000722476) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 990896932388569124) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892706439) (lf 3162467) (lf 114360215797796) (lf 13892706439)) (node (lf 26941189349415) (lf 85766202163224) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728595) (lf 136351119769646) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 1004410481660166204) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429905047) (lf 123156241842200) (lf 891810587452260400) (lf 14429905047)) (node (lf 31339772796967) (lf 85765396987932) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 1008916274136809536) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419772) (lf 91268592222216) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1269903) (lf 102265520603188) (lf 8707755016679445807160) (lf 1269903)) (node (lf 1548349) (lf 954855485616848936) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 860280996711710732) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 936825693676109836) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3293461) (lf 111060070252556) (lf 1335431)) (node (lf 10805813393) (lf 12483584058) (lf 111063828348996) (lf 10805813393)) (node (lf 68723570745373) (lf 113260972589096) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693637) (lf 1099000914021089292) (lf 7315693637) (lf 7315693637))) (node (node (lf 900812294115631238) (lf 3260741) (lf 6567806592340562624548) (lf 900812294115631238)) (node (lf 101716168319113) (lf 9150341744470226436112) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027399367) (lf 14362001452) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 1098983323848310826) (lf 1957999) (lf 1957999))) (node (node (lf 936836693155233928) (lf 3539321) (lf 6789203551122010554406) (lf 936836693155233928)) (node (lf 26941055115281) (lf 360472) (lf 26941055115281) (lf 26941055115281)) (node (lf 64327672045651) (lf 136347495432244) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130791) (lf 1062972121162809418) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111115) (lf 92369915838504) (lf 936856480001851440) (lf 14698111115)) (node (lf 35737953558581) (lf 837755296893321244) (lf 35737953558581) (lf 35737953558581)) (node (lf 12839492372788973043740) (lf 8043735289215570313288) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445872513900345131196) (lf 103363220307976) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2483200005) (lf 3195173) (lf 9002749779680795328532) (lf 2483200005)) (node (lf 88253503491431971867082756) (lf 963880282359513160) (lf 129756331606096) (lf 88253503491431971867082756)) (node (lf 1564847) (lf 1008901980485435436) (lf 1564847) (lf 1564847)) (node (lf 7986798631) (lf 945860935041040404) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624369291) (lf 3490127) (lf 936838887815643172) (lf 13624369291)) (node (lf 129205167022219) (lf 819734300642934800) (lf 129205167022219) (lf 129205167022219)) (node (lf 8634058124478159274122) (lf 1117015860944044076) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248919761) (lf 134153237332016) (lf 17248919761) (lf 17248919761))) (node (node (lf 1220629) (lf 89619861766160) (lf 801734195516145706) (lf 1220629)) (node (lf 837769598262853778) (lf 113254932578328) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134705007206597) (lf 900819985864589366) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775554745) (lf 16376389748) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 121506572230797) (lf 95668450738220) (lf 16375513136) (lf 121506572230797)) (node (lf 66524816023593) (lf 119857237147676) (lf 66524816023593) (lf 66524816023593)) (node (lf 1135028616763703452) (lf 123159664394326) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056439) (lf 8707529812508821061644) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2617368583) (lf 3408175) (lf 97866467393556) (lf 2617368583)) (node (lf 88858040197222780681601030) (lf 1008922877850550356) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728707) (lf 927841584031383596) (lf 1728707) (lf 1728707)) (node (lf 1876169) (lf 860290893927120932) (lf 1876169) (lf 1876169))) (node (node (lf 3154255887) (lf 3490139) (lf 7305757420083579682852) (lf 3154255887)) (node (lf 33538393350181) (lf 981863889644290064) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523123217) (lf 954858784151830574) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846315699) (lf 1098983324385181746) (lf 16846315699) (lf 16846315699))) (node (node (lf 116558232961156) (lf 10939105304) (lf 103365502009386) (lf 116558232961156)) (node (lf 33538930286613) (lf 13422362648) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108007568553951430) (lf 113262180548666) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315707) (lf 7748299118475156291592) (lf 16846315707) (lf 16846315707))) (node (node (lf 270363) (lf 117660831105068) (lf 7231970454783723536440) (lf 270363)) (node (lf 103916399648939) (lf 1134999473395957800) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450596896) (lf 1004400582565707784) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658034753) (lf 6936741460621285212172) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 40133852274697) (lf 3359035) (lf 111060607123476) (lf 40133852274697)) (node (lf 31338833174565) (lf 79169132363792) (lf 31338833174565) (lf 31338833174565)) (node (lf 98531217821732469624815622) (lf 116553870213164) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943819) (lf 1004396186532397094) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361882121) (lf 3178861) (lf 120957285662756) (lf 44531361882121)) (node (lf 91277957943850287122137102) (lf 783718697226534936) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102158438020455122562727954) (lf 9150593962542034059310) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028053) (lf 12819333180) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10330428900450345598996) (lf 138549404860440) (lf 846777889042399280) (lf 10330428900450345598996)) (node (lf 93696104730989123407855638) (lf 900805692213264412) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 14227767360) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245789) (lf 93467615510536) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1564823) (lf 1597492) (lf 115461069619256) (lf 1564823)) (node (lf 68723839311931) (lf 7822239234749645635624) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990885) (lf 860285394758287372) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 1098955282677366796) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3178765) (lf 101164465455116) (lf 90119)) (node (lf 1318945) (lf 119859854393396) (lf 107764756545596) (lf 1318945)) (node (lf 68723570860077) (lf 954855485616947240) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892547) (lf 882810539720867852) (lf 1892547) (lf 1892547))) (node (node (lf 79791760605869319544422404) (lf 3350935) (lf 9002956945263654748180) (lf 79791760605869319544422404)) (node (lf 31339370061861) (lf 756683905188560912) (lf 31339370061861) (lf 31339370061861)) (node (lf 8486466157489704943750) (lf 138546787123244) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224444023324234301610) (lf 14966636582) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79724190736521) (lf 3482023) (lf 765703199339659302) (lf 79724190736521)) (node (lf 855780147877691534) (lf 11274616856) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133604958691475) (lf 1116992771199516724) (lf 133604958691475) (lf 133604958691475)) (node (lf 1135043461982863572) (lf 14966882372) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 3959660571) (lf 107212853116956) (lf 945857082320945200) (lf 3959660571)) (node (lf 135802102669479) (lf 1116978477548273692) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 16912449600) (lf 1810525) (lf 1810525)) (node (lf 141304224719085) (lf 9127198728) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1335443) (lf 3490073) (lf 129751768203276) (lf 1335443)) (node (lf 319523) (lf 1597504) (lf 134153572876356) (lf 319523)) (node (lf 138551150198940) (lf 136350717116456) (lf 138551150198940) (lf 138551150198940)) (node (lf 1941733) (lf 105013292957716) (lf 1941733) (lf 1941733))) (node (node (lf 5033271307) (lf 3227975) (lf 7453250307880231714852) (lf 5033271307)) (node (lf 1400875) (lf 79169132527632) (lf 1400875) (lf 1400875)) (node (lf 936859236700815496) (lf 1008919572671741996) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1958063) (lf 103360468844592) (lf 1958063) (lf 1958063))) (node (node (lf 5570453523) (lf 3416479) (lf 9002839861568947552294) (lf 5570453523)) (node (lf 32439284441139) (lf 136347495268376) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045637) (lf 1008916274136809524) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781975) (lf 14966997074) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537050976269) (lf 92369916002344) (lf 13288128560) (lf 33537050976269)) (node (lf 35737953558553) (lf 10469507100) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103053766869) (lf 9298276015816687157320) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056891) (lf 108860778528776) (lf 1056891) (lf 1056891)))) (node (node (node (lf 11074084997) (lf 3162407) (lf 828743699055116308) (lf 11074084997)) (node (lf 125355601207458) (lf 14228676692) (lf 134155183489116) (lf 125355601207458)) (node (lf 96718788228421268288241696) (lf 4295393324) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892519) (lf 1062972117538930708) (lf 1892519) (lf 1892519))) (node (node (lf 9887652990688889487364) (lf 3227987) (lf 6789203550022498926628) (lf 9887652990688889487364)) (node (lf 8633913991695749628042) (lf 819734301314039824) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912858300615) (lf 95661807009838) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852679251) (lf 882810542271004722) (lf 7852679251) (lf 7852679251))) (node (node (lf 46732801155093) (lf 963859940119330832) (lf 909820588183650346) (lf 46732801155093)) (node (lf 33538930286643) (lf 100059853537304) (lf 33538930286643) (lf 33538930286643)) (node (lf 990909030104334484) (lf 123157516910646) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17249018041) (lf 6272523563778688778248) (lf 17249018041) (lf 17249018041))) (node (node (lf 103914654638221) (lf 107214597963820) (lf 101167015591986) (lf 103914654638221)) (node (lf 136351858475176) (lf 819747494782402600) (lf 136351858475176) (lf 136351858475176)) (node (lf 778327) (lf 136354475212896) (lf 778327) (lf 778327)) (node (lf 2023647) (lf 7231862344203410636812) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13355786375) (lf 3326257) (lf 7748461254658811691028) (lf 13355786375)) (node (lf 127005338443943) (lf 1135026963804553306) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681115941660810297348) (lf 102258876825644) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1646761) (lf 1004411579561197604) (lf 1646761) (lf 1646761))) (node (node (lf 9731956875) (lf 3375457) (lf 9002857874867945439268) (lf 9731956875)) (node (lf 59926672416781) (lf 9150485859658302554128) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912858284177) (lf 109962840309806) (lf 114912858284177) (lf 114912858284177)) (node (lf 68727597867061) (lf 945860937456959544) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3691192343) (lf 13086752792) (lf 114360618450986) (lf 3691192343)) (node (lf 33538661720085) (lf 15033171992) (lf 33538661720085) (lf 33538661720085)) (node (lf 1794139) (lf 9150512904345811009594) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 6567779555349635563528) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86441664369572614215221262) (lf 136352529055788) (lf 7674728341350577111096) (lf 86441664369572614215221262)) (node (lf 138001260109995) (lf 7822203205952626606120) (lf 138001260109995) (lf 138001260109995)) (node (lf 1153045214564843680) (lf 945860934235734024) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2105593) (lf 8707628891700623392780) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1106053) (lf 3326221) (lf 7674692288364302270476) (lf 1106053)) (node (lf 6509830173) (lf 138546787147828) (lf 111063291478076) (lf 6509830173)) (node (lf 68723839311925) (lf 1116985074618204200) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925283) (lf 945860934504169484) (lf 1925283) (lf 1925283))) (node (node (lf 92918464454789) (lf 3473729) (lf 9003001981259928535060) (lf 92918464454789)) (node (lf 10920724715757726105608) (lf 756683906530738192) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 44535120453641) (lf 963880277192015916) (lf 44535120453641) (lf 44535120453641)) (node (lf 1639370194860933164) (lf 1004400584847409194) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 114908697043081) (lf 3342709) (lf 828753594659766310) (lf 114908697043081)) (node (lf 26941189365801) (lf 1134999473395925016) (lf 26941189365801) (lf 26941189365801)) (node (lf 8929206034056162730178) (lf 954865381221548084) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2023543) (lf 13289119814) (lf 2023543) (lf 2023543))) (node (node (lf 10537361555) (lf 927831143905607708) (lf 882808885621522480) (lf 10537361555)) (node (lf 135801968320663) (lf 819740897712701468) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718605909) (lf 113263120072776) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224653501) (lf 97865662087176) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 872488965) (lf 3490077) (lf 738671705970737172) (lf 872488965)) (node (lf 1368227) (lf 119859854393408) (lf 115462009143366) (lf 1368227)) (node (lf 1564735) (lf 837765192095219756) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 860290892853379092) (lf 16443613413) (lf 16443613413))) (node (node (lf 9597722763) (lf 3162443) (lf 9002776810074652622884) (lf 9597722763)) (node (lf 32438747488267) (lf 954842291477250064) (lf 32438747488267) (lf 32438747488267)) (node (lf 12175328519691862294538) (lf 1008922871206674476) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911023) (lf 122608834625584) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 3506559) (lf 9002857875967457067046) (lf 14161191059)) (node (lf 63225878470707) (lf 900815587817930776) (lf 63225878470707) (lf 63225878470707)) (node (lf 12544308438262509879316) (lf 14362001460) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2039929) (lf 1098993770618060882) (lf 2039929) (lf 2039929))) (node (node (lf 85835946946058649289785356) (lf 13087604776) (lf 13959299120) (lf 85835946946058649289785356)) (node (lf 66524279136281) (lf 1134992876326354972) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709890928797) (lf 123159127523406) (lf 123709890928797) (lf 123709890928797)) (node (lf 974959) (lf 9002956938666584981512) (lf 974959) (lf 974959)))) (node (node (node (lf 13221601413) (lf 3424553) (lf 990873288056373268) (lf 13221601413)) (node (lf 30239724216359) (lf 15033172035) (lf 30239724216359) (lf 30239724216359)) (node (lf 565315) (lf 116553870114860) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 860280998322323492) (lf 16577781927) (lf 16577781927))) (node (node (lf 702640716170477700) (lf 3359063) (lf 97867541135396) (lf 702640716170477700)) (node (lf 59926672416811) (lf 837748699823554576) (lf 59926672416811) (lf 59926672416811)) (node (lf 8781650092566125297862) (lf 100067235512366) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577896691) (lf 1004413779524010034) (lf 16577896691) (lf 16577896691))) (node (node (lf 83418980840616371454885892) (lf 1008913528579162128) (lf 6789203553321033809962) (lf 83418980840616371454885892)) (node (lf 33538661834789) (lf 1116992771199516696) (lf 33538661834789) (lf 33538661834789)) (node (lf 1098999269653250196) (lf 954865381221597242) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8389615675) (lf 6936606350433440595976) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572181645) (lf 109962102112300) (lf 107764085456946) (lf 121506572181645)) (node (lf 16644513960) (lf 11274649640) (lf 16644513960) (lf 16644513960)) (node (lf 1827031) (lf 105012756471820) (lf 1827031) (lf 1827031)) (node (lf 1827007) (lf 8117306059743079727116) (lf 1827007) (lf 1827007)))) (node (node (node (lf 13355901063) (lf 3309875) (lf 9002857866071852417044) (lf 13355901063)) (node (lf 6715398561535624495238) (lf 1135030264486920288) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1026930679425286276) (lf 981886979388424236) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742795) (lf 1004418176631062564) (lf 7315742795) (lf 7315742795))) (node (node (lf 11745222795) (lf 3490145) (lf 108862657576996) (lf 11745222795)) (node (lf 59927477723149) (lf 123154966773776) (lf 59927477723149) (lf 59927477723149)) (node (lf 14027399313) (lf 117659421818926) (lf 14027399313) (lf 14027399313)) (node (lf 112434528969722038816768052) (lf 1098983324787834936) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14429642899) (lf 113262784528408) (lf 828760191729549360) (lf 14429642899)) (node (lf 93091568025198314593337364) (lf 756690503600504860) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 67626072694859) (lf 927851479636181056) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366077) (lf 9002749773083725561864) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1564833) (lf 13087653934) (lf 9002893914660080746552) (lf 1564833)) (node (lf 9224227824150620029082) (lf 9297942731852075089960) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 827427) (lf 1004384090159480844) (lf 827427) (lf 827427)) (node (lf 3187075) (lf 846753699786522636) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 8707745985290935238668) (lf 1597573)) (node (lf 4362346513) (lf 1135014320695902262) (lf 129754989428796) (lf 4362346513)) (node (lf 33538661785629) (lf 8265042157312772997160) (lf 33538661785629) (lf 33538661785629)) (node (lf 8929278100447367282850) (lf 1062954524816015372) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900799099506311300) (lf 3178821) (lf 91270471270436) (lf 900799099506311300)) (node (lf 101716168335497) (lf 7822176171160722800656) (lf 101716168335497) (lf 101716168335497)) (node (lf 1477224663142154248) (lf 1135017065582231596) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16980484331) (lf 12819185706) (lf 16980484331) (lf 16980484331))) (node (node (lf 7674566190327676371080) (lf 3449251) (lf 990883183661023270) (lf 7674566190327676371080)) (node (lf 26941189333009) (lf 102258474057752) (lf 26941189333009) (lf 26941189333009)) (node (lf 8929206034056095482002) (lf 113254932676660) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 13557555274) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627475) (lf 1116999920441557020) (lf 12616958000) (lf 12550627475)) (node (lf 9076653869361651826838) (lf 954848888547082268) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555767837) (lf 136352864600136) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664395965) (lf 101164197019656) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1409392645) (lf 3490079) (lf 7305649324896429572116) (lf 1409392645)) (node (lf 29140078370853) (lf 138549404860480) (lf 134153975529546) (lf 29140078370853)) (node (lf 516143) (lf 927837185984806956) (lf 516143) (lf 516143)) (node (lf 16443547813) (lf 1004411578487455764) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 3359055) (lf 882795691481890852) (lf 11476787339)) (node (lf 90068884532266470469812234) (lf 783705504295010320) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 981897982089117834) (lf 1008923970718318636) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1958097) (lf 1564720) (lf 1958097) (lf 1958097))) (node (node (lf 14161240211) (lf 756694357259911184) (lf 115459861659686) (lf 14161240211)) (node (lf 102816619585683) (lf 4295393304) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470319301) (lf 16912449588) (lf 134704470319301) (lf 134704470319301)) (node (lf 1693423836756623416) (lf 15839256684) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 86322065875085) (lf 1116985077504344104) (lf 1098993765584617520) (lf 86322065875085)) (node (lf 31339638497305) (lf 113260167282716) (lf 31339638497305) (lf 31339638497305)) (node (lf 1008927827197329564) (lf 123159530176596) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105583) (lf 666609713886167052) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1105927) (lf 3375405) (lf 6936777493816350752788) (lf 1105927)) (node (lf 56628540203047) (lf 16913031292) (lf 56628540203047) (lf 56628540203047)) (node (lf 1614019) (lf 100059853537324) (lf 1614019) (lf 1614019)) (node (lf 1892521) (lf 1004400584444756004) (lf 1892521) (lf 1892521))) (node (node (lf 85771370446980) (lf 3359067) (lf 101166076067876) (lf 85771370446980)) (node (lf 33538124898317) (lf 927820693310537744) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092016033906830) (lf 900815587818078254) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 14966734898) (lf 16577880275) (lf 16577880275))) (node (node (lf 85771907383428) (lf 107212852920344) (lf 8707691958588081111082) (lf 85771907383428)) (node (lf 64324987412517) (lf 116553870213144) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164807) (lf 1135009369000771642) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599003) (lf 6051198663690790535176) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117288054694580748428) (lf 116559171977260) (lf 9002947954557074407474) (lf 8117288054694580748428)) (node (lf 67623924949035) (lf 981877083783659560) (lf 67623924949035) (lf 67623924949035)) (node (lf 12986944728738600452128) (lf 1004384089891045384) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8658067553) (lf 91268860657676) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13745036271621) (lf 3359031) (lf 9002893894868871446548) (lf 13745036271621)) (node (lf 8486322024707295297670) (lf 79167790186512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47834058006599) (lf 109955995140140) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846266603) (lf 1062972118612672548) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892968591) (lf 3260771) (lf 8707800041680603316260) (lf 13892968591)) (node (lf 25841409253391) (lf 10469212184) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033618231379) (lf 138550143057966) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641320661) (lf 1004413780195098684) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 963870385950048390) (lf 123158389325848) (lf 936846584397054000) (lf 963870385950048390)) (node (lf 30239992635415) (lf 819740897712635932) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439179) (lf 1117002666804314176) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658288700) (lf 8117315064743311228936) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1564827) (lf 10939269172) (lf 111063023042616) (lf 1564827)) (node (lf 35738222026805) (lf 819747495453573160) (lf 35738222026805) (lf 35738222026805)) (node (lf 106994141370981130044981282) (lf 1004396184787566604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 9395634188) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597575) (lf 3326229) (lf 114358605185036) (lf 1597575)) (node (lf 15100813469) (lf 1008908582051905594) (lf 114362363281476) (lf 15100813469)) (node (lf 95509714816837451367415836) (lf 116559507521576) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7315693605) (lf 860277698713649172) (lf 7315693605) (lf 7315693605))) (node (node (lf 900812294115631236) (lf 3293509) (lf 6789167521225479897124) (lf 900812294115631236)) (node (lf 12416524453) (lf 783705503087034384) (lf 12416524453) (lf 12416524453)) (node (lf 13490512009) (lf 14630469676) (lf 13490512009) (lf 13490512009)) (node (lf 7449731119) (lf 105015306240048) (lf 7449731119) (lf 7449731119))) (node (node (lf 936836693155217544) (lf 3187075) (lf 6936777503711955402790) (lf 936836693155217544)) (node (lf 35737416605713) (lf 113254932512792) (lf 35737416605713) (lf 35737416605713)) (node (lf 51132995624981) (lf 138546787123252) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130775) (lf 1099000918181838922) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698373275) (lf 107213658357800) (lf 13153894448) (lf 14698373275)) (node (lf 31339772813353) (lf 7379535384781250838556) (lf 31339772813353) (lf 31339772813353)) (node (lf 12839492374438441811996) (lf 8265096218100487585864) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9445872513900345000124) (lf 8707709954294892953608) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630683653) (lf 3227941) (lf 6936723450620822208532) (lf 4630683653)) (node (lf 88255274414894044227608610) (lf 1008916278633300040) (lf 134154378182736) (lf 88255274414894044227608610)) (node (lf 35738222010417) (lf 1116988373152940076) (lf 35738222010417) (lf 35738222010417)) (node (lf 6912794663) (lf 1004418175557320724) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624500363) (lf 3211601) (lf 11006246948) (lf 13624500363)) (node (lf 837765199679471754) (lf 79169132593168) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695823) (lf 1135030259721961516) (lf 1695823) (lf 1695823)) (node (lf 2105553) (lf 860288695843356722) (lf 2105553) (lf 2105553))) (node (node (lf 29138736029715) (lf 837759150552727568) (lf 828755793683021866) (lf 29138736029715)) (node (lf 1089973376620322978) (lf 116553870114840) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510330671253) (lf 12214337590) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130745) (lf 1099008064269221996) (lf 16712130745) (lf 16712130745))) (node (node (lf 121508719730843) (lf 107214061027372) (lf 1062970465587003440) (lf 121508719730843)) (node (lf 66524816023577) (lf 123155772080156) (lf 66524816023577) (lf 66524816023577)) (node (lf 1135030266232471708) (lf 138552827412566) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2056431) (lf 6272631652368769122316) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4765048839) (lf 3457327) (lf 9002812830075578630164) (lf 4765048839)) (node (lf 88859811120685952419553314) (lf 1135023667417153620) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1613893) (lf 954863182198259756) (lf 1613893) (lf 1613893)) (node (lf 1876137) (lf 1004406082002976804) (lf 1876137) (lf 1876137))) (node (node (lf 5301739535) (lf 3539291) (lf 7453331372673524531236) (lf 5301739535)) (node (lf 26941055082509) (lf 1008885487811166224) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412305) (lf 963865983540789294) (lf 53331750412305) (lf 53331750412305)) (node (lf 16309182643) (lf 1099000916571226162) (lf 16309182643) (lf 16309182643))) (node (node (lf 954848892909928580) (lf 13086588952) (lf 8707709972986590625834) (lf 954848892909928580)) (node (lf 64325524332597) (lf 954873077803057176) (lf 64325524332597) (lf 64325524332597)) (node (lf 999917328870719638) (lf 117660227125306) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250203) (lf 81372987424776) (lf 16846250203) (lf 16846250203))) (node (node (lf 270359) (lf 119857706909740) (lf 7674692312553558081592) (lf 270359)) (node (lf 103916399648923) (lf 783718698434543656) (lf 103916399648923) (lf 103916399648923)) (node (lf 1153045214564942032) (lf 860288693024784392) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 8657838145) (lf 7231889365801174908940) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 40134926016521) (lf 3391803) (lf 114359142055956) (lf 40134926016521)) (node (lf 22542605918217) (lf 900799095143333904) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466157489772093634) (lf 117653516058668) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943787) (lf 1004411579695415334) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398541) (lf 3244397) (lf 129753378816036) (lf 44533509398541)) (node (lf 96218744414351) (lf 92362466721816) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953392339) (lf 837769590141796404) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641205973) (lf 14966816828) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10330428896601853558792) (lf 138551552344088) (lf 882806686598234160) (lf 10330428896601853558792)) (node (lf 93696104730989123407757334) (lf 10469343260) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 14362001472) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245757) (lf 801715503818473480) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1826967) (lf 113260637044788) (lf 9002956965054864048184) (lf 1826967)) (node (lf 33539064504365) (lf 9150404808059149271080) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876163) (lf 1004400582834143244) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 6936804511016068513804) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p32373 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d165a28f8101fa3fb25a2c0ff02023d3259ad265166a2d1468083bf1a0d2d161d383af1a392cd69328b45166a0ea459b533b88721b4436a83f2a67300ec9995337845202b415b532f845a4cba99ac7070da6151a999c61d08d1214630e8671089e08a4052803b056e2144234489f91ca227a40ec8e510394cc61e086eea65f0134125532d8c5e1e54382532b889e06a495a92d32653228440fc887103d4c9e02a9284a4d3194493453258c4e191c98253238fb2111a990c8c9107548a608f8816a1db4c143f087d09f0b08847c247478e7e1d1c3e84869815a0ad208fc91f10d1046608f81ed023109261168051049143ae87586230c3e48a2875d0eb0c3643b298fc1390a2d0df621a837ca63b200444c531b8c5a4a1297cc43125f14c6601a8464a62f116403580f7090d4c561c09268a62718b4988c04d25094c3e05a84b6a61b173c939802b031e0812985c88910b724ac42d53098b86176c0d8930791d220ae493882aa60b1d543a98616a6072dfc2c68c9e9f0b03ac08e40d9a17a444c13f8f8481ab035400880d884e708bc1395301816a12e2934c22f24d1134e2e880f709a54bfe05a84baa5fb1d6c2828580a5f72244477c8f111dd4be610d844aa5ef012c094802aa5eb1d440c683d8a5e710e43b092f18d421f42977c05308dd4bb637e879ea5d71b7c09c8340a5b317dc96c8692a5a70d642968123029d4afe1dd83ab1a7d11f631f805f08f9471e12088ff810a22be41e8801924220023fcc10f094a02623f7c6a70d81186630c862d0c56435c8f5822500821fbc3fc91c704891fe631690d70c4e22ba3f9c04b02ad1fbe42187f9113e1fcc3f791e08fe7210c3fc889f107e1fcc47f862b23d6113c31690d7008218a49028627240618643b782eb08d21a4c95f866f23ed1fbe31591eb0c5a18a431392030fde401c22790d70082481430c92b508d241a428c804b039a4b4c0af51c78c5647ac31686290c4e480c3f7900721ae48141b6836906ae41a48f091c725d304b402581cd02ad4b9e3ac87d0a5cb1f8c3cd52e3a58e20fa970c8cf1256208295fc52d0a4e1484834920123fa04bc95f52df8eda1a4a952d2a511354b764518896a57f17fc2fe85190a424afa96dc68f0bee4b6647e891f11e94b5e3b6852b0de14b56112803905da0912969c44f256a11a48348521025e47f2968c67105b61a3a967c0cf036e070410252cd87c60812965c4650d264b2644d92c7922223fa962c1c7021a033a961c36925771dbc3784851a5762142457d20305c246223f7d0d705da00e490282250c3218042fe844f115e4b0c9578245238e41a41b4812d068647841e883dd22aa029433882b710a21fbc44b88fd08d21bac34948af889e18642ff85fd1076210c3f787f9115e227c23492b50a32149c2909069240247f409785150ace15dc8fb80a70cde12ba961c22b0c3218b431490d7240a0bb41ab8244a5831cac0ba8394a57f47f42bb8514a57b22bc95dc91f112d4ae6337868ea56f00640088096a56b188401f852d08d14ace35c86b30fa14ac62928125029d4abe311836d04894ab639581750ac14aae0a792a99082206e482881aa54f20fc952c7f311fe1a3a951c73b0e821f42950c04f08dd4a7e0b48715253b060494dc7372533209c478891aa52f1a9436052958d4e0c32949c43502ce1c5c1bf873710ee24ac48952918eae16020b0c62d048d056e0b0801302b5027e05980ce813b027c007809ca51f172c2f3412b88b604aa34ac64705320e1403682748d231a542f58690a51b04a40ab528b8cde1a4a095c685017e12e2094c12b02520812944c869123e2422269c6b109a50c2e21e830a8f4b174435884d68f471e8c3d987a4a4bf08cc92f484d8ba2134a3fec7fd109922a647288a8a5034a044285287923e22ba451c7ef11454a161168248a4f7115c93d48c9923e21423f8c7f11161001600280010ce20ad23fac7f511912296315927c90db1fd443647f18fe22292941c63924ed2126424892110d54a0648f88fca4ff2484424527d88ae1284237527b8c6a150c2394307887a0c1a93cc457093211ba429c8491242214a423c91f108d49de116824aa4eb23b4409c907102549ce0b78173005549c60b8816d005549be3ab81950b0149b606e8319020949ae31386c0a4d301c413a492390fa24ac491444988621122933c12d06811c36045808f00551c1e38685fd0e0d4996932926707720e8c5a35267a4ca350c1d08b5aa4cb0ed41ce83b3169d498e8828fd905da4532882c2e105be0b247f34ffd845e0bfc15f4d53a1fe42fc1738fcc9aa3441486282e71fa5353e17682e11ff931c617382cd22bd31be6a7840b07ee31bc638858918d9353e6a78d5107fe32042c48c829aa3354c2c48d509a9f31f41ff8d4ea4c347ac28d91fca4bf04b436a8340a4bb06440ca84baa4af08bc00f860704ed09061128240a393472492b925d21ce0d248e651c9a3920d7c1a3835b21a1496692c835f06b6431292ec34d06c6432292dd0b506ae45c292bd257239347241a98369218d472686d834f2391496685983692319495e86991c506ae479292ac3b3076a25ea929c06900da0812928c04f08e53ed6025815e9e8749447a1802f00663ed27a1d2511eae00e47a15251806200dc01e8f44a49f0bbc17282d91fb1493616c82e505d6426a925c21b088d) (ReplayFast.packedGroup 6 0xad22edc21724d912b62e185da86ff10d41bf4263844e098a12fc22704bd0986113826084bb089c12e42fd886e0bf2229c4530959090e1128242847f089411f4245844a091219ac22b06690cce1158332912b10c492544478862111a222c4310889110e218844288cb113c2324461889e1182234c44f08d113ee22a84fa88f7114423d45758b8a15d2261c5c9098520d644a8834912722544494883912a220a43dc89510f5079e47881e6905f23c441748bd91e222f2443c8f111b920564788814904f23c4413400d910e0032433c88710cd21164438844901f221c4074805910e2012438c88710e11fde47287f6901b239440648bb920e22ea456c9071159217e483885e90b3241c42c48cd922e233243ac91710e9234e48b88d29157245c4554905924e249246cc92711b121fe493887e90e7249c43948f7925623da46bc92b11ad233e49588ce916f24ac45b487d925621f243bc92b10ed23ee482890a910b241444248e39222238a460c911118122ce48888b290cb244443248099222202245fc921117d218e490886291eb247c47a47ed923e1fb2462c91f11891ec649687b091f324bc3d848f792521ec22fbc8f70bed23d647a85f6907323ec2fb483791f217da0f3c83703cd20d641c81e68ff720d40f3400d8ff600323fbc7f700191fb63f6800ca73f014c29f847287b310cc1ec43db88660f6a2b9c5c50ae5154e2e385528aa3171c2a845558b8e1552262c5c9098912be22984ae89fb115427e539d8b8617622eac5c30ba9175e2e185d6a717115c9c5538184364e029bdc29526f54dce21c9372a523173494845e78b96179a9acc22f26b1494622b9250969f115c5a74d438462350a9a8c43926a14d8e22e9362a62b194498a539b8fbe4be299bc673266d4c3e22d930ea63f1b7c98f52ff88b64bfa95ac44f25694b5630f92d4a5eb10cc97a4161845a0582980c45b260111f6228847ca5df115c97752a188ae4a8297ec5cd25f94a5621e9294a4df16ac9374309887a0c22123c22d048d135e2e884d6857f08c415f42c384620b0a160c231058111c622b847088df115c237457d8b9a15f2236c45708d911ce22b847288d7115c23544bd88b612f225bc45b096d12d622d84b4a4cf08cc93344d18ba21342267c5d1099d13562e884d4872710ec1c9439788760e5a1ccc43b0731143e22e850e87e710e41f943ed88720fb21f5c43907d509d6117827484e308bc1384277845e09da162c23105893ff605b8ffc867b08cc19e434184660d0228bc45d0a2d144622e851084df08bc137448588b212122b2c5cf0ac9158e2e785628ac3173c2b0439188760e421cac43b07290d161198344867f08cc19f434384660d0a163c231058d121e22c848689071164241447f88b211fa240c459090112e622d84b88977116c25d451588ba14522aec5cf0ab9157e2e7855e8bc7172c2f145858b9a16122c0c5cd0b0115fe2e6857e8b0717342c1525d88b649722f0c5cb0bc1177e2e585de8bcb172c2f2538788b24e1a9abc63326214d0e22e935697ff08c49a146158c2a2ffa9ccc63704914ab62e792aca5d708cc97552c188764b02452c04f11491a561178694a4f7014c93d522982460cc4914814ea72f04740348272a72b05f49c9c8eb104b245c41253918c8e09d2419c83303cd213e48b884e91ab23c446a4879922e21e2486c6ef08ce227c486538f82462d6a9c6c81d12194e2e3188472a7131a5c34c8616a70f01c43288486a70b03cc077802a88cf113c23353838c0e007c13953818b861f7c2ec53798fbe165c0a18b47260e4de29bfd37f0a4a1484839537fa10614b49104b49a6fe2d2458283a717f12d261dd8b48a6ff2d4c69e83ab18014df621e80eb25294dee11686472636003c13a5379841a0fec0c381b2a6ef189c33548318fb6165c5a3820f11e606cc44a88309aab086c6aa5375831a1d4427b8572a6e71d641f645dd8b8617729b8c6470cd54dbe35186a10c2d4db63988bf791d6245648b8914968f170c10785970bb12c065a38bf716060ea45804bf7877e0ebc5fb4b4787820eb41de8b4693534db44ad83bf13514db61e083bd12cd4dae0329369808a0252993c639264d31ce3da87bd0f352d6e227803f029a4ca42334b0d96b62c325d6c45d08ae152a5d0cc73175a2e841fc8b86a36f46948298523236d4d9e3f192f126aa185a9b2c9b9146a0eec4bd4d558b861f7c2ec92fb0891350e22d86850c2d31ce6aa8c8507f631ca5ffc607003e09d21f7c43907dd2d6e5ad83bb074e2ffa5adcc0f0756350a5a7c05508e52c365a78b0d074a2d6a9b1c12f0a294d8600b801f01294d7e9aa9358a6bb01140ac801b01294d6e87d851b21d14d660328274a6af17342e7850ea6ab193c32587d0866308ac1984d55880a10446aa535385ca0bbc7e0451388ba04bc28953518eb20fba978c7e325e14d3e22e851296932d241d28b5290072394401534d872e05c404d534b845e191c138534981ba0bf21f8c43907e14d1e21c875907e14d160c981daa6871a1405f82c4a6831f543738776861b10f4186424b845a18dc125533fa67e3f9c7ee82cf20253f9e92782cb1fcd4cfe7ec8fef05b23fea638c2e318e10ace11480a505654cf618486af8d5e1aac30b4463889e118a68ec229014a0ada2f3c4ed0fd6179a428c2db10a1341e80381791f75)) (q (ReplayFast.packedGroup 6 0x86406f84c30bb922be019828b0c460d8c04388af0485526e0cf87630b0152663f48748a92f16bca4ac7e927414eee9dd844aa927061c3a783d8a9231f5c2c584aca91f1f7ca4654278432137ca13548d843213842ee548b883a0aa4a03548982d21c542a954878c4a119a479c187081223caa25c58b1b8523cea25940690f71774a40887b11e552169398562a5ef02cc11892f6a90702cc06b5307841e06242c69307273951d61d79474a9030ebc0b3871706fd51fea3f8fed05c23f0aa3fc2ed05ce42caa3ed00905be43626a9cd5328fa0bb41708ff6a8fb46ec16f9026a8f705d42b2534d8e9a4d32a3cc215030151de38a8732a8eb059ca394137826e04cc102510385ce440aa39c7db27ef08549fb5471801e006406b54518426103c3ec83b3088d50e621c81930409507e0c983f0a7f31ecc3ae876124d6185a9eec07d283d4ed616186a928714d1e35880f709a94c2e1698e529b6342d47f782d32281362e0b594509b130fe46b5c2a927b9359ea2b91c89ac70aa41fc8751031a4ed41ed8d5990fe222a528c0b310af19ec16147ab89b21f8c3d5821d10ae174435280ed0d82046c08e84d5109a1a5c33386570196022c22c848525fe49bc2858a510e19215e3d5821d09b24fe49e788570d2e33f467c8d631b8e36c467a8d851946086c34f80e505520fe418893b505f74c2c17d4cfd858602dc059811a90af1eac10e87e309b24fe49e786c10cce195c32f87bf0d42215c67e842103264d4467c879d04661b5416180250c2d33f66b58d6709b6356267cc421268d215e26c93cf0f5608743f193f90cce33e4a398cfd0d821a741fc885699fb362c6bb84db1b1133e667e8ce909b633e242bc85728e151ce65e8c9509b632a2a38c31105520bec42d88891b8e216610d93b490af03946d847ab89b24f3ca3842f185520fe4178885710b2216c44782fb0f561122a38cdc715e213843338d96a8df064c9a8546d8daa1c22a25d44b036951ae27f8560a8b7516c0cc833ca8d318bc382546780b2098aa32c1fb0731518e03e8180a8b74baca2d833ea8c31a0c162545f828208240d9545d8e9a1de27c6c3571f19516e36e8580a8b3011404b416d82da0e42261c4c3117722ec47653498b2a08549a45457825a0cf2a2ac1750ac54d269ce93490eed4d363eb934ca8a74e14186457f88ba116c2bf54518e320df2a27c4d317fe4dd2a26c01b02ad4e969d281ae83c7078c45c544b905e22023fdc8250ff55126025809ea88f099418483070f8a07ec1cb5445849e0e7c887537581ee4dd2a21c80f1141178610f85e0a7db1f649f6844aa883013c9c5541188725042a1fd325012950f69a4939ca87707d408e54398d0a2132a1bc64d09094e4e107814327262d1a9d8c21b276150d6096815ca86718dc1235431a636091c008942f8bf60b0aa16c0470c6649daa15c449036a50a64178890a84f037c0815425a7e2119a9e7c7e5279d508e3f5928ea80b233c47385dca76f1f949db530d819a4c320c8c1872809063e0c78191005550860cb8204a80b1024a02541f82ce06029a3c193268d50762ee9393a726060aa0dc0f7252950661549140a82f0a549cc54158e461f42a09c69f098550463ae83ef0db31b643e8540f8d3e0beaa06c05124ed502e3b083f0a81316643eb84aca80f061ca02c74f07b5500e33d82c0a7f303ac9fc811c9fc70b7c7f1540184361f7c2ee53ff88921de49fec90511154fee4438572a7f30a6c94a53c185520f6a0f1c8d30aa9036e06d81e327814fde2ee939303014fd6027846c8d570c1c18686ab05894fce03a811ca7e32114450481190b620429f7c44727db4e8c0c053eba4e20e5a9f4c0e509893fd67e58fe305923fd29f3c31901ba4f8a9f2c04b01a14f8e22493bb02054f86074811ca7bf0bb47f153dd831a1d441ed53db866e0e429ecc06504e54f5e07693d589aa127c08e534da69a12b20eec1dd07b54f4e3238272a7a318c423553cf843e16c42f253cd843e4a3a9b2c6a501da49ac9b284d4a79718cc12353c9832a160a9e3c65109094f1617692d527874b8c34953c187b60a9c18553bfa76a4ef644888ef0bb94eee40a8890a77303ac18553b78b624e829dac7df08914c1e98381b4a76703ac9c853b18fbe11249d7d2fb09594eb60c381b4a757010c05a80d6a7531fb444b53a78442178a9d2c82b10454e8e4138890a743087c2f153918d4e0c2a9bac6b106154d9e34f82fca6cb191433551b7a6fe46da9afc62b08d520b6409882ca6a71fd444e534d8ef24d2648288e8a67b49d40825333912223bc9c0532b91ee239a992c06100c6081241bc7f7106d4c8e0f388f8a6331a9426a530980320252486c62112194bc6023931aa5db42dc31090c4a5bf16649ce52d78d4e0c22969c1390dbe0d0a967c22f26cd4b2e02592cea58b113c96552c3845e4e42957c43b26994a4e21e933ca4db08bc9af524b841e4c227f3c2e31fcd17663ed85d8961b186c96b4b018c464b0a4d4c61b25bd24be1d79292925b17149ba47558eaa4bc2495c9a926c924a61759352924f10dc9a4492596022c32490c22f2649247e2189322922f113c9994911889e4c62485c03f265521a63398868920f00f495748f180864b12472c03f25a51fe602187f891bb1f84976423d844a08f2225c43108950bee21b82fa856f08a415b42b58452) (ReplayFast.packedGroup 6 0x119c0d0848915a20d1430285fd1d5a010ca784ad1802600840684887887210ec1b08ea290cb471c0414829a54a11a22e3ceef087210ec2e386c3067d171e21d83c706da0e6c02094dd087209e415182430b8e210c4208de7113e23ec23386f109221d9479086bb1e562c045868ef929ce3ca22bacf0500825494a6e80830aea0e6c13e88651c7a54147248ad10a421b1c121884111f620a2432c0830aea09f4782804106c2090c42088fb1c26221c041804104fa0d84121883f10ca34e2704c1211c1134e6041827d29fa03e4041860b0daa3b2475e8e9d05ea0b2419146c5875e0efc36284091a71221e29694fd0d8620a6377872f2a691b1637194dd064a10e421d83af077e34e46a081870a9a161c0da882910fa0f64a4986c50de115d678295250aea221aa9ed5051c35171e1b682431076231409280ab0d8e171c27d4eefaa0a3cea443c8871c813a8ea678eee910f5374a8280411e76374c79280ab86da02ac1214575810609ec13c843b078a3a8a055c6c70a4a049422a8083044e10bc41d88431082231440e88fb09f613f4958814d0dde1bc438a81690e9a164c0c482090faa1cdc94f891b00b2221c0f387ed015615d295dc5250d8e4aeaa9dc3251e25549621c843b28ad0ac612b82b111e953ee17a843f186153e612191c784f609f47514b2b87520efc5954ec9887210f4a8b4ec3849a0a92756c2a50cd53a1629086ee9ccb10e421e867b2a2d39561768240935319c44d44ddba54e08fa6eac2e105aa3a2a6b1c3111ac51fc63f8845290ab215440694ca95a30d8c1b68e2c9597090c9f8846481073a1421d843d29f64d2c14a829b2a76020c6ea8f051596010401a8dd8959710ec21e864704ee006c007934b05360a54a7c8ddb1cca394c6ec8e79091a2b2c72e843f0cce35b2565c43b24be39546ec8439040207bc0ab81cd022a55245618ad1064e2b2a6edc43b087a191c13b801b00ae003c9a58279053653e43128ead06b60d24a8d8ec31d92376c74f848d02ae07348e38dfc9d5b189421d843d269609e41218843113e10ec21e934b053637a4a7c953d087610f432382770036003c75684669c6b34f41d78d769bab3754a9d4e09824a38d26eac43b087a4d2c14d8dd51c8238240bc8de89c6b10e421d94dd068a1b547974e0986c22cea6eac43b087a4d2c14a8e70810754ec21d843d0c8e09dc00c8057001e4d2c13c829b052a53e4a9f95430c42020c7328dd91c3e123401a81790a5a549498e84668107020c6f481791c81020e310804106c6090c4218803103a382407c80831baa14b40a68123024a376ca6e8de69c13188402083630486210c401881d1bd2021c704848d01a238d40d0852d02a1550e7308de31d5638c43118363006605e412188431006020c07c80fb01a6381aa9fd53b1e0a10ec21e864704ee006c00c8057001e4d2c13c829b052a53e475686212a8e00d4aa184672a7e228407c884501a655241b18242aa93394c07d8df0aa8700d4310848d1cca0d8caa155478c4237641b195458082550e12195419086227c234553f806a119c98e8084aa7b12347874ead8a320572704c0870106123475680fb1c1154ee21d843d26960a647755539875e0efc62b553798560c64623553588762cd2a99c00f24ed54c6301869aa9eb10e421d843d058253d415f552f97860c645e5552d83a20562a95c16928ee54a694c817caa4f19e4980538f8a5a4e3aa92c05b010d548e369812f0a764d3aa90c3571d8d547ea128242aa3b016c0bc8086aa3710e421d843d2a330cfc19e8605003609da764c43908763b22789c43908763c2ca678ec69d933b24a678f12aa2f02cc1635515887210f417082d505823a2aa89c439087a544634280bf058d235646a88f8a9f718aca7d550f8ce6114aa7dd4fb1d0954360078472aa17004c23955098fda20ec12154fb887610f4a8494fb08dd542621d843d0cce4d2aa83c4c115d1541621c843b299d540e19f8ed4a38f03ec16f91c6aa03172407281e6a9ff29ec1d48a7ca9fb10e421d833ea9f7003c32382768fef1fdc42154f9887610f4a7bc65100e209da457c179115d53d6301801904ed53ce33c92fea9e3025ca77c01901a153b60338484a9d702b433984aea9d31e64a73c1d3085153960d094e38eca10a2a70c439087a19ec9c58011058d537e31a853d24a1537621c843b29b704e436f8344a957189ca5554d989d60472a6bc439087a52e2631cc85074e318aa6ac439087a500aa69c3a9074e534a437c6c902465354198886f023e20744849331a6620532a6ac3ab075a534e0a6938d0ddd53460e68422a99f1b5419f54cd8c664cbaa65c0a501915326010815ca98f0f4c3388d1c9013202441f54c58c521c22a61c1cf1f69530636987930e1552fe0ea81a7297b2e4c5c883fd173152ee3cc8426a97302cc15f54b78e5e0f22a5ac03d029a4aa412154b38c8a1212a58c2450dde52be47d8840a95b10e421d833f067a17f4009928480930124a55c4a308dd52a63ca8424a94f1b4c9b154a5808e18dc942426f887610f4032826ea84713a4a11531989d64c62a51c4330e9e23daa50c877111147ee9f882408a1b1814241850c8dbb08c411783088a1b14342b246d98dba1b623bcc74f0ef1419683291fb06da43529d3c7eb274d527e11084f12845504e0729412a93b1c540b485548987))) (q (q (ReplayFast.packedGroup 6 0x38062da85bf032a16126fed2a7048137d641f92c7257137b6053866f08a5375605380c89a3b19c416d8d1c9b9f0e0413a4d3b87020d02687c72b28f53406020824499ff049c1a7833305620912668c02101ad332e21d8c5f84f20f125c7d35308d1221e13d82409093090c131927f10790abe21c81d11a1d0aae73880ab05563c1415788491daa221c1a783551c5d221e77e8ed5010610ec44383751dd61d141e44887887207bc0fb843b171d212628c8ccb110e212476a4b8f8d8633fc68081d90b660ff468448498c4a010428c88491e0255046614849810610e421e88491c5e535c71283d3171e3312424c6c90c4a0104041843b024621246f8883b1082047c47d83310dde0dd439783c91dc1212609186c90c4a01044248cc2910f332c31280411bfa37b47018dcf1c36048c12286c9109320ec4218841023e207447d833311ca20de20486f0855f3c141558e7101560abc4248ccb106d212628c84391c26535c41b94a9109120de31280410a325504312804129f2020a2e3c083198e3a5a157ce711e0a189402082ab0a3202ac62f8dfd1bda048c1aa82af1c36171c9548836855f1b241aa81230106221c1574c5f9ce23c1415580ab18be3434668854e99ab1f3c3994cd1887253a262fcc5f1996146479b94d70c4a0104aa08dd50489332e69d8e2b06da3b7262fd4d70a32317c424c8491c8a0d5476c48498c4a010423488a1108a21247158e2505aa3802424c35510923a3262fc62500821464aa0883690930b547044837887210ec1218279084a1bf41e345c78a3210e421d814f0342109c37e83c885570aac782432f8042034a158c11f1075097e158883b048617b42f483311092097a158c847023e171a157c03d0c460abc12142ab865e39c40558e1305560ac42948e4085630aac7208f330a5a37d479d42ad841a50aa155d4d705563894a6b8e8d06aa0ab2157c4391086210440e88fb029e539437842ad887a34646658c4f06223a2a155c2ab056238ac76e836d1d3e020c21e82f519950aae15882af1a760aac1588d3b0c4a01042278e0f05923af2155c1230c4a01042278083044e10e421e86c92a82241c1218c5f04a2094c1278cd505560ab441b42af9a760abc1648e26855f317c0418439087a31b461c832d055e334269dc35706aa3922158c625008210e41588d3b1c5611a445088451c020b5421287951c8934ee0568083087a385c70f83550246317c6658cd18c4a01042278227049e0954a844c5f887210ec21e8d3b19a20aa462f4e1f887252a476c4e178c4a010416a84691142211412283551c110ac615886250082113c7668e3906aa343478d82d51c1d343621c94a88563385c6868e451db218940208355056209141648eba8563113c1584d0d8f2a343270bc62500820b5470b8e2b2a823802580c12716013806312804108760914120834904f238047164e1785aa1894020844f1c120d54707c24505630ac441d4e098c4a010421d846911422114122824106c209e475f8e018e8a0f1a6fac43903a6343e3cb842696031b3427e432f96023bf2158c083044e10e421d843d1a06343c665832f056137c6041824304f63a92580cb011c2520e60418227087210f412b825510721fb433680a1058d379e21c8c45188e0fec5ba4dcf85a20bac6fa94d51c2d2c0673880ab16023c126b4d4d71d2134363178cfb8cf21a6a663c2f51d6d330e0418243048a09ec16894d71d152e3e17a8e26971755041224b0188722c045c78e2b069e343c1e98b8a971f0d9c6964b019daa0d3c5808b8b0a4614b42948cc70c4a01046618f3705d6091441f92c7171d331e7328e9d1d263a6431794c0971f19bc5c74cc39d2e544c78b4b8f9d2e1a4c3b28ec90bf6182c3858f3a9717535c7124b01869e0f4c21c8d0c8f9f224c48e40a98106089c3e187bb087610f4371876f0f3a333496c82571a11017611380a900ba0032361c439087633fc68083fb171d171e12f85f3066102ae05585c71be2537421c843b087a0cf4a2b833f0042182c36a82c71c9e1b0c2128e6d1cc2387c29187c308721f3c3dd843d0846074c9378e750a9a1e6ca798e690ad235a467d82a919591b0e21c860b087a0b1c7278e791cda398470f8523010639741b586c305ea394a361c439087a332c6628cc70a9a0ff41fd8ccd0b662e2a2e3c4390876541419f85fd0b8e4cbc70d45c7887210ec19e833f0bfa182c21e8021058e1b0c09095250b8e020c5808dcf265e381c6fa8df905ea14b401f8365087610f466194d3198d373e9978dec960310e421d833f0bfa52b4997829f1c011b1642382608aeb020c21e85748b8f02ac2e386210c36398470394cd1e11171e0558439087654ec30e94cf1cf2386ca668f3e8aeb0b2ca7d40ab864a02ac31286231e2502aea928f050aea171ca9e8f052a4a15d42e38ded29ba383c29181251b9e010421c843b06da1b1c58082430156210c420881d11f605340a786ef0de208243624b018106221e13d8df88b8f39042e3872f008253740418eef0a5a0db495a88a1113a211447d82430dde09ec3638eb290cb19c434745c7a9ba171c291852d2a0a3cba2e3c04129ba10ec2e38865110e0db41218843103a2c040d092b1166a3b9a69cc01901a52c0621c843b15a20cf2443c865008208d4041824d087210ec70488870486210c40e889f029e) (ReplayFast.packedGroup 6 0x14498d5597829e002c064559581d6564e10e8114a83b048caa54df181760b0a6edc61f1bb533fe3668cfe9987330c6f8486f86ca21ba9fcc21528390bc618882f0a7cf1efc9fc53e3842e4f8a962c61d2589167628d859ca6a718749a941ad814a06b295dc36b2575389601c8e248bb31f542ec534d8b164d32261c4df09854d263eb9348a7bb08449ee526d842e4f9a137c26f24d925ce1078972971718945c541b58b1a06d272ac0391ca939a621c8e68920f08944835501807611a2945c61d2515531e21b950085b30b64a6355918fb624baac7c6252b1d55fe16d957e9cdb1a9473654ab809e52aaa04c20f28114ce6227933890d308a443448958fbe2252a53c53b294d4c660769318a4df1734937558f80821192ac6c1e903ea046a8adc2dd0592456aac5d58b06220c544ce558b934e0c3c4e55589846608c4ac3c4252b0b10b4ac1c19307e5560631285291715237e29288deaaff029433882b4aafb15dc25d557b8d560afaabcc0512a5951563959454aaef190432187d0809318ac02455758c564a82ab8c5a92ae10df638b837caae702cc057830a895b12b445d84c4aae313fc2c0c1950b0155be04083ab28f155b63e287bf0dc24dbaab5c06f090155a6ab48491091e486aab4cfa709163e8aab3c1f303d6075a286c01b02de1432ab2c2a30139558e3248482aac301ac102555faabe2bbc26e8daeaabf138426d8ae8aab7556caaed55d01fa04047fb555d9ea203fc7c3555ba35e475e7d580fb203d474e8e9905d069e40ea8e9c36706a2433a83dc21d01d2081282dd05b06aa0db48eb505ba1020d5c82d5059a0b20d5c1aa907aa0b341641b691d2aab30a8497855578db20d0aaaac5d101da08125d4c21302f925ce2c6939c91c725c44b986168b3b15a49fe859d11c6231a59bcba9166e34640a08b56966f05240a18b3697532bd45c981471751164627b8591210915ee3548616817b02f42bd84ba971701045c5555381660b12aa8c7b70f7e1e6aaa7c22109e2046a0dac189041e06d2aa6c7db28ed237e01e836d11bd552e3648330a80b1f6c10a9405291155261b683591cad551e2e785cd0b1a36ea5ddc5cf1775550e2e785cd0da6145aaa0c6d50e094aae01e92ab048554fe08784f29bef0b546fb553d919e244a983c7db260d5476018951caa774c8499b55358b9617442795531839a4f9272ec11f045623d4199866d1cb90a4e14994a4aa3f0fcc2124819a95e090a400c801103116de0e785b6852f0a5c9ac550b908e1ffaa84c60b0bfa1a6aa7ec0412a3d539e3ca94e6a9f702cc1614ee38b9e174474e4ec19d820d241ad8ec49d833b8c1a78ec09c57146c71554f98a763b72a78c631254153a66fb84bd1c19539e0e6842ca9cb0ecc9d1c17d2746111aa60cf211d693c7678e85691e5906b616b81ad01914b262998ed89353113c29389a925924ce274dc2ed05a63a6a75ec5cb0b9a3af25a7c639169d52b62608f04906f100441b45b983421d942dc4f5783a2172c2e685411ead524e33d82c4a66714d476e52d98ce623d2766c21b0fbe4ccc2254e2985ce38a227cc5cb0b9a14f496c8ecc88f313e423c87ec8ad715b42b59322a8f7173c2e88e87270e3c42a21c045052e50ae032809a9ddf173c2e68eeea81f0d5c76b538b80a64e2aa03c5cb0b9a16442cb8dc0a7ff0b7c71453fd8ad22c029e3c6d5271b04b41a153538ee60bbc9454d018c4a34029a1c04724ed4c7ea659443122d4be62e685d1261d4b9e2e585cd0f2616ea766d4df0b9607c40fc85cd24f63b3296cc7970b693c1602f863f08f5237e3638f052561236e08a84f291071f6c9ce883597ee1cda365c6c9103e1884227835911ca048c37886ef0412062436583330662164c2b9840902ce236c46f8879110620d4a40805d280d4ae60b482150fae4e549ce47f587824a7a000c66f118e1fd4459889d095e000448b52a983a61e72952c5fd2a15471e2fc9530972b34cc5ca858d1a613d9e3c985cb0b9a15042da4f598c624e7a4d4c2db135112f62e685d1017e1a1425e4f578f2e16e279fc6d506853cbe2e585cd096b1d942dd40e38b9a174425b84b5002217ec23940e181c2038c3f64f2b83e207e475694cd03ad18de31b932e9e530f742124f218b9e173475f4f1b8b1a2d92789c04123f611a2782d38d0de13c06072940e9b7f173c2e68dbb0b1636fa77cc051049536ae3ef92f905f7039434f82fa95db173c57685cf0ba23be426f8daa9df3172c2e78dbc8eef4ff43bb4eef825e145a773c3551bfd3b862e785cd024204940918e111bfe1b7c28b4edd8b9e17342884ed98da64d0a766c1d50b6d144609785109d9338446ff8ebf88ba4c7a75ec79903a216e2759c36d04853ab6319940c9d4717342e88e9f8cf212d274ec06709013a66650858b193d3a4e4468e8d922a1cda73cc7d90e9a4ffa414c66f0c3a20a2365c6cb0e9e0cca73ac071278d39b627284d48bb3170c2ca86e50bb22fdc3994e698fc64b9a72ec3d10589393e02f82609c9319ac35287469c8b191c6e7490785da241a71ece3d06ae0d647ab4e3d9eb20db47b34e398c8a120a712c2e91c4938be1b482e9048938b63ab857c9c5715a46da4e278cf61a6a712c367034e4aac1224e1f8cf212e270dc6850975028e05181e69c2f0ac41994e0f8eca1a42704c0a7018d380e2da81950b7d)) (q (ReplayFast.packedGroup 6 0x5a0e8b482c921ed20ce43f883299c72cc41888b5496c72d7426d8b6299c3003c00c821d01ad2fae5f5830f19c52fae670831b17d5125e24b865f2d065a16187831118055a0e353967ead03104c1df891eacff336418d8be2a87b50f43bc567d9826136c60e4775922a24143ba55e3877e578a596ccd919ce33d46758413077e581a3bac6e70ee92bf657e831b061e2cb257ecafd06222c0a671c3111819078e23b871903c52fb65f6831b061e338a5f6cbed0622303a5f0cbe106360c3c66b4be197c20c44600567b85920b848b544978cbe125ab3cc40f2ba5125e24b86a70cb659e22b9c573163159e65ed8c85062a30fab3bcc3d062a320ab3ad2e1179957a63eb93f6895b2f0c5e88bd92bd203943eb82150959125e32f8496ace73224b3a8ca0ab8f5714ae35639881e5812af3c41517094b8663b83151865320637386e5189d125eb39949f0d4e125c46bcbcf062a30d22b9cafb062a2c4224bc6a50faa2f2c58c8c8318f60f0410a865d2bce31dc97084db18fe1774a3a94732b9223ac4738c5703c21eb4455891511ae125cb1c847518fa343c27a84ff1902162c2b9567589b632629eccbd109b62f329cbd3d9272d59ce32f8a9ea69344147df45d9842a176437287ad26914f262d593c8ace331e418c8c34acdf31ec18c8c36acdb01f4970566b98820c64643566996220c6458c566799060c6461e5529aa521ccaa97c3dd05814e4e3ed85dca497137464c4bdf89be32622ebd3950bad2ade2cb821107721f6c55b80fb27252ade0a083b90fb6492caee4a9f8d4e2a265ef8a89153e0c6c1878ab6953f2a9c18a8a9e95132f7c5438a8906222a3a5efcbdf063a0c8418b8c3097bf54bc18f831317bd59960ba8398acc705ac2a955c3acc6570c5ba56638282050c62750af842a1774474882b028257749fc81e101f606ba7e9d0af059a3f4a866c21504222a6a82dd03b0592410a7b7d05b21f240e41ac90cc83bf077c7b747758eea1eb43994fdbacc63f0c1648fdaacc70b7c166909e9f8f0b347e3566198a21b9c65f447d88fa393a0f1c1e30989597e3d495daacbb0b741718fcca5c305a42aa92e10301596e2cc84152ba5596616f901e82df05bc28a455582d21552925c1e12495595e0f98398acab059c1be53ad841e10149d653af8816575a9d2c7df275e225282cc1412749155623b87150aa921ee10a887aa06f416481b53a584124e940be5653988610345bb46ab8d560812b28c04108d1593e38b83af0e6d1fee3fd817cac9b1f64865564b8fbe4fdab24c13504094a7638b81672539591ea2a8c7eac8b48b4246921eac870fd43ce564182ea0e5ab1fc8c92afd58f602082428d8b1b1441d563b8036025ab1cc6e50e7158de3df87b72c6b10843d040058ce200143475631808258c27bdc03300823dea002c8fd1206232442280050481393e31f8e4eac27515464e4863826a584a41ec863107a0902b19c20d082a247ab18d1fb2b1d58be40482409f233ec471ed225091a48c270bc6c91c2d077e11a8e3d1ec20d547c84183807a09020bfc18303be05fa0d9c1e103652f5e97a8bd6a9ff120c0798306a7df4c7403886b12ac543c65ae8d6d077e365a566c2cf213d2af60cb870c87430e84a7f83af07722af21d0cacd1a6a0e845414fd180da09d27dfcfbf1fa1432e10993eea05b0d648165037a1e240dc1ac90caabeb02c4afa562da5a60e62b15c10f1aa558a602195f0ac4f43dc1738fcaac4b3dac87a849121d1588ea7d8d52ac43067c1f9531d80e209ca044d31d011157e6afc8f6aac3f43fc16790aaac3b57349d080d4a5371c5c94d93dca15b0164adb4fd1a15a0b347e84fbf85ce0b3c7df4f6f9c7a3dbaa40c7dd04265202b0dd0f7059e42a2b0cc2131d273a4c22356178e2e1762355c1f50d560c1ab0ac8cf2bb5584e1ef8342ac23085438b81670fb61774475960f904a21e448a837d02fa0d64399560d8faa1b9c39943cba8aa0f2ab05c0110032026a991c7d50e2e059c991560584365812b04c6950409581e109960589b65742b01c06500c60e62b00c7db042a1772affc3b72bfb0ecc5e555fba8aa32daafcc283212d57de45e891aabeb06ec06748a982ce4fda429c00f2be10986429826088fb212c454847cabe751541e255f1816206ec06b55ef81f62aaaaf6cf6b21d2123487754a188ee31eaa40d4812942111aaf4cbd12bd22f3248cc3a707562f2a456c737115a2462355c3e301761aaaaf5c3e3058957a623b8bd4abcf2f2c0408c76abcb1f6cae455e384265742af0c1d102b5577e10d95c8abbb4e542ee55db88ee1552aecc5dd028e4e52aebc21b2ba157560fd8114aba74e0497d8894aba31f7c9de8894ab9f016cadb4cb395420ed455a4cb1989e32cc3738cb0ab9b074c06a55cb826e145aae4c8350bb9571e62383b9163157161df8b1cab87051c5c055c198ca56fe38b87369d1b1c5c74655b7806a56daadec19f0b0956ee24f80671c7156e6252809cab6f021498e8910ab6b2fdc2ee55b381d60c1aad8c6e7076a479263ad5b1081e0fdc63a55b198ce100c64355af81d656b610e811cab5702cc06955a9994a31ac1fe8c78ab4f07a40fa8114ab4b04c41a055a387e2507c0cd80d6ab43043cacfc04301a5567610e81d4ab37019c24150e5a1ca0b941718fd0a1cb3f1417390e496df304420e8b6eab33) (q (ReplayFast.packedGroup 6 0x161c28084230f3e1be44e889d326dd140644a888d11a6574c28089d3139b1f343df87cb0f8a4dbc9678231046627aa280c7bf0f8a1be419c86e109ea14142809489196a16345c146e98d4e571c24b8c790d461a840b587bf02b6570c43d83f5139a37c44eb87092d561ba484649cd919a313c5ba93791889233620683f716f121eeae182152bc6225426c888d1122209448a882f02fa05fc0f08075023203040d78b81215e2dd22c0c581197e320c6289451111a2454b3083bf0e691606ae3816b139a21ec63186a707921a942c08bef18ca32c423e458198f2125c3df88cd084a56a4ae985870b1627842c0822d0466184c4e08b778e0a4722466cc790d42087435384970f7e064c46695e32ba613642c3858b19fa507cac489e10b031efc2c0936e919b0fd420783f1188633f426c847c8b03574c46685870b01273643d87db139a31946298c871712059c9d149cd8fb608545bd965b16ee2dd438b852e919b3a64ae9487b8d4e1a9443d8bef190e31043338cb1182121ee0b58c63119a1a94353849710f62734ad49341abc6235e65888d6939b1a8410e87bf03262adc1fa95892bc6574c26c85870b1633f44f083f306724dba43dc6a30d4a1efc3e289cb139a311c9b786e7268254dc63a8cb110f554de350821d0f7e064c55b833907e60fd467e84d910f54d061e78cbb06721b542128c7523c932ee1ca839302e209ca466cc63092e1a8c35087db2682314c6438b89119a4e8c0b4968f19754d063ed821516f6596c4c1898116ea4dbc29787152d1e2e0a6f8c33907da37c41f74b7b8fb6311c9a08b7a98ab0ff462a4c81acb62dda631d53718c60f243838c81240959a6b468c7caae3066c161553782d61a9c24b95c72a6e55c4629966907ea2adcad455718f7e1a84a9b821d19021c1cae386a32ae20fd421281932cd2321c46695e30672136467e83f2acd3176464d5571956e31d490c553799021c1c0ad95c321194f763eb81412d6533560fd811c9963199cb3949c7938e27149b74c6f83f6046a5fbc7bf0f8a0ce44f5ccb10731278622e845b0afa278243dc215272623ac48a86e710f65534ab88c9c919b27a44f5861690f73a642ea416b82d62aaa297c3bf28a21b9c66a447d842a4e4c5fb96ba82d71a9c23e86ad2cce08545448279092e1a74352966f01be137c9c988eb11ce245445b84c50a5e318c0b596bb0632315a297d5c70d4e14bc356d66914ed11f6b3d8c8482d708549c988eb104a1f6c4df89bd185a4dbc43d816b27ba11f2297d5370d4e599c352966f09be1ab4b5e852f07ea578c63c452f8d4e1a94b3784df092e2adc29783192bae0fdc617452f8a5e1a9c24b87bf0f6e272c4e6936f119a59ac2d9969c919b125c4e586a7139a4dbc10a86a52cde137c9c988eb122a1f6c37394772d1e31fa297c6a70d4a59bc26f84972d7214bc1fa8ab68a5f1a9c35287db042a1efc34e939311d6239c4668915116e5ae463a96bf0632037463e8c7b028e1ba4b4c84c3098a31fc25484751a1e4f2427a8c6f0a5d5afe61783f718615ae610a939311d62454af18c7d215f1ba439a4ab78d421efc0c9941f07de08c416183392d711ab635287db042a125c0a08ab7215e10344e589cd18f64dbcb4784df0d5a31fab5ecb7b06322dca55bc7db215e103463e8c7b09be2adab5dc7db2b7d5ae6012936ea15f2f7c8574cb183e60fca640cc811962314ab59c5992d655ade117823307255ad633f94faa683106c9a056b384124e7447588e9104a20ac0d9c1b302f94d062cc86e726824e72356c1692bb915ee356857aad631b543a4566d842259b2b57d07320f212347af56ad87664e8a39bc41b16f5160628285808aab1cdc2aa53a384264e8a0b5c91502d61b8ca3b56ab9386270430b56a980ea4a7a4eec45d08b2277468789c6a747050420693a2ad4f272c4e68616ad4b14040b9c5610aba05cc241553988ba11642ae4c63aa72318ab51c17507324ab4b50c23308ba1b7c30b49e792ba257c30b49d993ca279c30b49d793ae276430b569f837a035a6c5c3a92b7d21e6021809a82d71c640b587bf0f8a234c43c8d8aad3b1be43cf569b86b2433a9cac21502864e545a355d9abfe5762b4cc169280a51dc29295dc8e6f1c5446789130e6d5a5ea2a8bd4ab6708c411795b29643570c5898b2102922bca6c5c5531b1613d419286e08e731b4c38447358e721ea439a56958afa067425c56938e2a1cdab48c5010ab95a3e28092acad1b0c5461c5677a93e59dc5ec567b956a0c6461f5667acce2acab0dd67b2c354b86a4f8c82986f174c9708c3709b65a2e18a8c7aad132f8426d8c048bab1b9c3ed85d499631ba465855c18b2a32922ead3410ba92ab655684db15514d0647588e9122a241439987ad26812f7e5ef8aaa892f197c24b4da7876634d20b7c56302de1572672c0b70585125e24b9685092e31e418a8bce99570c54ae98bd8892f1a9c24b8cab0d3217ec316962299571a9c61a4497892e1a9c32f8bee9823325c655869d197e084c3ef85dd11ce22dc9f48477197611d4475891519820efca2a95c097df369c5f78311061e30425f7cce506362fba6d3cc4117ba0c546434da39b4e368c3748d28ad07366426d8db2ac47588cb0f567b85c25a0ab0fd67b2c3d30de61b84db187955be0b3956e83c705ac0f1568782d2432a375c6eb1a69) (ReplayFast.packedGroup 6 0x35b20adc9f11056056c0b5814306221a9c0b586a1144a2e9c24b8d15028223a44918157011e012c08c4923805204bc096936f0df255b20adc16b02865a14350816b02860c44353849712461ad4b118b3702b649dc4f78a1b80220b0a4f7d08b059e410a4e3d0f505be0b2480f94fb22cd267e8ad90e1059642a2491c6a102d6050c18889f10d4e125c59b815b105e23a682d903b29f60b7c7dd482fa4ee4cbc0478118905727c4417849702d6050c188882b174e087435086a30d4e1efc4cf96850cce248c35a89ef11d2271c46b49ef8d6a1a84353816b092e286a4e3c42503260fcc4e396a113de075ca069348945f0c3c601492393e2087435386a119fa20bc351816b092e1efc333869b124631c499f8a1ba65e588a491c69b084a064c1f996a1138e248c4f7c1cd254215324e3d33b0e09267e4f8816b02860c444158ba70d4e1adc35084970d3608740b58cfd133e31c499f932f0d42588c0b5482f82d6050c188882f1b0d267e0e98923a20a0464aac8fbe905f05ac0a183110d421a9c24b869b11d220bc6be48e98586004493b9622905f1b944cf482b93e2527c0b581430622360c0b581430622361c3ed849702d61a9c0a18311105e08240d087790b324e7447489051056248c9ee8d1492471efc4b989c726de1a841dc8922938f117422d8a2f2b7a286a4b9c231046628b4b108a18924710b459a8df11a1520be20b841d1a3d1a762d793a682871a9c67a892313e21a9c0a1869d171a16c4679469d99b20efc0a1869d0d4a05ac24b87bf0f6e59fc67589ef13da2e349b785b30df21e7c1fa96050cce339a34eccd902861a84352816b0f7e59fc5c68ced0d3a102c664469d99d60efcaf195d32c0a13642c48ce719e2024c4e393c88b6316c49d3414399b220bc3ee83bf041205ac2088447112223bc24b87bf0286574c4b985870d392cb60f58c6e92471a9c67b892313e21a9c41749238d4a1a9c0b5967f0cce2cb2417d49f19e516061df85808ef31664a45877911020b9c41793ac8ef31074a4589230ef127c6353816b13e22d1c18f8cd8968f27c43538ab8953f006424149f182d60c441898ad493af058c1cc49c7a60204624dfc58b1a61267e0b584970e0e45b416482cd22024cbc814482b8b321f6c98382e728b91a76676882b0d3a117422d857d13e120ae35286a10f7e33c497e85052d291a764f6936e836319fc1604143842a165c34e8143168e4e5417188e903c220ac0d8491980c605da46bcc71267d22e616f8ffe906b10b41f74831a8fe51f234ed39503c2050c4184573875e08543ed85730816223444a447d875e11f22b9c1670e2e583a2a8d3930e2a20d20bdc5870a9905ae0b5866502f51256b50856482f705ec54f86a72ced05ee35388b902f615cc35186a50d421a9c24b869d0f8a085446b8b810aa259d4b528b7b08fe1adc24a8081123257fc1dd8c46923305a48f8964b2941235e3e284970d421a9435182150d4e1a741cd8b810aa259d4b528b7b02d2125404093f728f2592c3d488212c2a31ea24acbcb17862f443ef88ba82f71a9c2b988b90d461a840b586a7092e1edc3e2817b0aa2125446b8919137e315a46bc6a70d4609c4b3a86a51702235c4cf89c7062a315c1279124938f08545e58bc5178e1f7c0b395d882f722e40bd8a9e895b43d413d913482f70e6c10a86a30d4a1a84353869d11ae2e04b3a899f095a271c18a808118f605ec7d58c7f2b3657ca256c6a70d4a2e04b3a899f092e1a843518551042a174c0b5869d0f8a304437a86d317de57040b987d7095a2dec45d968a938f174c5e58bc513ae271cae8821d17de0fdc67e8cf917913046353899f042a1ad4608831518f1304635387bf0f6e2f2c5e289c72ba2590c5f7499f978630ac6188081028e1f7c9fc48b98cc605aa455c7950e1515464cf96a6892b5ac465d417b88ee05a49f488b9104a22ac469817b092a148c2a848bb89b611dc2ee88bb27d12f562708aac970700742414b81986e4f625bdcc7f17aa0c5461d41e381ca136c0f14b799ede077c2479036956f0834206844693d71e4c34d49bf985a0c545e349bd845e08b4152499f933e185cac589bc933f26fc18a899e93c3086426f85dc93af2db45e58bc30b2e103465549cd85123dd24e3c5952cf105ae0b5949f0d4e260eb388aaa8367050420682090366111a46bd66917a51cce63e8c3906322aba2c0c143042610542cd891f036722344488825105e06ca280c1670e2e54a20b5cb1d19463284280858102d6571c4c18c790fb6085435388d72bae4e4c4758915138e1b8c399871718b5271e1fa86a1043a1efc3db879d0d6a271c67e8cf891af1a9435388d69307140463c86a7092e260c1fa8ab7138f312c1fb8c6a930731e435286a7268121ee284926e8dd34c449428047023114063ed858102d6125c3e687bf0f961edc3e295c70a0231e437489c707ea21ec37c92b30f3921ee35186a12d56260c43d49c78fb6125c44a95d3111a161c48a89cd0dc61be43998717138d27363e687bf0f961f14959955090f71a8c35096ab138e4dbc0b393a313011ba63ed82150f7e1edcae1887b07ea594c0b3871702fa54a441286e311d61e7c2c3939c8a03571c2c086a7092e31e43748501139a23364668b7507f631124e6c3f50d461a843df8df12d5627344c1c40d130514063df87b72ba6))))) (q (q (q (ReplayFast.packedGroup 6 0x143a8e0d615233d2e0e3048b82a343312463b840f192d34a68d08d13082634a28d0c40b083235e2827c6051701412e82591a1238214b482756558132018403384d480d71214035884caca7019c04c51b5a34246d4291904e90930ecc1d3884888db014c2365649881e1f643bb9450ac8b16cc3d156438caa1974982562d82ea5154956931d2c5959063ee93bd84364ef2b18c7bf0f661b02b13c65b0ca64c12a5acf01282622f443047f78cae197c98242fb85f621620a8c7e9251d052e3128523024a52d2001c1510006052a11ec7f70479469622c91a491bf188c46f52bb8c364aea6b1c21b1ac543ae34490ea957b1f6c55e5621875e5952a69c7232d214fa634f93e88a1b1c8c2864e558c3e39529e4c757279151be3959640a63b194498e53ef884251ba054c61b015115ae2e2856a9c930e74a69447988a211e26a2c5d11c912fe6021810f2c410eb65fc8d45075a0ef469e464b8c964fba6a2cd45074a35dab11d2af072e010c5965621a79e035a9efd13104fa43a28d2c6490c2d419e83393df234a36129efc3bd07822d528d2c3bb16d145a6009801b013543de02391a4a0434f7c8b4902105a643daab1c84f1119543e00a801d0135498e03395629f4b01947d24acb8c4a010456540c58352053c00580c4a34b18cc942504ba34a414c293904aa34b14ac29491a4a2d7498c8b55169a7be45a2138c64b04e130668958f9d04fe438a5fccc0118320ea45fc53dfaa1e0b549ef550f9f960b6c8545425960e300c1d38bfaa5db2f2c57d83bf17b5498e93190ab05b63f328b5d16b204e0b4c87f45d7842a175a962c0ad2a1d47fe80890e305a645728f7cd010c4a0104a125067960e309c1df8c02a0c7418c835852120cd3dc61458f70a3d304942918b5a9f5f34049f8958e9f4b192c1394fa1a5da188c31291a49ec33d84296852323fd3d868f7852523d13d7602092c49eb73e847ad8f5d0a423d827d0cfa10a5a148c7d74fa19f4a14947d04b0180022c02ac4c27f2b1158668a582d5237558568de852d209933460098cd0ac1f1b1c37855ffa57a114aaf9cbe109b65a245f2c31117c957667b282d51ef155b613f956cabab148441455d19f0e445413f90beab93469c8cf848d1f0d55c6ab891aeab8746c416a9148aaab32d4491811d2aaa2e02adecfab21ea09fc89a55b19ada0eec5ae558980b223fa931c2d524c555b602c956c86030c045a355719f0e12448cf556d8c3e23faab4d03b02f2435a47fc03311fe090a044c911006a0222aaed2490a42490aaa6c03f0a5a2432988c6df262143ae30e90eaaa6f45fc8c0848d1f0154a68d191a9091a3e2aa45d62705c2408416f9626915f3e1c8d391bd217e4624826805b115d4936926948aa9df450c16a90b6a94342e416a914497572eac5d28c77080a352a926d24d229a0b44861524fa2820b6c8cc4af985ae493c8a64af595f22bd2a45d14123320b5485a5489877e2d9aa42c58d1b692eae5d5841107f631a25d5cb7d07f22e7a57acaf5175551f610983bf28ef1c5467e546b802a008c06b41738f8a19240b98cde96c3086c1098b60a10b086c4bac21312e941d6842852120e950f63129630a87746e48cf91ab1c5646ca9ded3bd27350bf642d82fca77f086c3ef93bea6a34dccab89350a83f116422b84a6a7b3117400b84570052055c2a34cf5a8d616ea578ccf515e14eb63ed95b52a990f66246901486fb0df40f083d88b4b16949d053a39a2a0c646644d6f89be35ba39ad451111a245437387349f2b401407d8f9484c7017c13152df8faa4b7a200c40108062eba55ec7dd15791f3e3e79476a72708649c94cf59b0a0c6467a5395ab360a922a8c7db0aa12b4656887f2a6f3071c1115341876635da99dc48319c54c4609c851495074c445418ae1077229f2541c3b3076a2a0a988cd35157e0efc53c52fd8e2e47c2967d55f15c54b3638b83a919f949560218096a3af08648eb51f18fba577a8ebc7db09c257228add037090544167b5848f21dd438696993c70a8d034600a802301a142be3b9841ea0b755748eb5037801e53ba7dfcb2d07312d8e5b18b669f770a8c8fc4d8d841a33f255ec7d51b191f362cc943c82631f343e581312c91066e0cd8abc9edf0c9c6a34e998b1a3602749c6b5023137c6324848689a303b42684cfd8fba3a4a676c7dd2c312bd610d820f042a2bd2671d5692c8a3eaa66fc64908fd33560f595d4946b21cc44549f9aa7252124b3c96724aa34d41df896092cf27e451a83b912cd2e8e1fb840d081e2e8a65ac1eb19a932ae020882895f3084c106821b15f12eae5ac8209175531c635b811890571b544154c6fa46a487c91c8e2b2475318e2468c458c3a56da61dc40f2b6106be106840d156e50a40d744b98cfa12e261bc0b1015e0812355c7cd0f960c0418186aa98231f343e581b119ca4b321efca9b09b62a5209ac13507be0cf25c0c06b09052dee058969e968f19fc1614b37817608124f8c30f19bd27be0db80d6828705ac0a186a719c5271e597831116a5248e0f4943a82b719f4980414382b605ac0a183111b0920bea38827690575a842a5415b924605ac0a196850d4a20ac0ad89f10b6205ac0a1831111d2125c35086a70d6e20bc4e3492382d6050c188830f0cce300a0adc6b702d6050c188830f1806125c4f8882f02b523a66c18d7b09b6) (ReplayFast.packedGroup 6 0x122c80a54158b9e5052a58c6a717f1519e2a7957d0a95418e0ba872b25820e6413283ce9c5f188c7174f7180b60a0c31f80852a16519a7b0c0452d650ab63ec81890b260ab2785c7251e130f3c1cb4103862603740814f0386b24312201ce212a9239ea1bec40306f92cde15f80b7166d3bce13e827f1f013b967b8910e9d8f15e4287475f8c3e1d7a755cf6120c53a46127892e92db289c512802a92d725b44b5802a9b4f3a446d38b689d230ed41df8b3a8663049c1984e618f8a3e941cb46618cf212ea32cc6590cc2185a718c60f0c021a6a6b2cd6518d732941fe8c6a9acb104c1fc8d649c0f08c48b589d09bc747ac8fe852320d11d7e176875e8bd717ac90d477589821dd26b4cc792b8a328a686d2ad24d1319e21e87eb18831a9c3e84c398e420e5224dc62b0c8a126c3354c2f831e0752615c4e90bc12f0e29294b729610e8e1a881a717210b3e01b81a70191097e30f92a71ca9097612e8f091d56097c17382cf1ad2381a12fceab04be3b940418281179e199421d834598b631e41d48ca284bf09747848eab04be535c70382e707462f0c18a8bcf08723aac12e8f0904be535c70383a317860c5418c843d0582182c21d82bf00420d1476382e70cda08040f796890546398408a8ddb154a0c9c5514bc39d560974784825f29ae381c1738083074610ec62b824f179610e4633843d0582182c15f8021068a3b1c193866d1bb60a7c73043a39d560974784825f29ae381c173843d1869097e12e8f091d5610e421d843d1d225b341678c2f185a097c6159457064e3b1a12fc25f1de610ec21e8c2d087230bc71883a31d8e0c9c61543a38f8610e43dd843b087a536ca828f031e16109421185250f3616cc61c425f887a10e46178c310f861eec1fa83fd07a6310476395050f3909767558439087a0e8ca6a8e912d9a0b2c6188c2f07ee30aa004c25f10760024423825c87473aac77994d51d220e8c16496d11cc10e8e75580831786378c14180591de65354b668e911a1a3c2cb688e61006654841d182aaada310e40f781f71d5a109421194cd0ae92f0e75594d52d9a3a44041843b087a5564730827b05922f0c6188c2d05463b941d38b10aa4310e421d843d1856515ca9056cf89d62132b66c08305ea3a42b65c645093e0a84316866b2d731f9c3604129825201140ae5243a116489429192429503084c10b8a80abff223448a83bf0fb65a4a349c6710d2554fe5dc8db90b3236da400c0552d71021e0a68801010d247e2e785d10936067240cc5cb0ba254fa3bad5ff2b1d1b1631188192c1d17c63ec83b5123e22343ba888a8bd748cc290922e874702941d185eb0bd2098613082b4874709041d1883b0be2232415a43a38d8a09021bec3a3064e1c5c3a7837d122658321bec87710fa0df27aad31d01ee5a7a46cc71f0ab9234646c88d08dff1bfc37b86169e973d2c7aa83571e890676322847e833306740cc56bb80865aea266c4cf099a2132b64c64529d9219647e8864a53718d423548c188b618bc460525d8d4a133a0ccc199005513360fa84cd0b0937d61d7929a8fcb1f9492e475f9bea4b523adc75b0ebe185ab63c6a510995b16311851d0ee20da4b0756c380a611c2b60c6430e46185ab5fc7e30d815af63f485de918319e430b48a79182229a458c8bf11614f0e33893c2a6c714d49b156bb816a00aab5cc63908dd230e05780b510992016042880511855ace097802aad631fac2ef43318d9a0cc2159c2e307a60bd4159554f8a362e2a443c625110d4a0e02a9282a74b086c9d252cfa59e365426f8d8ea8c710ec39087d08feb084403d87f49f0b0c7ca314bf98fd64ecc278954f0fde49ac7c2957317f2389a70dc0bf1c355aae27580eb252a5a7e038969e9fd3196c3298616892f125c9354fd39fa60b7c1648fe8865f004c19756a7802a008c0695253a4a609dab4fc65109054c869908244ad3b020403f8a78ad331c9c2b1569587ca5182b46c6a7252a5a341844da38c0617ec3354d238db20cfa372cda30dca348c3738da0a963188ca585609ac124a52375c01901de09d494a46e58dca1baab48c6db0dae1f422b2c7230fa21b6c2b2568f8a624f42b46c0ef05895a2e71c8645170201c494a5689853e0582b42cae3182601ec5ae567f9182226aad6c6d10d9e1f423e7c29926e1112e10b87dd0f9e112aa63c75907e5518e10b841308914d9e3f387ee9ddb03949b34eeb9dda3bac10253d78d3e093c493502d8e3a1c6c30b41e58896079444688252059041610b8104a77747f4902852123d549762d685dea13b085c03d8321020b4eec082502d8422518a469c7e10f3515c61df939a8aa71a7c21b85c5111a224444488d3298e23dc2b885528a17087427580ed0a16046a43dd02d213915d63cc81d68a1756b49eb84eb01da4c6422c86a5109a17443f1821d0182032c066926b0d824a8434b94f30c8a556492e926f29da156443d850b040a4e246a193851ce20aac0e6967f05463a5c7758efd0aea3adab3fc0831d6e562c13d89a0ab5b13ac07695aca7af1a94275821d27ad59ee0eb80c1055515662ac806f090959e638f8562aa9f03acaa7567789124fd467156758c9a1f42b38c63908e159be93787572a461e6a66fce75061a1ac466f53858dba00ac9c28065061959ae00a801d013159a610b8448acc32024a6556158da6)) (q (ReplayFast.packedGroup 6 0x17476a8efd00163cdc054862f0082189422f843d1c260aac5288e9707a60b4467f8f250da614ec385418b9ce2017476a8efd069e02a4020862500163cdc22f843d0eca1e4c0558e13055629446618e9710820f4c168888519fe107c79281a1025e14ec7da40ab9e6639c402e8ed5069e02a402086250f8607dc17482452a9e56044218f251c822034a5381ad0b06544c74b40a99e7639c402e8ed506ae002c79b8083087210f4055818b1c26294474b81fd1dfa0f4c05441fd887253420c5c00b1e6e10e40fe85271e66095c0c58efc84af07f42908f25025e146402e8ed50082002c79b8439087a0ba4717883b1086232440682571d2e19ec16380110142057c0d080c884af020c1598eb683fb017476a835700163cdca6a8e9705a62e2a0c5c1d1297502ae738805d1daa0d5c312800b1e6e117c04184391c820aac2968123121638947998efd0f32109c0d08eb704f64aaa02ec4390876541479d805d06da515c720405da9ba3c94a828f3b0d8e148422f80ab008218940fe8439040207bc0fb843b087a515c19f833d1c82152c30581210042340c68c82c71c923a5c77582d31785002e21c843b00163cec02e94cf1da901760058f3b0316017412c40a9998e331202ec0a9119220ec02e8e970c3a010416a8257048902a60c5800b1e7602a412cc6371ce102a60c580c100ba3a5c30e845f046a010416a82ab04ae09144208885015206840e681cf1dfa3ccc1e990ae8153017474b82d50c3a010412b8245107e4b1c0c580c108be08d4155800b1e761a4c16a876501523bf41e9877319fe4cdc7998f251e2e15dca5342578316030422f82350556017474b82d5008218740fe8439040207bc0fb834f06923bf477581cd084e332c3b293c30481062e02e8e970ce2187422780831c2600ec16d80a5031639c412b81a12996201c40688c910863474abf82590489095e02e8e971c26062c73882551dfa029416d803b0ce2187422780830872095c4648d1d2afe0964a7193c484b3089c195832911ea09643f64257887223f4a71869284ab0b641a788c910764b520c5ce130076017474b800b1e7618740c581a104aa3bf40d38ef91c81095616d80830872109c3b286931d6e23f417a963e83170b6c04194cb100e2324663957e80bb002c79d861d010607f421c820103de07dc21d87c9087a544478b866f00ba3bf412b818b0342535c70981d505de029c12a80c91ce2201c4079399250e228425784690ace0a7ca538eeb0ac23c941ba834709ee341212bc03b29ae384a0c5c05d1dfa10f421c95111e2e002c79d861d010607f410081ef03ee062ca6b8e1304aa39c49cc829f1dd60dd41a386c284ab029c177866f069e4b549e2883b10864a1c40684af0192159c20494a719fe3c920c5c05d1dfa10f421c95111e2e3904091835129ae19bc70982ef014e069c06488071016203c943881b120612bc0a7928b26a6159c28c87650b7a3cca02ec43d0872544478b800b1e7618742278083044e10eca6b8e130076029c02e8e410246062c05487971e6606a42948b8d1736540412a93a88317002c79d843d08725444a6b805d03de07dc0eb8797084902a621c842680bb3c5c0058f3b0f8607dc15785831e66529c79285690a362c02005c439087a017428c85210a5a149c7928e411e6653740978ed5031602a4738800b1d2e5444a6b8f170ebe384a005c0a91ce2010402e85190a5a39042938f330a423c9409794dd1daa062c364861d089e020c113867105aa091441d88c9023e23d412b954b0016331c15a42578106095cabf825a815301742908f250a5a390409785271e661464054825ba986384a054c05d0a5a39042938f330a423c9409785192af23bf43b794dd1daa187417780a91e2e544c74b869325020b62054c05d0a5a39042938f330a423c9409785192af23bf4177868929ba3b540c586c9089e19bc054418b86ae0d4cb668e7080bb18742278439087610f402e8e972a223c5c33794d71c2600ec99c80a7112e228444e9287103e23ec2578ded097e062c720825b06b20dac76a8efd067e182ca97425b918a19bc04182271ba610bc12d8ed529ba3c94363812509f6583c2b7847911ea1bbc0a68715293a1dac31d88d484b7047c11386c9024623d43f6825b2a95062e4228083044e374c21783d71ce20144a928ed50d9223d431f863d0c763c3cadd8de900b20034093818b13521bbc37887d50ece1db49fd88f8935318b40fe820103de07dc1a69285053e3baa1ebc43908764b541ab950280bb01744d494db1e490176338861d1ba6020c2178e4107ae4ce402e95211da90f5e72086710c3a117c6e98083085e02ac76a92b500bb0d6409186c9007e113c11388971142227408f88f5103e017447d954b066618ec472814d0dde1bc40c383d704124c8a4d4d5151ce226a4b598e12935304bca6e8ed51352214479983d30a6a5b36abc8efcad67545473895c58c5a4cbaa6dd5151ce2548476a86c909ea049ca6d95c526724cbc70955c58ce218742278083044e225c46488f5265e384c052957f04b200ec3f655218ce2187422f844f0106089ca9294dd01563904792803b014a4ce409286c7112e1fb446488f504b255faa8ac43908760b545c5950b86da0d5c7209503a8ae3b52a6dcf250a4210e421d85fb0bfa18b4738951517160d5ca8154b7a032) (ReplayFast.packedGroup 6 0x213cae3828e89ff161c25d949b2b8213fc64d4b6d863a0c6c56a423f910a2e5c341823e913f127c42a8885172e10f4771806716da19ec44f87e70fa208fca0d83d3171a120a11fc885172e2ad436e843d1dc6116411f4b97a5ae3d54185423f9eaa194493481752c160b149f383e9047d2db624f8855110a3b8c5b686030c9a1944b468b8d9cd2471a5b6c49f26ed2c0698a906295f35aac04e4ae190aa2aeea0d95ba956b39d4a0d8e9c941f127c04e49a993520da405449a9935240f41a9903093530d441b590d08f1b1e343c087d08b7f33d42df49a1acfe138a42ac49f10aa0272494d6910a29242e360864526ed23e61da95d691bf193439594ec91ab03b4275811a90ab215498e849f00ce1914add9377110a19ac27596cb24d61f4c3da87eb0fc621e4076811b043a582c9da934911aa0f3cb1148d597de24942e388d5190a2c646188e9118ad235618a8b732cb630f244fc64d0e3e53b242ac85509d656ea42ac49f00ce11643f388850d821914add94ed01da2152442c6a524c5215616386790fce21e4a878b2d02363fa415b81ef0db65052420c06710f120e611081508ceb19d433b87d0875f059c1d7947890170c7c6064807934e24dc18c89a08967189425947c98e565a8a3e1cc4715420c845e247bba11a40ec1ab905c8ee70d8c1ad92188ee30bfca1094928ecf2f3c18f8c028ebf1abc30b867b06151b0e18e831f181d1a4e5708a9d06362ad231ec18f043a081408d80cb24e118ee33a867b277118e687182df2021171e5ec8bcb16da596c5ee45bd897621322bac2590adf04e495645338fd24f32292d0e921f6148c81d44c98da614521d1c0f10745131e37a86fb0c2d12ce02091fb08cd12be8118521205111e601d8464853b0a74a52442f8e420e6220fc41f062e0c5456c441f99ba0c8455d43d38cf60f4a200d12505ea45521fdc6c906650f5e5e78c7906422aaa1e9d493058202dc18643a389662132196c28706571894a7e4329a63a49a49ba92c1270d0b663528df0859f03ac18642c781da1a94b6742b78e3e158215ac67b2aa50acea1184e903da213433c9296855f0fd499f8fe715f109761fa825d05ba439212ec92921860ba47fd425b84b60974543808114ed097603f807d15f5096e5e68aa900f62c6a12cc72b2cc9095e8bd835520a5095642a8d1c848b34349c3423f840a044c04e41fd898e5a7a0edc65b205902e605c84c9096d06b613a934b00d20c2a0d5c4a126bd062e2bb851482430d5c1b4836d20ad02a6054835506ce4732054d06f069e417a02ec2650619002e99a8704800b002c79b818b1ce2017470994d71d2e020c75b82d50c3e09ec17a800480bb3adc0058f37031639c417680390356020c21c843d04f6395441d8843119220340908e972a22375478b400b8016097402e92831ce1017602e8efd087252a421e8f3b01523324a6a85c68357017477e84390342108a090c2f52afd02a621c843b2a150176005825d03de07dc1fa80a91c8201740d68121034e06ac70994df1e6506b60ec94df03a90486090843917222e4c1fc8de6824301740548e4106a2541476a40aba97a2e8c2008b9c80bb02a472083f5087210ec21e8f3b06d6062c738803d0c4601740908cc31076210442288fb035a3cdc3b792bb1a22283c6848ccd1e4a537476a81230d920f4c05541ad8152390479d836b07ea062c738803d0c4601740908cc310862074005825d087251040d687711e6614c479292b1082a102468541ad9cca3a5c041843d198e333202ec18b1ce202a47208f3b06d60fd4005825d0f861eec3b2879f0f3a18c40d6925100ba14c479241ad8f860fd43dd879d0f3e1d940c58e710152390479d836b0016097421c81ef03ee384c0ea81a71722237c79294dd0a623b54a7083d31d2d062e005928304b904860548e4107ea10e40f781f7297e384a054c00b04ba02a47388639273e10e421d94571daa048479d835307ea1f0c3dd81ef03ee3ccc3cf87711a22347c1e983fb1d2e2e64a6b81da8243002c93d825c8153002c12e927b087210eca2b8ed5069e0fd43e187bb1e7602a4799879f0ee234da054c00b04ba02a47928539025e3cec31184390876515c76a86c9069e0fd43e187bb087a3d64a618f370f3a384c3b78d11007238bc12a8a0f1a123334196883b108a02ae41c8e9681533cec21c843b28ae3b541a783f50016097404187c30f7610f40548f331eb23cdc3ce876f05d6314a054c62307ea161c3b896c50f3e347c6848ccd121e3444127884507f208fa02ec6c70a4a188c01e86f1295e330a005c05d1c8202a4060800b1e6e117c0f781f702423bf40ea80ab034e3b54a8294dd1e76152c9bf836b172d02ae0058f370152030402e81211dfa535474b83d30155048621c81ef03ee108c2ba84248157017472080a9018210e40f781f71dfa07541d1405d80163cdc756805c8153002c79b805d299a384a02ec45f00ba02a470981fd055502a60058f3700ba535474b80a90f2a39c4020808308720b4c21381a11d6e5984443405d815239c402e8ed5008218940058f37087210f477e834f03160ba405582451086203444f81211d2e19ec163801101420084a808519059e032472081a102bd04861a782e9048a20ec08f88c9014a0f4c15b8cff266e17d47928f1706661b4c2998577024214520c5c18b1ce2))) (q (q (ReplayFast.packedGroup 6 0x18541b98a2706362be4570919e95f311748d94ae18c421b245704abb93460d3436485eb08ae11749ef862115760dd413e90fb15c30cc4438890f1d092aee2f59097050e44524d1c847069a268a52fc7210725211e1a680a708ae116422e8279108e486c910829b2262296e1ba8a3b94760cc2423c279069a1b242f580a70c42211c29086ef1212243c08f884506620dd4b1e829b212d211e13c85eb014e116422e922f21f6010414d8243226e20ec1ba884704c528ee435927f04c5232624584c108f24af46f6486983260faa432c869119221924d7c0a7002e122400f809a91bf010429086c48bc70a8c04d459b8c4a3c4a2bfc45b08ba296c46f857f10aa15f452f81e90f66178c2cd4953850e467a4a7ca03122b057453048fd88ae11742d78544910f1d14aa045258052115c00b845d0a324d6c292815f03a243f230dc029002e54b2053c9151476029c4a785ff08ae005c22c8ce30d76489430d82e124ee43a230dc45708b6029c90e845919c61aec912866f12a609e47d1845d2442486c22689cd21d20a5489882270c7e221c91386c70c364b6a443c0a708ae11644a98fa304f2338c35d922508b6487433789cd21d20a5489888872436184401489af0eca1a4447e884704c60dcc1ba8341239d26be4d786110bfe1c124e6c0331399221e4a9827908ae029c7d1845b243a253c22c91eb053e43a4019888719c61aec912866f05c2273630f8dfc935f19944a9c457014e3e8c4a785ff002e26bc144928521d1029e0538887922a28ea414c45b08ba43cc2b490fa814f029c2f5c5ff002e49da053c0a708b2115c671894f2bda254c2f58949105212347ba8263108e20ec44382e10d763e42414c5eb08b244cc22d922b08ae57b4312895319c6253c35d8f9105c219bc95388868bd7254c22b84592bda338c4a789150bfe116c22e89cd0f9e1d1435d8f9105c22aec246922b0bd620a255dc45b08ba3eb47d495d51f65273622b84592bda18944a98ce3129e116c570848d051248ac8f989cd06c20d8c1a4835b20f248cc8e8920b278e0f741e88abb22c92b8622b84592bda18944a9894f08b63ea47cb828713fa0d841b1834906b63d7c7d98f8f1f3a4f1c1ee83d11efa2aee164953b04812ad633289a2814f116422b801f0c0e0dcc55a95ed15f2029c13a8299144e2b847cb40a788b2115c308837300520d0455a95ed15f23e3c22d8fa90c4a254c671894f0bfe2aec053835716d23eca55ac61106e600a41a085ff002e4a1455a829f15752be622c848d0c220dcc014834123a2116c915803508ae338c4a785ff05122be455d8b0106ae48cc5b4c7450e121aec28c8f9105c220a2580c45908b648ac22b8ce3139a253a57cc459091a0dcc00f860704ea0a6451391f315c30e741d38960814f11747d681270d9a116c7d484591f4e08944a7860d089a25247ba824300be20ec3f68847023e02b40538e4f06663df47a882f307a2545a55dc459157612348e891f306ea44ca55dcf8f1f2e0dd47ba4ab5803e181c14a8274939b1aec91882e10cde376a4dac4c123f126c62c592b892a700d40208f6a929f245422b84592b9228ea4a4d5f904f6273248ad41f122a26c426c84ed09de198c4a98949129e1f6c41683bd2bbd26c648a89b10642289a4d8c9151f0e01ec4d2c029003e009400b896a922b199c48a495b8c4a09024a4c70f0e2a54e44a44915a83e2454416895b0766268a48ac4d908b2117427684ef0cc626d449c89b904321f6c9c9855111d626c448a8d0f2b7e2692131c63f04c5298622b845d14bb4dfc913908d0a46491250bc7bd0f39283e50b8d0f14c1134622c845b09ce13424cac157175920b6014801f004a005c4b6412184ea4df2054c121015106d641681b4932318442ff845708ba1c142a248df88b61174716459b91be166c2cc8a5c91bf26442ca89948d631ac422c845b01ee135a460c321236d22e638f9538913f49049118521248d221622b845d2482488c291908890ab06542bf480ba84e204478047a581ee1e9227fc369219d0a3e6ac92f4847f127c7718855087a2214405828f0fce1f4411f8aba851f127c42a828f110a283c9be96ab17f25a7c48588410fc6235410e84ff25da171a27fc49f00ce21544428a0f156a2e5c9be92690136011cb55969f1082235410e828f12161f8ca2784ff079e4b041ee889f16de0b8c21f8fc2913f419c869484facba438a405c64d11be566c934941a89ff215427f8aba8ca3202c54d44ff89fe0a3c976849f10aa2ad49348885172e5a7c420865105ba0b7c170884f15f2513a427c39b25820f749bb901289ff127c42a9269156a2c0424f888510aa10f4771926911be08fc3e887e32d3e21043288f55046a0a3c5cb8ab508b213fc35e8831179d13fe96082350dba2134a27868507ba0ce430b84ff1182213c16e88b8909f2f2c5ee8bdb18762f1227fc83117962f745ed8bc50c5230ea147c49f10aa221421e8ee315c249a446f823f0fa21f9c147828726e2186424f885515c2221421e8ee324d2237c11f87d10fce0f3a147c49f110a2b847aa969f10aa10f4771926911be08fc3e886bf109a1f9ca278da32ab21f8c3e98c67156a582c420824d113e01d404e88d5043a081c6a984ff164a32f45c28c83197e0f04b199563051d13fe27f8c8519822e1c5b483bb2cb513fe27f939d11d6) (ReplayFast.packedGroup 6 0x6cc50588fd132906ce9c0858b2cb6281c257898682cb20b414b87d912ce15fc2ff801724ee1844382816512f6514444888ef02f6265c0f084af14d629942c5938082f700a422b801708ba06840d9815702f5078647e899682cb1f640b281e12c1a24744498ab7112a3e1422d897683c318442ff860d0c0e116422e87150e2e238c687896282cb1b9c3ec844d08ae1174a2882130a5e223444485f10f5a1c443898717104a21d443e868b21d659242c3854d027a2ea41b8836f03c2059411282d50bee0f6c4368334852f1f6430885ff0c1a181c4e1895f13b20a5c297459da27e42cc1698fec8aff20b420784131385140634f88ba89a30ef4b2d44af8b52215222dc9570d3a24ca158c7eb09e21b0214bc7150e2e277211dc45908ba05a40b38a0e84731054a2f942928a108ae4c685b314ad056600490be804b587cb0c90be801b587c926400980123f9416f914a80130b241698ff680030024000872f064a17ac30880290bfe005c30a89fd23a61c143cb90e306aa41b2004c001001200340ac872f0c2217fc01289910e050566014801702ae0034115845708ba0562012c22b08ae11749db802502b3151c501402587361b8c22c845d027a282c4b087db042a1404a9589f31a1e2812006c6e300021cbc19285eb13a6184401485ff004a183422b801708ba1c1438487650a8e04f40ab81a127de0b140068239069e08ec39e932d039a45aa006c5eb08ae116c22e90e921e643ec2ce90fc8013000400489fd076a289a004c5eb08ae0ac2000c0090002003414b81588563435c8f5862500821ac214bc22b08ae117469a8a031172151c37e8a05027a28449ec896110aa525c50389b1141508ae01480170a32057422b845d0afe221428f85292441056600680010052115c00b845d0a8a253a006c001045617ac0538025089a115c303845908b6117415884d10d9a003487490f321f643bc88081270c422b8429086ef06e6242414b90970c7e23d472e86732155003615889d308ba003417482df0072056431284af0a322984af092130a424862257c4d1014e007c00b84af0912178a257c45d0d9a186a0acc457233d003622e82b10d9a1344000822b014e0094306844d08ae181c22c845b02b2003490d921d2442489c09386230dde242408f833106660dcc1e88297058a44c48b1863f25b1003626880a70c4a0104151800c82b300a422b801708ba14645308159039e12bc80a400d88ba1b3426880010456029c012860d089a115c303845908b61d0c90d921d2442489c09386ef1212243c08f833106660dcc1e88297058a44c400691628e87117436689af0c37119c44b88a1023e186a366c6cd0d92491230dc4d1000208ac05380250c1a1134303845908b611744869237248a48cc093833106660dcc1e88297058a44ec8b6800d80be02b400644d1800200242f5845708ba435c8f591fd240a189402086cd0a421bbc486890f108a048413c89ae85630ac4004845923e6116c8fb8001014e007c00b861b04f24d8404d84d1094a26d4500461b80022ad469a4469ac3e4622158c0010e8a34d2000c00913a618442ff800104720d3c11d835506ae1cf4234861b05621e5c29290688c3700a400b861b211911a6000835508d215fa358c45708b611748f591fd23ee480493086b08aff115c22d845d20e6151c83e9083211215a428d857e88d3274c0008239069e08ec1aa83570e7a00a400b845d02ae07343a1846920460b7c8d94743802e00a40ab81cd13a6116c80e82df235511a600b802902ae274c0008239069e08ec1aa83570e7a073422b8469202a0b7c8cf446993a6000411c834f04760d541ab873d002e00a40ab81cd02ba14642348897118a4ff481282df23711cf60148457002e116c22e920724264864907906d02ba14642a092150d632e3c9fe4001864a17ac4e9802908ae005c22d845d21d243cc87d800121c6105c20c835323a6167488090fd0c2b15040ae40018bd6002486b8029002e000430a910106b240ec30dc1d102ad185630885ff0f2e14963a28704800317ac292845d21f6116c8798e7308ae43a43088025000a43f441493fd0afe231c0008545116643fca75932d21561cf43a188572d2a3102004c5eb004a183422d845d108e00241a3834b0692438c81d90f321f6440429281270d9a0ac487e882927fa232c4638871116653ac85582c5144e0f441ce83348563150430d40098bd6002415882818c2a0a1c14090968c2b42fc13e91148563002413c85eb13a6029c00f845908b64e0c3588a2706360eec8d591a712de13048d787f90d76354a090c6252c790026004886b0bd6029c22e90bf23661894b1e883b023e0cc41b983750c2a4452004ca2710d604844e9831100120ac4053801f002e0a6c4d1892a801317ac22c845d001243ec51d90ee8013189402080092c790ac62f5845d212e44dc3128331056258f2090c9d3003e181c1b983751372289c18f8953024224e24dcc5eb13a6009430692570586425c164910a92a70dd443588470bd6274c053845d074e10fc14d913b212e44dc89582e105be052c89c8fd729ce4102435c0a708ae21ac1b983752262185614d861490d7115c4a9845d2442116490d80a7066221ac93f826322620a6c053801f002e26e44d1c6630135254e22b85eb12a643a2423c9d308ae0d3442389a31576)) (q (ReplayFast.packedGroup 6 0x1c32015c0010055185e000861690e321c41648fe290e342a41668fca90d721ac6a8486f9e723c1c78c82e119551b6e36d85790a2d1bfe00092a30d061bfa436c76d0d21206e1b288fb10364cc2435c2df05c240aa434cf03216111e6227847900764ea2213d291084d217e116823102b110be119822f085d1d8e10787628c0b17f430248558c3a232230ac0450c29211e1fa89a8905b08b4703482b84f63bca414d55f259d208e27796aa8ec30c5c9eb46ab8d561d8238cc71b0e3116be0cb85ae8f9b01044ad47b18db63b1a02ec6a700b91ebe10d8a808f5b172c6334779ab161842354c0b32d290e8e35483a28d970154b3845c58b8a1b2a062c03701891dde1d58e8c8ec71f5c3e646058c0a20aa3b0c67f18211d3e1df8cec8e8712245ea452f8fb214ba20dc41b27b91cf63eb87788e331814b5246e7874e5202358c7dd1b151a2e1dc961083bb27440ee8e31045a08c4012444d8476424485982851ec90fdeae190bc86fb0df41c841dd93a2184411993ef03ba0aa450e42fb8c2227d415489c083bb09e400e822d045e08c400a81dd2136441c13f80951ef1077611993ef0b62142c17d83f7030a0fd43088a1f146229641d88f0110ba216c43f8889089a110c3d381dc87ef142c512818507ea184442c888910b63c0452142fb830a0fd43088a0913ee0bec4ff41858c2208c41fb818513a20aa48a0861113a2186e1888a24830b08cc118818526e628722fbc0ed10990fde2fb861b07f20fdc4e0461b8bee272c1ff89f68bef08cc118818526e6286430d89c88be33f641688fc086f3218442f81e706f21ec21bec721079d0dd63ed929e85ef0c644e542ad8c220c441898940830b184415682f7055206141188e3106ea457a17bc2f7055a1844116823114320c44718924c86eb08c411682ad030a184415490a105c21a2492642f785ee08cc11883eb032651aa17bc1850bee0ab20c2c185055a08cc1188413083a1a2c4348988830b0ab41198231146e06141fc8411144221a44cc4185855a184451b8311046206144dd82f7049e2854373941914410bde1568611146e0c442f84185855a18443098233045a18041188a0d030a2884154915121420c9c1ab8a1522c21c443824185855a184451b8311046245041ba839b146e0ab43088311046608c41f5819313320834221889106e2299c2e286e7142a061451b8999041a28343088437004e08bc00a897d02ae059c0a081e705ee40fa1bac2ad0c2228dc188823304620dd41548a2106e20fac373819314ce061450a89990b8a0834506839d06fa22442214375946e08cc1178231221245448a98375142a1c4453883bf12f911163a5874d0e9e25ca1bec611086e08cc1178231073a4714890915306ee0bdc0f3437b9112216c448843701ba085c493837b03cd0ab61198231144a27a415686b1082a0fac0c98980855b28944f482ad0e32184c30089c10e0a0df422247199382103c1be874508890ab615686651382184c119822d0c022dda389c667012d1116308822f046211121bec37d0c2208cc116822f0462496c1ab90a105ea4252388c233045e0f0c52f4445a33644bc17a916086fb1844119822f046245448b882f5223d0be61be89f6855b289430889ad062a0ab4309822d0c02183c117860913d2272435887d922223a9c85a827d088a224444482f90426279a377d085146208544b246b18d62272a17cc611086e08cc1178231222245048b8824f05f20bdc1ea89c52946079c38789d6889b112442c8974855b0ab44dd86e7142a08cc11883eb03262664308824f146e0c541179111081a2832156c23304620fac0c982ad089a26242078984889b0ab420a8a24855b184422682ad049e2672226c6e713890ab6117822d212a08cc88f823122120fac0c983ed0e960dc41e886112b16272c4ce89df13020e942c9820d055a113473c803906ae188c9908d1c8dcf08cc117823107da0fac3de96568c37102c4fa40df81be186a366c2330462560a358c3fd13911a7603f808112611a2e4e58a37080e286230dc3bb213918464f6860d845e08c496b460791a224b22ffc7df01be4f8a2fbc22d046217dc2ff8fc5059a42822ffc2c905be3f722fbc22d046236c22f8c22f222117ae718916a86e3067c1b845e3841e4b7a262c477116e233c26287af2bb507860f0948e8b5f0cdc1f9459d8c4a1244ac4457f8c8e0a6c9ac44af807e1884437445d87de0fac34194fa88b703b4a6c4459ad2654f4a4e44578d4e3982226c7d90eee11121edc0010eba1d847f44371846608c43b183f283c705e47c340a78c42119a00fc69f03c5005e3ef93bc8003029c000801f002e198c332809a82ff1c640bf433581be137c99e89e0852f030c1548fd884773bcc772422ba50e4b120f0d2750bb500a63eb939c8003000452380010c2200a42ff80170e1224520bfc4f72cc500060008a5282cb0854aee400193fa26940b287650052005c4e980010b66055c5d6822b0f2e050420b906c8003029c03a89d30772115c22e85450a8e1b8c000813d02fe208c439836f081620b20bdc36b2bc505964e98165142229cc4bf83b9047618442ff870508ae117441687dd02f6084c205899b088e5394448813d11de15342c385af270229ba0d9cfdb0b39059630885ff0e0a00a400b882d12ce0a5c0b28d3512c2084cb40889111de) (q (ReplayFast.packedGroup 6 0x6d44a08951126251f44a341b5830a0fd40da807d12ca25e44b8821728ed06d60c286110466009c116801503be02640ab81d1063207346158a3314563d2c3778a3101fe15420c3c01d002a0e6c0a4c7131379040e1b6905481bb08cc1168231229e427c1ab915881a308cc116822f020501de25f91bd00ee01f41ab836d0c4644f4886904502ae05740e685191fd603f41699177048212cc41d917311463c1493c9174813308cc116814880ff08cc116918d21660d5c8b7402380fe00bc0c283f50d4a008c04c80dd01a2254426c88f91281037604c807f0c2219944b38936813301fc04c8665062d026603f86110632008c10c802f0d4a08b411780d109b213943048961054a0e6c0da4023805e008c308894d063228c2011c4e9004501fe01786a5013219940688187005e1a9404c866501a2139403f822d045e03744b082a50736250410c81b594661544119822f1456579412c87171425061e2748a4c813301fc0178233003a08bc00a89ad041e182404c8745030e297c0da8a12841f1a9433184e501a1061e116822f01b2061c27287450c1101fe26c807f005e008e0c286130046183c35287eb01a24a5c45585df02a216840f685bc80ff1364017807f0d4a199406841b58c2208bca22407f89b200bc116822f002a1a9406886630e8a595403f844d126e13844d54187845a08bc11d83b1216501fe01786a501a2198c4d9807f076228c2068c1850c26180499696bf0e0901fe4d9894d005e0054b2a8a3f0c1201fc3a28f80805f00bc06841499eca3e347bf4103a21a42441ab911a81a3008c013801d002a25b2017c149128600bc26c96a702064f3c0684149928600bc0818943131627ec0178149148a1fac26c8027003a008c00a896b0fca177c52a85870b4208e40c48a488293184418c8027002a14640a4815f0c2608cc116902f208a0d241ab904704ae1d14a6241039486137c52640d19c6220b2067c233045a0504064d053208a0d5c817402f819e032401780d1149a262c10c818507ea18440c381b50626030c081881311da223ca048859146e28643ac8972830f06141fa86110b1a061c4e58319276106d64e4837113bd061e10c818507ea184406181b50205033e064802f01a224d44a6893f06e2252c2c6893b030a0fd415693b11281032601780d1030a18441198027045a008c1188015019e03240c38935129a24ec39e9349055225543ca8fd3127a055c43d836d2085061e308831305ed0326064802f01a206141fa8611126a25144a6893b041e061c1548f0110c22174477887f27821e9c2ee40c9805e034430880c914b2278c4c982a90416030c780881102050326011802f002a033c1e8861104c603244c282fb1382030c40542638c2208c44c7829713a903260648981004e00540ab895d02824132064c6110552202c061898a805f0bc4068818507ea00bc4a693bf128100be0c28611005e032406e8a6d14b2108450f89e3055252d478084a910ba4f2443f8d8914c503760c283f5277d03260c283f50c2228a451b84211432272c15494b51e0212a442e93c910fe35ac516402f8c220374119822f05f229342e182190fae00bc514844514261a7c2f58259134e28ac2808a230bba0cd447382fd050a198c2a88a32805f1f5c0d0818507ea184442c93b124da2244444858b102a22f442d85db148600bc03a80c10c2208b4117823128264fa47808eed015a53ac45a87fd101e098c06480d90d7645aa17cc18507ea184421b82f9146229643ec85c90d3e49b4b3488911112222c45e885b120a504c780876113660de450f86cd06e2278c3a58a6305b623dca2e856d06f50de6a5187170cca29a217cc18507ea4efc10c818507ea184451482f914320dc44e58a2d29224d3447388ed10b6204c78082db284d0be6308869f088a1f5c10c85c301ba10dc119822f04620be45198665134e093c3b09107221a0f541bc42f18c220ab417b82f08bd7184421b8233045e09643888a2b14661c54995939285e30ab449d40d18bd6258c118822d01a2008c00a80cf05e240844e842f181a2008c00a87eb030a18441198027003a08c434487830f32179410381e907e627445218943131625b450e80e501860bc2403c317100e259e18a894092c717ac4b143178c220bcc18b880692c710b40c24961803a005404b40d181a21aec41645eb845a08c4b5389d1276e17aa4afc1f703de59ea455c62f11551c2e314870a92b701bcab045058df214142a24957817e1a1416140db90fa036a4a9d0e706b243224a7c3b32ba524e614f824889fb049427e46098c121804335474d9f624894248923c816302c44f740298e9a162c47b88e700511d7e29a8512847b1d5430b4225844a08f2324c647045e18a43a092a32b5a1a0c30b46078c9259d20bfc60702fd0006000875e8c7b000431e44c78002131a499c00128a5076e00081da925b00047b0465980021962495c0012d751d6e000875a924f0004b60419980020662490c001185d24760009384922b0004986418f8002063a3fbc0010fed243600096269213000481648fd80024faa471c0012c8523460008fe8833700040cd457b800215ea465c00125ed1abe00086ae919300049f348c780024e2245dc00126dd22e60009292916700044904893800243b2442c001260921d6000927090e70004939470d8002) (ReplayFast.packedGroup 6 0x172c011822d066a1bf46e380c3194217342e8817b06f605120bdc0230b962efc11680c3194214ecaa18cd1031205ec6f9418983520c5a0bdcee71bdd05162e585cd0046370409f85cb0b9a008c6e080c31e3a32841768bbf03121f043dc8587066a1e846c183b50fba06bc1aa82f70ad23b3a070c1f103f23be431b81d68187172c0118ca10b0e07c40fc85cd0ba23a7c061862f01c205140f38d6107fe05ec30586d30d361e5437c81d9271613ea0bdc5cb149a06340bd8d4683cf1f040fc93ef1c4e0fca0c6c62f03fe1f1c1ca83990c8e231c292417b8b9632846b083ff064e52a4762414581c2030c2e58023149a32843e081ff03f21f1c1168335177e1be43ca88c7082e3b141f786471ac20e647b7413f9cd615a473740c38b0e030c19a8f2b01b6038601185cb0b9a174474f8dc10b9e3afc1b840db9ce6503c79e40c38b96008c5b387c10f72161c3cf83f50eca172c2e680231b82293c52585d11b5e32842e78dbd0b8205a40618bbf1e5610846c18d610862084c1d98751031a0de467980db028a04fc14b8147064a167c97a88e1110203840f340db8b9617346e0818d0ea2084c21885cf1b7a05a43e585c117521fec06d88208187173c2e580231b7a05a42e68dc11942062406190590766360a061c6bb0406172c0f880c10186046c57740238046098c2e6817b041e0bc417e82ac86f310cc072883327810bf60b4820303e21f7c1d996ad16fe4ebc20584d909be432c9f98a84855b3a645d3417b9e362bda011c02302cb038c0b2817b16760eec3328bf282f70ecc1d88665160d05960718b551a2a0edc22240e39b4e36145aa83b91a29008e0bd85870f8217342e880e3004634ac28f8d3511ba0fd468a96050cc63482071c5cd0ba2038c15681650b160bf4b4193af0ad90bf607185cd02f6198c2c6416581c6173415682fd02f616340b283f50ba236b41bc86631b250de6b038d8082cb36fc0b4858703e207e42e681d9027a05946e287d70951059609e8dbf0ba2162c3318db3042a05a40be8821119e5a0c6cc965f02c9038e0bd85870f821ee40f881f90b9a174407187a10f3e076474f94f907aa23746e183719e3215a479340e382f6161c3e087b907ea038c1bc95d718f2361437e879b1e560dc4222c66518050de607185870f821ee41bc86fd0f363cac33285cb0ba211141b886632ce51116331967c8807080c0ff81f103f23baa1bcc17b19461eac0b083cf184e08dc72d40e387ea05ec2e680e306f2575c33287aa86f336042c48d7c82f70de43ed82030b9a17440bd84451b7e0bf42b680230e2a05a410a840b0ae614bc44a8d491b8a36cc2a9805d080505ee2e785cb0ba2327463c8c4b163a32c410d87db02ca05ec9d644458b9e17342228dbb16ca36046988715042a102c67e44458e5e080c0ff81f103f2111402e83c91dd511162c387c10f7207c4222849316aa358c5a88cf908424d1452887a08927173c3ed85d1042a124c6978d2b1a2a1c540b4855306224e6a249c215086e1f6c2e884930b1e1c540b485931af62b54072869f0ad6130a2c9c3112bfe4e6a2c7c5cf15da4ebc6bf44938b9e124c6bf8d630622102c6af84211d51124e10a87db092613642a84493840607c4b54811c888b173c3ed820303e217446778cd919922cc4675840b275e5a1c26c84df00ea047455c440399ee162c67843798e5e080c0ff81f103f20f3c77542a9915a124a071c5cd0a3e0de42e8859301c6058473182a9088a39bc75184bd261e146c73b8e511be60b6c64d42a98b9e173476e8f212c2a100a071c22d0b0e1f043dc85cd01c62d3c2c78e6b0f363b6493d8e6f055238822c9c5930b12327c11b8c228b27326c11b8c1e8b1f07c40fc94412716075a2c6d44b1b9515b66c0858b1b0d147e69885891a5913ee2e68ef71dea38ac77d44e78b9e17446978d2b08ee3482254c2150b161064a728d80889b172c2e683791b8237242c78db6888b17347378e631c5639aa1eacedd1e4e17342e8927b1df23c1c715851b1e32326c751837b897a4c3c8b5437986f216542c48dc486f336e42c58db482cb05a40b24371846e39ca19ac5cb0b9a0bec6e48dc10b262efa17dc2fb1782162c5de43179c52391a17ecb6b0b162d9217dc58d0b323712011c5cb0b9a008c69b42f986aa39ca17bc5cb0b9a108c17883551da60f7474a82d526063282178c5cb0b9a2e52156cc9f0b163292154c5690a3e36d214bd5491dbe0d5473d422d8b9a08b414b859729090a5e5de85891771098e2e585cd0ba236b46d7858d176d08e60078d38845b172c5df85cb280e36da107d547177503b607684e727a9077e1dc8734836b084c966418780224c220a4c043287d03769cb8ce104e5034610987dd253902663e48097a63a515203fc62d127101de092852309f500be3148886804726fc699401d93f6037404b802f004606141198027003a08b4300822f0462005404a8149013201fc49b8959136e01dc1dc83cf216501fe0688285079e01fa0a4c0970291037633180dc82931844179880681bb025cb3580230c220bcc06e88070131037604b89ad0d3a28e204bc665012d01fe3088233045a08bc03f80dd05ea424c89383572239025e04b83c9003a00540a440978cce08bc1198259030e06141fa801d002a025c0da8a2312d22904a3e8a3c836b008c017818507ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x384018802f040607fc0f881f91dd60cb4aac8e72851b00c48b481e700463cd430a8e4283cf1ee43e3874907360384018802f0046172c2e78f231e7a079c69295591a4e2ce473980c302d247bc29685d683cf00c42528145903200c208bc06505364f4a070cf07009200c2063c31d09c5028610a8715110500c610181f1022e04740708117028a3c1c791828d1bd600c47398033005e17342e881e71c2a03f414b8f19097a3a8c25b916b1e720284063880925a90a5e07e802f00463cd42e884f915d23cf426086232b1251ea0f3c0e1022e051478381e7123e3c420f3c11725f23c646f58f230ba2130457481011d7105161468deb006239cc017845f094e11d4a3d827f1595045e070828d1bd600c47398117005e3ae41448aca822f128478340e1851a37ac0188e73005e079c788805b01c2051478386252a6a03e414b88fe81c3172c2e88f2310523c8c14681e71e22080c0f881170b9a174498780e11b1d0a5e1448eb8851b122417881e7028a0a5c788424980463cd473793331c41053677d8f211d89051610185cb03e2174445288da810f18841934031ad12100c01896890c5a021c1248144810f37ac018802f1d720a3457f403180625a240ff87b90f8e1d2459a8295072d00c601880231e6a4b24b4481ff0f8e3c9c0438145055a4e641ca866505f9021e01785cf0b9a2cfc5a184f7168100c66f59689040607fc0f881f91dd6008c79a92c91e4e008c79a853d05e2150401896890a3200bc0a68059050a390c0a28125010d0536b4480231e6a150429e803105e20f5428c8455005e17342e88e43028a51ec0928b5b00b605342f785ed0bd2187440b8f39114623143f68e9f08f613f42558f18866b12d4b0742f18912079c1788f10862f346c23b8d1685f33c84747402f866a5a24017422d80463cbc79a417f86f207441b8402f82fe3b5c0178e43025a0be40118f3503a208b46f58e73066a57841b887f30a3214fc783831706f23c4474382f104fe0dea116c2f902fe008c79a802f1dae390c09681d1045900be0178f3d06da39ca1ffc2ed28790dee06184b2805f0be40118f350f2e0cd40bf802f1dad0be617c8e7306f6008c79a83ff0a823bfc1b38e4287ff18a419a874502fe51b476b43d580463cd429e8f0686f73cf41bd8efe873b01941bc437b85f20da47394379853239121a5c745079d0be6b44833482ff05fc10181ff03e207e417c835306a20d3c1a583791dd50d2e1a58e4a86f31d14739829f079d0be60bf820303fe07c40fc82f91dd50cd60bf840285f30cd4b4482f8866b3bfc721817f066a0de40ec8e5a86f30cd403f8e7286e3003ca26434b9de201fc73d433580463cd47ab83571e7905fe0bf8eb8855b01442a0943482ff07c41569559040605fc1bc811506f6390c0ff839b0f8e0e541b882ad2ab20d2c19a8ddd01f605e453d839d14f90dee156862d06f60a54123437b86e21b5415681ff073618b43e3839724ca0d04009866525090de61b88637055905fe0f8839b06e20ab4aac80231e6a1f0410181ff0b9e07e43e385cd00a2505c2a08f57072e50d41f78379068e10fc6ee837b022a37fc07d8ad9158e2b3c56e817f15b50dee0118f350a82172c2e685b686f3505c0118f350a820e6c3e381ff072e3d5c9cc95590b9617342db8de103e2080c08a8e0501f619941d0437183fe0e6c3e38371049a0e5c3dc874924c90dc6156862d02c2503414a8e8906ca388a156c37106f639cc1ad839b0f8e07fc156839500463cd41bc87971dfd0de636a80231e6a1c2c2a08e42855b0de4156437b86c239ca1bcc39b00463cd492f8f571d82395c1a38e5e86e33cf41b18e72866b18dc6ff432786b24e3a018c031007e00d46eb40319c6600c46f243178b9e1744322848685fb080c0ff81f103f22cd477542f78c4a0d84aa24145840607fc0f881f902890bc66f5848d1e0d0ab673983611c850a5e6f5848f1e45098e75f8f0c845b01140ab420faae600aa0f3c5cf0ba206720a7c03f029e4ca423141af84f63aba0bdc6c70d9205ec737418d8b9e17347678ebf1e2906262e785cd1db63afc796417b9e42395a0a2ceeb1bd605e4721413f824218949f8965081c3130478c40db9d9e3b442608eca8187385473982df1d71008e2e580231a66172c2e680231b8232842c385cf0ba2030c06d8ebf028a04fc77c8637049603840088bbf096e06240bd413f8b9a173c06d8ebf0186172c0118dc1194217440c6930f1e3a04fc17094c10ad23ac20a2c5cd0b9e036c75f80c30b96008c6e08ca10b0e1f043dc85d10f3611346e481e7031a4c3c78e876d1e3e15a479840db8186161c3e087b9028a1e6c22681af01b6079e941854d03b318b4a0641af81861ee43e08587028a1e6c19a81f103f2036cae281d7281a17f477741458b96008c2e88daf1942173c6de8587028a03840d79543003639cc11b8c250cce365424084771e2106be2c3814501c2030c2e585cd0046370465081af031b06340ec84bd1d3639dc16d8e5083b33c74176813e835f161c0a280e10186172c2e680231b8232842e8930f1e3a04fc17581af0ad23bec76981cd06aa38fa0d7cef71d9e07341aa8e3a831b38646f98e1105aa15a4a7441458186172c2e680231b8232842e8822d066a2efc38081451df218dc93b81890022004c25b954302f738342b48e10828b) (ReplayFast.packedGroup 6 0x8e003867f0dfd001e01f85d10062001c03f95bb01c2011c01d802f0c4a008c71b848b08ca228442293ff1a01008e070802f00462e2c03f80c10185008e0118f3501c2189403f803b005e029c23288a1108a340496a82e9010e3d5c77f40878a32008c79a933301c2557475e8efe80ff01fc70a8519000e008c79a85cb0b9a16dc721407f810e011c07080310ba256ec03f848b1e2101fe2e880312b76008c79a807f01464ccc0708041008600bc3e5832b290e225c08f809f1e1a036c73f822f00ca15fc08b83730662031c76540db8ba200c4add81ae813f4be404f8f18818f04b4107409f80fe03840209487112e4a1c45180231e6a028c0e780310086011c26094ad258a027ca418e7c813f011c070807f0082521c2608899117e028c01887cb0406045c185803100463cd40e78043008e027c07c84e28147001c721407f800e0384018807f0c3a18840518e21028a391a051c03100463cd40e780a305424d5c9cc8f408147008c79a8e7725ce39ea03fc04701c200c42e895bb0146122c03f40a38ba200c4add92f90086001c02380e1005e1f2c051857f022e0dcc0638e671cd6388412484610982225c08f928706624b1472b8e51025a02cc48e40c780620a6c98940a38ba200c4add80c7014601fe03f8e66818f01fc72640a3a5f201fc02380e11cd6118496e94ac810f00c404395591be5021e02380e1006200bc2e685d10c4a021c70c8e9f1c1a56ec70595451716594424584c1113222fc0638dfa810f0384020862500463cd40038def2666384401785cb0b9a245c5c5889d05d623ec7028f5703a20cd470e400781c200bc0438523000e12f475192f9007e2e2c74d8df71c3100fe03f8e72800f001c79e8f1901c2021c291803f014e118c44b811f114618a42e880312b76011c22f802f04063c44a568e87045e15fc323811706e63ae41988ed70daa0a4c000886f1ce5021e0fc8007800e038431080a7007e14b4233889d11f6228440f86e30559001e00380e10c42029c01f852d08ce226445f88a1108a225c2e880312b76079c02384d9005e1734051808703123a7c06d8ea100fe395c271831d1a01021e0708621014e00fc2968467113a23ec450881f112e047c0f3803100ea00bc2e585cf0b9a1b240438123095e552c47283332a9a1bc421a883704121f542e2929f0ec63732051c8a30ba200c4add81e7014e011c2e785cd064a3afc0c48f0d1d3e0634a568e8300ca0de47748eb5050e5564737400781c21884053803f0a5a119c44b92870ba200c4add85cf0b9a028c0928007045219c40a6814f25f23b220a7c04709b2173c2e6818d258a036c2608262829b038431080a7007e14b4233889d11f6225c08f81e7089e00bc36480870246552caa686f111ea1f54129892e800f028c0708621014e00fc2968467113a23ec450881f112e047c0178023000e1b24043812311ca0ccc378820911e5001e09280e10c42029c01f852d08ce227447d8897250e228c2e880312b76011c0178297097a0634337814d0de217cc78884c108a6001c23d414d824a028c07080a70a5a00bc0118f350ede053411681a103a63b840a7412581c21884053803f0a5a119c44e88fb1142207c44b88c503ce00c403a802f024a1b1c958960f23d2206c03b954d04121dac94f40a381c21884053803f0a5a119c4508845120e0a340f880a302f61dac0d2819082f7038431080a7007e14b4233889d11f600c401786f12ab205ea0c8c5d1006256ec02380e1032212f40c688552ab2399a0c8c0312ab23942051c22701c21884053803f0a5a119c44e88fb1142207c44b811f03ce00bc2e086c9010e048caa588e506ee0ccc3788209086a09440d1819108f2028c44041a581c21884053803f0a5a119c450881f112e231444e81e7006201d401781250d8e4ac48f480772a9a206c0d2929e83e30a340708621014e00fc2968467113a23ec450881f112e047c37185d1006256ec023802f055a3c4442a81f10afe0dcca0e818d097a0a5e17c8e94851b038431080a7007e14b423381ff91364b1c96841f980463cd479e92c91e4d079e018955903cd07c674084bd1cf9079e739804701c200c42e785d103ce12242458e9d1e21079e0178acb01c105161509356818700c4aac80c2808f011c053c5d10b9e00c42448e9d1e2200bc273407faab200c2023c031008e1294791404783ce01fc7918145040607fc0f881f91dd6385405380471ce60a34070802f00463cd42e585cd06560ffc28c852d1e7216d43c98f3c808f07c40ff81f904063bac0188047054200c40ff87c728560a5a053c1451c2a07e410181ff03e23bac01887c7014e39cc31682a126e20a5e1cb83ac814f390c053828d850e3ae2053c0231e6a4ccc79380e1005e0cac1ff85211e723d9c79e407f81c200c47918145014e3854721807f288639cc74386bb1d723ce413d83fe814f038401f803100ea00bc2e585cd1ba20a5c14e8f3d0a5a029c44b88a1113a047c40f88fb055a3c9c790828d1dae1b242e2941d2a9a51d46d242ad81c214b401f813d08be00bc0118f350b96173427a92b12c1e152c2dc429d81c200c401780231e6a4b2414e8f271ce6148c06191ee852f038401886250c4239cc14e8f3c851b03840118f3525923c8479e80871dad079e33280231e6a079c9648f2701c20a3429187451d72)) (q (ReplayFast.packedGroup 6 0x1cd671a8b528e27047c388c66702c11bfeae2811e8de30a7c08f4227845a089c34d46ef9f62181c90146df861a24cc0fd80b727b60b1236ccf9f05ce3d3a362c6c5201d1b367ea82e722591176059845d057d17a62f4915c8d8f06143f188e30f391b1607f80fb1f351a7617380fb1f3d18e63328b348bd717ac17282e32011181e0bc908a8bbf0934041817b071608b430b43138bbe0c7c1898cd88bd73ffc17391e28bd30b3480845d18fc21e722e0c6390c0d063e13a818f10ea011a2c9c01b1239163e6d182c4823f047c2c745738c3a2684488411f8ba2047c2b981850c4e1a9c35c92d7252a19ec2f482b4823f1aec2b985d1023e1a9cab9959f27660434124411f8ba215cc31386470d7218f42c980d50d3a03dc17f8b812a4e047c4cf45b78b6e17045d245b7882610445da45938b1e17442db92d70cf6164a0dec1c9037a011a2dbc58f0ae6174435395730b6e10f40c286270d76191c33386b90cea003c13a863d01aa1a7407b82ff2a4e267c08f8245270e185c395822c823f047c2f582cb214e3d8c85281012a0d17ae7b485eb02022ba234ec6a7030a4e4400082b50326051231ec18501d618f4000467581a656bc06b463d8d4e4ecc491814505690b7608882dc8b1f047c2c790e280db02cc03693e48b6f15cc08f85d1008616dc172863d25ae4df4ad5463d8c7a4ecc08690ff04931a9cab98043123a10f40c2824910ea15fa324c51f207118f635395732b3d18be45384e28b27189c0c286a7252a1ae4b46865503ea164a122c6b90cce079c12245b7823e438a16ec04b053a02c4034411f85c20b742db921680db02cc08f81c100da05322dbc5d1030a16dc33d86a70ae60ad431386b90c5e4a542f4c1f50bd118e618d831d15a518be35d86b90c4e0ad4353867b087a061432383270c2e0514491819301a9188631789ea8c2b35c418f8ae48c2747941b690608c1f1d9c5494609a82a231a303cc01063e2a42300c06510f117de48480a68bdf1e1c0d745e9828a185c32181890d35176e71c85ef005d17462f482e50bb6174487f43f1830a0fc22f9c667151117be0c994708bd7437c26090dc8b8310746bc44af895e17022edc5e9059617442ed8a51215517a62e890e28bbf2b541888ab88bb7174442745d78d7604622cbc6b310ae19ec1e980bb0b2d17462b985b714a20b8416e92168b6f0b742db45cf9ada0c4467345cd8d66165a2e5c0432b55171602180650b1517065f28c048b7b0d94873458ba9f602cc301858b057d16e666b8b2f077e33a2115c035010a08ac3ff432b86c20caa1f8c8c907e116de164915c8b3f036c13b4597830a195c31386b90b27051430b458f85ca43fa2c6c14f01ad162e0c2802b04ee065c19b845c857b02cc15f94fb030a010c045819b08ba0af459a4573acba18e2039c43b043a0334065810f021221d4039818f008d15c6096802a84af095c434456d86c20d94862456ba47a43d417091ae8ad32b2457383a915a50af619b82bd005514468628d4f238513e627c85108acb3f3c88190c08aa71e0c0c6453b83de080408d452f80be2122296c36106ca4402292c7b50f8a1b0201bc037103a2034acb451f86c20d9487c44f98a3e13e4645451f8e8613746534511955a2aca12bc36d04ad13eea5091a889cf20c427344f989be324a27bc623007a3aca273d47f231500e616f8038897b4b8c436403981fe00e4b1784bc898721cc2af44bd8072382225ac2ed0cde097a256c2c3095a368a257c31b061e336a256c857168e5ae2255d18921ae09ec89244a9a1ea48fc1ab91d4892743548c2827b224511ee25691ae87ef586c1fb42d39fea030443890bd05a6452223ccc4918a2136c626446782f60d02232cd6f15a5118e3ad8582807f1d6c01f446188720f6c03f4459a17e41341aa917888ab00fc2a4445386ce0da4829444f8f760db4226c35523b511161ad834922e10f7e1ef84dd09c230a221ac11726ce4dc2219c55b286d100e29b929a83230644a3843edaaea012408c43d5aaaa338a1d7c4eb252d0eb6ac283ec86f7580497d857086ef08740a740a98152254c81a4335924e27e2199c3dd25a5090e35e8b2c80d301b4034804680ef14b401e86230486052c362883b0faa231422c8076827304e436f8d3a866314d428840778d8e01da196c32d0662421c29390708663146c28e9076865b41d484743278c8e15fc35c88c90c2e1c9403f42fd81ee39b217cc7db2c9e4a641d742f18f061a6a156c0bb008d0a76088814c852f1f1432685f709050a4eab48f6a851b1b3c36886b70d7e01fa0d5c53d0355001e003895a8293001c0a4426f800e1922131c0070c0d08f6003823c84a7001c37f4251800e348a124c0070ee108b600386748453001c4944227800e1e32107c0070c7908260038b368253001c0944205800e1592101c0072aad07e6003960883e3001c61b41e7800e5a420d7c0072b59069600392528347001ca314191800e41ea0c6c0072aed06260038e6882f7001c36c414f800e50e20a6c007119504de0038136828b001ca084125800e4c9208fc00725950386003875481b7001c9aa40c7800e09ba061c0070e8d029e00388928147001c951409f800e4aca043c00725e501fe00387d0808f001c102403f800e5a44ae5403b800e06dc9464031891e130402d880509c500be003895b0905) (ReplayFast.packedGroup 6 0x248c0c8832b07360a641678a510afa087406680cb2aaa338c424802b040a0b9421283c90fee1a5c1fd42e58f2616bc1724205938e212435c8143010a0fd44fc82050abe1c3c46385030f560c441098cfd19d115f6332814305320b3c52886bb12461d4432f8085087f51ac6688466865704dc35d87510b72199caba87a70cca050c32b8085137a0a940bb821d2b5e555467185ce82ef1aec4918751196a064435c86672aea197c32b866502ee121498c8ce32a4e0cac15a842b277222cc34b859f07f71c4c04f432ba93e03041fa8793085a1f243ca8799118e079c2be41778d72197c32b8177085622cc30441778f2621a404f41378b72199caba87a70cca050c32f8279026e0a6c04782cf02ee00941fd94b882ef035c0598024826f16e43d38665028605dc09b8299059e52e4012413782ee16e433395750f4e09e404289bd054a0934041886d043a033406581d3039a06ec22d8069005638e401286f11ffa218409b922521fe3ec49018e3d087e0caa436c085084605de2dc86672aea1e9c33281430cbe195c13c808508720feca35842d02ee1f8c0c482a50d820f241c4802507c620121fdc3d1010a074c0e68421001600941ee844f07f505de21c8143010a3344a38842d0fc606243608869004a0f8c402838f02ed21a6493872b04ee0aec9d9486185c20a4caf68b5c90bb1e4ca0a485ba20a0b84918848f1f610fee37883fb249243fc8ec84f70246385a1fdc2e1219e44041fd90fc8db31b64b12484f8cbe4cba3b0d5590ea2248c65a8191009a1d84aaa4837a3d647e42488f968f4f197c99785b88ec3087471c88c301ad1a763de883687f7048c3648b0d25120fea2f5c1911c710bc611682f08b7319942dc81190d7617ac075937d00ba0a5414c869c8bd717ac33385ce8bd716e408c86bb1aa616e408c84eb0cbe199c2f595331c7117ae33385b902322004b4486bb0cca038c3b082e723da3e6424691f48b7355646a986bb165a19940a1829b059e0a8caac86670f4e0024042940307ba0e442dc85ea8f4f19940a1829b059e55643d395bb058e255c00447a78d765564024884f296e0b7c874848b21dd0b3616687a709160b4a073c85705c6535407380469067030495b88332a620aaa419c0432bea4adc419925490271f8c409807e909f596487a484b819638c448a48498c220c4451148118d06204241bc6870e2520ce4788124905b010c05a892b10e604dc2b042cd859a0b2416f8fe0903b20748ab82c921b120761708acc903700143fd48199a320c7c5624149808657d40a441f183e2035a40bc1af28d120561c4807e9027098c2428723118d1e9e3d382c905be3f7a408c3e50581202e2d7842488cf10b421184670d2e1c4c0c448098fc610b23c6c2bf058200442fd92768afb153c2be8a5d0f19036e35483e301b5201e0078019285e49da06dc0db03491d8e3c28762900b0444084804690071f8c3ff8783018d1ffe35382f30c2210f43fec6970fc61a643c187fb8e2601fa328c65106360c7456f45938032164a3f6d0db218e0d6481947d7819a063a307cb6d0c1d1f4621680848f971f840d147c999a21fca3e3c2f30c2210f403f830d0e26193c13a47c197e20c7c54542438d4e0bcc308843d01d608749be804700d209d443a838f019a090c03f47bb8d4e0bcc308843d0fce242403f47b981b609d23d5cb531aee35d46bc85d91ae11e9e7e390a2859b3f2416690a48f3f03fc0808f4505923d1a3c9c6770ebb1d7430b4593801e164a393d4150e4e185a227c7bb089e5a6c8804465810a0fd4283831f16a635d469e846511511e3e1f284248f1b2ecc6d08d9f260e36723c3cac1063e344a3b8c6311c4d141e53f8ad315ce06d456442b9842a29f209dc2f30c2210f415c83e5005601fc09d85030a0e1cb23b7c43d04c64c5a303c6071f611db66838f508ecf0134ad5432d865a3d6c0bc8eaa8ec71e4403f474d8e9a341c7a6474d85ce480a394c2630905119e211842d0f1e119ca6347138e521c9430b46ff8eb606642c1443f887e0b8492146818d0201fa378d08b05c240ea36cc2e10e991b3690182e121ad1a7659a88308c731484aa24633a00a0b7c86a462d87a60c222f5d0d705be401a004c0091f9a0b3485545e98f3210b221fd0e9207614a487e43f3a2aa0b2486b42e580fe0fcc0bd872c85c70f8c05d9492823f1e0c3c7807e810b047c0428160859718ec34d40858e26047c94186ff010a0b2c46b862d2ab20a5414f92770bd6003c00882c30c060b8c3b186d905ca12343b3848528de18e2172c0850e26173a171c6ff05960b9417190268597021437f811f0c6649dc00888570bd21bfc042811f0c6649dc008885705960b8c7f240858dfe047c94182790e260bcc21f876d0ec618b4aac8295053e49dca0686d928361b342f5800f005a38e402c8767091a393c42588032a3a021434e8fb8887f1bfc08f92830e260b9417186f10eda17ac80b843f0c5a556414a9277281a3d4ca0d800f1f7a38e41ae901b091a344a3b6c11f0c6649dc008829525ae4a5433d949303ea17323b5c7f70f411d9e90682e720191d8e90482e720151d867a69001091a400a3aad1df1f2612448ee443380de10ca3a8c1ef040204723a5c22d0d351cd61888b2b19a60e9c59945b98b720c4439a474790e655aa3a1c69b0ea6185a39ec3a1063e))) (q (q (ReplayFast.packedGroup 6 0x1f9c329873f014e1184212431d8f820c7418d8abe85cf00a432883df09c2136c18d8ad685c300a4361869282870b14b4686470dd5039e07381611aa6039c989814305ce0b840128085087a1aa435380c285c30b9c0a180e7262600a4042831f0cc61a9c04e95732a620b820a4d4652529050e07383cf0286039c9898029010a0b9c21e95732a620524170831e829323c40a4431f886e0c7c18e8b02886f00a453e831b14e90b9e0738029151103be07783c8828f0f7419f860b2aa503be15d83dd0e260e62073c0e72ab204cc0a387eb0fde0a6c94a80ef2b42354a0a3c13301ce0a6ca0d95590cce051c01482e6828f4b5c01485ca81cf04cc21e86650286039c3f58085028e0a6496b929501de5a5403f865f0052007421b87130576108c9db8424886f051c189c6650791051e0a3802901ce1fac06a831301090e5e3ed936d29190b9e27980291052522a073c0e705ce0a7c6a942e781ce051e099865f0cae199c6a98295281a4a54a0d839717020f6440082e681cf199c09984370532506c32b9295170207ec96b839b109e02140148665028655cca98865f01ce074c0a388a50d821f4c3da87e30ad6216c21c8f29073110e63328667005202141fa84650202141a0a3d29503f64b5c014808507ea10e41ec81470a9e151c36984f506660f24382945507321f8c38787ef09b216e418f8d771ae650146ba45b995ce1d3c569414787b200a430a86f1028e1e1a21bc6670cca197c099884f054a02140149379028655cca9882e107b2039c0dd92a1087a021421c86d92d1639d435f80f726ea011c354855b00fd0f660148b53063e29fa1cbc5b90e990dd62ab807e85cf0f641738f90864f55640248832862757349d0430f8ade0a92099c0290625039e06a8029805204cc04280e7087a03acad9937d0d4e0c3c31386bb0c76046408d83271006087421440bb81760b12187c02902660b960b08d5281cf00a418786270d76046402480e70cc604cc0148119047e1ba4b0584ad059a2f82073c13300520c3c35d86270dd2527c00480290d76046403a8b2d0a76189c099808504622044073867b013e081c389892715fa2fb45f5892506ea0b92187c30f0266196c01482471aa50c3e0a182b102660e5c26c8afd17da2fac04283f52bc60c3a1cbc143005204cc08c8b2d0d82556408b87b5086e0e5c4928830831f0a2414190988053063c21e80290d4e02149d986a9018610da178c08d27c1063e0148133262602140c786270d721acc2e186630e7e53c42e781d3039a257c17880c28b9f03043e482ab0621170e21b80288623194c32d946b0621160e0928878831f063c09984afa626009221bc133079d063e0148133010a1aa4a6b96b501860f3a014c02901d610f40998779010a063c01493b3010a10dc35480290c76189c07581330d4e1ae4a3887c6886f00a4257808509de10da257c02901d610f40998779010a160c257818f843a032c0dd80cd26fa191c034818e8b0703ac313863b0d660c349dc93710d521eea257c0290266021421e93b326fa1a9c35480b30c8e51c413a84370d7e01fc0d1838f1b4657ac402443790121fba172c2e5063627c21f9c65306231184053842885cb2fa41888c08805304cc04280290096073497480d728e202cc9e982e50cc619740a183f30d721f443c1843708cf001403f43f382861de4989881d08ce2492172c133010a00a40e6804b01ae02d416394712aea2f84b058e3905ca1aec67142e5810a00a40e694710266012c06b80b5058e38e4b058be12aea4c4c21c402982662bf43bc931301820214172821d0196074c0dd80cd274e2fac2e786bb0d721acc31383f30cc619540768bed01ba12bc70f846300522fbc3c184370c2201fa21bc13315fa2fb404283f50e1e1d3c187ca2f19b100a63bc80290e1e1c5c47e8ccf17f60c5469f40298fb608542e1808507ea1d3c66c8437061e1a7c0148c0a87e7173c528862702661acc35c86bb010a0b940e981bb0ef24c4c06095750556154c32980dd07e617dc34d43f3810a04cc35c85530d661aec9d38beb0c1619dc33c822d01460b1c2c1871f07e6153c140850f2be631ba2e7c13305ca03340658afd0ef24c4c2e786630caa13bc0a180dd0d821ed447e89250d99173e09993130c0e12b408782e085cb04cc3bc808519a2173c35d86b30c4e294430482e48c231d4402482aa8c1358a449145538c4e368c33585530d35173e09985cf0c0f4c4cb0f45cf82662bf498980b301ae010c17045b98eda0b9c303459f8c5206bc382457d816a135a2b7c6470349140e0d781e70a950f667a883d9203102c602580b0829705e40a542e185260b84377403f807e01fa233c391072621d43de8713016a1a1a21cd5ed05c23e421fdc56f25810b3e3229698840b10e403f8137810e1d72099c5b90cce55d43d386650286197c32b8085293e04dc35d820505360a8c045808f021a041c16795f114a20fec06581d3039a257c023846729da0fcc98c9527026608cc3088e3106221e5422789f6826700ac10786ff02661cd42a388e918dd119e1fd87a70b72199caba8085039a074c4af80cb040a041c086808b122a186c30843fb8b7204dc3328143040a0a6c1678a51010a023caf8865f065751ac66882e5800a119a102c1370d721aeca4f85b90cce55d433281430cbe195c0428751196a) (ReplayFast.packedGroup 6 0x1fea073c00904ba42d47f782ed233102163c186770d3501763328085109e039c35c80850cce53c4077816d196a1d44491865f0322017434d8679045a0a5c3878ce307ea35b46cb874f16b9017607387990f2a021433394f101de05b43a886570012017410e81cd07aa0a4e2a7904b1b21017607380ef02da248c3a880850d66197c02e843e852332d4491875103220fb4b1883f700120ebc36087290d4213ec67193011b1e13048a391ad05aa42ea122c00929dd05de32b86670cbe1cac9608177085a4b0406580cd00560cdc21241778fc603841d78729092905b602e86bb004903beaac80ee82b319cc3ba40efa93e021404980e729e20a8c02e93b3022e043c13c800901de51bcb649319235e42fc8cf91a7231244545b188e90082189431f852e81df0a8c00480ee81cf0174012408581ce175c04240e781ce50b4042413380123a2c9858df881cf017406dc00902b1021602e8009229646ec16d8ff680bb01740428a5126fa0a6c35382310d7656bc0bb405d810a036c073805d02321af4749867b29aa08c44088ce500fe564c1e4842d0d321c4a073c2a301b500a61ca80290f6a1f1493540db810a19eca6a823104f2002432f86570d761ae43598617023206bc0f3817b2ab201248bc90bf231246f48d98fa1233e0d2431c4085810a036c02ec0eb00ba0f2206dc08526fa03ac02e937b0cbe036c14d866704f2002459a918b2166187c07387ef2b5e2022073cf8101f24a84411917f2a6e573c8c040db810a4df406d82911aa5036e04280eb00ba4df459a829509cd021606d94b907c65ad4a6b808505465a244ab82c71022199c13c8133196a1b042f580e6827742f4aa2919c82671afc402807f07120f2206dc0852d12354a042c0851aa602141188009016652e41ee80db05361c340b680ef966a462206dd4b907ba0f8ca6b86570cbe0a9406d87b50fc61afc2168cb5043a0e542b740dba9ea08c4b5a94b907c61b041028111100a0e3c06d40e781f2002435f91ab0ad63e1c8d390bf006600c2042c65f12ae0b1c33380f904f20024aac8295265e201c3c6928319aa38e41ee8391166a443c8c0917f23163e04a9b805f18890156324851f06c64202014c7130729002607386b30d72189c014801d010a04cc02a86670cc619541e7800927224b5c0fa81fb01e64b0c3ff85df072a1ef4a8f400980aa199c004813301ce1acc01480ef0b264da2077c0550cce0c7c0428029003a039c09980ef0d721acc31386550cc60b840048ead05921aec1fa84a71eb2014cb588651042a416c09d824d2b220c740148a8d06362b1a09dc67b003a18b436f8949040a2494547870f19f903be31386550cf6185c333843d0d661ae435d80ef00e20bfc12287c707ca513a077c43d0c5a4a543c994150edd0156073808500123ab409982c90d721aec01480550b82141c9ba939105a65a2c0f682e7059a3d642f2405581ce0024756813305921aec014866500aa4b5c16982990536099409d40558cca039c04281330d66189c014801d01de00a4073813300121acc02a859328b10156014801d01ce04cc32b86270cf6185c2e1866500123ab435d82a5049a099402a92ef19c50156073808500123ab416486bb00520fd41ec873d0c662d145698ae70dce2b22004c1330592039c04282df009201543338663063e4c9c1498009079a1ffc3b8405585be04cc16480e70d721aec014808500aa1704283932726ea4e4416981ed251e0b9a02ac13300520b7c02482c901ce1aec332805525ae0a5414c826505a604ee7ed879f074101560428029003a039c09986270d66199402a80ef853210e4077862c80ab0214014801d01ce04cc16f80550d76195c313867b0c2e170c9a386b9087a1acc0d7817b0cca012416482a5052609941ec8b3516f218cc53c84dd1679015635c86b3087a189c32b867b0c2e05ec17186652d120a5402a86cb0c5a4a5436f81fb01e604ea16fc50305be0ca4004c2c900110ca6014801d0cce04cc9c880f325ae4b0c07386b90d66195431385df0d765a2487b8329094d0c763ff8e2685bf15a407386b9026610f43598029003a189c28186550cf6185c0d7817b0cce113c18e429385260b7c3b645698e22140e09982c901ce1acc35c86bb0c4e00a400e80850a061704283937527224b5cb4581fb01e6191c9b892c30bbe0b34b448c388a0f19ec28387830f1d141e21e86b90c4e1eec0c693768a0704cc16480e70d7600a433285b90a064dd496b82d32d160a6414d82650f3e0b342b48fda8a0700a400e80e70266195c313867b0c2e1ae421e86b303ce06bc0bd85b90a06297428345c3887a1acc35c86bb0c4e5a2c07b944f10ba337a2dcc6570cca04cc21e80e70d661ae43138029003a0214b449559052a18b494a92d728360aec1ee81fb2d16185c1c881af03ce2cd47558133087a039c35986b90d7600a467185030c29151e313869a8a0f113c40c44658cc60f3a164c0290c1e039c3328029010a1acc313801d02660b2414c84390c5a03bc96b42c9810a00a40738133299a1accab995310cce0c9ca7886650d760a94132846526ea5a2c671873d07b24554164829288cb021401480e70d66199c1938133299a0a94ab99531087a53c432b86bb0d72189c00e867b29261aa430b83dd282a06bc2818e75089e59dc3c3443983f61a5418644378cb6)) (q (ReplayFast.packedGroup 6 0x16dc3e994b100124c6447484491122365c6cc8d95176223bc2f143a180520b946d194fb26fa026c30095af0fde1f8c989842d07410fce04d87ef0fc600a4172937d0c0256bc2db8009085a46521dcc3b907b300a425782e4848b002412243b98052368c172809b001253ec9be93710c561804ab843a180123d947c582eb1f050e3ead88c1284571a0c16040998462194c331822b08fe1c7c230405980b6016489440878e560264043962c863b10ec30b871302f632ea188c4c10ae50b5e6018c25183a36ac5f142d18d0601fa149cbfb184a2c1c17c8c2681370b441498721087613bc275802900121adc329865b01360b5c0878111114a4c4c92683a1071e032c06681bb063e201443a81dd13550b5e123916a81370a4c16887e70d6e068c32d84ef005208c434183db2aa60b04b4682c504da0044942809b05ae039a149c3b905ca043c0149313114a13ac277811105a2194c004924d063a0e3c18f86b70fce0f643a2873f062207340e9829287b30ee4172810f00524c4c45284eb09de044416886530012493418e838f063e2d2423443b98d6e00a4172931305a213bc11894d707720f641f980c30d060f6caa943f380122d241f1d17d21660bac8c543d98d6e535c01484ef00121aa406183d5969246221dcc2e50242229408780092b910e8632d87e728d60fca1c7ce3910a600ba172c02905c9007e5fd8c25183a2f8c00f8c20871300246fc8ebb05da394a19dc43b058208243418814866f09cc78442dd9fda462c177917c85a30b440148160855f0abc004924f267d0a5e3eb80ab852e02aa168c2d11aa6009401484ef1b462294084800929ae0484a7d937d26e20b743148329879e57244574245848a468a090c0b30462042408884ef09d6208c09082c3001e180c241431f801213eca948245091a576218ec0091d163aec16a8e5286371b6c2a542e78c861cb216bc4232b2a0b02168c02925e258aa02ecd651a9a101c6c340298052213c02e4297882210742028d5680bb00a402e82a102310176332805c84d716cc2a7405d8d760172134c26b01dd048605994b90e8e163202ec12100ba213c014405d89de13ac411805d00520abc40384830bf2180c50d927684570b0415f8603153d05b60b68d79080e352a0bcc7e30f3905b620983f91ab50486014884f02da00a4277805d1002048414f8178824300240904179801205e47a48fed1fe61234878417980120bbc8c5952921e105b6aac802882433fc417791a280531994014405d80ba01de0049196806341241b6919a805300a40b6812100ba03e413c80090cce195c14c937d00ee1aeca788a5112461d441f8813b05be05e45d5821d08b65554a93803121223d9484d90b9217642dc02c84c1045500c600482d1228e45147bc8f7b006105e603b86bb02da048433394f1001255c209dc009232a42d48888f83231e016424886252b6d01de014829926fa199c32f816d0242017413c8009249a5ad403b86c10fc605e469492a100ee00a414c937d00ba0024926895704f204840b6865f0cce195ca6b96b5058e1b043f18179124611741ea8ce3043a38e416d954106e23e848e0813b04d23d9424890b684d300241759545234505e607c9195222246647c18059011255d48c740898922311203bc02905324df402e8009249a255c163816d2972535c32b8667024203e413c8111114a176c124911123323e0c8c7919100b2318a014c16d024201740c28279054a197c3338657049a020c03b86bb29e21ae4359863d124632d452883f1011205e413485df01de00a41ca8679052e0af66718d2882f30974a7b8ce31755022635d86b90c7a1acca7881850012465485a917d1f06463c24880890bbe1114565408984ba20ba03bc1210cae199c32f82a502da017413c8009249a02cc18081790d821f8c044807704d209942c58957019a013c16385b72d3e338a03bc0090112493405983010d821f8cb18825d0b6e4a8403b425d92460934041821d2b5e15ba03bc923049a020c00483d519c6087423a969f29ee0b6c163944f0d0a350c1f796a106761b5459a8d350fe64634859917f208e01dc8c3408981f2465485a917d23323e0c30f92a1231e1244565808907724d020bcc121054a0174004924d02da0934041866701f209e42758109114a5a7c16e8179049346ec17590be82f342d48be919923223e0c8c790490c3e05e4246808882db048402e816d02310486332812083e309242e2412185ae041c086825d011e022c049805d030a09e4004865f0cae0a8c14d937d057a2944a7886b90d66048421d820f28de0b2407781f12d921a6c0f9822d07e20e3417382df05c22e84a4f8b63077e23a2173d195216a45f48c79191088a122c5654121857a0b5c14d937d14a20a8c32f825d0116024c02e827902422cd417042e380123a2c1688e5285c3002485982d1227d0b7e00490bd05a24522090d4f1030a00248ca8ea5216a45f4888918f24ca048441d88a3059256eca9391912326122ca5642c9820e043498c82c7059220b4b6442bd85364df415182d700ba002492682bd23110b5e02e80e705ae0b4a16dc40b082e10645d742d785364df42cb42d3801247fc16982e905ae426a169c0090be10b360048ff705d242fa164d319058e5b2433c892684bb0174087816d8d76039a099d4d5026503be34b8699110a) (q (ReplayFast.packedGroup 6 0x2c12086c00b0d76007c49186b90c4e0aac04286550c7a29441f8805d00ed03b60048f83216a126c98e813b04fe444202bc925079a0b8200fc029055603b416481f105c6015c08393192766045c00586b30d72189c00491c70d364ddc33b822d0346030c38f949f003d015e08680570b050b260f893b3022e0aac00594ab0d7602140048ea5231e465408393192322549c24582cc820f002c31382ab010a0614add8067059103b60f893b3022e0aac0058107021a010c35986b90c4e1aec0428009091202343318655093e03b4a9382cd05c60614a84869b0cee08b4ad180ab1096083c39642cda282465488891910742464a0f8c2ab021a02140058a5103e24df2155c2cd00ef021403b42a79836305c2cc8b7085230b6c5c98413173109162028b9283770fe42088b90822b2e0401781bb0229090e60383a717f9065e33d80da819b06bc38140cb80124622042c0cb0cc6002c35d80cd023253c43a88cb51246194c35986b90c4e00a400480850322068c03f80c30e3e121467183d482db2424230401f803e0a048c440d7a17a444c13e9184819b033408680cb0cc6002ca7886bb0052182402180c12c1621e406b8125039a0aaa066c24500161aec29d80cb0ca61acc31380090d2e217c2fb40cb852205b400586270d7600a416b80cb019a08740dd80850d3638c48e38e27048619e46d180dd09120bc401582d5101600a400480f9124a0f341538f812166443c24d819685ab05b416b80cb0522002c01486270d36471c0dd8085048619e471381cd0182002416a42d7852210b214bc3d9235d0a46005869702da0a5c2859301052233e40e693b30d7618243cc879501821ae4014800901f20f3c16a8cb50ea206442a993d309120b5ca20849b0a920a9c969839085af038c7c090b3221e065e0cb917e85ab0f3c35986b90d7601240c981170556038c2a9913f230a443c8c1918109120e82153c00b0d7600a400483cd124a44fc8c2910f23060e848c0429782da0a4400586b30d761824313832a8523002c01482b514a210843ff937d28e24b0a0b6c16d048b036c00586271c4d064e24f890a82db002c35d853b0d721e0c0c680db001600a435d853b0d661ae4004823101de0ed204dc185098e1e7204cc24f0dcd015e2db819302d9002e04d802905ca4c4c00587e70cc64d9c02b80990d4a5ad4931829080af4c641728057016a12e404c405780ae026c005936700520b94989800901f20264b5a90b92176426c1fb811d091e122c7b280490489022688290f480af0b9402b80b501321a9425c40578016198c172957501120a9c16395bb0136002c9b38029263a015c00480f9052d0266005809b2d710226005809b26ce0a9c16380990cc638e40078b830ca611fcadd808900ae196c01482e526260024b5c86a1234a3e2c38c849108e2091204cc6631c7200643f38b4701310a9e02b8089054e0b5404d800b0cc61f9c01482e526260a4216ad3190016196c33187e700520b9404d8009086a01248a691a923464464360848b0742056c8d642a78136002c9b3866300520b9405984ac8113015c04d80092361015e04d800b26ce00a407c82a701121f9c94b80568113026c005936701120b9405a80290cc60b5a044c2a70136002c9b3802901f20b1c17580578cc638e400c8057001e2e0c329847f2b764c7416a865b0fce002436084ad1ef21a848d291070e3209fc238808922850bae00586631c72006404d936705ca00a416bd313095a0fda153c2d5054e002c33187e700520b94989809b0d824d9cb5a8290854f4c64005865b0cc61f9c01482e52626026c00480f9086a012436093672d6a13ec88383f7048a122c16b815b228d0a5e8d18f8b2232065e312827f2159047626084e311624b12005c00923760a9c0148197263a026c3f787e3023a127c49196312b5e4ecc934865d0caa002c5ff8d43067220d2005c2a70052065c98e809b0fde1f8c08e849f196a1494ad782e50d4e55cca5880710936197432a82c7090e002433a85bf0096002c2a791c12a7e46e20cbc2a7023a195401482e5013610a408e819709460b9402782a7016610620cbd3190256026c15382e501660c0436087e305d600a49898009217a0934041822f023a195424480f906223d940868107022e164c0cb829707e50bae153811d0caa00a4172809b05d610a69d980dc85d70a9c17582e50166047425182e5009e106604d86550052105c06b42eb823a026c15382eb07e6129a20bd5af01b90fce04d82e501660c041268083045e047432a80290012043408381170b26065c29287d72aa60384214919687b344548d382d723550a9e1ec82a705ca00a49898009217d0c4685b90b9062242ea16bd4ad098218ba153c11d09120fcca4f937d12ae0b1c1538029001203e488a956d04fe0b5a1f9c2e526fa08c4a6b80b32972065c1dcc0091f0d065e08e82e500520024021810d020e02340158197008e21d41dac3cd124a462216bcc03184e0ed416b43a18ce602b426087f1295904761728029262600941dc80291b460b94a7d811d01361fbc3f1802905ca4df430095af0b6e00242169198823b00a41dc82e51b4653ec9be93710c560fcc04d87ef0fc61804ad785b7001203e41d0811d2d1612fc2b9842d231d047601483b905ca368ca7d937d07e6026c0758601023a081c3f787e32b5e) (ReplayFast.packedGroup 6 0x2c0b583af01ad03660058279004e198c06787e70d8205ac35087ef075e582ca878fa5168e234406bcbf7084a527c32d82790dd2198c00580d92ce6035a06cc74508f646f485f919706d211e2067c65b0e421f9c21d874a812f1f9c390843b045a1acc35d86530cb6582ca8788d102da05eca499603276609cc43c8fbe810310b41bb8424804f527c0058081004e025c58c8c57190a320cac8828305f10266b3980d8812f09e401389250102002c58c8c57079a32140678c770132025c27882211f0246141f98418819f09e400584ef0cba1ba485992e105f209fcac8409984f22c6462b8c77190a320c04b82f8804f009c27884ef09b2020413c800b1632315c63b8c830756059c04b956f27ee20843d4887706fe0934127937d1861009e13c865b0dd2198c13a937d0102002c6188c5718ee093c04b911504f2002ca4f847b1eea320c11f84db05d5005600580271382002c00a895d03ba26040ab80ce810309e400583f901320b940ca84d909d613bc27886bb1b46020418a82d727664df40a193710eb218a40bc83f52bae0fda040c3f9002e0e9c6308cbd19260204068419580160fe413c82e5079a026417887e3092e1ba4214819485e309e417283cd00161032172c00b07f20b9426c84ef09e2317c8c4831505ae10d49be42d787f2104c3ef8c3c8133002c1fc809905e20b7c20a84d909e22bd419685dd2bae23ac16b83d50eee316a20ad49f0829106602495bb22fe122c8c0441584f20bc404c800b065a105420c937d258615fc21cd4710231106618a8279083110d69bd84298afe106e7cb828921ad10665f78c3f09a22dca20ac00b05e209e41e6840d87f24622196c2f10132002c17183f685e3026400583f905ca13642788ca116fe329420a95d685cb09e413a8c5f00160fe40ca42758fce08bc9a593b30d4e4d9c31d926b02da050a0a7c2c719f64a5a04cd49f0016026416f8279079a0fe40a7827509b2103418a841326fa09e430c937084eb09e410e814f07e6026400582df07f259cc2068315082609749be414f84f202641e6800b07f213bc0a7819584f2186437484aa829f13bc12e4099a93e02640a782790cc6002c10e83f32ce60fe4206800502d6110418a8413276603ac9be865304ea4d6432d826f001e01a4ac9846f16f606dc2a7414f8fce026410e800b07f209e417884d909de10340b58441062a104c21e93b301d64df4329827526b23f449af826f003601a4ac9814f032a380c0db8c7505ca08a462f832d189d104e61e8c2d162230cc04088a8881b0fe458e80171912084c6308cbf0102059c9f642f1843a002c1fc82790cc60fcc32d86e905e20974b39849284bb15fc12e42f1843a0fcc005800505e20ff6b3991ae87e7235498c884108b50bc63f3816b092e1b0439f874a8133527c1fe827900160fe410e83f72bae13641f982f101324b0c9be43fda93e002c1fc866307e6324c5928c61197e02040b3964c87e7002c1fc8895111a20941f943f987760e9458a43f780162c9465e8c610dce0934127937d18790fce58e8c892ade316a1f8cb7d081a31221ecc1af29890f565c3841519810f0620a8b74877b001405143b58eb205e20b4c0171979039610d83bb0426020400b8c3d194e32dc07281688437086c59243a7964a2c6c58f84db002d0cae0b18167029e315463243118f7e1e82180cc51081a2e12175d31918f50b9659483fd162d0b8eaf38cbe85bf1f743ec8cc085af2ca420a8af282d305a416b421b84361f7c5918b1105be2c6a170c6310d3611bc3ab80110cc10b7e2808b1e85af0604262882085ab103c2068b8885933214654960519790af664a80ed0e2a323a155d2111f3a123c905427d988e314cb2d8b7483e32c6c64b8c9308362df208ec083023a0a1413e8dd882772974627405980b2328c38a8c9c823b020c6ef827f1cb104360868c8507762c9a086c3bd07822c6204ccc3518f2328c62d80991639041e5e58afb074e2f1a076cc77192a36345be40ab98ee575c64940a1aba632146238c8718f6136c2ea4077887601dc22a4097963202045e54085997e2c9465e8caf0b022e1203bc09704b1016658e8c790e9e328a02bcc83190a2c6464385d918f900a6ae08c9a803f320c63f8c8501422c62005c00b003e00a49e5401f801600a404281850556007c34b86990156015ca7880770d761acc3a882a70c8a338c08e40578156002c00f87e3055602140c2802909de1d4402c86b30cc6195409d80ef14a2015a02cc0ab09de1d44244800b003e1f8c1558085030a00a400480f9216a3e0c35986630caa04ec07688c701ba06bc0bd911100b2466c13f862324b623fa055c00b003e1a6434b87e3055602140c28029021e07c4055810d05c60b7c3598107263204741538643044e4e9c47483f90312358426d8d5c854f17dc9bb411d9ada102c690410d859202ae0f8801f0fc602140c2800b005201dc17186b30cc619540778056803f0aac042800b0d76007c08694f10276294408e82bd00160aac042801f0276294408e810d0d761d4449186452aaa0fc410e80aa82771ae431386bb26fa191c31e411d810a002400f8f830556002c08694f1231e1aec8ca8491216a00a407c93b3228204ec98c91912a4e04748c9413b9f064654248875101f2191498e95552222088410e827f0b3a0a9c6008c17129e))))) (q (q (q (ReplayFast.packedGroup 6 0x85405083f5030a579438782052b51022e07280eb08761994333865705460e6c00581090116031c03b8cbf197a077c64141098016087422d955507da59cc65080a119c64682075c31301c903a609e825681cb00540058bce8117022c59240a1abae31e2047c2d50e6e321a045cb191652596c579408181ba2af406c808f011601d4a3993f902c604f40238081030a24840cd8199018e07c463a82fb0141037664a8c851a6a330420782c881b32c6c58f8b1916262ca4b1c8b2481af04c419e4087810e059c6308c5719023192043c181104a223404380cf98ae3214a3a8c82810f0b7cb258087088d031e13e8c5081332df464b8c932cb631da04bcc83197a318404381b4812330f461f92fd1859021e1718c8280af08ec4158289050e3dca01fc22f0f7a1c4c0634027a35e469c245919e802b015c01f84f109d60054043802700165a7c0868ca319422c7464c8c890fb61554b09408d8836462202bc015007e13c49be80e4807f527c13c8057023200fc0469313001605ac35386a3010e00543f1936501ba0262046c279010e005401f87e300ae0464935931301ad021e01f8279004e00542778057023232d404386a70d46037413c8027002a00fc2778057196a0234043c7e308761b0432a80ef045e08cc1e7839080af527c00a802704f2021c02180570f8a1a9c7d280e904f200fc02b92f1010e1a9cb5a800b02d61d9424486b30092452c8dd919f217e19c47ae4057810e043c021803f0fc60054013827900161b0493581930d2e4c6402b960b22d2543ca159673123a1c4c47e839b012d015e01f87e3010e043c36080270876002c02b408781221adc04884d9001600540868279004e00fc067960b01b2368c08b93b3010e062416240d9812213640058015021a0362048c00b002a043413c8027007e033c3f18b2d26ca024493593712ce603669be8096819f13bc596809109de1f8c21d800b0d82015e32a89d101dd00fea4f803f0d6e033c08c801500ae002c01f86a304f20364075864b082e338c64a8c97192631dc2688b7c81d7033c02b803f001605ac08c827926261a9404c40cf807e1adc00a803f0d4e015c13c80270f8a3e94067804301d30f3c95740cf807e09e40138015165a02461e7845680af00fc35384ef00ae046465a86a3002a009c13c80dd011b1f1413c8f0880af00fc046802700ae05d416c84ef165a1a9c13c8fa509121a94005816b0d4203e4980829680af00fc35382791f4a1f1400a80271e160e64119865d117500fe13c8015012213bc275803f004e10ec005810d00ae042498988a5010a4dc4b4f8629019e4ecc136829d06520f3c20d40e58016043426c809680af005404884f1007e002c06780eb2b26015a06cc279264e18ac06bd3710109033e00580150122136408684f1012d024613c80150122368c2a382b1007e002c06b8279007e046465a80270876248c0c8931327a60212048c091056200fc00a800b019e035ead78056819f02442928655007e32d408c80270876248c0c88279002a0cda058c18f1eee09ec7b640918caa00fc65a8119004e10ec491819104f24c4c04d8273010b2524ae840659906321463f82150aa100fe00a8027087609e40058085022e4ecca58803f09b213bc35f810f2c16368ca15810d010e0b14022807f00ae0fa41f2959c807f021408b8065045e09e400a8049004e002c04d810d0122582c6d19371285621e4022811701d6046c10e958d165a18a49d982c5013658c429294b1001618641ce83ef07ea00fca33854f0a960b1c2df84f52ce6328c6508b1d280a3272048c6c10fa603aca5880750876002c048849f041e515457a8ca3163a4a7c64e409b8c4e0b2a04bcca3194231e461a83152c81021e3878ca3194247c463c4029805232ba042c01504f2556414083cf0955015e6518ca118f232942688b7e807f00fc02b8029010900fe02b95d301090056013843b04f21f9c39086630cb6194c01f80e1010e00543df86a70d661adc638809b124632d4b5a842f098e22ec97281d308460ce4a634015804e1c8421d803f01c2194c32d82790f9617dc0c287790efe0052043c72108760384329865b0fce002cb05950f012e17dc48688bb075e026c353816b0d6e3e945a38bf7084616c41fe403f8ca6196c01387210fce10ec00580d709e21adc0d180d9019e08bc102803f276603ac341955311a23354ac9817b18720e6c650807798f23294b2d8b7e807f009c06b86b701b2033c33187e704f2194c390865b045e081421d93d3001e006c237803f040632ea01fd3d3001e4c6c0b880e90036194c32d87e70d6e068c117875b0e4210ec00587450702021c0728111100a00fc0588b7b089e01dc09d40e58016564c0ab844f1895033e06c80d70fce009c33180cf075e196c32986b709e21364390800b26fa05b40c282050ca6196c3f3827902c2021c23f8949183232248d38c7501ca0c5a0b6c7e70d6e068c13c8425085a0f6c3bc81dc81b3009c3f380d70d6e068c329865b0cc61c8413c960b2a1e081406c811728c24eca06cc00b004e198c06b84f10fce09e432987210cb61adca8782052ab245a403a84d901b2050e14084aa81b31c8421d839b04060e646508b1d194a058caf440d78fce09e401380cf0ca61fbc06c811901ba009c06787e70d821a8406c8cb5085e23443f781192d6a) (ReplayFast.packedGroup 6 0x164c212842d012a0aec022861700b2158c2ae94d30a1216d4ab340599aa6016208cd0671512046208dcdb71b52137c575410fa312378c08741199fda46148bf9181231621548c1410f883e043a08bc54b0a9e16a428b411580160272089d1bb233e452c4288ff6822313840f0410f821e301a02ac05520c9043e54b831917cd042e09f921e81074afc0414087a30245fc8598087230904261438f8681f3435425991e681db22ec0d140dd8b0a1d7c23140cf924e0192058c1e70ac1026e00280a68133090c584408396aa0e945a5408187760e945a6407982860a4a039c33d0a1a0cfa032c8730ac100d60588f89222e09fc860401f8636153a00acc9518ee0ea462c400b801603b46b480ed006a1f8c00f800b0136199c00a843b00e6136427584f10d6e026403c811b01020194b5b87f700fd0196387872b231201941098109088204548f88ca70aaa32da040c43b0cce1f8c4e78c77192a2d8464987f70aa201fc3958c8e80f309949be4073802a03b404d80350fc6007c00580810cae1acc04180eb28de06144ae89e5137a272c4ed83f50fba01d4b4340158016007c01a80ed0136199c03984eb09e21adc35d801509b2031c58e813101ba1fdc067865f0fc61d9407c80052312480c03f870f0e4e042433683f50f4205e40d591eb0c3a1a344808903101a211443387cd0646435c17982a126f63e5c2008079091a255c8f991f70242382480340cf8fc6001403f870f05ce1b3c08483f502f101ce01a87e3003e002c0398081819e1b02039d49f01da026c333801f00162c7406e810b02c61acc04d86670cae00d400f931900e602040f780968217002c04d80e58cce322206ec185138a27944e583f50369026e076801f002a002c5e58afb17b61f7404d8bc701ba13ac2778bd1179a026407240dd802a002c04d8bc701da2f6c00f8bcb0fba2bec01a87e301ba2f349b2809917a203962aa969681bb0054005809b178e007c4ce80350caa03ac067c16b2311026e005801515f603b45ed8bcb0426059c35892cd1236244c413887702fa58841a88bc4812f1a643f188c7110a505203bc0e1098d00d601a937d002a002c0768077068a09949764077806a4df400a800b00ee09945e74077806a026c076937d29620bcc00f8015001603e42bf937b019e2c7403b84d9018e46249018f9721ae0c8c03c861f107901de00580ed006a52c49be857f163a56bc03b8096819f00d4a588015001613bc33395af0b8d031e58d813b19250266b4f80918c8a51bc23f4087891650f2040d1f92d923e5c08c84912aea47aa01ad49f001603b46b48087027a03b4005809109b213ac58e80352d3e02046418c85042a1544b234081812213ac09e80352d3e002c0438b1d01da0b7c0408cbd1926329c2aa95fa8103002c09e809109d62c7410980ed006a039432f8647045e1afc35b84d92bae0374af2870f040a31aa01ac081012213ac0438373027a007c07c80e5054a51bc32b880108fe44948c48f9723e647ac01a848d1ee10206005813d010e024427584d9087603b4089810f021602040724091803e47e409e83ed010e10ec00f800b2ce64c640488cb50232248c0b8845b032208bc98e8e75043a197c04c814f0f661ae40bb80c70ea9024608b946f2d91021e076813d003e00540058345163a055c26c84eb0d762f3c043813105be033c0488cbd18c22004761892e812310c416f82130122033c61e8cbd192632fc6308ca70e2e56fc06892cd0b921a7c489848d11ee1da48f640cf994611f462d409185be024461e8cbd18c2329cadf95f727d10246a008ca30122239c23e88b727d23172043c4d9068a01d4089810b019e0b7c1098087022232f40b68c6082230444aeb41578302191c0ab4181827a002c076801f068a058c00580ed163a0d140b88075194605b462d4171a6321914352813d003e0054005811908b61d8410e82a50b8d05b606882f91905058eb3991f882af045c12e843904ed04f607680150016199c5e58afb17ba2f6c0ef8bc48277325423e8c588263320c62b847d1909046e58c94550435045664a8c3f197a32a42808cb88103020465040cf819e2c62088c32b27ed03b633280e481071f8c1268083045e09a206cc72700fd007e00f829901c9031e04780c6811724340614073858e235422d850b2755007ea4f80e50cca0f2421d808b0fc6199c14f82a30736002c06c84d909d61adc35d8073030a1fdc03f81790f421c3c3958725070653142a085870b66007c58e8af501da042418091d32bca34d2084c74f059103b61f880ec80e70e6c07282a3011619941e480d90d6e13ac26c843b0fc6199c00583f501560b2408887f700fe1c3c0398af52bca33f464140738d6e13ac21d808b0fc6039432b866705464df410e8421022a0cec03995a70212564a088c9e32bae272a084c6bb0d6e10ec3f1865f0fee01fc395869d017216acb3781d681b3197c32b8cb501b206143fb80eb0f8a1acc45d83990daa05e2075c43b0fc603bc36040d988761994333865f0cae002c1fa80d908461d6407581190cae199c1f6947128d64cec3f193190d4a204c94b40eb8876273c07682bd0e1e096419c823c81b30fd4005821d0a1604541f6967319c602aa045d49f0115028662983c1188d022e07286650cce197c32b839b0016022c26c84eb0d7e1adc06e80d91942)) (q (ReplayFast.packedGroup 6 0xbbc7f6423b8866135a11bc18d098d08561188214846b002c27942218cf61f9c32d865303b608543a4421ba4b2086c110919a842b094c02b41ff84b63e1a0f1d18903c641320efc0f527a506b65a28f95230904760c686168213002c06a40a78c8e06b2051c67f0d06028a046c6f30bda1bb2011c0a70212037c08e8235011a029c08480df1f2e002c0118bdb178a2f6457d90cd03be136424e868b0aa25a5c5e341df80162a1c8fc8101231105ce00491ae823b186412390d682130224053c6630045015e3a0873b014e06bc385402383fe02240048109023a077c08e80570b0e05cc084802301960474121807d0766002c547411d8212002408e800b0499047601181610212032c02b8237047614b4121903b050a578429a853f212e0474af641df95fe002c1248a8a82e72c2c0b98b028047042401181df15fe09540058a8a83bf008c39d94330212032c02b8005001600741278b0b14ea138412b81df0146027c35b856a83bf1b443be870a82e700242058d548047042401180ca823b01dc73a4109871e032a02bc0570212037c0ef410980ae022683380ca80ef4ab4934855d0abe193c7e8405780ee015c0ef40778196015e10a8077071e008ea19800b0046096c0848f6a80471f9c00e811d0c521cec32980570da2243430b870b045a008c01240578ca61cec314811d014622ec35380890daa015c65d8270811318a445d86a50d6e1b4c0b9808880ef0e3c0058077178a2bfc54580090491095603e83b9178901de0058005042a50cc3a0807704b63dac7c3835b06c20d2403c825480ef085439d800b003a0014a198009049e2c2c12b865300ee2c2458785952371095e39d87410c52001437b865311a222ec129822d0049095605181af1f3a3d7c7c783e12719093e1d9800904922a3a126d69d1f0d092603e8f8684873ecc1b183651ed656647af4215842a05840cb8009217e3e1c8de828b06c62fca11fc3b7073e2c5211dc77321c60d7c880422f8c26434a110c3632169085600580cb042907fe0cb81df801608520cbc1ff03be065a10ec00907c5086e92c917c842b096c7cb42138af6133a01bc1a9006d02a642380a8837f072c0df8046841f1f1434e4199833240ba0fcd295151106ee0dd81f8831755f4305818a83ff311c58983bb178907e659d83bb1a2907c60cd90b3208e0db48c641e1a08e46341ac916e83af0d9c0eb41df876e0ec458c41dda2d60f7407341d786aa45c20ddc3b707622d520dad0b3208e0d548b741a78cfa1a020cdc56d205e0d8c829419986d643120cbd5fd15f506560d187b8806300c485a4193883a104468f4191a17e50f48cf40e988761c8411640c981d20322095c12b12ad063e9ba8bff0f49041e0c7810682574d1c095418f87f2315c1d58b18830f328c58e8c7906f632820c0d07f203e069c90840998a36491200fc01f0185020604c80811a820eac5ab4083810650920bed1bd233e149c8dc41338266047c1694163a30a45fc8879181227e058c8c141778a9e152c2d0851682e3002485f8ff705d2465a0b6c00907ad00b600595b9005901b6a7a806c82d71f9c230416790d61442068c3bf01a10006306800082b30564466408f85b6023a0b1c48b0741056620581ba82af19e4170414f8b4e14120a1c6dd1265043e350810e827b18343fb413b8c161812098c60d117104862bb85310bf612ec01085fd0a29046634c86970016007430b4117887a07e208ac61d10c9043e3f582b281d70bb412f40a58012586203cc00902d501666018b0707662fca016c00b030e567c016403f98fa2f4c1908aae805b00fc005809d093e00b487b839b0caa198c35986270d721224005801d079a10ec075869b0cf619e411684cf07060e1c18485f300b2179c9e681e9085a0fac16995a9059900fe00581872b3e002c04e849f00f2179c0f68e6d005a1ae49e696b109461954331862721ee12240c3801d1c3e419c01f860b0cf600042f980a4807f002c04e866320ce1ae435985e703de189c11381ed0946195400e85470c2e00fc2d681e7252a4d7408740798016027424f86550cc600b4359862721ee061c03a9067022a133c02c857f00f10166005801d01d6515434d819700b1045624f800b1c3e0bf42f99188814b42cc7f6917f2302461489f9183014a0562086c36706d241aa016c02d2ab20454251800b030e567c3f186c10fde2d1c8b5810c812b0024124919680b3328c6508aab193a326410c84df0aa10106004902f20a20bb47db402d801600b40218d39012900b6aac8115094600b4073805900820436331848900162a2406f83cf21663fb48c5917f022e44fa06fc10d25d90166aac802d01ce0454251849f0cc6002c02089570232328c5e78b1d155632943ea87f507963272020d559005a039c08a849f0a4a58c400587ad0fde0bf43e98ca1155632645e78b1d18f2137c06f402daab204542518663001601640168040822f18940ff958e808345ac54483cf084a10b46b4913f21663fb48c5917f07a206840208254805b556402c916b022a128c24f865d0cc658c400586a725ae164c1e78425085a561c6b4936b0afe02542d781a12a820ce4a2a802d022e4d3c8aa91eb2406401c52e931e80b30454251849f0cc601644ab83cf0233002c08c405987ea556408a849f0cba195433185252c62002c00e87ad0d4e) (q (ReplayFast.packedGroup 6 0x1d1416587ce85c314a409f42a98e2a11dc15442dfaae20642150c07f070609420c0c2950542008a087c00b01aa043c5558c8916fe492c0c042dd955632246518397194101b617f806c842b134c3d284e501ed044657882152cce0444a3a86ac822330b462b8111154505a60b48c8484c331e49d28ca080bf0bd402f826085b7155c32686d70e590b663db87bf0f39098e1318484846f18d4b6140a181ee09ca047c08f0141064ea5995c88143064c05041ef83de08dc5da8407173d07be0f78c96803f1d1400f42d7a936109a15cc7af05710b463d782d104222b7a16aca3508850b463d782b916b10b3e355916a85630ac416942cd869e4112148c2652835064e0c982908573086415c42cb8cce11920aec32f02b9075e82481d721690b268de917906ae42fa163c0090e650af66238ecd18a100e68fc803923110ad69d18ac28073401c86b91f700724812159c71307910576025815c83ef129415240c7818e467a077c43b01dd00ee0fb803a821b359c08642ad8cfe0ab2153c2330ae1095e35982a681bb1d6c06e40ef8fc603ba0aac2330bbd00ee0f4803a8217095c085415382aa054c01542b18cf64d44a0142459632005c592415982b2342c1228c46855b0c0c672425384a634b214ec5ab0a2908be132946e821b043414e822f0b7a40d2117c35f06ba40f2086c22f021a436c1b59032853b0d841ad836320dd090629a8240852f45f48c6835322dd0a4e21d838304590a2682691bd0a5646e201cc62300710a1e9698548850b5a7c269825e825f04bc2614283854600b2140c0132c75042e08590f48127024c016427fa9ee09769ba825c81ef337c07980f70901097612e969f0bf253fa07fc005018503f607f80fc823f001408f40d7aa32094418280d684fb097498e427b8a1e297213ad2d30a9909060f3824084e74dd470d87a484e346d48d9851b233d09a61a881d72161097e73a92ad29ed09769ba969f0262413c183405180a250d20fac1f503da0752078c4d501e2198212cc011299109069b1857906ea090212bd23b247e149c90f42558036373a120c1e70a25026644f80990a4e090204cc099244d094e69885891a65093e3da87bd0f8a0362126c24d049e0d4c27f424fa3b60d3c880424da432472c1ab90e2848314749104237880a10746ad42219a6a3144621847d1625006600c9492835b1f6cada87db0e6106768c5917f21660ffc7f64101910a1e72003c007008e00bc078802a81ff1b1407f81011e9d03f67f7919501fa3e0a07dc7e3044102d661883a91859024605b82ac8047008c05a80810cce199432b80fb0c4e1acc35d87eb001600748788ce3166a10eca3780ef012203d434d95090962081207dc0b50102199c35d8023001603ec35d87eb00164f3406a40fb906e03ea07ac19d090a006407a8661109903ee0d68ae2816b03ec05a4231800a0f62110c00b003a1daa071c0790d8102d607180b4843f00244c1421d8fee4b9210acae31ada0c64673421391761b02102c84d042603d424241ef96fa1024634416b8fce002c00e816b0405069e0d392fe828b002c5444023804603ee33280808047038c01140cb8cce43c2057c0af0af9031e7d180fb20290136aad8aa8804702d435d8837016a1aec02681ad0046002c571404d816a1aec011804d106e002435c86b30016031c96b84011865031e313801d14a20ad4a0d814509f2031a026c0b50d661aec011800b22fe3e048c284911052230c069804d054a5a12011c667004502d605a80cb00163e5c0f79188816b020405a82a4820f535c1689552816b013400591eb24064624004876701a6455420080b5020d07beaf7900683c72a9c00b8ab2835732cc55341779b0652246e3415197be328202ec05d2b51051615d881b0e260f9c1c941438df21c0430b40b1859e185c49380b0822b079c2874107822a47da074c6a70285028e30f84bd048101ae035819c811347aca1e90d681030514005801d00461fac04480a30102189c32986b30d76054412d81ed03de08841858a891f02041c074831c828b002c04480810289022633180a3011218c4040802301be128400587eb0d66179cb588655279a07b40f78f5901aa089c3de81770be6000430595090f8e1f94a864177a30a078c5a28a768113008c2f381ef0146189c040802301be002c3f586bb0d66179cb588655279a129c0f680d5044e02242f981f900021c94934414584b6037c7cb40a38016028c040825b032e05b47c040a38cc6008c04080df00161fac2f384ed0d82087c03c80d5011346145a28aaa8107350c0a28bfe8103020435d80230112020404186b31072054429996bd003a07bc11081610bd20b4a041c6bb10720932040c24f0046022404093272aea039c273916b0712095411887e90146020c0d59495085a1dfc11b40838a665af43cb842c8103094c011824f0112002427486b70cb6194c1028249042a526438d871f0e4211fc04195992636078c8e0801302ee0204a9b8b5e8107020c273421582c245ac1c48214840b022401182530d6e1fa410e820504ab52643908082840b002c00e86530cb61cec102825526264c6c1578011042a10f415f425581ce0034a6b821484a7008c1278089001220e4ab8838f2d0a3e02127c6630111093629980d484931fac005961c8487002416e421d801208748be918b2626) (ReplayFast.packedGroup 6 0x27a06ec1210a6211cc00880130315036e005815081af16cc2d59310801f003ca2c4039840200e2007c005001d033600080fa8187002c0fc40bd800a053205dc7eb048102de3e2823a816b0b442e982b88163002cab240578c52015a056d51b01ad029e1fa8268813f061408040978dfa234a047c6a50469021e04882c2807f002401f40838186020203ac6670d96060200cc0190c5901ae8b8919b069a45f202fc4890325017614b834706be476a02dc543046d015600485651ff20bb48df403baaa602ec0ea4039816e0ab2013c6fd0b66152200ac43d0d2e1a64005801d0d6a062412780f70d7a4dd4a0d80a1042a063c133819f0106108408c87990dae0b5a000c04d0002016c18940018c4e1aec00a96b10d724a3c0f686b3004e013404e81eb00164f3406a805b0cae19943338279000a089c01c860b0cf60b9c000855f2d1e021c59a81b28073189c35d80152d621ae4359804d013a002c9e680d50cae001400e86170d3618840bd8799239205c46254027809a1aec00a96b1013a1ae494781ed03d6016c32b86650cce001435986270016007411382db004e19e434d80b10b46017a013d6c7050a4e5200ac04d013a016c02686570cca199c13c80050d761ae435986270016007402e80fd013e0054396806b03ce05ec0d7950924ba1d94414802721ea48e490f923f0952237a013c62729e24bbc9e880550a9208843cc8170802b0014005801d0c4e013432b80fd013e017402d86650cce09e435d86b90d66093c04b94150cf6023c92e882900ea0054a788049080600e200ac279004e338c0b98c9519262aa464b8c59002a0864b0b80f8804f15fc0988173004e3eec8b3913505ea00ea013c027002a058a043c21f068a021a03ac6270abe07cc0f581fb00020c3c03a81730222061a047c00500160074313804d0cae03f404f824f0cf61ae435980970e1e017402d86650cce1aec16d825d016a0a9402495bb00ce13341d1808f014e033404c82c72875029e0268665000a1ae435988170a89023e00e8e010b76054c92a854b0dc62cd40d982dc80bb013432b8667000a1aec35c86b30c4e002c00e867900ba2ffc4ab88c901b203dc095405d8c4e013433380050d661ae4005801d0cae19e430b81e7035e017435d80fd0d36036402f814f24de035404780db0132326a047c00b0c4e19e434d80050d661ae400e804d0cae185c0f386bb0cce03f406c805f24de03540d7805b0cca1e6405e85cd021a0564169834523c1017e07a80f11d3d017633c92ef08de4f4434d80110a92169c25d403981b600e4aad81aa80b7023c005801d0d66013432b80ef0cce001435d86b90c4e1a2407e869b2a12027c33686790cf61cac102806b288e027402d93cd01aa10b4169928f03d2502c103800b279a5ac42c3801d021e037464f8ca518f2087c02e8e7880b702743338279001620a402d838b02e646bc916923522ce44d4056805e813b199c400818080b7199c3958279235e48b48ea90f5246a47e48b3800908a20d24056805f226a0a6c7d5805b00660894091812720fe48e497795230ebe042a047c00b003a1acc026865701de199400286b90b3e0a7c15182990cce1aec31380fd0d36542404f86790cf60a4c098872b040a01ac1d69587011e4f34053824d0569023e06a808f05560272026c04d059606ea07ec6770e85029e41491ae813b07bc21582d301f9013605380050d76189c005801d024a1a6c0a582df04ae1d5c3de87530f02191402695592b32338c2a7816f1b21013635d8627024a1a6c002814b0f025ac445987590d660f4c005801d04ae19143de8757014e0274671804d29e6497441495bd18250136099804c824b001435c800b045a368c39f8138814f001435d86270092200405396b127a216b4040869b024a368a0a5c6b90c4e002c00e809f031a076c33540a7801601240a586bb29e2556c22f80050d72189c040839b02aa029c9bb9371031a02140ab8a9115322a6c54e925d07be1f6c1548a94814f01240408005024900669618019014d05560248081029600140929455079a0202092c6b90d66189c005801d0e7e04920a5c0050c8a189c33580810e7e1ae4359800b003a0496045874a816b097435c86b30c4e191413e825f1cea09fc14c85590aae05541ca406185160d840a5403b816a2bc2007c37100c2003c01d81c1024901ce9698d0f00e500c60188453033104a6002812885d71b549f742e98c3e4aaa172c6f50cb109ee3da8a16823b1e243be81af023905be0b7827a83030a7c0c042e38eb258d2156d695055a01fa11dc1fb047509562fe85f904aa34ea16fc7e30c521dec34b86b30bde0472164d2eb2936516a146c00b003a10da120c4e9252d0796160916a81fb03f455441c38cce02020c4c43d0fc601fc0c4888504ce5a32082c21100fa1f741df81e5020906ee016808082ff5adc1c986d50c2d01660dd805882fb45fc2cd90b280bf18fc02f415f8f6e0c4209cc09d010104d6141919f217e001409a859b03220b7c28c95c9027246f40be852123661afc35b824082731d1414694c4826b467c85f800504f2021417191bd026a04e45c58faf0a421224ab895c92366192c35f8240827346f485f8369059205fc8cb4135a37a467c85f800502fa2e2c1b482c9232e0de41c08139025a04d400780690a8a070c0af42e38c52)))) (q (q (ReplayFast.packedGroup 6 0x4ab4933404f809a00c401c85b3002a182c3a987230dc2013c67c82590585013e9569456809b00c401c81cf03a216ac00a936301ae182c2fe93ef05825034020c2d3189500e600180310b6601d40028003006216cc07a807303e2470469640318006002c00e80010439005600a8003000204f49724015802a1f8c07c4015800600c433393b7046a005409e81788063001400193b7084207440e987990f22072c0188039009a1a9c0208118809b13640fb866904ca2cd405684e702060882020c1cb0f0a1e442d593b7046a4dd4a0d82730142156c02740398b6601d400140318f221e643f74005809a00c400580050d321a5c01c86b3023d00e600e82b2800b1f8c026842107ea010401c839b00064edc02a8c730a4a161c0e582990cce136411a941b000a45ac1304055809a10841fa804100720e6c001800b003a4edc02a95510d4a1a9c2c381b122d6036c130405582320872026c0030002009a020c0010fc6000c005801d043a1fdc9544039853e000a018c6650005009e16c827b013d0066031945880070134001801903a255440dd800b003a0f141e787e100f500660dd83cf0016007448685d0800706ec000800300320f140b08027070a0f3c39f87e10062002c00e890d0151000e00c8009078a0584013803907020f3c3978373005a00c43b281a10396071c1448f43000201540b38041011a03bc48790b11fd6000c7bf4027879e058400c803100fe072c0e380590fc255443cd802722d501fe1e780310e7e021c3f0816100320244054807f004902a63cd846703a60b3a048c0590061021e0008161003200c421081fb004a55ec0598d5280b31e0c35980ff079d013e210809105fe524c090879a807303241c081f0804f1ef4408803906190066027802700161f8c0b087c300f22a24018842107ea00749db801900b201ec086844e80b31f8c07184d900b2037caeb405995660c845ec404f8016009c3f180790062108400e93b719062a9c02792d301fa043409880e309b2016403dc90d0345016610c80df190a154463f80770ae9013e5e58027001605843e18079151200c40278059018605240fd837c80b300c4005802700f21f0c3f1816117962a24027801d04da016406f83cf02050166486811c809f08fc081814b078d00660988018804f312c01381610191009e625803108420fd400593b7064a4b4c93780270a3246dc941819b03e205441c080b5005a31e4221888910fa021402c402780621084969804f00f6009c63e407ba76e002c01883f508420c94969926f00f6013c62582170152222443e8027010d02a6221885907622f6203dcaa715662a94558828f10b1013e62580a9276e01ec0278cae815300c4210851901524b4c06492832636091c82580130bfa0a72054d1b725060f3c0f8407b80f631f4027cc4b0b6600c421080df079e013a03dc0df189600c41fa8859111221f403d8087079e0782043c42118da0fd419292d325ea49bc656407b8062312c21085b304d64a0c14380c880b32f5c5e4404f83e2078494182748063000416c8031009e07d4186830b00f6039c98d8247002217ec02c82c5048609549f7407b8f46161c9db819700e6058a027c0310f4616ac16c964500164c4cab9832f01a6013c03d81790f66042c3a98759068602a46238c4f154223045e2407ba62609ec16c800d00f61f8404385d080f701ec006403184f6002c5448159262600c4625800d01c253ea0acc00b15121e8c2c393b702b20abc0cb93b70f46161c0058a8902b20abc0b1c2bd02c200c20acd43101ce00c40cb82bc82af19a4040401780e6312c58e8ca118f20ecc00b4125824a16ea037c06f0036012c0db81c1000d055629c96c282a70cbc06a85a502150226044819c82a30cf4952833e829f1b946cd8d7115ca112c6d041038fda040c226908c82070d5c081414d96fe08341058aa680ff0244b4a4005800a01fa048c0050121052e002828c828700141504137800a098a099c005061d007e002801e826300143fe412b800a05aa08ac0050229049e00281a6824b00140de4007800a001a02bc00500ad048600281be823b00140ca408b800a022a06cc00501b10466002876280d30014034402f800a00ba088c00504dd043e002823c821b0014128410b800a08a2080c005041103f6002820281f700140d240f7800a3512070c00501c1011e002804681cb0014005801d25ca03840a140d1991a323c2c88c908107001404140c58f7a04da03ec00b105101ce004800b155601cc62d80f70cce19946448ca318f21f746fa8b1c80e701e407b80c505220994186830903f603941cc807d0cce195c32f968b1a1e01cc15d96a080fb01f407b80c50016002455583c319462c741488c9907360342072c07d01ee0314005800915560f0c6518b1d052232641cd872b01a33274b3680e480fb03ec0048ca300122c740058aab042203dc3338c8900fa31e40048b1d01ee03143ee83bf01a24a7c62d822f193903ee33280f681f300043f740898012106c04440f7801605b2062c00b043d027e00286570002002c00e87e301c2027a043c759020d01ee36383b50b1d01ae0028086800706a41b6881f101e2114062800300f613da02ec05d00d503d6333935e81e314dc39c40ef8d9248a205bc5190f62297203fc957041208ac0d880b700fd027e066865f023a) (ReplayFast.packedGroup 6 0x9f2001c00700e60274001400780e6199c0038801000e413400091bb0cbe199c13c90bf007a4a847fb8d5301d639542fa866f0ce220ec8d5914b118a00248de80a3237203742358e1b236614640094009800246ec13c86670cae197c00392a11aa642fc7fb8e55107e4b1c348876500160074075866d0c2e210c826800d0daa146429e8459006e46e2003d04d000246ec0c0919f217e00240038d528013189413c81830b3620fc28c91c1258e383c0064007830242fc82680010cbe195c005801d04f2029404a8007002a002422c4015a17e467c17095cd237100260058667064e3e1c0598181217e467c332833307ba051c8d982bf2aa6002495680170a46018407980e10326053a003d0bf233e413413c851905ee04fc8c48459028e04ec1ee8383021e1092001c003000e0a94333800104f2002c8dd90bf002a3e1c09a803308da016c29f91bd014646e2001c019000e197c33286670002195c13c800b003a0a8c02294ed237642fc88a9189234e000c33786712356452c95b8021003603a44ab4021808a0a9c496917923660d2452d4003801646ec85f80152312376c1b1834906b646f48bc91970006550200cc0070cbe199c0008279001600748dd90bf0c3e005400c89cd1bb61a3c7c38903054621148c487cd06c6467c02d91bc803319b43378671124e46ac8a580bf00320a9409a815500a6019200cc045066a033c033892c802b00546a940138ace13f2008c0732311001e0098011000e0a54332865f0cce1f3c14d800104f24bbc0444013802219940654011800e0a540008d530026199c2368007052a199432f87cf0536000413c801100e63fdc85f91bb096a46aa008c021003207f4008402180e655c2008c00b1506004200cd55b03fa01ccae44013800e0a5414d8519002609e40058aab018e166c03990be8027199c32f92ee80233e5c8f9848d25de47aa003c00700164f9401087f3000f199432f86670f9e195c00381c1036e01a414a865f0cce0a6c0008279039a025497780730021001e0db81c10096002c00e801300320fec0ba8006803309fc03694f6802707040db806900160074a2a80130d4e03ea00ac02728920092009c04b28aa09dcab9812f0055004602f8190801b1994383400987060e2c15240038f2a004c04980090f2e003400890e10e02000c1fa86e301264d0c0ee814d0029003636a94c500261b540068745005a055a009c2330daa006437d878b0efe03b400c86fb00061e5c3bf8795012e1b543c5925f2b4a533c1a092eb05920adc1ee8013003604dc125847100160024140916b16fe2c84b5780d0803318a43ca80190016004200cc00b0f2a1e5c36a870921c20f741e88519001201cc089401583ba005463c8b1d0766312a00ac32503ba01cc5bf8b1d189631e40a082d506dd004636a80110686004c31a878b0efe08cc45d814308de128c0e140118022004c36a8635046622ec93e878b0d81004600c86d5068200441ee863510c61e5c3c5877f000608cc45d81a3002a03c41c6820f252202e425b804709d2088a00cc6350f161b54119821280231b543c586350466004445d927d0d81003633494c480130354001c003001200b41a58080800b00140068c4e801300040044017816652e4132957a802b1e2c3bf84668013000c01c86fd0df21c0400a801700164edc05a86e3003a1f8c36080cd0cae13641fa810f0e1e00640048d69007633f4aeb8cbc8077320c0d68c848033002c00e800300721bf400b86f90e02195c333810f0e1e005406683f50fc61b0426c93b7003235a412281e3015605a48eb81051905006604e80170fc6002c00e87f7002a0b8c01c851904f2068400c8143004e41348dd8459217e45e409182e880330064005801d000600e437e80170df21c0432b810f0fc61b0426c82a523121c3c00593b7016a000c3718b3502ee0e2c0d68d35004e116200cc00b003a000c01c86fd002e1be438086570cce043c38787e30d82136400a82e3019a14649db80b504f21b8caac80b100920a6c1408f3f0076010459a8177072206b400c84591a69010627390b322fe07340da813e807735a40be4039802e000c3f18665046100c68b581cd0019009e04a81cd1aa5005600b80030f121df42d98014802f00c401396370d4a19043df87c5276e039400b87c500ea038435381e48063009c32087bf0f8a039400180270d4a00c431492508063057c0e680c107ea01e4001800b276e0cbc0ad93c9099209c408d8da91afa36dc2ff8aea804f1a94001862900f2002c00e93b70f2e009c31b81c9039e0cbc0188cf9001a3cfc0028c4a8063000c005801d2d6a19fc01d82eb0d5d009e3cb86410c521f1400b80e7055e0a7c14a867f04860b940bf8b34802f036c00b4015877a08c2002c1d7014e0b348174003802a0014001800b003a00c42d585b300720744020800900f20b1c3f18665004e1a6434b87812716036440d8331068a4eea020c041006200e40e885b3000a086c028805c808300e40ec80310072073c0e8801500820134027860b00aa312c16082d280ab182c01c812d006206e40e28015000a000c67c833900d62464099404f839e07442d9938d009e039c625404f99f2096442b404d98960ac40734041809a00c401c81b9038a073c0e885b3002a0014001804f00aa4fbc9608133025207ec080804080ab)) (q (ReplayFast.packedGroup 4 0x2c12d4009800603dc004401380060f3c008400980fa08d4004401182ca0042007c00300e65a240058001012a0a0c006866303fd003600183ce801301cc8d74007800600b2002c003000e00043f3800b003a08e41979313000a1adc329865b114a198c3fc80830eb6221411a80810f7a003409380af001e1d1426b80d303f6012cb3c801f0b6a0022002c6b700160354a4b815d09da04e49fa87e727420924989832f000e00040a988d90ca6196c07f873f0e8a003405b812b007e0012007c4d70f4a077a006c00b003a1ef406281068013000c08a8099010a305418f8bd2800f1274005800d15a21adc005800d001e1f9c4528003000e1d140048653003a196c04d95c50002073c0e081b7292a01bc01784cb008e02f408b85590062096c0a28545013200a47c44009803a1c74004806f206d003624e86530026002c006949709d2456a006c6530026002c00e808f046a1994265865b114a00340038745011603fc2a7854b0eb6156409240078fce008c00380710f7a0472009c01300160cba009c01500021f9c005801d0026000c329865b093a1adc71c805726261fe4a59800908ce02ec095809b0eb6042c2da80770132113c5fa82530069005624c93f48027002c11c400d8086594a004c7bd0e3e04da003c65b00061f9c01187490222) (q (ReplayFast.packedGroup 1 0x5840098663000601cc00280011f0e354c0054005802200140078010800b04240e980090bc200140064009801a0004331865b000a194cb1880088017) (ReplayFast.packedGroup 0 0x70006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32373 : (runProg 6 (evenMask 217) (s32373,get4 s32373 0) p32373).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h38 h44 h76 h86 h88 h90 h96 h102 h108 h116 h120
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32373 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3352,Z6972,(R u1 Z4 1)⟩,⟨(R u79 Z754 79),(R Z4392 u90 90),(R (R Z7678 u44 44) u108 108),(R u79 Z754 79)⟩,⟨Z1506,(R Z5258 u96 96),Z1506,Z1506⟩,⟨(R u113 Z2529 113),Z6054,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z161,Z3595,Z7157,Z161⟩,⟨Z975,(R Z4747 u76 76),Z975,Z975⟩,⟨Z1813,(R (R Z5368 u86 86) u96 96),Z1813,Z1813⟩,⟨(R u113 Z2743 113),Z6264,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z372,Z3816,(R (R Z7286 u44 44) u108 108),Z372⟩,⟨Z1168,(R Z4924 u76 76),Z1168,Z1168⟩,⟨Z2112,(R (R Z5510 u90 90) u96 96),Z2112,Z2112⟩,⟨Z3008,Z6530,Z3008,Z3008⟩⟩,⟨⟨(R Z590 u44 44),(R Z4126 u86 86),(R Z7503 u88 88),(R Z590 u44 44)⟩,⟨Z1369,(R Z5081 u86 86),Z1369,Z1369⟩,⟨Z2344,(R (R (R Z5720 u38 38) u96 96) u102 102),Z2344,Z2344⟩,⟨Z3211,(R Z6794 u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3432,Z7020,(R u65 Z28 65)⟩,⟨(R u79 Z793 79),Z4510,(R (R Z7754 u44 44) u108 108),(R u79 Z793 79)⟩,⟨Z1536,(R (R Z5279 u38 38) u102 102),Z1536,Z1536⟩,⟨(R u49 Z2549 49),Z6104,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z194,Z3641,Z7191,Z194⟩,⟨(R u116 Z1012 116),(R (R Z4785 u86 86) u90 90),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u116 Z1856 116),(R (R (R Z5386 u38 38) u86 86) u102 102),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u127 (R u120 Z2834 120) 127),(R Z6352 u88 88),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨Z406,Z3868,Z7332,Z406⟩,⟨Z1199,(R (R Z4945 u76 76) u86 86),Z1199,Z1199⟩,⟨Z2144,(R (R (R Z5542 u38 38) u90 90) u102 102),Z2144,Z2144⟩,⟨(R u127 Z3051 127),Z6630,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z671,Z4194,(R Z7527 u88 88),Z671⟩,⟨Z1397,Z5136,Z1397,Z1397⟩,⟨Z2375,Z5772,Z2375,Z2375⟩,⟨Z3227,Z6842,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3493,(R (R Z7063 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z887,Z4582,(R (R Z7833 u44 44) u108 108),Z887⟩,⟨Z1621,(R Z5326 u86 86),Z1621,Z1621⟩,⟨(R u116 (R u113 Z2621 113) 116),(R (R Z6150 u44 44) u108 108),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨Z247,Z3691,(R Z7211 u88 88),Z247⟩,⟨(R Z1071 u86 86),(R Z4816 u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1978,(R Z5417 u86 86),Z1978,Z1978⟩,⟨(R u120 (R Z2909 u88 88) 120),Z6404,(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨Z471,(R Z4006 u96 96),(R Z7400 u88 88),Z471⟩,⟨(R Z1285 u90 90),(R (R Z4973 u76 76) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2181,(R Z5601 u96 96),Z2181,Z2181⟩,⟨(R u116 Z3108 116),Z6712,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z708,(R (R Z4258 u86 86) u90 90),(R Z7563 u88 88),Z708⟩,⟨Z1414,(R (R Z5164 u38 38) u102 102),Z1414,Z1414⟩,⟨Z2401,(R (R Z5807 u38 38) u102 102),Z2401,Z2401⟩,⟨(R u127 Z3255 127),(R Z6903 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3542,Z7107,(R u65 Z115 65)⟩,⟨Z940,Z4692,Z940,Z940⟩,⟨(R Z1733 u38 38),(R Z5348 u86 86),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u116 Z2688 116),Z6194,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u15 Z315 15),Z3742,Z7241,(R u15 Z315 15)⟩,⟨Z1089,(R Z4857 u96 96),Z1089,Z1089⟩,⟨Z2048,(R Z5460 u96 96),Z2048,Z2048⟩,⟨Z2961,Z6450,Z2961,Z2961⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4068 u76 76) u90 90),Z7443,(R (R Z511 u76 76) u90 90)⟩,⟨Z1302,(R Z5017 u76 76),Z1302,Z1302⟩,⟨(R Z2238 u108 108),(R (R Z5676 u38 38) u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3165 127),Z6747,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4296 u86 86),(R (R Z7638 u44 44) u108 108),(R u15 Z731 15)⟩,⟨Z1480,Z5212,Z1480,Z1480⟩,⟨(R Z2502 u108 108),Z5988,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3291 127),Z6937,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3375,Z6980,(R u1 Z9 1)⟩,⟨(R u15 Z759 15),(R Z4406 u90 90),Z7695,(R u15 Z759 15)⟩,⟨Z1510,(R Z5262 u96 96),Z1510,Z1510⟩,⟨(R u113 Z2533 113),Z6066,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z167,Z3614,(R (R Z7163 u44 44) u108 108),Z167⟩,⟨Z982,Z4769,Z982,Z982⟩,⟨Z1818,(R (R (R Z5373 u38 38) u86 86) u102 102),Z1818,Z1818⟩,⟨Z2753,Z6292,Z2753,Z2753⟩⟩,⟨⟨Z383,Z3842,Z7296,Z383⟩,⟨(R Z1177 u88 88),(R Z4930 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2121,(R Z5520 u90 90),Z2121,Z2121⟩,⟨(R Z3015 u90 90),Z6562,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4146 u96 96),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u15 Z622 15)⟩,⟨Z1377,(R Z5087 u86 86),Z1377,Z1377⟩,⟨Z2349,(R Z5730 u96 96),Z2349,Z2349⟩,⟨Z3215,(R Z6802 u88 88),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3451,(R (R Z7030 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4522 u96 96),Z7768,(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5288,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6116 u88 88),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R u1 Z206 1),Z3649,Z7195,(R u1 Z206 1)⟩,⟨Z1025,(R Z4789 u86 86),Z1025,Z1025⟩,⟨Z1871,(R Z5395 u86 86),Z1871,Z1871⟩,⟨(R u127 Z2846 127),(R Z6360 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3880,Z7344,(R u65 Z434 65)⟩,⟨Z1241,(R (R Z4951 u76 76) u86 86),Z1241,Z1241⟩,⟨Z2154,(R Z5550 u90 90),Z2154,Z2154⟩,⟨(R u127 Z3062 127),Z6658,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z689,(R Z4212 u96 96),(R Z7537 u88 88),Z689⟩,⟨Z1401,(R Z5141 u96 96),Z1401,Z1401⟩,⟨Z2381,(R (R Z5789 u38 38) u102 102),Z2381,Z2381⟩,⟨(R u63 Z3233 63),(R (R Z6858 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,(R Z7084 u88 88),(R u65 Z65 65)⟩,⟨(R Z914 u90 90),(R (R Z4602 u38 38) u102 102),(R (R Z7848 u44 44) u108 108),(R Z914 u90 90)⟩,⟨Z1630,(R (R Z5330 u86 86) u90 90),Z1630,Z1630⟩,⟨(R u113 Z2632 113),Z6166,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3703,Z7216,(R Z272 u38 38)⟩,⟨Z1077,Z4828,Z1077,Z1077⟩,⟨Z2007,(R (R (R Z5422 u38 38) u90 90) u102 102),Z2007,Z2007⟩,⟨(R u49 Z2921 49),Z6414,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z478,Z4028,(R Z7404 u88 88),Z478⟩,⟨Z1290,(R Z4981 u76 76),Z1290,Z1290⟩,⟨(R Z2185 u108 108),(R (R Z5624 u38 38) u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3120 u108 108),(R Z6717 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z712,(R Z4266 u86 86),Z7577,Z712⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5196 u86 86),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5813 u38 38) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),Z6908,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3553,(R (R Z7113 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z951,Z4714,Z951,Z951⟩,⟨(R Z1737 u38 38),(R Z5353 u86 86),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2693 116),Z6202,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u79 Z331 79),Z3759,(R (R Z7252 u44 44) u108 108),(R u79 Z331 79)⟩,⟨Z1093,(R (R Z4868 u38 38) u102 102),Z1093,Z1093⟩,⟨(R u120 Z2064 120),Z5471,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z2981,Z6472,Z2981,Z2981⟩⟩,⟨⟨(R u15 Z519 15),(R Z4082 u76 76),Z7472,(R u15 Z519 15)⟩,⟨Z1306,(R (R (R Z5027 u38 38) u76 76) u102 102),Z1306,Z1306⟩,⟨Z2300,Z5688,Z2300,Z2300⟩,⟨Z3186,Z6753,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z742 79),(R Z4310 u86 86),Z7646,(R u79 Z742 79)⟩,⟨Z1493,Z5216,Z1493,Z1493⟩,⟨(R u49 Z2509 49),(R (R Z6010 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3296 127),Z6945,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3392,(R (R Z6987 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u15 Z763 15),(R Z4420 u90 90),(R (R Z7713 u44 44) u108 108),(R u15 Z763 15)⟩,⟨Z1514,(R Z5267 u96 96),Z1514,Z1514⟩,⟨(R u113 Z2537 113),Z6080,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z180,Z3618,(R Z7174 u88 88),Z180⟩,⟨Z998,Z4774,Z998,Z998⟩,⟨Z1831,(R Z5377 u86 86),Z1831,Z1831⟩,⟨(R (R Z2777 u38 38) u56 56),Z6310,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z394,Z3854,(R Z7309 u88 88),Z394⟩,⟨Z1184,(R (R Z4937 u76 76) u86 86),Z1184,Z1184⟩,⟨Z2131,(R Z5531 u90 90),Z2131,Z2131⟩,⟨(R u63 Z3019 63),(R (R Z6584 u44 44) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4164,(R Z7513 u88 88),(R u79 Z646 79)⟩,⟨Z1388,(R Z5103 u90 90),Z1388,Z1388⟩,⟨Z2355,(R (R Z5754 u38 38) u102 102),Z2355,Z2355⟩,⟨Z3219,Z6817,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3458,Z7040,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4538 u96 96),(R (R Z7789 u44 44) u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5316 u86 86) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2573 113),Z6130,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3663,(R Z7202 u88 88),(R u65 Z225 65)⟩,⟨Z1038,(R Z4794 u86 86),Z1038,Z1038⟩,⟨Z1911,(R Z5401 u86 86),Z1911,Z1911⟩,⟨(R u127 Z2852 127),(R Z6372 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3974 u76 76),(R (R Z7357 u44 44) u108 108),(R u65 Z446 65)⟩,⟨Z1259,(R (R (R Z4957 u38 38) u76 76) u102 102),Z1259,Z1259⟩,⟨Z2167,(R (R (R Z5554 u38 38) u90 90) u102 102),Z2167,Z2167⟩,⟨(R (R Z3092 u44 44) u52 52),Z6672,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨Z693,Z4232,(R Z7550 u88 88),Z693⟩,⟨Z1405,(R (R Z5148 u38 38) u102 102),Z1405,Z1405⟩,⟨Z2390,(R (R Z5794 u38 38) u102 102),Z2390,Z2390⟩,⟨(R u63 Z3247 63),(R (R Z6876 u44 44) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,(R Z7093 u88 88),(R u65 Z69 65)⟩,⟨Z925,(R (R Z4614 u38 38) u102 102),Z925,Z925⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5336 u86 86) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),Z6176,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3718,Z7226,(R Z295 u102 102)⟩,⟨Z1081,(R (R Z4840 u38 38) u102 102),Z1081,Z1081⟩,⟨Z2025,Z5436,Z2025,Z2025⟩,⟨(R u113 Z2943 113),Z6424,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z485,Z4042,Z7412,Z485⟩,⟨Z1294,(R (R (R Z4993 u38 38) u76 76) u102 102),Z1294,Z1294⟩,⟨(R Z2211 u44 44),(R Z5658 u96 96),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3140 63),(R (R Z6726 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z716,(R (R (R Z4278 u38 38) u86 86) u102 102),(R (R Z7600 u44 44) u108 108),Z716⟩,⟨Z1447,(R Z5200 u86 86),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5934 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3263 127),Z6915,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3561,Z7131,(R u65 Z130 65)⟩,⟨Z965,Z4730,Z965,Z965⟩,⟨Z1762,(R Z5359 u86 86),Z1762,Z1762⟩,⟨(R u49 Z2707 49),(R (R Z6214 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3763,Z7264,(R u79 Z341 79)⟩,⟨Z1100,(R (R Z4874 u38 38) u102 102),Z1100,Z1100⟩,⟨(R u120 Z2076 120),(R (R Z5476 u38 38) u102 102),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2990,Z6492,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z555 79),(R Z4098 u76 76),(R Z7490 u88 88),(R u79 Z555 79)⟩,⟨Z1314,Z5063,Z1314,Z1314⟩,⟨Z2314,(R Z5710 u96 96),Z2314,Z2314⟩,⟨Z3196,(R Z6765 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z746 79),Z4352,Z7653,(R u79 Z746 79)⟩,⟨Z1497,(R (R Z5224 u90 90) u96 96),Z1497,Z1497⟩,⟨(R u49 Z2514 49),Z6034,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3320,(R Z6949 u88 88),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3413,(R (R Z7004 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u15 Z767 15),(R Z4470 u96 96),(R (R Z7726 u44 44) u108 108),(R u15 Z767 15)⟩,⟨Z1518,Z5275,Z1518,Z1518⟩,⟨Z2541,Z6096,Z2541,Z2541⟩⟩,⟨⟨Z190,Z3633,Z7184,Z190⟩,⟨(R u116 Z1005 116),Z4778,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z1845,(R (R (R Z5382 u38 38) u86 86) u102 102),Z1845,Z1845⟩,⟨(R u120 Z2790 120),Z6334,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R Z402 u88 88),Z3862,(R Z7318 u88 88),(R Z402 u88 88)⟩,⟨Z1190,(R (R (R Z4941 u76 76) u86 86) u96 96),Z1190,Z1190⟩,⟨Z2136,(R (R Z5535 u90 90) u96 96),Z2136,Z2136⟩,⟨(R u63 Z3037 63),(R (R Z6612 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4186,(R Z7520 u88 88),(R u79 Z657 79)⟩,⟨Z1393,(R Z5114 u90 90),Z1393,Z1393⟩,⟨Z2364,(R (R Z5760 u38 38) u102 102),Z2364,Z2364⟩,⟨Z3223,Z6827,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3467,Z7046,(R u1 Z41 1)⟩,⟨Z881,(R (R Z4554 u38 38) u102 102),(R (R Z7818 u44 44) u108 108),Z881⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5320 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2577 113),Z6138,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3683,(R Z7206 u88 88),(R u65 Z233 65)⟩,⟨Z1063,(R (R Z4804 u38 38) u102 102),Z1063,Z1063⟩,⟨(R Z1920 u102 102),(R Z5406 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 (R u116 Z2896 116) 120),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u120 (R u116 Z2896 116) 120),(R u120 (R u116 Z2896 116) 120)⟩⟩,⟨⟨(R u65 Z452 65),Z3984,(R (R Z7390 u44 44) u108 108),(R u65 Z452 65)⟩,⟨Z1274,(R (R Z4969 u76 76) u90 90),Z1274,Z1274⟩,⟨Z2171,(R Z5587 u96 96),Z2171,Z2171⟩,⟨(R (R Z3097 u44 44) u52 52),(R (R Z6684 u44 44) u108 108),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨Z704,Z4248,(R (R (R Z7557 u44 44) u88 88) u108 108),Z704⟩,⟨Z1410,(R (R Z5158 u38 38) u102 102),Z1410,Z1410⟩,⟨Z2397,(R (R Z5801 u38 38) u102 102),Z2397,Z2397⟩,⟨(R u127 Z3251 127),Z6890,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3531,Z7098,(R u1 Z91 1)⟩,⟨Z936,Z4634,Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5342 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 Z2682 116),Z6186,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3735,Z7236,(R (R Z299 u86 86) u102 102)⟩,⟨Z1085,(R Z4852 u96 96),Z1085,Z1085⟩,⟨Z2030,(R (R (R Z5455 u38 38) u96 96) u102 102),Z2030,Z2030⟩,⟨(R u113 Z2953 113),Z6442,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4054 u76 76),Z7433,(R Z507 u76 76)⟩,⟨Z1298,(R (R Z5008 u76 76) u96 96),Z1298,Z1298⟩,⟨Z2230,Z5670,Z2230,Z2230⟩,⟨(R u127 Z3154 127),Z6735,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z720,(R Z4288 u86 86),(R (R Z7625 u44 44) u108 108),Z720⟩,⟨Z1470,(R Z5204 u86 86),Z1470,Z1470⟩,⟨(R Z2477 u44 44),Z5962,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3268 63),(R Z6932 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z156,Z3575,(R (R Z7140 u44 44) u108 108),Z156⟩,⟨Z970,(R (R Z4737 u76 76) u90 90),Z970,Z970⟩,⟨Z1783,(R (R (R (R Z5364 u38 38) u86 86) u96 96) u102 102),Z1783,Z1783⟩,⟨(R u113 Z2732 113),Z6230,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z353,Z3773,Z7277,Z353⟩,⟨Z1142,(R Z4917 u76 76),Z1142,Z1142⟩,⟨Z2096,Z5486,Z2096,Z2096⟩,⟨Z2997,Z6510,Z2997,Z2997⟩⟩,⟨⟨Z579,(R Z4114 u76 76),(R (R (R Z7496 u44 44) u88 88) u108 108),Z579⟩,⟨Z1357,(R Z5076 u86 86),Z1357,Z1357⟩,⟨Z2327,(R Z5716 u96 96),Z2327,Z2327⟩,⟨Z3201,(R Z6779 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4380 u90 90) u96 96),(R (R Z7668 u44 44) u108 108),(R u79 Z750 79)⟩,⟨Z1502,Z5237,Z1502,Z1502⟩,⟨(R u113 Z2525 113),(R Z6046 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3326,(R Z6955 u88 88),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3357,Z6973,(R u1 Z5 1)⟩,⟨(R u79 Z755 79),(R Z4396 u90 90),(R (R Z7680 u44 44) u108 108),(R u79 Z755 79)⟩,⟨Z1507,(R (R (R Z5259 u38 38) u96 96) u102 102),Z1507,Z1507⟩,⟨(R u113 Z2530 113),Z6058,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z162,Z3596,(R (R Z7158 u44 44) u108 108),Z162⟩,⟨Z976,(R Z4749 u76 76),Z976,Z976⟩,⟨Z1814,(R (R Z5369 u86 86) u96 96),Z1814,Z1814⟩,⟨(R u113 Z2744 113),Z6272,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z377,Z3817,Z7288,Z377⟩,⟨Z1171,(R (R Z4926 u76 76) u96 96),Z1171,Z1171⟩,⟨Z2113,(R Z5514 u90 90),Z2113,Z2113⟩,⟨Z3012,Z6546,Z3012,Z3012⟩⟩,⟨⟨(R Z591 u44 44),(R Z4128 u86 86),(R Z7504 u88 88),(R Z591 u44 44)⟩,⟨Z1371,(R Z5082 u86 86),Z1371,Z1371⟩,⟨Z2345,(R (R (R Z5721 u38 38) u96 96) u102 102),Z2345,Z2345⟩,⟨Z3212,(R Z6795 u88 88),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3433,(R (R Z7022 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4514 u96 96),(R (R Z7759 u44 44) u108 108),(R (R Z810 u76 76) u96 96)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R Z5280 u38 38) u102 102),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2550 49),Z6108,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3642,Z7192,(R u1 Z195 1)⟩,⟨(R u116 Z1016 116),(R Z4786 u86 86),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R u116 Z1860 116),(R (R (R Z5388 u38 38) u86 86) u102 102),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u127 (R u120 Z2837 120) 127),(R Z6354 u88 88),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3873,Z7336,(R u1 Z414 1)⟩,⟨(R Z1205 u56 56),(R (R Z4946 u76 76) u86 86),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2145,(R Z5544 u90 90),Z2145,Z2145⟩,⟨(R u127 Z3056 127),(R (R Z6636 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z676,(R Z4200 u90 90),(R Z7529 u88 88),Z676⟩,⟨Z1398,Z5137,Z1398,Z1398⟩,⟨Z2377,Z5773,Z2377,Z2377⟩,⟨Z3228,(R (R Z6843 u44 44) u108 108),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,(R (R Z7077 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z888,(R (R Z4590 u38 38) u102 102),(R (R Z7835 u44 44) u108 108),Z888⟩,⟨Z1627,(R (R Z5327 u86 86) u90 90),Z1627,Z1627⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z6152 u44 44) u108 108),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨Z261,Z3696,(R Z7213 u88 88),Z261⟩,⟨(R Z1072 u86 86),(R (R (R Z4817 u38 38) u90 90) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2001,(R Z5418 u90 90),Z2001,Z2001⟩,⟨Z2912,Z6406,Z2912,Z2912⟩⟩,⟨⟨Z472,(R (R Z4014 u38 38) u102 102),(R Z7401 u88 88),Z472⟩,⟨(R Z1286 u90 90),(R (R Z4974 u76 76) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2182,(R Z5606 u96 96),Z2182,Z2182⟩,⟨Z3110,Z6713,Z3110,Z3110⟩⟩,⟨⟨Z709,(R (R Z4260 u86 86) u90 90),(R Z7566 u88 88),Z709⟩,⟨Z1429,(R Z5193 u86 86),Z1429,Z1429⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5809 u38 38) u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3256 127),Z6905,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3546,Z7108,(R u65 Z116 65)⟩,⟨Z941,Z4694,Z941,Z941⟩,⟨(R Z1734 u38 38),(R Z5350 u86 86),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u120 (R u116 Z2690 116) 120),Z6196,(R u120 (R u116 Z2690 116) 120),(R u120 (R u116 Z2690 116) 120)⟩⟩,⟨⟨(R u15 Z318 15),Z3745,(R (R Z7243 u44 44) u108 108),(R u15 Z318 15)⟩,⟨Z1090,(R (R Z4859 u38 38) u102 102),Z1090,Z1090⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5462 u96 96),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z2965,Z6452,Z2965,Z2965⟩⟩,⟨⟨Z512,(R Z4072 u76 76),(R (R Z7448 u44 44) u108 108),Z512⟩,⟨Z1303,(R (R (R Z5021 u38 38) u76 76) u102 102),Z1303,Z1303⟩,⟨(R Z2240 u108 108),(R (R Z5678 u38 38) u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3166 127),Z6749,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4298 u86 86),Z7641,(R u15 Z732 15)⟩,⟨Z1481,(R (R Z5213 u38 38) u102 102),Z1481,Z1481⟩,⟨(R Z2503 u108 108),Z5990,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 (R u120 Z3292 120) 127),Z6939,(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3376,Z6982,(R u1 Z12 1)⟩,⟨(R u15 Z760 15),(R Z4408 u90 90),(R (R Z7700 u44 44) u108 108),(R u15 Z760 15)⟩,⟨Z1511,(R Z5263 u96 96),Z1511,Z1511⟩,⟨(R u113 Z2534 113),Z6068,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z173,Z3615,(R (R Z7165 u44 44) u108 108),Z173⟩,⟨Z984,(R Z4770 u90 90),Z984,Z984⟩,⟨Z1819,(R Z5374 u86 86),Z1819,Z1819⟩,⟨Z2762,(R Z6294 u88 88),Z2762,Z2762⟩⟩,⟨⟨Z386,Z3847,(R (R Z7302 u44 44) u108 108),Z386⟩,⟨(R Z1179 u88 88),(R Z4933 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2122,(R (R Z5521 u90 90) u96 96),Z2122,Z2122⟩,⟨(R Z3016 u90 90),Z6566,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4154 u38 38) u102 102),(R Z7510 u88 88),(R u15 Z631 15)⟩,⟨Z1382,(R Z5088 u90 90),Z1382,Z1382⟩,⟨Z2351,(R Z5748 u96 96),Z2351,Z2351⟩,⟨Z3216,(R Z6804 u88 88),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3452,Z7036,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4530 u96 96),(R (R Z7771 u44 44) u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5313 u86 86) u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6118,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨(R u1 Z207 1),Z3654,(R (R Z7197 u44 44) u108 108),(R u1 Z207 1)⟩,⟨Z1031,(R (R (R Z4790 u38 38) u86 86) u102 102),Z1031,Z1031⟩,⟨Z1886,(R Z5396 u86 86),Z1886,Z1886⟩,⟨(R u127 Z2847 127),(R Z6362 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3881,(R (R Z7348 u44 44) u108 108),(R u65 Z437 65)⟩,⟨Z1242,(R Z4953 u76 76),Z1242,Z1242⟩,⟨Z2155,(R (R (R Z5551 u38 38) u90 90) u102 102),Z2155,Z2155⟩,⟨(R u127 Z3063 127),Z6666,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z690,Z4214,(R (R (R Z7541 u44 44) u88 88) u108 108),Z690⟩,⟨Z1402,(R Z5144 u96 96),Z1402,Z1402⟩,⟨Z2384,(R (R Z5790 u38 38) u102 102),Z2384,Z2384⟩,⟨(R u63 Z3234 63),(R (R Z6864 u44 44) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3505,(R Z7085 u88 88),(R u65 Z66 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z4605 u38 38) u102 102),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1631,(R (R (R (R Z5331 u38 38) u86 86) u90 90) u102 102),Z1631,Z1631⟩,⟨(R u113 Z2633 113),Z6168,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z275,Z3706,Z7218,Z275⟩,⟨Z1078,(R (R Z4829 u38 38) u102 102),Z1078,Z1078⟩,⟨Z2010,(R Z5424 u90 90),Z2010,Z2010⟩,⟨(R u49 Z2930 49),Z6416,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z482,Z4030,(R (R (R Z7406 u44 44) u88 88) u108 108),Z482⟩,⟨Z1291,(R (R (R Z4982 u38 38) u76 76) u102 102),Z1291,Z1291⟩,⟨(R Z2186 u108 108),(R Z5653 u96 96),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3124,Z6718,Z3124,Z3124⟩⟩,⟨⟨Z713,(R (R Z4270 u86 86) u96 96),(R (R Z7583 u44 44) u108 108),Z713⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5197 u86 86) u96 96),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5816 u38 38) u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3260 127),Z6910,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3555,Z7117,(R u65 Z127 65)⟩,⟨Z952,Z4716,Z952,Z952⟩,⟨(R Z1759 u102 102),(R (R (R Z5354 u38 38) u86 86) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u116 Z2697 116),Z6204,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u79 Z334 79),Z3760,Z7255,(R u79 Z334 79)⟩,⟨Z1094,(R (R Z4869 u38 38) u102 102),Z1094,Z1094⟩,⟨(R u120 Z2066 120),(R (R Z5473 u38 38) u102 102),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z2984,(R (R Z6474 u44 44) u108 108),Z2984,Z2984⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4086 u38 38) u76 76) u102 102),(R (R Z7481 u44 44) u108 108),(R u15 Z531 15)⟩,⟨Z1307,(R (R (R Z5028 u38 38) u76 76) u102 102),Z1307,Z1307⟩,⟨Z2303,Z5703,Z2303,Z2303⟩,⟨Z3188,(R (R Z6759 u44 44) u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z743 79),(R Z4312 u86 86),(R (R Z7647 u44 44) u108 108),(R u79 Z743 79)⟩,⟨Z1494,Z5218,Z1494,Z1494⟩,⟨(R u49 Z2510 49),(R (R Z6012 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 (R u120 Z3298 120) 127),(R Z6946 u88 88),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,Z6990,(R u65 Z21 65)⟩,⟨(R u15 Z764 15),(R Z4426 u96 96),(R (R Z7718 u44 44) u108 108),(R u15 Z764 15)⟩,⟨Z1515,(R (R Z5268 u38 38) u102 102),Z1515,Z1515⟩,⟨(R u113 Z2538 113),(R (R Z6082 u44 44) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z186,Z3619,Z7176,Z186⟩,⟨Z999,(R (R Z4775 u38 38) u102 102),Z999,Z999⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5378 u86 86),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2778 u38 38),Z6326,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z397,Z3858,(R Z7313 u88 88),Z397⟩,⟨Z1185,(R (R (R Z4938 u76 76) u86 86) u90 90),Z1185,Z1185⟩,⟨Z2133,(R (R Z5532 u90 90) u96 96),Z2133,Z2133⟩,⟨(R u63 Z3023 63),Z6598,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4174,(R Z7514 u88 88),(R u79 Z647 79)⟩,⟨Z1389,(R (R Z5104 u90 90) u96 96),Z1389,Z1389⟩,⟨Z2358,(R (R Z5756 u38 38) u102 102),Z2358,Z2358⟩,⟨Z3220,Z6818,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3462,Z7041,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4546 u96 96),(R (R Z7790 u44 44) u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5317 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2574 113),Z6132,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3665,(R Z7203 u88 88),(R u65 Z226 65)⟩,⟨Z1044,(R Z4795 u86 86),Z1044,Z1044⟩,⟨Z1913,(R Z5402 u86 86),Z1913,Z1913⟩,⟨(R u120 (R u116 Z2886 116) 120),(R Z6378 u88 88),(R u120 (R u116 Z2886 116) 120),(R u120 (R u116 Z2886 116) 120)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3976 u76 76),(R (R Z7365 u44 44) u108 108),(R u65 Z447 65)⟩,⟨Z1260,(R Z4964 u76 76),Z1260,Z1260⟩,⟨Z2168,(R (R (R Z5555 u38 38) u90 90) u102 102),Z2168,Z2168⟩,⟨(R Z3094 u44 44),(R (R Z6674 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z694,Z4238,(R (R (R Z7552 u44 44) u88 88) u108 108),Z694⟩,⟨Z1406,Z5150,Z1406,Z1406⟩,⟨Z2393,(R (R Z5795 u38 38) u102 102),Z2393,Z2393⟩,⟨(R u127 Z3248 127),(R (R Z6877 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3519,(R Z7094 u88 88),(R u65 Z70 65)⟩,⟨Z926,(R (R Z4616 u38 38) u102 102),Z926,Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5339 u86 86) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u120 (R u116 Z2678 116) 120),(R Z6178 u88 88),(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3719,Z7227,(R (R Z296 u86 86) u102 102)⟩,⟨Z1082,(R Z4849 u96 96),Z1082,Z1082⟩,⟨Z2027,Z5441,Z2027,Z2027⟩,⟨(R u113 Z2946 113),Z6428,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z492,Z4044,Z7423,Z492⟩,⟨Z1295,(R (R Z5002 u76 76) u96 96),Z1295,Z1295⟩,⟨(R Z2212 u44 44),(R Z5659 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3151 127),Z6729,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z717,(R (R (R Z4280 u38 38) u86 86) u102 102),Z7604,Z717⟩,⟨Z1452,(R Z5201 u86 86),Z1452,Z1452⟩,⟨Z2454,(R (R Z5935 u44 44) u108 108),Z2454,Z2454⟩,⟨Z3264,Z6916,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z139,Z3564,(R (R Z7132 u44 44) u108 108),Z139⟩,⟨Z966,Z4732,Z966,Z966⟩,⟨(R Z1763 u102 102),(R Z5361 u86 86),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2719 49),(R (R Z6216 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3764,(R (R Z7267 u44 44) u108 108),(R u79 Z343 79)⟩,⟨Z1129,(R (R Z4905 u76 76) u86 86),Z1129,Z1129⟩,⟨(R Z2078 u102 102),(R (R Z5477 u38 38) u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z2991,Z6494,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z556 79),(R Z4100 u76 76),(R Z7491 u88 88),(R u79 Z556 79)⟩,⟨Z1341,(R Z5073 u86 86),Z1341,Z1341⟩,⟨Z2318,(R Z5711 u96 96),Z2318,Z2318⟩,⟨Z3197,Z6767,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z747 79),(R Z4372 u90 90),(R (R Z7655 u44 44) u108 108),(R u79 Z747 79)⟩,⟨Z1499,(R (R (R Z5226 u38 38) u90 90) u102 102),Z1499,Z1499⟩,⟨(R u49 Z2515 49),Z6036,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3322,(R Z6950 u88 88),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,Z7007,(R u65 Z25 65)⟩,⟨(R u15 Z768 15),(R Z4472 u96 96),(R (R Z7736 u44 44) u108 108),(R u15 Z768 15)⟩,⟨Z1519,Z5276,Z1519,Z1519⟩,⟨(R u49 Z2546 49),Z6098,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3635,(R Z7188 u88 88),(R Z191 u76 76)⟩,⟨(R u116 Z1006 116),Z4780,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u116 Z1847 116),(R (R (R Z5383 u38 38) u86 86) u102 102),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6344,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z403 u88 88),Z3863,(R Z7319 u88 88),(R Z403 u88 88)⟩,⟨Z1193,(R (R Z4942 u76 76) u86 86),Z1193,Z1193⟩,⟨Z2141,(R (R Z5536 u90 90) u96 96),Z2141,Z2141⟩,⟨(R u127 Z3045 127),Z6622,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4188,(R Z7521 u88 88),(R u79 Z658 79)⟩,⟨Z1394,(R (R Z5118 u38 38) u102 102),Z1394,Z1394⟩,⟨Z2367,Z5768,Z2367,Z2367⟩,⟨Z3224,Z6832,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3488,(R (R Z7048 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z882,(R (R Z4556 u38 38) u102 102),(R (R Z7823 u44 44) u108 108),Z882⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5321 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2607 49),Z6140,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3684,(R Z7207 u88 88),(R u65 Z237 65)⟩,⟨Z1064,Z4806,Z1064,Z1064⟩,⟨(R Z1922 u102 102),(R Z5407 u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u120 (R u116 Z2897 116) 120),(R Z6394 u88 88),(R u120 (R u116 Z2897 116) 120),(R u120 (R u116 Z2897 116) 120)⟩⟩,⟨⟨Z455,(R Z3986 u86 86),(R (R Z7391 u44 44) u108 108),Z455⟩,⟨Z1280,(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),Z1280,Z1280⟩,⟨Z2172,Z5591,Z2172,Z2172⟩,⟨(R u116 Z3099 116),(R (R Z6686 u44 44) u108 108),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z705,Z4250,(R (R (R Z7559 u44 44) u88 88) u108 108),Z705⟩,⟨Z1411,(R (R Z5159 u38 38) u102 102),Z1411,Z1411⟩,⟨(R Z2398 u102 102),(R (R Z5802 u38 38) u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3252 127),(R (R Z6896 u44 44) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3536,Z7100,(R u1 Z92 1)⟩,⟨Z937,Z4656,Z937,Z937⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5343 u38 38) u86 86) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u120 (R u116 Z2684 116) 120),Z6188,(R u120 (R u116 Z2684 116) 120),(R u120 (R u116 Z2684 116) 120)⟩⟩,⟨⟨Z300,Z3737,Z7237,Z300⟩,⟨Z1086,(R Z4853 u96 96),Z1086,Z1086⟩,⟨Z2035,(R Z5456 u96 96),Z2035,Z2035⟩,⟨(R u113 Z2955 113),Z6444,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4056 u76 76),Z7437,(R (R Z508 u76 76) u90 90)⟩,⟨Z1299,(R (R Z5010 u76 76) u96 96),Z1299,Z1299⟩,⟨Z2235,Z5671,Z2235,Z2235⟩,⟨(R u127 Z3162 127),Z6738,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z721,(R Z4290 u86 86),(R (R Z7626 u44 44) u108 108),Z721⟩,⟨Z1471,(R Z5206 u86 86),Z1471,Z1471⟩,⟨Z2478,Z5978,Z2478,Z2478⟩,⟨(R u63 Z3270 63),Z6934,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z158,Z3579,Z7144,Z158⟩,⟨Z971,(R Z4738 u76 76),Z971,Z971⟩,⟨Z1788,(R (R Z5365 u86 86) u96 96),Z1788,Z1788⟩,⟨(R u113 Z2733 113),Z6232,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z365,Z3774,(R (R Z7278 u44 44) u108 108),Z365⟩,⟨Z1153,(R (R Z4921 u76 76) u86 86),Z1153,Z1153⟩,⟨Z2107,Z5489,Z2107,Z2107⟩,⟨Z3002,Z6512,Z3002,Z3002⟩⟩,⟨⟨(R Z587 u44 44),(R Z4116 u76 76),(R Z7500 u88 88),(R Z587 u44 44)⟩,⟨Z1361,(R (R Z5077 u86 86) u96 96),Z1361,Z1361⟩,⟨Z2330,(R (R (R Z5717 u38 38) u96 96) u102 102),Z2330,Z2330⟩,⟨Z3208,Z6783,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4386 u38 38) u90 90) u102 102),Z7672,(R u79 Z751 79)⟩,⟨Z1503,(R (R Z5238 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u113 Z2526 113),(R Z6048 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3327,(R Z6957 u88 88),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3359,Z6975,(R u1 Z6 1)⟩,⟨(R u79 Z757 79),(R Z4400 u90 90),(R (R Z7681 u44 44) u108 108),(R u79 Z757 79)⟩,⟨Z1508,(R Z5260 u96 96),Z1508,Z1508⟩,⟨(R u113 Z2531 113),Z6060,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z164,Z3602,Z7159,Z164⟩,⟨Z978,(R (R Z4759 u38 38) u102 102),Z978,Z978⟩,⟨Z1815,(R (R Z5371 u86 86) u96 96),Z1815,Z1815⟩,⟨(R u113 Z2745 113),(R (R Z6274 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z378,Z3823,Z7292,Z378⟩,⟨Z1174,(R Z4927 u76 76),Z1174,Z1174⟩,⟨Z2115,(R Z5515 u90 90),Z2115,Z2115⟩,⟨(R Z3013 u90 90),(R (R Z6550 u44 44) u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z618,(R Z4134 u90 90),(R Z7505 u88 88),Z618⟩,⟨Z1375,(R Z5084 u86 86),Z1375,Z1375⟩,⟨Z2347,(R (R (R Z5723 u38 38) u96 96) u102 102),Z2347,Z2347⟩,⟨Z3213,(R Z6799 u88 88),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3434,(R (R Z7027 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4518 u38 38) u96 96) u102 102),(R (R Z7761 u44 44) u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R Z5281 u38 38) u102 102),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2551 49),Z6110,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3644,Z7193,(R u1 Z200 1)⟩,⟨(R Z1017 u88 88),(R Z4787 u86 86),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u116 Z1863 116),(R (R (R Z5389 u38 38) u86 86) u102 102),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u127 (R u120 Z2840 120) 127),(R Z6358 u88 88),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3874,(R (R Z7338 u44 44) u108 108),(R u1 Z415 1)⟩,⟨Z1235,(R (R Z4948 u76 76) u86 86),Z1235,Z1235⟩,⟨Z2146,(R Z5545 u90 90),Z2146,Z2146⟩,⟨(R u127 Z3057 127),(R (R Z6654 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z682,Z4204,(R Z7530 u88 88),Z682⟩,⟨Z1399,(R Z5138 u96 96),Z1399,Z1399⟩,⟨Z2378,Z5779,Z2378,Z2378⟩,⟨Z3229,Z6847,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3496,(R Z7082 u88 88),(R u65 Z63 65)⟩,⟨Z889,(R (R Z4594 u38 38) u102 102),(R (R Z7836 u44 44) u108 108),Z889⟩,⟨Z1628,(R (R Z5328 u86 86) u90 90),Z1628,Z1628⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6162,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R Z269 u38 38),Z3697,(R Z7214 u88 88),(R Z269 u38 38)⟩,⟨(R Z1074 u86 86),(R Z4819 u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2002,(R Z5419 u90 90),Z2002,Z2002⟩,⟨(R u49 Z2917 49),Z6408,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z473,Z4018,(R Z7402 u88 88),Z473⟩,⟨Z1287,(R (R Z4977 u76 76) u90 90),Z1287,Z1287⟩,⟨(R Z2183 u108 108),Z5615,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u116 Z3112 116),Z6714,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z710,(R Z4262 u86 86),Z7567,Z710⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z5194 u86 86) u90 90),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5810 u38 38) u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),Z6906,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3547,Z7111,(R u65 Z117 65)⟩,⟨Z948,Z4704,Z948,Z948⟩,⟨(R Z1735 u38 38),(R Z5351 u86 86),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u120 (R u116 Z2691 116) 120),Z6198,(R u120 (R u116 Z2691 116) 120),(R u120 (R u116 Z2691 116) 120)⟩⟩,⟨⟨(R u15 Z320 15),Z3756,Z7246,(R u15 Z320 15)⟩,⟨Z1091,Z4861,Z1091,Z1091⟩,⟨(R u120 Z2062 120),(R Z5463 u96 96),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z2977,Z6454,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4078 u76 76) u96 96),(R (R Z7456 u44 44) u108 108),(R u15 Z513 15)⟩,⟨Z1304,(R (R (R Z5024 u38 38) u76 76) u102 102),Z1304,Z1304⟩,⟨Z2241,(R (R Z5679 u38 38) u102 102),Z2241,Z2241⟩,⟨Z3177,(R Z6750 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z735 15),(R Z4306 u86 86),Z7642,(R u15 Z735 15)⟩,⟨Z1482,Z5214,Z1482,Z1482⟩,⟨Z2504,Z5992,Z2504,Z2504⟩,⟨(R u127 Z3293 127),(R (R Z6941 u44 44) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3378,Z6983,(R u1 Z18 1)⟩,⟨(R u15 Z761 15),(R Z4418 u90 90),Z7703,(R u15 Z761 15)⟩,⟨Z1512,(R Z5264 u96 96),Z1512,Z1512⟩,⟨(R u113 Z2535 113),Z6072,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z174,Z3616,(R (R Z7166 u44 44) u108 108),Z174⟩,⟨Z987,Z4771,Z987,Z987⟩,⟨Z1822,(R Z5375 u86 86),Z1822,Z1822⟩,⟨(R Z2775 u56 56),Z6298,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z390,Z3848,(R Z7307 u88 88),Z390⟩,⟨(R Z1180 u88 88),(R Z4935 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2125,(R (R (R Z5523 u38 38) u90 90) u102 102),Z2125,Z2125⟩,⟨(R Z3017 u90 90),Z6580,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4156 u38 38) u102 102),(R Z7511 u88 88),(R u15 Z634 15)⟩,⟨Z1383,(R (R Z5093 u38 38) u102 102),Z1383,Z1383⟩,⟨Z2352,(R Z5749 u96 96),Z2352,Z2352⟩,⟨Z3217,(R Z6805 u88 88),Z3217,Z3217⟩⟩⟩,⟨⟨⟨Z35,Z3455,Z7038,Z35⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4534 u96 96),(R (R Z7777 u44 44) u108 108),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z5314 u86 86),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6122,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨(R u1 Z213 1),Z3656,Z7200,(R u1 Z213 1)⟩,⟨Z1032,(R Z4791 u86 86),Z1032,Z1032⟩,⟨(R Z1894 u38 38),(R Z5398 u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2849 127),(R Z6366 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3884,Z7351,(R u65 Z440 65)⟩,⟨Z1247,(R (R Z4955 u76 76) u96 96),Z1247,Z1247⟩,⟨Z2156,(R (R (R Z5552 u38 38) u90 90) u102 102),Z2156,Z2156⟩,⟨Z3068,Z6668,Z3068,Z3068⟩⟩,⟨⟨Z691,(R (R Z4218 u38 38) u102 102),(R Z7544 u88 88),Z691⟩,⟨Z1403,(R Z5146 u96 96),Z1403,Z1403⟩,⟨Z2386,(R (R Z5791 u38 38) u102 102),Z2386,Z2386⟩,⟨(R u63 Z3237 63),(R (R Z6869 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3506,(R (R (R Z7090 u44 44) u88 88) u108 108),(R u65 Z67 65)⟩,⟨Z917,(R (R Z4606 u38 38) u102 102),Z917,Z917⟩,⟨Z1659,(R (R Z5332 u86 86) u90 90),Z1659,Z1659⟩,⟨(R u113 Z2634 113),Z6172,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z284,Z3710,Z7220,Z284⟩,⟨Z1079,Z4836,Z1079,Z1079⟩,⟨Z2016,(R Z5430 u90 90),Z2016,Z2016⟩,⟨(R u49 Z2932 49),Z6418,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z483,Z4034,(R Z7409 u88 88),Z483⟩,⟨Z1292,(R Z4984 u76 76),Z1292,Z1292⟩,⟨Z2187,(R (R (R Z5654 u38 38) u96 96) u102 102),Z2187,Z2187⟩,⟨(R u63 Z3127 63),Z6719,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z714,(R (R Z4272 u86 86) u96 96),Z7587,Z714⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5198 u86 86),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5853,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),(R (R Z6912 u44 44) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3559,(R (R Z7123 u44 44) u108 108),(R u65 Z128 65)⟩,⟨Z960,Z4718,Z960,Z960⟩,⟨(R Z1760 u102 102),(R Z5356 u86 86),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2700,Z6210,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z335 79),Z3761,Z7256,(R u79 Z335 79)⟩,⟨Z1095,(R (R Z4870 u38 38) u102 102),Z1095,Z1095⟩,⟨(R u120 Z2073 120),(R (R Z5474 u38 38) u102 102),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2988,(R (R Z6476 u44 44) u108 108),Z2988,Z2988⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4088 u38 38) u76 76) u102 102),(R (R Z7482 u44 44) u108 108),(R u79 Z550 79)⟩,⟨Z1308,(R Z5057 u86 86),Z1308,Z1308⟩,⟨Z2304,(R (R (R Z5708 u38 38) u96 96) u102 102),Z2304,Z2304⟩,⟨Z3194,Z6760,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4334 u38 38) u102 102),Z7650,(R u79 Z744 79)⟩,⟨Z1495,Z5220,Z1495,Z1495⟩,⟨(R u49 Z2511 49),Z6030,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3317,(R Z6947 u88 88),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3397,(R (R Z6996 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u15 Z765 15),Z4466,(R (R Z7723 u44 44) u108 108),(R u15 Z765 15)⟩,⟨Z1516,Z5270,Z1516,Z1516⟩,⟨(R u113 Z2539 113),(R (R Z6084 u44 44) u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3620,Z7177,(R Z188 u76 76)⟩,⟨(R u116 Z1000 116),Z4776,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R Z1840 u44 44),(R Z5380 u86 86),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6328,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R Z400 u88 88),Z3860,(R (R (R Z7315 u44 44) u88 88) u108 108),(R Z400 u88 88)⟩,⟨Z1187,(R (R Z4939 u76 76) u86 86),Z1187,Z1187⟩,⟨Z2134,(R (R (R (R Z5533 u38 38) u90 90) u96 96) u102 102),Z2134,Z2134⟩,⟨(R u63 Z3024 63),Z6608,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4176,(R Z7515 u88 88),(R u79 Z648 79)⟩,⟨Z1390,(R (R (R Z5106 u38 38) u90 90) u102 102),Z1390,Z1390⟩,⟨Z2360,(R (R Z5757 u38 38) u102 102),Z2360,Z2360⟩,⟨Z3221,Z6822,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,Z7042,(R u1 Z39 1)⟩,⟨Z864,(R Z4548 u96 96),(R (R Z7798 u44 44) u108 108),Z864⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5318 u38 38) u86 86) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2575 113),Z6134,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3670,(R Z7204 u88 88),(R u65 Z227 65)⟩,⟨Z1046,(R Z4797 u86 86),Z1046,Z1046⟩,⟨(R Z1918 u102 102),(R Z5403 u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u120 Z2888 120),(R Z6380 u88 88),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u65 Z449 65),Z3978,(R (R Z7378 u44 44) u108 108),(R u65 Z449 65)⟩,⟨Z1261,(R (R Z4966 u76 76) u90 90),Z1261,Z1261⟩,⟨Z2169,(R (R (R Z5557 u38 38) u90 90) u102 102),Z2169,Z2169⟩,⟨(R (R Z3095 u44 44) u52 52),(R (R Z6676 u44 44) u108 108),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨Z695,Z4240,(R Z7553 u88 88),Z695⟩,⟨Z1407,Z5156,Z1407,Z1407⟩,⟨(R Z2395 u102 102),(R (R Z5797 u38 38) u102 102),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3249 127),Z6884,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3524,Z7095,(R u65 Z71 65)⟩,⟨Z934,(R (R Z4618 u38 38) u102 102),Z934,Z934⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5340 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u120 (R u116 Z2679 116) 120),Z6182,(R u120 (R u116 Z2679 116) 120),(R u120 (R u116 Z2679 116) 120)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3722,Z7231,(R (R Z297 u86 86) u102 102)⟩,⟨Z1083,(R (R (R Z4850 u38 38) u96 96) u102 102),Z1083,Z1083⟩,⟨Z2028,Z5447,Z2028,Z2028⟩,⟨(R u113 Z2947 113),(R (R Z6430 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z503,Z4046,(R (R Z7429 u44 44) u108 108),Z503⟩,⟨Z1296,(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),Z1296,Z1296⟩,⟨(R Z2214 u44 44),(R Z5661 u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3152 127),Z6730,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z718,(R Z4282 u86 86),(R (R Z7613 u44 44) u108 108),Z718⟩,⟨Z1464,(R Z5202 u86 86),Z1464,Z1464⟩,⟨(R Z2475 u44 44),Z5958,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3265 63),Z6921,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z141,Z3566,Z7133,Z141⟩,⟨Z967,(R Z4734 u76 76),Z967,Z967⟩,⟨Z1765,(R Z5362 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2727 113),Z6218,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3765,(R (R Z7273 u44 44) u108 108),(R u79 Z344 79)⟩,⟨Z1130,(R (R Z4910 u76 76) u96 96),Z1130,Z1130⟩,⟨Z2083,(R (R Z5479 u38 38) u102 102),Z2083,Z2083⟩,⟨Z2992,Z6496,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z557 79),(R Z4106 u76 76),(R Z7492 u88 88),(R u79 Z557 79)⟩,⟨Z1343,(R (R Z5074 u86 86) u90 90),Z1343,Z1343⟩,⟨Z2319,(R Z5713 u96 96),Z2319,Z2319⟩,⟨Z3199,(R (R Z6774 u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z748 79),(R Z4374 u90 90),Z7658,(R u79 Z748 79)⟩,⟨Z1500,(R Z5228 u90 90),Z1500,Z1500⟩,⟨(R u49 Z2518 49),Z6042,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,(R Z6952 u88 88),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3418,(R (R Z7011 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u79 Z786 79),(R (R Z4478 u38 38) u102 102),(R (R Z7743 u44 44) u108 108),(R u79 Z786 79)⟩,⟨Z1520,(R (R Z5277 u38 38) u102 102),Z1520,Z1520⟩,⟨(R u49 Z2547 49),Z6100,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3637,Z7189,(R Z192 u76 76)⟩,⟨Z1010,Z4782,Z1010,Z1010⟩,⟨(R u116 Z1850 116),(R (R (R Z5384 u38 38) u86 86) u102 102),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2806,Z6346,Z2806,Z2806⟩⟩,⟨⟨(R Z404 u88 88),Z3864,Z7320,(R Z404 u88 88)⟩,⟨Z1194,(R (R (R (R Z4943 u38 38) u76 76) u86 86) u102 102),Z1194,Z1194⟩,⟨Z2142,(R (R Z5540 u90 90) u96 96),Z2142,Z2142⟩,⟨(R u127 Z3049 127),Z6624,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4190 u86 86),(R Z7524 u88 88),(R u79 Z659 79)⟩,⟨Z1395,(R Z5127 u96 96),Z1395,Z1395⟩,⟨(R Z2373 u38 38),Z5769,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3225,(R (R Z6834 u44 44) u108 108),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,Z7052,(R u1 Z43 1)⟩,⟨Z885,Z4566,(R (R Z7825 u44 44) u108 108),Z885⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5323 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2609 49),Z6146,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3686,(R Z7208 u88 88),(R u65 Z238 65)⟩,⟨Z1069,(R Z4813 u90 90),Z1069,Z1069⟩,⟨Z1923,(R Z5413 u86 86),Z1923,Z1923⟩,⟨(R u120 Z2899 120),(R Z6398 u88 88),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z459,(R Z3994 u90 90),(R Z7398 u88 88),Z459⟩,⟨(R Z1282 u90 90),(R (R Z4971 u76 76) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2179,(R Z5598 u96 96),Z2179,Z2179⟩,⟨Z3101,(R (R Z6688 u44 44) u108 108),Z3101,Z3101⟩⟩,⟨⟨Z706,(R Z4254 u86 86),(R (R (R Z7560 u44 44) u88 88) u108 108),Z706⟩,⟨Z1412,(R (R Z5160 u38 38) u102 102),Z1412,Z1412⟩,⟨(R Z2399 u102 102),(R (R Z5803 u38 38) u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3253 127),Z6899,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3538,(R (R Z7102 u44 44) u108 108),(R u1 Z100 1)⟩,⟨Z938,Z4660,Z938,Z938⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5344 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 (R u116 Z2685 116) 120),Z6190,(R u120 (R u116 Z2685 116) 120),(R u120 (R u116 Z2685 116) 120)⟩⟩,⟨⟨(R u15 Z308 15),Z3739,Z7239,(R u15 Z308 15)⟩,⟨Z1087,(R Z4854 u96 96),Z1087,Z1087⟩,⟨Z2037,(R Z5457 u96 96),Z2037,Z2037⟩,⟨(R u113 Z2956 113),Z6446,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4058 u76 76) u86 86),(R (R Z7439 u44 44) u108 108),(R (R Z509 u76 76) u90 90)⟩,⟨Z1300,(R (R (R Z5012 u38 38) u76 76) u102 102),Z1300,Z1300⟩,⟨(R Z2236 u108 108),(R (R Z5672 u38 38) u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3163 127),Z6742,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4292 u86 86),Z7633,(R u15 Z726 15)⟩,⟨Z1478,(R Z5207 u86 86),Z1478,Z1478⟩,⟨(R Z2479 u44 44),Z5980,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3271 63),Z6935,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z159,Z3589,(R (R Z7147 u44 44) u108 108),Z159⟩,⟨Z972,(R (R Z4740 u76 76) u96 96),Z972,Z972⟩,⟨Z1789,(R (R Z5366 u86 86) u96 96),Z1789,Z1789⟩,⟨(R u113 Z2738 113),Z6236,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z366,Z3810,(R (R Z7283 u44 44) u108 108),Z366⟩,⟨Z1154,(R Z4922 u76 76),Z1154,Z1154⟩,⟨Z2108,Z5504,Z2108,Z2108⟩,⟨Z3003,(R (R Z6514 u44 44) u108 108),Z3003,Z3003⟩⟩,⟨⟨(R Z588 u44 44),(R Z4118 u76 76),(R Z7501 u88 88),(R Z588 u44 44)⟩,⟨Z1364,(R Z5078 u86 86),Z1364,Z1364⟩,⟨Z2342,(R (R (R Z5718 u38 38) u96 96) u102 102),Z2342,Z2342⟩,⟨Z3209,(R (R Z6788 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4388 u38 38) u90 90) u102 102),(R (R Z7673 u44 44) u108 108),(R u79 Z752 79)⟩,⟨Z1504,Z5240,Z1504,Z1504⟩,⟨(R u113 Z2527 113),Z6050,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3328,(R Z6958 u88 88),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3372,(R (R Z6977 u44 44) u108 108),(R u1 Z8 1)⟩,⟨Z758,(R Z4404 u90 90),(R (R Z7692 u44 44) u108 108),Z758⟩,⟨Z1509,(R Z5261 u96 96),Z1509,Z1509⟩,⟨(R u113 Z2532 113),Z6062,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z165,Z3613,Z7162,Z165⟩,⟨Z981,(R Z4768 u86 86),Z981,Z981⟩,⟨Z1817,(R (R Z5372 u86 86) u96 96),Z1817,Z1817⟩,⟨Z2750,(R (R Z6276 u44 44) u108 108),Z2750,Z2750⟩⟩,⟨⟨Z380,Z3830,(R Z7293 u88 88),Z380⟩,⟨(R Z1176 u88 88),(R (R (R Z4928 u38 38) u76 76) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2119,(R Z5519 u90 90),Z2119,Z2119⟩,⟨(R Z3014 u90 90),(R (R Z6552 u44 44) u108 108),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4136 u90 90),(R Z7506 u88 88),(R u15 Z621 15)⟩,⟨Z1376,(R Z5086 u86 86),Z1376,Z1376⟩,⟨Z2348,(R (R (R Z5724 u38 38) u96 96) u102 102),Z2348,Z2348⟩,⟨Z3214,(R (R (R Z6801 u44 44) u88 88) u108 108),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3437,(R (R Z7029 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4520 u38 38) u96 96) u102 102),(R (R Z7762 u44 44) u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5283 u38 38) u102 102),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6114 u88 88),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨(R u1 Z201 1),Z3645,Z7194,(R u1 Z201 1)⟩,⟨Z1023,(R (R Z4788 u86 86) u96 96),Z1023,Z1023⟩,⟨(R Z1866 u108 108),(R Z5393 u86 86),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u127 (R u120 Z2841 120) 127),(R Z6359 u88 88),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3875,Z7342,(R u1 Z426 1)⟩,⟨Z1236,(R (R Z4950 u76 76) u86 86),Z1236,Z1236⟩,⟨Z2153,(R Z5547 u90 90),Z2153,Z2153⟩,⟨(R u127 Z3061 127),(R (R Z6656 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z688,(R Z4210 u96 96),(R (R (R Z7534 u44 44) u88 88) u108 108),Z688⟩,⟨Z1400,(R (R (R Z5139 u38 38) u96 96) u102 102),Z1400,Z1400⟩,⟨Z2380,Z5788,Z2380,Z2380⟩,⟨(R u63 Z3232 63),(R (R Z6851 u44 44) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,(R Z7083 u88 88),(R u65 Z64 65)⟩,⟨(R (R Z912 u86 86) u90 90),(R (R Z4596 u38 38) u102 102),(R (R Z7845 u44 44) u108 108),(R (R Z912 u86 86) u90 90)⟩,⟨Z1629,(R (R (R Z5329 u86 86) u90 90) u96 96),Z1629,Z1629⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6164,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R Z270 u38 38),Z3701,Z7215,(R Z270 u38 38)⟩,⟨Z1075,(R Z4827 u96 96),Z1075,Z1075⟩,⟨Z2004,(R (R Z5420 u90 90) u96 96),Z2004,Z2004⟩,⟨(R u49 Z2920 49),Z6410,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z475,Z4026,(R Z7403 u88 88),Z475⟩,⟨Z1289,(R (R Z4980 u76 76) u96 96),Z1289,Z1289⟩,⟨(R Z2184 u108 108),(R (R Z5621 u38 38) u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u116 Z3115 116),Z6716,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z711,(R Z4264 u86 86),(R (R Z7573 u44 44) u108 108),Z711⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5195 u86 86),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5812 u38 38) u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3258 127),Z6907,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3551,Z7112,(R u65 Z118 65)⟩,⟨Z950,Z4706,Z950,Z950⟩,⟨Z1736,(R (R Z5352 u86 86) u96 96),Z1736,Z1736⟩,⟨(R u120 (R u116 Z2692 116) 120),Z6200,(R u120 (R u116 Z2692 116) 120),(R u120 (R u116 Z2692 116) 120)⟩⟩,⟨⟨(R u79 Z328 79),Z3758,Z7247,(R u79 Z328 79)⟩,⟨Z1092,Z4866,Z1092,Z1092⟩,⟨Z2063,(R (R Z5464 u38 38) u102 102),Z2063,Z2063⟩,⟨Z2978,Z6470,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4080 u76 76) u96 96),(R (R Z7469 u44 44) u108 108),(R u15 Z518 15)⟩,⟨Z1305,(R (R (R Z5025 u38 38) u76 76) u102 102),Z1305,Z1305⟩,⟨Z2295,Z5685,Z2295,Z2295⟩,⟨Z3182,Z6751,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z741 15),(R Z4308 u86 86),Z7645,(R u15 Z741 15)⟩,⟨Z1491,Z5215,Z1491,Z1491⟩,⟨(R Z2505 u108 108),Z6006,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 (R u120 Z3295 120) 127),Z6944,(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3380,Z6985,(R u65 Z19 65)⟩,⟨(R u15 Z762 15),(R Z4419 u90 90),(R (R Z7707 u44 44) u108 108),(R u15 Z762 15)⟩,⟨Z1513,(R Z5266 u96 96),Z1513,Z1513⟩,⟨(R u113 Z2536 113),Z6078,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z179,Z3617,Z7169,Z179⟩,⟨(R Z994 u52 52),(R Z4773 u96 96),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1825,(R Z5376 u86 86),Z1825,Z1825⟩,⟨(R (R Z2776 u38 38) u56 56),Z6300,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z392,Z3849,(R Z7308 u88 88),Z392⟩,⟨Z1183,(R Z4936 u76 76),Z1183,Z1183⟩,⟨Z2130,(R Z5525 u90 90),Z2130,Z2130⟩,⟨Z3018,(R (R Z6582 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z645 79),Z4158,(R Z7512 u88 88),(R u79 Z645 79)⟩,⟨Z1387,(R Z5102 u90 90),Z1387,Z1387⟩,⟨Z2354,(R (R Z5753 u38 38) u102 102),Z2354,Z2354⟩,⟨Z3218,(R (R Z6813 u44 44) u108 108),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3456,(R Z7039 u88 88),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4536 u96 96),(R (R Z7782 u44 44) u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1553,(R Z5315 u86 86),Z1553,Z1553⟩,⟨(R u113 Z2572 113),Z6126,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3661,Z7201,(R u65 Z221 65)⟩,⟨Z1037,(R Z4792 u86 86),Z1037,Z1037⟩,⟨(R Z1896 u38 38),(R Z5399 u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2850 127),(R Z6368 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3885,Z7352,(R u65 Z441 65)⟩,⟨Z1248,(R Z4956 u76 76),Z1248,Z1248⟩,⟨(R Z2159 u44 44),(R (R (R Z5553 u38 38) u90 90) u102 102),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3071,Z6670,Z3071,Z3071⟩⟩,⟨⟨Z692,(R (R Z4220 u38 38) u102 102),(R (R (R Z7547 u44 44) u88 88) u108 108),Z692⟩,⟨Z1404,(R Z5147 u96 96),Z1404,Z1404⟩,⟨Z2387,(R (R Z5792 u38 38) u102 102),Z2387,Z2387⟩,⟨(R u63 Z3241 63),Z6873,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3510,(R Z7091 u88 88),(R u65 Z68 65)⟩,⟨Z922,(R (R Z4607 u38 38) u102 102),Z922,Z922⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5333 u86 86) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),Z6174,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3716,(R (R Z7222 u44 44) u108 108),(R Z294 u86 86)⟩,⟨Z1080,(R Z4838 u96 96),Z1080,Z1080⟩,⟨Z2024,(R (R Z5434 u38 38) u102 102),Z2024,Z2024⟩,⟨(R u113 Z2940 113),Z6420,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z484,Z4036,Z7411,Z484⟩,⟨Z1293,(R Z4989 u76 76),Z1293,Z1293⟩,⟨(R Z2188 u108 108),(R Z5656 u96 96),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3128 63),Z6720,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z715,(R Z4274 u86 86),(R (R Z7592 u44 44) u108 108),Z715⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z5199 u38 38) u86 86) u102 102),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5879,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3262 127),Z6913,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3560,Z7127,(R u65 Z129 65)⟩,⟨Z964,Z4720,Z964,Z964⟩,⟨(R Z1761 u102 102),(R Z5358 u86 86),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2706 49),Z6212,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3762,(R (R Z7260 u44 44) u108 108),(R u79 Z340 79)⟩,⟨Z1096,(R (R Z4872 u38 38) u102 102),Z1096,Z1096⟩,⟨(R u120 Z2075 120),(R (R Z5475 u38 38) u102 102),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z2989,Z6490,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z551 79),(R Z4092 u76 76),(R Z7489 u88 88),(R u79 Z551 79)⟩,⟨Z1311,(R Z5062 u96 96),Z1311,Z1311⟩,⟨Z2312,(R Z5709 u96 96),Z2312,Z2312⟩,⟨Z3195,Z6763,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4336 u38 38) u102 102),Z7651,(R u79 Z745 79)⟩,⟨Z1496,Z5221,Z1496,Z1496⟩,⟨(R u49 Z2513 49),Z6032,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3318,(R Z6948 u88 88),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,Z6999,(R u65 Z23 65)⟩,⟨(R u15 Z766 15),Z4468,(R (R Z7725 u44 44) u108 108),(R u15 Z766 15)⟩,⟨Z1517,Z5273,Z1517,Z1517⟩,⟨(R u113 Z2540 113),Z6094,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3632,(R (R Z7183 u44 44) u108 108),(R Z189 u76 76)⟩,⟨Z1004,Z4777,Z1004,Z1004⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5381 u86 86),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u120 Z2781 120),(R (R Z6330 u44 44) u108 108),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z401,Z3861,(R Z7316 u88 88),Z401⟩,⟨Z1188,(R (R Z4940 u76 76) u86 86),Z1188,Z1188⟩,⟨Z2135,(R (R Z5534 u90 90) u96 96),Z2135,Z2135⟩,⟨(R u63 Z3025 63),(R (R Z6610 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4184,(R (R (R Z7517 u44 44) u88 88) u108 108),(R u79 Z656 79)⟩,⟨Z1392,(R Z5108 u90 90),Z1392,Z1392⟩,⟨Z2361,(R (R Z5759 u38 38) u102 102),Z2361,Z2361⟩,⟨Z3222,(R (R Z6824 u44 44) u108 108),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3465,Z7044,(R u1 Z40 1)⟩,⟨Z875,(R Z4550 u96 96),(R (R Z7811 u44 44) u108 108),Z875⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5319 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2576 113),Z6136,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3680,(R Z7205 u88 88),(R u65 Z232 65)⟩,⟨Z1048,(R Z4802 u96 96),Z1048,Z1048⟩,⟨(R Z1919 u102 102),(R Z5404 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 (R u116 Z2891 116) 120),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u120 (R u116 Z2891 116) 120),(R u120 (R u116 Z2891 116) 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3982,(R (R Z7383 u44 44) u108 108),(R u65 Z450 65)⟩,⟨Z1273,(R (R (R Z4968 u76 76) u90 90) u96 96),Z1273,Z1273⟩,⟨Z2170,(R (R (R Z5558 u38 38) u90 90) u102 102),Z2170,Z2170⟩,⟨(R (R Z3096 u44 44) u52 52),(R (R Z6682 u44 44) u108 108),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨Z702,Z4246,(R Z7556 u88 88),Z702⟩,⟨Z1408,(R (R Z5157 u38 38) u102 102),Z1408,Z1408⟩,⟨(R Z2396 u102 102),(R (R Z5798 u38 38) u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3250 127),(R Z6887 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z88,Z3527,Z7096,Z88⟩,⟨Z935,(R (R Z4620 u38 38) u102 102),Z935,Z935⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5341 u86 86) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u120 (R u116 Z2680 116) 120),Z6184,(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3733,(R (R Z7233 u44 44) u108 108),(R (R Z298 u86 86) u102 102)⟩,⟨Z1084,(R Z4851 u96 96),Z1084,Z1084⟩,⟨Z2029,(R Z5454 u96 96),Z2029,Z2029⟩,⟨(R u113 Z2952 113),(R (R Z6432 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4052 u76 76),Z7432,(R (R Z506 u76 76) u90 90)⟩,⟨Z1297,(R (R Z5005 u76 76) u96 96),Z1297,Z1297⟩,⟨Z2229,(R Z5662 u96 96),Z2229,Z2229⟩,⟨(R u127 Z3153 127),Z6731,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z719,(R Z4286 u86 86),Z7617,Z719⟩,⟨Z1465,(R Z5203 u86 86),Z1465,Z1465⟩,⟨(R Z2476 u44 44),Z5960,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3267 63),(R (R Z6927 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z152,Z3572,Z7136,Z152⟩,⟨Z969,(R (R Z4735 u76 76) u86 86),Z969,Z969⟩,⟨Z1770,(R (R Z5363 u86 86) u96 96),Z1770,Z1770⟩,⟨(R u113 Z2731 113),Z6228,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3771,Z7276,(R u79 Z346 79)⟩,⟨Z1141,(R (R (R Z4912 u38 38) u76 76) u102 102),Z1141,Z1141⟩,⟨Z2084,(R (R Z5480 u38 38) u102 102),Z2084,Z2084⟩,⟨Z2994,Z6504,Z2994,Z2994⟩⟩,⟨⟨(R Z562 u76 76),(R Z4108 u76 76),(R Z7494 u88 88),(R Z562 u76 76)⟩,⟨Z1355,(R Z5075 u86 86),Z1355,Z1355⟩,⟨Z2326,(R Z5715 u96 96),Z2326,Z2326⟩,⟨Z3200,Z6775,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4378 u90 90) u96 96),(R (R Z7662 u44 44) u108 108),(R u79 Z749 79)⟩,⟨Z1501,(R Z5236 u96 96),Z1501,Z1501⟩,⟨(R u49 Z2524 49),Z6044,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3325,(R (R (R Z6954 u44 44) u88 88) u108 108),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3420,(R (R Z7017 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u79 Z788 79),Z4498,(R (R Z7749 u44 44) u108 108),(R u79 Z788 79)⟩,⟨Z1525,(R (R Z5278 u38 38) u102 102),Z1525,Z1525⟩,⟨(R u49 Z2548 49),Z6102,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3639,Z7190,(R Z193 u76 76)⟩,⟨(R u116 Z1011 116),(R Z4784 u86 86),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨(R u116 Z1854 116),(R (R (R Z5385 u38 38) u86 86) u102 102),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u63 Z2826 63),(R Z6350 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z405 u88 88),Z3866,Z7321,(R Z405 u88 88)⟩,⟨Z1196,(R (R Z4944 u76 76) u86 86),Z1196,Z1196⟩,⟨Z2143,(R (R Z5541 u90 90) u96 96),Z2143,Z2143⟩,⟨(R u127 Z3050 127),Z6628,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4192 u86 86),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u79 Z660 79)⟩,⟨Z1396,Z5128,Z1396,Z1396⟩,⟨(R Z2374 u38 38),Z5770,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3226,Z6837,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3491,Z7057,(R u1 Z44 1)⟩,⟨Z886,Z4574,(R (R Z7826 u44 44) u108 108),Z886⟩,⟨Z1617,(R Z5325 u86 86),Z1617,Z1617⟩,⟨(R u49 Z2610 49),Z6148,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3690,(R (R (R Z7210 u44 44) u88 88) u108 108),(R u65 Z239 65)⟩,⟨(R Z1070 u86 86),(R (R Z4815 u90 90) u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1977,(R Z5414 u86 86),Z1977,Z1977⟩,⟨(R u120 (R u116 Z2902 116) 120),Z6402,(R u120 (R u116 Z2902 116) 120),(R u120 (R u116 Z2902 116) 120)⟩⟩,⟨⟨Z462,Z4002,(R Z7399 u88 88),Z462⟩,⟨(R Z1283 u90 90),(R (R Z4972 u76 76) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2180,(R (R (R Z5599 u38 38) u96 96) u102 102),Z2180,Z2180⟩,⟨(R u116 Z3106 116),Z6710,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z707,(R Z4256 u86 86),(R Z7562 u88 88),Z707⟩,⟨Z1413,(R (R Z5161 u38 38) u102 102),Z1413,Z1413⟩,⟨(R Z2400 u102 102),(R (R Z5806 u38 38) u102 102),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3254 127),Z6902,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3540,Z7106,(R u1 Z104 1)⟩,⟨Z939,Z4672,Z939,Z939⟩,⟨Z1712,(R Z5345 u86 86),Z1712,Z1712⟩,⟨(R u120 (R u116 Z2686 116) 120),Z6192,(R u120 (R u116 Z2686 116) 120),(R u120 (R u116 Z2686 116) 120)⟩⟩,⟨⟨(R u15 Z309 15),Z3741,Z7240,(R u15 Z309 15)⟩,⟨Z1088,(R Z4855 u96 96),Z1088,Z1088⟩,⟨Z2039,(R Z5458 u96 96),Z2039,Z2039⟩,⟨(R u113 Z2958 113),Z6448,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4060 u76 76) u86 86),Z7442,(R Z510 u90 90)⟩,⟨Z1301,(R Z5014 u76 76),Z1301,Z1301⟩,⟨(R Z2237 u108 108),(R (R Z5674 u38 38) u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3164 127),(R (R Z6743 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4294 u86 86),Z7636,(R u15 Z727 15)⟩,⟨Z1479,(R Z5211 u96 96),Z1479,Z1479⟩,⟨(R Z2501 u108 108),Z5982,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u63 Z3274 63),Z6936,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z160,Z3591,(R (R Z7153 u44 44) u108 108),Z160⟩,⟨Z973,(R Z4741 u76 76),Z973,Z973⟩,⟨Z1812,(R (R Z5367 u86 86) u96 96),Z1812,Z1812⟩,⟨(R u113 Z2739 113),Z6260,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z369,Z3813,(R (R Z7285 u44 44) u108 108),Z369⟩,⟨Z1167,(R (R Z4923 u76 76) u90 90),Z1167,Z1167⟩,⟨Z2110,(R Z5509 u90 90),Z2110,Z2110⟩,⟨Z3005,(R (R Z6516 u44 44) u108 108),Z3005,Z3005⟩⟩,⟨⟨(R Z589 u44 44),(R Z4120 u76 76),(R Z7502 u88 88),(R Z589 u44 44)⟩,⟨Z1366,(R (R (R Z5079 u38 38) u86 86) u102 102),Z1366,Z1366⟩,⟨Z2343,(R (R (R Z5719 u38 38) u96 96) u102 102),Z2343,Z2343⟩,⟨Z3210,(R Z6793 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z753 79),(R Z4390 u90 90),Z7677,(R u79 Z753 79)⟩,⟨Z1505,Z5245,Z1505,Z1505⟩,⟨(R u113 Z2528 113),Z6052,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3351,Z6971,Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32373 ok32373)
