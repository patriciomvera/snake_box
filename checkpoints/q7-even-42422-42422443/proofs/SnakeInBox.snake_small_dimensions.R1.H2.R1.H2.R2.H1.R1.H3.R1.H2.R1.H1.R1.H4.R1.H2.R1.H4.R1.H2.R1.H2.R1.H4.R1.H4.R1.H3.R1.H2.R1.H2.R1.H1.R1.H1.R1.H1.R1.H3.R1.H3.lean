import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s31514 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85771570872336) (lf 57349) (lf 57349)) (node (lf 128105521160359) (lf 9298239990318203011150) (lf 128105521160359) (lf 128105521160359)) (node (lf 51133264076883) (lf 1062958370959122502) (lf 51133264076883) (lf 51133264076883)) (node (lf 13724936101522781798484) (lf 8560136020396645777450) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11611021451) (lf 116558702215196) (lf 11611021451) (lf 11611021451)) (node (lf 1089973376620322962) (lf 1004400583371014164) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 120410684874907) (lf 936823494652755976) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329235005) (lf 129756868477016) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 450583) (lf 117659287601196) (lf 450583) (lf 450583)) (node (lf 1135012671898615964) (lf 1004418176765280294) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 7852564549) (lf 101165002326036) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 945870277131780176) (lf 3490065) (lf 3490065))) (node (node (lf 1826977) (lf 1785946) (lf 1826977) (lf 1826977)) (node (lf 1712325) (lf 936853737799548978) (lf 1712325) (lf 1712325)) (node (lf 15906726061) (lf 1062950674377408548) (lf 15906726061) (lf 15906726061)) (lf 3342673))) (node (node (node (lf 2483101701) (lf 116557896908816) (lf 2483101701) (lf 2483101701)) (node (lf 102816082665643) (lf 666607518017028104) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327672045637) (lf 1098989372571549770) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880247) (lf 111063023042616) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301739535) (lf 9298239962830412316700) (lf 5301739535) (lf 5301739535)) (node (lf 4362543145) (lf 1044916484390510612) (lf 4362543145) (lf 4362543145)) (node (lf 68725718556701) (lf 97865662087176) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056879) (lf 7969876246530466807864) (lf 1056879) (lf 1056879))) (node (node (lf 10330573028832359645192) (lf 123156845821996) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 141300197728441) (lf 1004418177033715754) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257863) (lf 9002839851673342902292) (lf 15638257863) (lf 15638257863)) (lf 3195173)) (node (node (lf 794657) (lf 131956428636256) (lf 794657) (lf 794657)) (node (lf 8781650092566125297862) (lf 1004413779926663224) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194319) (lf 114355383959588) (lf 16175194319) (lf 16175194319)) (lf 3293533))) (node (node (node (lf 10134560903) (lf 9298140877041540218896) (lf 10134560903) (lf 10134560903)) (node (lf 1351112876580225060) (lf 882780300131205128) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 1098997070630109332) (lf 115461539463250) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17248887001) (lf 129754989428796) (lf 17248887001) (lf 17248887001))) (node (node (lf 9731956873) (lf 123156577386536) (lf 9731956873) (lf 9731956873)) (node (lf 138001260109995) (lf 107758515421220) (lf 138001260109995) (lf 138001260109995)) (node (lf 106389051217826615441096736) (lf 7231952413996934955016) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1958111) (lf 9002893916859104002108) (lf 1958111) (lf 1958111))) (node (node (lf 14698373275) (lf 117659421818926) (lf 14698373275) (lf 14698373275)) (node (lf 1468229559387799623) (lf 13154115652) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 15638257833) (lf 11140382756) (lf 15638257833) (lf 15638257833)) (lf 3522875)) (node (node (lf 30239724216359) (lf 123158187999296) (lf 30239724216359) (lf 30239724216359)) (node (lf 16174948559) (lf 1099000917242314812) (lf 16174948559) (lf 16174948559)) (node (lf 132507192074449) (lf 107763280150566) (lf 132507192074449) (lf 132507192074449)) (lf 3228009))) (node (node (node (lf 756683911430455428) (lf 102265050841116) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1071961176664260774) (lf 105012488011784) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061472918) (lf 129757338239068) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599027) (lf 114362765934666) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013756563) (lf 8265069178910537269288) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311901) (lf 129749620613156) (lf 68723839311901) (lf 68723839311901)) (node (lf 1594336947366314084) (lf 936823495458422792) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 17248952545) (lf 936856480807256132) (lf 17248952545) (lf 17248952545))) (node (node (lf 12684894365) (lf 138550679928886) (lf 12684894365) (lf 12684894365)) (node (lf 1486237360290619402) (lf 1826908) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16846250187) (lf 13288128548) (lf 16846250187) (lf 16846250187)) (lf 3211591)) (node (node (lf 1035927981531660455) (lf 131955757547606) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12470512453668838203410) (lf 1044942872669577284) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 8255332403) (lf 8707800042780114944038) (lf 8255332403) (lf 8255332403)) (lf 3228021)))) (node (node (node (node (lf 155655) (lf 92368640737296) (lf 155655) (lf 155655)) (node (lf 127555698237606) (lf 9298140914424935563348) (lf 127555698237606) (lf 127555698237606)) (node (lf 51132995625029) (lf 936859779543466058) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664576213) (lf 936842187156095018) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1417355) (lf 131951865233436) (lf 1417355) (lf 1417355)) (node (lf 135802102669491) (lf 891794096455729172) (lf 135802102669491) (lf 135802102669491)) (node (lf 1126021967331868826) (lf 1098953083654012936) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 139105067245757) (lf 16375513180) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12282159239) (lf 138550008840236) (lf 12282159239) (lf 12282159239)) (node (lf 516143) (lf 1044926379995160614) (lf 516143) (lf 516143)) (node (lf 16443580645) (lf 111060607123476) (lf 16443580645) (lf 16443580645)) (node (lf 3293461) (lf 8560262142076933308496) (lf 3293461) (lf 3293461))) (node (node (lf 1826971) (lf 116562057658446) (lf 1826971) (lf 1826971)) (node (lf 44535523139655) (lf 1004421476105519154) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104396091565) (lf 103360267517988) (lf 139104396091565) (lf 139104396091565)) (lf 3277139))) (node (node (node (lf 4630814725) (lf 105562780467216) (lf 4630814725) (lf 4630814725)) (node (lf 129205167055019) (lf 122604673597448) (lf 129205167055019) (lf 129205167055019)) (node (lf 119311307530437) (lf 1004418179583852624) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577896681) (lf 12348784696) (lf 16577896681) (lf 16577896681))) (node (node (lf 11745239183) (lf 94569274638376) (lf 11745239183) (lf 11745239183)) (node (lf 12953526441) (lf 1098983322371915796) (lf 12953526441) (lf 12953526441)) (node (lf 12839492372788973043740) (lf 108860778528776) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2105595) (lf 8560226100085774745656) (lf 2105595) (lf 2105595))) (node (node (lf 3959660571) (lf 7896161321232462676012) (lf 3959660571) (lf 3959660571)) (node (lf 1153027620231151776) (lf 122606955757610) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577781959) (lf 9002857866071852417044) (lf 16577781959) (lf 16577781959)) (lf 3326245)) (node (node (lf 10805813393) (lf 105565330604086) (lf 10805813393) (lf 10805813393)) (node (lf 8781650092016033906830) (lf 1044936275599810616) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 115454895603748) (lf 16040911055) (lf 16040911055)) (lf 3440993))) (node (node (node (lf 13355835527) (lf 92369446043676) (lf 13355835527) (lf 13355835527)) (node (lf 130304812884139) (lf 1004411577682149384) (lf 130304812884139) (lf 130304812884139)) (node (lf 1761367) (lf 1062964968028889170) (lf 1761367) (lf 1761367)) (node (lf 1153056760913527000) (lf 114362363281476) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 14027071633) (lf 7896026211044618059816) (lf 14027071633) (lf 14027071633)) (node (lf 9224227824150620029082) (lf 111057050353700) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709622460577) (lf 8707691939896383438856) (lf 123709622460577) (lf 123709622460577)) (node (lf 8658067553) (lf 7674755365147364638780) (lf 8658067553) (lf 8658067553))) (node (node (lf 51131384569877) (lf 7822239238048180518958) (lf 51131384569877) (lf 51131384569877)) (node (lf 12027736550504854511622) (lf 13556768842) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16175145129) (lf 1044926379994693668) (lf 16175145129) (lf 16175145129)) (lf 3440961)) (node (node (lf 56628540203047) (lf 117661569302606) (lf 56628540203047) (lf 56628540203047)) (node (lf 16175079633) (lf 909834889686761540) (lf 16175079633) (lf 16175079633)) (node (lf 1153054011731837160) (lf 118758396592166) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3195245))) (node (node (node (lf 1138699) (lf 116558702215196) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 1062924286098661384) (lf 1466419) (lf 1466419)) (node (lf 5973401685) (lf 1099008066416705644) (lf 5973401685) (lf 5973401685)) (node (lf 16846315739) (lf 115462680232016) (lf 16846315739) (lf 16846315739))) (node (node (lf 1220629) (lf 8855392010868080934952) (lf 1220629) (lf 1220629)) (node (lf 139101174472891) (lf 12819152934) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925351) (lf 7969939270536971042824) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 9002956971651933814852) (lf 3187075) (lf 3187075))) (node (node (lf 270359) (lf 116560715481146) (lf 270359) (lf 270359)) (node (lf 14698537163) (lf 15839256684) (lf 14698537163) (lf 14698537163)) (node (lf 1941613) (lf 14496235556) (lf 1941613) (lf 1941613)) (lf 3162443)) (node (node (lf 1384489) (lf 138553095848026) (lf 1384489) (lf 1384489)) (node (lf 118211795902611) (lf 1099000917779185732) (lf 118211795902611) (lf 118211795902611)) (node (lf 16443662547) (lf 107763548586026) (lf 16443662547) (lf 16443662547)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 8264898028930557345808) (lf 1138821) (lf 1138821)) (node (lf 127555698237576) (lf 9298167937122211463254) (lf 127555698237576) (lf 127555698237576)) (node (lf 46734814781461) (lf 972888576562495562) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461525) (lf 114361155321906) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1286289) (lf 8043735265026314502172) (lf 1286289) (lf 1286289)) (node (lf 7010591510958326464662) (lf 936853735786283028) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057755) (lf 7969741112153366380552) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224653501) (lf 7231970454783723536440) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3825393685) (lf 102266124582956) (lf 3825393685) (lf 3825393685)) (node (lf 1564847) (lf 1099000915765919782) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 9932865556) (lf 16443547845) (lf 16443547845)) (node (lf 3490073) (lf 1098992666073071696) (lf 3490073) (lf 3490073))) (node (node (lf 1826959) (lf 119860995244116) (lf 1826959) (lf 1826959)) (node (lf 43435743043599) (lf 1062954527366152242) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980484269) (lf 107758314094628) (lf 16980484269) (lf 16980484269)) (lf 3178841))) (node (node (node (lf 1220741) (lf 119856431841296) (lf 1220741) (lf 1220741)) (node (lf 1053937981860438154) (lf 12818907144) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 117112149942421) (lf 122609505894480) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577798329) (lf 107764756545596) (lf 16577798329) (lf 16577798329))) (node (node (lf 11745222791) (lf 8855220874082240544808) (lf 11745222791) (lf 11745222791)) (node (lf 94905178124558541550665754) (lf 122606955348004) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 9127559176) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 8707836081472738623544) (lf 2105535) (lf 2105535))) (node (node (lf 10537361555) (lf 8265105209906579554348) (lf 10537361555) (lf 10537361555)) (node (lf 178126521409540) (lf 1099000916034355242) (lf 178126521409540) (lf 178126521409540)) (node (lf 1908841) (lf 9002893894868871446548) (lf 1908841) (lf 1908841)) (lf 3457325)) (node (node (lf 15100813457) (lf 138550679928886) (lf 15100813457) (lf 15100813457)) (node (lf 62127843434513) (lf 882808887433527356) (lf 62127843434513) (lf 62127843434513)) (node (lf 1974385) (lf 1062977062656868388) (lf 1974385) (lf 1974385)) (lf 3539297))) (node (node (node (lf 1122313) (lf 94568469331996) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 936853734980976648) (lf 1433647) (lf 1433647)) (node (lf 103366625961301253300994070) (lf 122610042765400) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153056760108089528) (lf 127556503011396) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 5570207763) (lf 113260972589096) (lf 5570207763) (lf 5570207763)) (node (lf 35738222026797) (lf 122609505796132) (lf 35738222026797) (lf 35738222026797)) (node (lf 1153045214564843680) (lf 846751502910849032) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 8657838145) (lf 8560226102284798001212) (lf 8657838145) (lf 8657838145))) (node (node (lf 10478164998020239958042) (lf 123156980039726) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 126458200178887) (lf 14094426194) (lf 126458200178887) (lf 126458200178887)) (node (lf 7315742763) (lf 882798990016725028) (lf 7315742763) (lf 7315742763)) (lf 3547567)) (node (node (lf 127005338443943) (lf 138552290541646) (lf 127005338443943) (lf 127005338443943)) (node (lf 1080987069898670224) (lf 936856481008582724) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1153054011597586640) (lf 134151559610406) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3285391))) (node (node (node (lf 1269899) (lf 138548935098396) (lf 1269899) (lf 1269899)) (node (lf 1378164162030886930) (lf 105013292859412) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 14564384981) (lf 8707529810309797806088) (lf 14564384981) (lf 14564384981)) (node (lf 16846119099) (lf 129756331606096) (lf 16846119099) (lf 16846119099))) (node (node (lf 117108525670533) (lf 8855446054063609479208) (lf 117108525670533) (lf 117108525670533)) (node (lf 139101174472877) (lf 1004406082137194534) (lf 139101174472877) (lf 139101174472877)) (node (lf 1876069) (lf 8560262102494514708488) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 1098986069003305028) (lf 3293443) (lf 3293443))) (node (node (lf 221199) (lf 116561118134336) (lf 221199) (lf 221199)) (node (lf 1053962173398212746) (lf 16375513183) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13429788193594314408036) (lf 16375513124) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293515)) (node (node (lf 31338833174537) (lf 8043735292514105196622) (lf 31338833174537) (lf 31338833174537)) (node (lf 133605361377491) (lf 936857586962661446) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 115460130095146) (lf 16846315731) (lf 16846315731)) (lf 3391869)))) (node (node (node (node (lf 1204363) (lf 95667175669776) (lf 1204363) (lf 1204363)) (node (lf 32438613270539) (lf 9298240000213807661152) (lf 32438613270539) (lf 32438613270539)) (node (lf 51133264076821) (lf 1044946171204460618) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023655) (lf 134152364916786) (lf 2023655) (lf 2023655))) (node (node (lf 1417373) (lf 8855419025868775440412) (lf 1417373) (lf 1417373)) (node (lf 9076653868811560468630) (lf 1004418175557320724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605853) (lf 6789167505832317108232) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606975676) (lf 8560136028093227171896) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 5973155861) (lf 113261241024556) (lf 5973155861) (lf 5973155861)) (node (lf 96718788228421268288241696) (lf 1004406082405629994) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274535) (lf 7231952420594004721684) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 1098993765584699474) (lf 3359007) (lf 3359007))) (node (node (lf 4362346525) (lf 119861129461846) (lf 4362346525) (lf 4362346525)) (node (lf 114912858267791) (lf 1004410481391730744) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584210991) (lf 936857579513495588) (lf 7584210991) (lf 7584210991)) (lf 3178845))) (node (node (node (lf 2617319431) (lf 9298086833846011674640) (lf 2617319431) (lf 2617319431)) (node (lf 33538124898341) (lf 860288693024784392) (lf 33538124898341) (lf 33538124898341)) (node (lf 134704738771093) (lf 1098992671106433104) (lf 134704738771093) (lf 134704738771093)) (node (lf 17248985273) (lf 115461338054716) (lf 17248985273) (lf 17248985273))) (node (node (lf 1187857) (lf 1376296) (lf 1187857) (lf 1187857)) (node (lf 138001394393267) (lf 122607492284452) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827031) (lf 6936777487219280986120) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 9003074058645175894072) (lf 2056383) (lf 2056383))) (node (node (lf 12550627475) (lf 102266258800686) (lf 12550627475) (lf 12550627475)) (node (lf 15369674949) (lf 12819300408) (lf 15369674949) (lf 15369674949)) (node (lf 1621357445551800360) (lf 972858889547218964) (lf 1621357445551800360) (lf 1621357445551800360)) (lf 3522863)) (node (node (lf 10773348923201055662084) (lf 138550948364346) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1513271052884099088) (lf 1004418178241675324) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 13577380161132323242064) (lf 6789167522324991524902) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3260771))) (node (node (node (lf 92918464454791) (lf 8264916049926136627228) (lf 92918464454791) (lf 92918464454791)) (node (lf 131403384971431) (lf 1004418174752014344) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116164759) (lf 1062972122102333528) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389615707) (lf 118760544075846) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013707411) (lf 123156577386536) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860077) (lf 122610042732580) (lf 68723570860077) (lf 68723570860077)) (node (lf 942181) (lf 882780299929878536) (lf 942181) (lf 942181)) (node (lf 17249050817) (lf 8560262131081817030716) (lf 17249050817) (lf 17249050817))) (node (node (lf 103914386186389) (lf 102266795671606) (lf 103914386186389) (lf 103914386186389)) (node (lf 1035945575865442438) (lf 14496292952) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15906726091) (lf 11945787428) (lf 15906726091) (lf 15906726091)) (lf 3260741)) (node (node (lf 100617059360903) (lf 131955623329876) (lf 100617059360903) (lf 100617059360903)) (node (lf 63228026200147) (lf 972885278027612228) (lf 63228026200147) (lf 63228026200147)) (node (lf 7852679251) (lf 8707691956389057855526) (lf 7852679251) (lf 7852679251)) (lf 3506545))) (node (node (node (lf 11476885643) (lf 105563585773596) (lf 11476885643) (lf 11476885643)) (node (lf 102266796662930) (lf 12819005460) (lf 102266796662930) (lf 102266796662930)) (node (lf 51133398278219) (lf 801715503818375176) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926889558109) (lf 129756465823826) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 116558232961156) (lf 102266124582956) (lf 116558232961156) (lf 116558232961156)) (node (lf 1135012671898730668) (lf 909818390569893926) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7047258149) (lf 828743699055018004) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 7969930297422576746566) (lf 3293449) (lf 3293449))) (node (node (lf 1319067) (lf 138551351017536) (lf 1319067) (lf 1319067)) (node (lf 15906463941) (lf 882803389875388466) (lf 15906463941) (lf 15906463941)) (node (lf 13429788193594314358828) (lf 936849882931986468) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3211601)) (node (node (lf 57728185999397) (lf 8855401038958056620110) (lf 57728185999397) (lf 57728185999397)) (node (lf 1089988771796639890) (lf 972886377539240006) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 2007157) (lf 129753781469226) (lf 2007157) (lf 2007157)) (lf 3383707))))) (node (node (node (node (node (lf 90117) (lf 8043483056850111528976) (lf 90117) (lf 90117)) (node (lf 128104447402121) (lf 8855401042256591503444) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933972369477) (lf 1062972120894373958) (lf 48933972369477) (lf 48933972369477)) (node (lf 1675407238955302996) (lf 7674728333653995716650) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 1187979) (lf 117658213859356) (lf 1187979) (lf 1187979)) (node (lf 1499191) (lf 882810540257738772) (lf 1499191) (lf 1499191)) (node (lf 138003407855771) (lf 972852292208590856) (lf 138003407855771) (lf 138003407855771)) (node (lf 68726792364093) (lf 134154915053656) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 712727) (lf 119858310889516) (lf 712727) (lf 712727)) (node (lf 532543) (lf 972868785353195558) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 103364025614356) (lf 7852564517) (lf 7852564517)) (node (lf 3522833) (lf 8707809073069113884752) (lf 3522833) (lf 3522833))) (node (node (lf 1269911) (lf 1835104) (lf 1269911) (lf 1269911)) (node (lf 1941713) (lf 936846585403932722) (lf 1941713) (lf 1941713)) (node (lf 139104396091621) (lf 882808885621522468) (lf 139104396091621) (lf 139104396091621)) (lf 3162451))) (node (node (node (lf 4630585349) (lf 119856431841296) (lf 4630585349) (lf 4630585349)) (node (lf 129204361732267) (lf 1004384089891045384) (lf 129204361732267) (lf 129204361732267)) (node (lf 51132995510293) (lf 1099000918181838922) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781975) (lf 114361557975096) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301985295) (lf 94569274638376) (lf 5301985295) (lf 5301985295)) (node (lf 106115288719529) (lf 1062954525352886292) (lf 106115288719529) (lf 106115288719529)) (node (lf 12839492374438441861204) (lf 101164197019656) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1056863) (lf 882806688208945208) (lf 1056863) (lf 1056863))) (node (node (lf 10330573028833030750216) (lf 131952938975276) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 869299194305118368) (lf 972882534281707562) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15638257831) (lf 7231970434992514236436) (lf 15638257831) (lf 15638257831)) (lf 3227941)) (node (node (lf 4362346513) (lf 138553498501216) (lf 4362346513) (lf 4362346513)) (node (lf 8191291231262545068174) (lf 936849883938816056) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194287) (lf 1044949469739221028) (lf 16175194287) (lf 16175194287)) (lf 3318163))) (node (node (node (lf 11208302727) (lf 9298167898639304491024) (lf 11208302727) (lf 11208302727)) (node (lf 1351139265865949226) (lf 1004410478170505224) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 9002984002601856041108) (lf 115455097012306) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17248886969) (lf 134153036005436) (lf 17248886969) (lf 17248886969))) (node (node (lf 14026940559) (lf 131952670539816) (lf 14026940559) (lf 14026940559)) (node (lf 138001260044443) (lf 122608700391460) (lf 138001260044443) (lf 138001260044443)) (node (lf 106390194929471084095537184) (lf 7674674271766769500168) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1958079) (lf 7674737350748855124028) (lf 1958079) (lf 1958079))) (node (node (lf 8043618171440365453450) (lf 119858445107246) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1468220762757849094) (lf 14966882372) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16175145189) (lf 828753594659684388) (lf 16175145189) (lf 16175145189)) (lf 3350935)) (node (node (lf 30239321546759) (lf 131954281152576) (lf 30239321546759) (lf 30239321546759)) (node (lf 14027448465) (lf 891820491177246788) (lf 14027448465) (lf 14027448465)) (node (lf 141303419347177) (lf 108862791794726) (lf 141303419347177) (lf 141303419347177)) (lf 3309929))) (node (node (node (lf 92368171745412) (lf 105563585773596) (lf 92368171745412) (lf 92368171745412)) (node (lf 1071961176664260750) (lf 74773166784520) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798001593970114710) (lf 134155384815708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 118760812511306) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161240211) (lf 8855364989270316662824) (lf 14161240211) (lf 14161240211)) (node (lf 68723570745373) (lf 129757338239012) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892581) (lf 8560226073697495678984) (lf 1892581) (lf 1892581)) (node (lf 17248952513) (lf 8707800059272789360708) (lf 17248952513) (lf 17248952513))) (node (node (lf 12684861589) (lf 105565599039546) (lf 12684861589) (lf 12684861589)) (node (lf 1486246156383641610) (lf 15570821224) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 16846250155) (lf 13556596772) (lf 16846250155) (lf 16846250155)) (lf 3227975)) (node (node (lf 1035923583082487942) (lf 138552827412566) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12470512453668972421138) (lf 1062957271447494724) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 7718199347) (lf 8560262118987189125158) (lf 7718199347) (lf 7718199347)) (lf 3277173)))) (node (node (node (node (lf 155659) (lf 92368640737296) (lf 155659) (lf 155659)) (node (lf 127554691580040) (lf 8855446078252865290324) (lf 127554691580040) (lf 127554691580040)) (node (lf 64327672045651) (lf 1004417079669555274) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980549861) (lf 101167015591986) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537279621) (lf 138548935098396) (lf 10537279621) (lf 10537279621)) (node (lf 101717107859607) (lf 1004411578487455764) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126021967331803290) (lf 91268592222216) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 139105067180221) (lf 129757942218856) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14429642887) (lf 6863008545114027376684) (lf 14429642887) (lf 14429642887)) (node (lf 1581247) (lf 1044957720237375526) (lf 1581247) (lf 1581247)) (node (lf 15638241477) (lf 114359142055956) (lf 15638241477) (lf 15638241477)) (node (lf 3326229) (lf 9002983999846767853648) (lf 3326229) (lf 3326229))) (node (node (lf 1237135) (lf 119860592590926) (lf 1237135) (lf 1237135)) (node (lf 61028331806795) (lf 105015306584114) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175177901) (lf 1044938474622779428) (lf 16175177901) (lf 16175177901)) (lf 3293523))) (node (node (node (lf 1122437) (lf 8265006115321614434320) (lf 1122437) (lf 1122437)) (node (lf 129205167022219) (lf 1004393985495842824) (lf 129205167022219) (lf 129205167022219)) (node (lf 134704738771155) (lf 972891875097378896) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577896665) (lf 127555697705016) (lf 16577896665) (lf 16577896665))) (node (node (lf 13892722831) (lf 8264916056523206393896) (lf 13892722831) (lf 13892722831)) (node (lf 105565532897448) (lf 1099000914557960212) (lf 105565532897448) (lf 105565532897448)) (node (lf 1826911) (lf 111059801817096) (lf 1826911) (lf 1826911)) (node (lf 2105591) (lf 7969939296925250109496) (lf 2105591) (lf 2105591))) (node (node (lf 6107144219) (lf 8043735273822407524396) (lf 6107144219) (lf 6107144219)) (node (lf 1153027620231119008) (lf 1044928579018416170) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781927) (lf 7748515297854340235284) (lf 16577781927) (lf 16577781927)) (lf 3162407)) (node (node (lf 12953329821) (lf 117659958689846) (lf 12953329821) (lf 12953329821)) (node (lf 1712209) (lf 1062954527768805432) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 1098993765584617508) (lf 16040911023) (lf 16040911023)) (lf 3473761))) (node (node (node (lf 11208417415) (lf 7822176177757792567324) (lf 11208417415) (lf 11208417415)) (node (lf 15906218155) (lf 909832137216704520) (lf 15906218155) (lf 15906218155)) (node (lf 48934106587207) (lf 1062972121699680338) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153056760913526968) (lf 115461874925636) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 936836693155233928) (lf 102265856147496) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9224227824150619963546) (lf 122609103093796) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214564909264) (lf 9002839845076273135624) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 8658067521) (lf 7748569363040101335100) (lf 8658067521) (lf 8658067521))) (node (node (lf 10478020867438799962132) (lf 7822257252446690033710) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 127008023109831) (lf 13960208464) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080992019110461608) (lf 1062940778772611108) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3473729)) (node (node (lf 10847144912192706764806) (lf 119860592590926) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 15101206673) (lf 909834883244310596) (lf 15101206673) (lf 15101206673)) (node (lf 1085498367919587536) (lf 11140825126) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3244397))) (node (node (node (lf 5033385995) (lf 117658213859356) (lf 5033385995) (lf 5033385995)) (node (lf 63225878470707) (lf 1062972116733624328) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510288983) (lf 666607514057605128) (lf 6510288983) (lf 6510288983)) (node (lf 16846315707) (lf 118761215164496) (lf 16846315707) (lf 16846315707))) (node (node (lf 5704491029) (lf 9298113868637915480104) (lf 5704491029) (lf 5704491029)) (node (lf 139100906021037) (lf 14966636582) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990887) (lf 945830694713180168) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 972885277826285636) (lf 3195139) (lf 3195139))) (node (node (lf 270351) (lf 119859250413626) (lf 270351) (lf 270351)) (node (lf 15772278987) (lf 15838576735) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930667) (lf 753700) (lf 68727060930667) (lf 68727060930667)) (lf 3195211)) (node (node (lf 31338833174565) (lf 131956428636256) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605361361107) (lf 909835989198389318) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662515) (lf 108863060230186) (lf 16443662515) (lf 16443662515)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 8855193839290336739344) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 8855446081551400173658) (lf 1400875) (lf 1400875)) (node (lf 64327135158293) (lf 1004421477716131914) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135041812513980628) (lf 11946131506) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1417361) (lf 8265096193911231774748) (lf 1417361) (lf 1417361)) (node (lf 9076653869361651925158) (lf 936830092729516052) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555816989) (lf 8560036922513145774088) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664527037) (lf 7674692312553558081592) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3825475605) (lf 105564659515436) (lf 3825475605) (lf 3825475605)) (node (lf 1581121) (lf 12819185706) (lf 1581121) (lf 1581121)) (node (lf 1099008067021611204) (lf 127553281785876) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3391773) (lf 9003074071839315427408) (lf 3391773) (lf 3391773))) (node (node (lf 8191210140627507527822) (lf 123159530176596) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 100949364644900102929432590) (lf 1062972119552196658) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298240007368016167084) (lf 1044942872669356068) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3211609))) (node (node (node (lf 1613957) (lf 123154966773776) (lf 1613957) (lf 1613957)) (node (lf 1053944578930204810) (lf 9127583752) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 134704470319253) (lf 1044949469739343952) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577667257) (lf 108864268189756) (lf 16577667257) (lf 16577667257))) (node (node (lf 13892706439) (lf 100066832859176) (lf 13892706439) (lf 13892706439)) (node (lf 94905178124558541550600218) (lf 1564708) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 127552476479496) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 1044936275599786040) (lf 2056439) (lf 2056439))) (node (node (lf 10537361547) (lf 8265123224305089069100) (lf 10537361547) (lf 10537361547)) (node (lf 178127595151364) (lf 12819251250) (lf 178127595151364) (lf 178127595151364)) (node (lf 1621357445551800420) (lf 7969939277134040809492) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3359023)) (node (node (lf 15101075617) (lf 105565599039546) (lf 15101075617) (lf 15101075617)) (node (lf 62128917192721) (lf 1004410481660166204) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695761) (lf 1099005860212703268) (lf 62129722695761) (lf 62129722695761)) (lf 3162467))) (node (node (node (lf 1140924423) (lf 94568469331996) (lf 1140924423) (lf 1140924423)) (node (lf 11142328850567594852366) (lf 936823495659749384) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311441748167) (lf 1044953867785855064) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153055660596461752) (lf 129755526299716) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 5570453523) (lf 116559507521576) (lf 5570453523) (lf 5570453523)) (node (lf 35738222026781) (lf 115455096930340) (lf 35738222026781) (lf 35738222026781)) (node (lf 9445746397715736690848) (lf 8707709954294892953608) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 2105597) (lf 8707800054874742849596) (lf 2105597) (lf 2105597))) (node (node (lf 10478164998020038606868) (lf 131953073193006) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 117661570228358) (lf 14093639762) (lf 117661570228358) (lf 117661570228358)) (node (lf 7181262891) (lf 909820588183601188) (lf 7181262891) (lf 7181262891)) (lf 3178821)) (node (node (lf 100616656707719) (lf 117661971955796) (lf 100616656707719) (lf 100616656707719)) (node (lf 1728595) (lf 1004417079266902084) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 6936804525309719674918) (lf 1990771) (lf 1990771)) (lf 3375473))) (node (node (node (lf 1400971) (lf 7084387479601361141788) (lf 1400971) (lf 1400971)) (node (lf 102816619585683) (lf 81370236092436) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101272279) (lf 747672307484622856) (lf 15101272279) (lf 15101272279)) (node (lf 9298289549712696230074) (lf 134154378182736) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85771907383428) (lf 9298167911833444024360) (lf 85771907383428) (lf 85771907383428)) (node (lf 139101174472861) (lf 882796792805621798) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315726437) (lf 1098953083654471688) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 8707908145663846449220) (lf 3318163) (lf 3318163))) (node (node (lf 188431) (lf 119859653066816) (lf 188431) (lf 188431)) (node (lf 14027415749) (lf 16376389748) (lf 14027415749) (lf 14027415749)) (node (lf 13429734148749317144620) (lf 936846584397053988) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3342667)) (node (node (lf 57728185999399) (lf 8265096221399022469198) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410953375891) (lf 936857580520210502) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315699) (lf 118758665027626) (lf 16846315699) (lf 16846315699)) (lf 3416479)))) (node (node (node (node (lf 80273610948740) (lf 102264245534736) (lf 80273610948740) (lf 80273610948740)) (node (lf 58827831877675) (lf 122606687084582) (lf 58827831877675) (lf 58827831877675)) (node (lf 64327403610181) (lf 1062960575552520266) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023639) (lf 103366441533496) (lf 2023639) (lf 2023639))) (node (node (lf 774704907479498884) (lf 9298140883638609985564) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 1515577) (lf 972858889748545556) (lf 1515577) (lf 1515577)) (node (lf 68725987057749) (lf 6936741458422261956616) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606910140) (lf 8707709980683172020280) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 5973155849) (lf 116559775957036) (lf 5973155849) (lf 5973155849)) (node (lf 11806492703664705601568) (lf 1004410480452206634) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6912794663) (lf 7748461254658811691028) (lf 6912794663) (lf 6912794663)) (node (lf 3408159) (lf 1098997064119582808) (lf 3408159) (lf 3408159))) (node (node (lf 6509830173) (lf 123159932829786) (lf 6509830173) (lf 6509830173)) (node (lf 131405666967695) (lf 891813887665029176) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449731119) (lf 936859778536783908) (lf 7449731119) (lf 7449731119)) (lf 3195229))) (node (node (node (lf 4764803079) (lf 8043735258429244735504) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964965) (lf 828737104602660872) (lf 59926403964965) (lf 59926403964965)) (node (lf 134704470204565) (lf 1099000918584492112) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443580633) (lf 118759872987196) (lf 16443580633) (lf 16443580633))) (node (node (lf 1224996691971784712) (lf 113260972589096) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 103916399583387) (lf 105015708942372) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827023) (lf 8707664918298619166728) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 7674728343549600366652) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 105564793733166) (lf 14698111123) (lf 14698111123)) (node (lf 14295801989) (lf 14966784056) (lf 14295801989) (lf 14295801989)) (node (lf 1621357445551783976) (lf 8707836061681529323540) (lf 1621357445551783976) (lf 1621357445551783976)) (lf 3162419)) (node (node (lf 1315106069458231300) (lf 113262583201856) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 12396716473473078771728) (lf 105015977672764) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 13577380161132323209296) (lf 97867675353126) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3309923))) (node (node (node (lf 92918464454789) (lf 9297933718055750565916) (lf 92918464454789) (lf 92918464454789)) (node (lf 131403384971407) (lf 972882532000006152) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798002144061571270) (lf 1099000919121363032) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615675) (lf 13288308806) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161191059) (lf 131952670539816) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860061) (lf 6376095780) (lf 68723570860061) (lf 68723570860061)) (node (lf 876647) (lf 8707745983091911983112) (lf 876647) (lf 876647)) (node (lf 2105585) (lf 9002983988851651575868) (lf 2105585) (lf 2105585))) (node (node (lf 12684861595) (lf 105565330604086) (lf 12684861595) (lf 12684861595)) (node (lf 1663051) (lf 14967046232) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 12348489764) (lf 15906726059) (lf 15906726059)) (lf 3293509)) (node (node (lf 127005875364007) (lf 138552693194836) (lf 127005875364007) (lf 127005875364007)) (node (lf 12470512453668972429395) (lf 1004421477313478724) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 7852679219) (lf 7674692302657953431590) (lf 7852679219) (lf 7852679219)) (lf 3539313))) (node (node (node (lf 13624369291) (lf 8265006121918684200988) (lf 13624369291) (lf 13624369291)) (node (lf 133053390700723) (lf 9932890132) (lf 133053390700723) (lf 133053390700723)) (node (lf 104576584825608357357961242) (lf 828737101985251336) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889492573) (lf 134154512400466) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 954848892909928580) (lf 105564659515436) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1135012671898730652) (lf 1004413778718703654) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852630117) (lf 91269397528596) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 7748569370736682729546) (lf 3326217) (lf 3326217))) (node (node (lf 1319063) (lf 1687630) (lf 1319063) (lf 1319063)) (node (lf 1663173) (lf 1004410480989077554) (lf 1663173) (lf 1663173)) (node (lf 139104396091627) (lf 945857082320945188) (lf 139104396091627) (lf 139104396091627)) (lf 3244369)) (node (node (lf 57727112224777) (lf 8265123242996786741326) (lf 57727112224777) (lf 57727112224777)) (node (lf 1089990970819895442) (lf 108858027245638) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 13724936101522781798484) (lf 6936804527508742930474) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3506559))))) (node (node (node (node (node (lf 155653) (lf 8264843985735028801552) (lf 155653) (lf 155653)) (node (lf 128105521160329) (lf 8265123246295321624660) (lf 128105521160329) (lf 128105521160329)) (node (lf 64327403610195) (lf 1099000917913403462) (lf 64327403610195) (lf 64327403610195)) (node (lf 16980549875) (lf 8707746001783609655338) (lf 16980549875) (lf 16980549875))) (node (node (lf 11611119755) (lf 119857237147676) (lf 11611119755) (lf 11611119755)) (node (lf 31339772796967) (lf 882786897200971796) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126021967331868874) (lf 1044909887320260616) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 114852675792889672121417788) (lf 15570108508) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282159251) (lf 123156845821996) (lf 12282159251) (lf 12282159251)) (node (lf 516155) (lf 1004421475300212774) (lf 516155) (lf 516155)) (node (lf 6778560549) (lf 107762072190996) (lf 6778560549) (lf 6778560549)) (node (lf 3178773) (lf 9002956978249003581520) (lf 3178773) (lf 3178773))) (node (node (lf 1269903) (lf 1966192) (lf 1269903) (lf 1269903)) (node (lf 1941701) (lf 945860937054306354) (lf 1941701) (lf 1941701)) (node (lf 16175177957) (lf 936852081955274788) (lf 16175177957) (lf 16175177957)) (lf 3195219))) (node (node (node (lf 2483200005) (lf 138548129792016) (lf 2483200005) (lf 2483200005)) (node (lf 129205167038635) (lf 105012487553032) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327672045589) (lf 945870283775557712) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781943) (lf 115461069619256) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956875) (lf 6715389554328785485864) (lf 9731956875) (lf 9731956875)) (node (lf 12953526455) (lf 1062930883168428052) (lf 12953526455) (lf 12953526455)) (node (lf 12839366271999406669852) (lf 103363220307976) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 909407) (lf 9002893914660080746552) (lf 909407) (lf 909407))) (node (node (lf 10330573028833030733832) (lf 138550008840236) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 1153027620231151800) (lf 105014769713194) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911047) (lf 7674692292762348781588) (lf 16040911047) (lf 16040911047)) (lf 3260709)) (node (node (lf 6509830161) (lf 138554572243056) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092566125297806) (lf 1004417078461595704) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943823) (lf 1062963868517138468) (lf 16040943823) (lf 16040943823)) (lf 3375457))) (node (node (node (lf 13355786375) (lf 9298239956233342550032) (lf 13355786375) (lf 13355786375)) (node (lf 1351139265865949220) (lf 891817738707189768) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 1098995421161226388) (lf 122609640112210) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248755897) (lf 108864805060676) (lf 17248755897) (lf 17248755897))) (node (node (lf 10805715081) (lf 138549740404776) (lf 10805715081) (lf 10805715081)) (node (lf 7010609527555859234970) (lf 108858027065380) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471084095471648) (lf 828737104401334280) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445859000902036996286) (lf 7969885255928744820796) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1286173) (lf 123156980039726) (lf 1286173) (lf 1286173)) (node (lf 1468229558850871302) (lf 13288333382) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 132506789388457) (lf 936839987327189028) (lf 132506789388457) (lf 132506789388457)) (lf 3375425)) (node (node (lf 56628540153895) (lf 138551351017536) (lf 56628540153895) (lf 56628540153895)) (node (lf 123709085573265) (lf 891820484734795844) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507057856721) (lf 111061815083046) (lf 132507057856721) (lf 132507057856721)) (lf 3342697))) (node (node (node (lf 92368641532038) (lf 1277980) (lf 92368641532038) (lf 92368641532038)) (node (lf 1071961176664227982) (lf 1044909887320743944) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1777753) (lf 1062977062656868447) (lf 1777753) (lf 1777753)) (node (lf 16980599003) (lf 13556744266) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161436819) (lf 7896161319033439420456) (lf 14161436819) (lf 14161436819)) (node (lf 106115557187757) (lf 134155384815652) (lf 106115557187757) (lf 106115557187757)) (node (lf 1925349) (lf 8707800026287440527368) (lf 1925349) (lf 1925349)) (node (lf 17248821441) (lf 7969939303522319876164) (lf 17248821441) (lf 17248821441))) (node (node (lf 846764701413228692) (lf 1523770) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1486246157188947978) (lf 15570108511) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 15772246187) (lf 13959299108) (lf 15772246187) (lf 15772246187)) (lf 3260743)) (node (node (lf 1035927981128999046) (lf 123159932829786) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 120410953392339) (lf 1062972120760156228) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577896691) (lf 101166478721066) (lf 16577896691) (lf 16577896691)) (lf 3309941)))) (node (node (node (node (lf 1161938600137375748) (lf 7600815242275805528080) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1044936279962468488) (lf 9298167936022699835476) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51132995624981) (lf 1004418179181199434) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980549845) (lf 103366038880306) (lf 16980549845) (lf 16980549845))) (node (node (lf 11611021445) (lf 8043708243428550230044) (lf 11611021445) (lf 11611021445)) (node (lf 135802102669479) (lf 909808494965243924) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 6789149491433807593480) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719085) (lf 134155988795496) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429905047) (lf 7084369473998944649260) (lf 14429905047) (lf 14429905047)) (node (lf 1564859) (lf 1062940778773078054) (lf 1564859) (lf 1564859)) (node (lf 16443613413) (lf 115458653700116) (lf 16443613413) (lf 16443613413)) (node (lf 3408153) (lf 1044949469739319376) (lf 3408153) (lf 3408153))) (node (node (lf 1826967) (lf 123159127523406) (lf 1826967) (lf 1826967)) (node (lf 44535523106831) (lf 1044940128856637490) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484325) (lf 936856480001851428) (lf 16980484325) (lf 16980484325)) (lf 3342675))) (node (node (node (lf 10000343173) (lf 113259361976336) (lf 10000343173) (lf 10000343173)) (node (lf 837765199746654346) (lf 860280996443275272) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 119311307530389) (lf 114362027835472) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577896633) (lf 129754720993336) (lf 16577896633) (lf 16577896633))) (node (node (lf 11745222795) (lf 95668786282536) (lf 11745222795) (lf 11745222795)) (node (lf 1531963) (lf 91265840758820) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 114358336749576) (lf 794719) (lf 794719)) (node (lf 2105583) (lf 945857082992246840) (lf 2105583) (lf 2105583))) (node (node (lf 3959644179) (lf 8265096202707324796972) (lf 3959644179) (lf 3959644179)) (node (lf 1613893) (lf 1062942977796333610) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 7969876226739257507860) (lf 15503777959) (lf 15503777959)) (lf 3309867)) (node (node (lf 15100813469) (lf 123157516910646) (lf 15100813469) (lf 15100813469)) (node (lf 62128917192783) (lf 1062972119954849848) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040714415) (lf 1044953867785797668) (lf 16040714415) (lf 16040714415)) (lf 3490145))) (node (node (node (lf 13355901063) (lf 8264898035527627112476) (lf 13355901063) (lf 13355901063)) (node (lf 15906349229) (lf 909801897895477256) (lf 15906349229) (lf 15906349229)) (node (lf 65426781003847) (lf 1099000918718709842) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153056760913395896) (lf 118760409858116) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1204243) (lf 105564391079976) (lf 1204243) (lf 1204243)) (node (lf 9224227823600260169882) (lf 114362027737124) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1013431976446263456) (lf 7674692286165279014920) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 8657969249) (lf 7969930291925018607676) (lf 8657969249) (lf 8657969249))) (node (node (lf 10478164982626875818004) (lf 105564793733166) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 118211393151111) (lf 13959422032) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925227) (lf 11408850980) (lf 1925227) (lf 1925227)) (lf 3506497)) (node (node (lf 100617059377319) (lf 123159127523406) (lf 100617059377319) (lf 100617059377319)) (node (lf 16174948497) (lf 1004413780731969604) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011731837136) (lf 127554489745446) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3260781))) (node (node (node (lf 5033517067) (lf 119857237147676) (lf 5033517067) (lf 5033517067)) (node (lf 63225878437907) (lf 1098983321566609416) (lf 63225878437907) (lf 63225878437907)) (node (lf 6510288981) (lf 81372987424776) (lf 6510288981) (lf 6510288981)) (node (lf 16846250203) (lf 13959397456) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182981046450943836164) (lf 8265105207707556298792) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 139100906021021) (lf 1004400584578973734) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990891) (lf 9002956938666584981512) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 8707836088069808390212) (lf 3219847) (lf 3219847))) (node (node (lf 778273) (lf 138550948364346) (lf 778273) (lf 778273)) (node (lf 14698504331) (lf 15839518828) (lf 14698504331) (lf 14698504331)) (node (lf 68727060930661) (lf 15570108452) (lf 68727060930661) (lf 68727060930661)) (lf 3244363)) (node (node (lf 22542605918217) (lf 138553498501216) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410819158163) (lf 909835982755938374) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880275) (lf 111062083518506) (lf 16577880275) (lf 16577880275)) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 94567664025616) (lf 1138823) (lf 1138823)) (node (lf 32438747504683) (lf 9298167939321234718810) (lf 32438747504683) (lf 32438747504683)) (node (lf 51133264076869) (lf 111057050501194) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986896983) (lf 127555295051826) (lf 7986896983) (lf 7986896983))) (node (node (lf 1286277) (lf 9298113862040845713436) (lf 1286277) (lf 1286277)) (node (lf 9076653869361651925142) (lf 1004417076045676564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605909) (lf 8707610875103090622472) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153060609606975724) (lf 7969840217733447778360) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 3825377289) (lf 7822284272944942678060) (lf 3825377289) (lf 3825377289)) (node (lf 11806208975238779568160) (lf 11409285162) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892455) (lf 129752305074196) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 972892974407680082) (lf 3490077) (lf 3490077))) (node (node (lf 270365) (lf 131955623329876) (lf 270365) (lf 270365)) (node (lf 114912858300615) (lf 1099000916571226162) (lf 114912858300615) (lf 114912858300615)) (node (lf 1957999) (lf 1062957271447273508) (lf 1957999) (lf 1957999)) (lf 3277145))) (node (node (node (lf 13221666949) (lf 131951059927056) (lf 13221666949) (lf 13221666949)) (node (lf 1053944579064422538) (lf 14966390792) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 134704738771141) (lf 1062963868517261392) (lf 134704738771141) (lf 134704738771141)) (node (lf 17248985321) (lf 111063291478076) (lf 17248985321) (lf 17248985321))) (node (node (lf 13892968591) (lf 102265856147496) (lf 13892968591) (lf 13892968591)) (node (lf 103916399648939) (lf 778276) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843423) (lf 129751499767816) (lf 1843423) (lf 1843423)) (node (lf 2056431) (lf 1062950674377703480) (lf 2056431) (lf 2056431))) (node (node (lf 12550643867) (lf 9298140892434703007788) (lf 12550643867) (lf 12550643867)) (node (lf 1459221260487139332) (lf 14966734898) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 13282160193960349040680) (lf 945837291782946836) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3408175)) (node (node (lf 1008911880453062800) (lf 9298023806540972556346) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1513271053890756686) (lf 891816086688284732) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084153425) (lf 1099008059235991588) (lf 70926084153425) (lf 70926084153425)) (lf 3195235))) (node (node (node (lf 2751602697) (lf 7822194192156302082076) (lf 2751602697) (lf 2751602697)) (node (lf 11142328850567594819598) (lf 945860934235734024) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311441649815) (lf 1062968272133914712) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056315) (lf 134153572876356) (lf 2056315) (lf 2056315))) (node (node (lf 10134659219) (lf 117659019165736) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311931) (lf 122609640030244) (lf 68723839311931) (lf 68723839311931)) (node (lf 843877) (lf 9002857859474782650376) (lf 843877) (lf 843877)) (node (lf 17249050865) (lf 9002947960054632546364) (lf 17249050865) (lf 17249050865))) (node (node (lf 10478164998020239958036) (lf 138550143057966) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 126457663250566) (lf 14966997074) (lf 126457663250566) (lf 126457663250566)) (node (lf 16040960235) (lf 936842186350477348) (lf 16040960235) (lf 16040960235)) (lf 3195205)) (node (node (lf 127005875314855) (lf 119860995244116) (lf 127005875314855) (lf 127005875314855)) (node (lf 50033618231379) (lf 945863680263340100) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986913395) (lf 7674674288259443916838) (lf 7986913395) (lf 7986913395)) (lf 3457393))) (node (node (node (lf 1663115) (lf 102265050841116) (lf 1663115) (lf 1663115)) (node (lf 133603213631667) (lf 122605478903828) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101272277) (lf 765686706262540296) (lf 15101272277) (lf 15101272277)) (node (lf 2072701) (lf 118761349382226) (lf 2072701) (lf 2072701))) (node (node (lf 954848892909928580) (lf 95669054717996) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 139100905906333) (lf 1004410480183771174) (lf 139100905906333) (lf 139100905906333)) (node (lf 7852597349) (lf 9003074032256896827400) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 9003056050843736145988) (lf 3178761) (lf 3178761))) (node (node (lf 778255) (lf 123158187999296) (lf 778255) (lf 778255)) (node (lf 15906513099) (lf 1004403883919212594) (lf 15906513099) (lf 15906513099)) (node (lf 13429788193594314407980) (lf 846777889042399268) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3490127)) (node (node (lf 57727112241161) (lf 9298113889528636407886) (lf 57727112241161) (lf 57727112241161)) (node (lf 1089990970954121427) (lf 945864779774967878) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16309182643) (lf 11409260586) (lf 16309182643) (lf 16309182643)) (lf 3539325)))) (node (node (node (node (lf 1089541) (lf 105562780467216) (lf 1089541) (lf 1089541)) (node (lf 58827831894059) (lf 127556167467103) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933972254741) (lf 1062960569982378058) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023607) (lf 107764488110136) (lf 2023607) (lf 2023607))) (node (node (lf 1171471) (lf 8855446047466539712540) (lf 1171471) (lf 1171471)) (node (lf 4362543159) (lf 1004421474092253204) (lf 4362543159) (lf 4362543159)) (node (lf 53332555767837) (lf 7231889363602151653384) (lf 53332555767837) (lf 53332555767837)) (node (lf 1139548161054703804) (lf 9002857885863061717048) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10330573015638220111880) (lf 117659287601196) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 11806492703664705568800) (lf 891806191083634730) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040927463) (lf 7969822183543728963604) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 9003074076237361938520) (lf 3490079) (lf 3490079))) (node (node (lf 270353) (lf 131956025983066) (lf 270353) (lf 270353)) (node (lf 131405532717255) (lf 1004411580903374904) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194347) (lf 945870276460675108) (lf 16175194347) (lf 16175194347)) (lf 3244381))) (node (node (node (lf 4765048839) (lf 9298113855443775946768) (lf 4765048839) (lf 4765048839)) (node (lf 59927477723179) (lf 1004403881100640264) (lf 59927477723179) (lf 59927477723179)) (node (lf 1098997070630109380) (lf 972892974609006674) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16443580601) (lf 12617220156) (lf 16443580601) (lf 16443580601))) (node (node (lf 1225023081257508878) (lf 116559507521576) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 138001394393259) (lf 101161445556260) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843297) (lf 9002812823478508863496) (lf 1843297) (lf 1843297)) (node (lf 2023647) (lf 7969876248729490063420) (lf 2023647) (lf 2023647))) (node (node (lf 12550627467) (lf 1425454) (lf 12550627467) (lf 12550627467)) (node (lf 125358554259588) (lf 12819333180) (lf 125358554259588) (lf 125358554259588)) (node (lf 16175145191) (lf 9002983966861419020308) (lf 16175145191) (lf 16175145191)) (lf 3359035)) (node (node (lf 1315106069726666756) (lf 116561118134336) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1513271053890756624) (lf 103360469106748) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 132507192107241) (lf 101166210285606) (lf 132507192107241) (lf 132507192107241)) (lf 3178857))) (node (node (node (lf 756683911430455428) (lf 95667980976156) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384938639) (lf 972852292678778888) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191327264458147414166) (lf 127550328922204) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255332411) (lf 127556637229126) (lf 8255332411) (lf 8255332411))) (node (node (lf 12013723795) (lf 138549740404776) (lf 12013723795) (lf 12013723795)) (node (lf 35738221912093) (lf 14966030372) (lf 35738221912093) (lf 35738221912093)) (node (lf 942183) (lf 9002893888271801679880) (lf 942183) (lf 942183)) (node (lf 2105569) (lf 1044938474623041596) (lf 2105569) (lf 2105569))) (node (node (lf 10805813397) (lf 1490998) (lf 10805813397) (lf 10805813397)) (node (lf 58829979639883) (lf 1564764) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 12616957988) (lf 16040943819) (lf 16040943819)) (lf 3342661)) (node (node (lf 127005338427527) (lf 119861129461846) (lf 127005338427527) (lf 127005338427527)) (node (lf 12470404365078758055954) (lf 107758515617860) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 7986896947) (lf 936839988132839462) (lf 7986896947) (lf 7986896947)) (lf 3178869))) (node (node (node (lf 13624500363) (lf 9298023790048298139676) (lf 13624500363) (lf 13624500363)) (node (lf 133053122240658) (lf 14966489108) (lf 133053122240658) (lf 133053122240658)) (node (lf 104576584825608357357895706) (lf 846751500763168776) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366109) (lf 14496268376) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 116558702747780) (lf 1409068) (lf 116558702747780) (lf 116558702747780)) (node (lf 9298023808194401632412) (lf 936839988334166054) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7315693637) (lf 93468420816916) (lf 7315693637) (lf 7315693637)) (node (lf 3375377) (lf 7969930299621600002122) (lf 3375377) (lf 3375377))) (node (node (lf 1319055) (lf 1736788) (lf 1319055) (lf 1319055)) (node (lf 1941707) (lf 891810589130145842) (lf 1941707) (lf 1941707)) (node (lf 16175177963) (lf 972878680487821348) (lf 16175177963) (lf 16175177963)) (lf 3260753)) (node (node (lf 57728185999369) (lf 9298140911126400680014) (lf 57728185999369) (lf 57728185999369)) (node (lf 1089990970954113170) (lf 1044943972181205062) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1675407238955417684) (lf 8707691958588081111082) (lf 1675407238955417684) (lf 1675407238955417684)) (lf 3539327))))) (node (node (node (node (node (lf 90119) (lf 9297861653864642740240) (lf 90119) (lf 90119)) (node (lf 101166412513416) (lf 8855419056655101018196) (lf 101166412513416) (lf 101166412513416)) (node (lf 48933972369429) (lf 936859785985917002) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662549) (lf 7674755355251759988778) (lf 16443662549) (lf 16443662549))) (node (node (lf 1286283) (lf 123155772080156) (lf 1286283) (lf 1286283)) (node (lf 101717107957927) (lf 1004410478975811604) (lf 101717107957927) (lf 101717107957927)) (node (lf 999919527894007962) (lf 1062924286098178056) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 139105067245805) (lf 15838576732) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14429642899) (lf 131952938975276) (lf 14429642899) (lf 14429642899)) (node (lf 516151) (lf 122606687322150) (lf 516151) (lf 516151)) (node (lf 15906709733) (lf 108861583835156) (lf 15906709733) (lf 15906709733)) (node (lf 3277077) (lf 972891874896052304) (lf 3277077) (lf 3277077))) (node (node (lf 1564827) (lf 2064508) (lf 1564827) (lf 1564827)) (node (lf 129756332376260) (lf 972882534818578482) (lf 129756332376260) (lf 129756332376260)) (node (lf 16980517101) (lf 972880879511109668) (lf 16980517101) (lf 16980517101)) (lf 3227987))) (node (node (node (lf 4630683653) (lf 100065222246416) (lf 4630683653) (lf 4630683653)) (node (lf 102816082649227) (lf 74773166325768) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135043605) (lf 945870277333106768) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 118759604551736) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956871) (lf 7084324435803647606824) (lf 9731956871) (lf 9731956871)) (node (lf 12416639145) (lf 1062972117538930708) (lf 12416639145) (lf 12416639145)) (node (lf 12839492374438441861148) (lf 107761266884616) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 115457138689183988937637950) (lf 936849883737489464) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269787) (lf 8265069181109560524844) (lf 1269787) (lf 1269787)) (node (lf 9445602264933595545760) (lf 93464864456746) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040911015) (lf 7969840197942238478356) (lf 16040911015) (lf 16040911015)) (lf 3309861)) (node (node (lf 6510092321) (lf 7822257256844736544822) (lf 6510092321) (lf 6510092321)) (node (lf 8781650092566125265038) (lf 1004418177973239864) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943791) (lf 1098992666072973348) (lf 16040943791) (lf 16040943791)) (lf 3408225))) (node (node (node (lf 11208351879) (lf 92369446043676) (lf 11208351879) (lf 11208351879)) (node (lf 12684992683) (lf 891787499385962504) (lf 12684992683) (lf 12684992683)) (node (lf 1098997070629994644) (lf 1044950569250971730) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 15638143161) (lf 111063828348996) (lf 15638143161) (lf 15638143161))) (node (node (lf 14026940553) (lf 100066832859176) (lf 14026940553) (lf 14026940553)) (node (lf 9224227824150620029098) (lf 122608834625572) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471083827036192) (lf 8560117987306438590472) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658067569) (lf 891816086486958140) (lf 8658067569) (lf 8658067569))) (node (node (lf 51129237069845) (lf 138550143057966) (lf 51129237069845) (lf 51129237069845)) (node (lf 1468229559387742214) (lf 14966898758) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 15638241449) (lf 972868784883023908) (lf 15638241449) (lf 15638241449)) (lf 3408193)) (node (node (lf 30239724199943) (lf 116562057658446) (lf 30239724199943) (lf 30239724199943)) (node (lf 132505178595473) (lf 1004411581708681284) (lf 132505178595473) (lf 132505178595473)) (node (lf 9445818464107210014928) (lf 114360350015526) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3178861))) (node (node (node (lf 92368641532036) (lf 113260167282716) (lf 92368641532036) (lf 92368641532036)) (node (lf 8781505959233624260750) (lf 1062954524547579912) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332287348821) (lf 1099008064269221996) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980598971) (lf 129755928952906) (lf 16980598971) (lf 16980598971))) (node (node (lf 7748434236364146507923) (lf 8265096200508301541416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115557187741) (lf 1004396186532397094) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990885) (lf 9002947931467330224136) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 945863680062013508) (lf 3162371) (lf 3162371))) (node (node (lf 270363) (lf 113262180548666) (lf 270363) (lf 270363)) (node (lf 12175328519692063694858) (lf 15571083368) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 9224444023324234301610) (lf 14093533220) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342663)) (node (node (lf 1035927981531652230) (lf 131956025983066) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 133605092925651) (lf 1098986074036666436) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846332147) (lf 103365502009386) (lf 16846332147) (lf 16846332147)) (lf 3342709)))) (node (node (node (node (lf 1106053) (lf 7822176171160722800656) (lf 1106053) (lf 1106053)) (node (lf 1044936279962468488) (lf 8855446079352376918102) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327135158341) (lf 972888583004946506) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443547861) (lf 107764085456946) (lf 16443547861) (lf 16443547861))) (node (node (lf 1187973) (lf 8265069172313467502620) (lf 1187973) (lf 1187973)) (node (lf 100617327796375) (lf 1004413777510744084) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555817045) (lf 7674593206973476683784) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224719037) (lf 134156257230956) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 963870385950048390) (lf 7822239236948668891180) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564855) (lf 1062972118746890278) (lf 1564855) (lf 1564855)) (node (lf 15906676933) (lf 118757188632596) (lf 15906676933) (lf 15906676933)) (node (lf 3424537) (lf 1062963868517236816) (lf 3424537) (lf 3424537))) (node (node (lf 1564815) (lf 138552290541646) (lf 1564815) (lf 1564815)) (node (lf 61028197556295) (lf 1044932977064927282) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906676909) (lf 945863679390810148) (lf 15906676909) (lf 15906676909)) (lf 3424599))) (node (node (node (lf 13221568645) (lf 116557896908816) (lf 13221568645) (lf 13221568645)) (node (lf 1053944579064430763) (lf 9127321608) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 134704470319301) (lf 114355585384528) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577798361) (lf 134152767569976) (lf 16577798361) (lf 16577798361))) (node (node (lf 13892706443) (lf 95668786282536) (lf 13892706443) (lf 13892706443)) (node (lf 33539064487979) (lf 122606686879780) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 118756383326216) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 9002956965054864048184) (lf 2105567) (lf 2105567))) (node (node (lf 6107389979) (lf 9298113870836938735660) (lf 6107389979) (lf 6107389979)) (node (lf 178127595274309) (lf 1098983323848310826) (lf 178127595274309) (lf 178127595274309)) (node (lf 9076870068535266164902) (lf 8707745989688981749780) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375405)) (node (node (lf 12953329809) (lf 131953610063926) (lf 12953329809) (lf 12953329809)) (node (lf 53331750412305) (lf 1099000916973879352) (lf 53331750412305) (lf 53331750412305)) (node (lf 8855513644349823500462) (lf 134148203970596) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3514795))) (node (node (node (lf 13356032135) (lf 9297915703657241051164) (lf 13356032135) (lf 13356032135)) (node (lf 129754989961386) (lf 1004413776705437704) (lf 129754989961386) (lf 129754989961386)) (node (lf 47834326425623) (lf 118753631895640) (lf 47834326425623) (lf 47834326425623)) (node (lf 1108019664322756792) (lf 13154091076) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 3422724115) (lf 7822284270745919422504) (lf 3422724115) (lf 3422724115)) (node (lf 1548349) (lf 114355585286180) (lf 1548349) (lf 1548349)) (node (lf 1153045214564909216) (lf 7969840191345168711688) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8657969217) (lf 936852082760745020) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663781805736280084) (lf 116559910174766) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127007486173319) (lf 14966980688) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315742795) (lf 828755793682972708) (lf 7315742795) (lf 7315742795)) (lf 3522881)) (node (node (lf 96218610196615) (lf 131955220676686) (lf 96218610196615) (lf 96218610196615)) (node (lf 132506252353681) (lf 936856487451033668) (lf 132506252353681) (lf 132506252353681)) (node (lf 1153054011731804368) (lf 129753513033766) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3342701))) (node (node (node (lf 1171595) (lf 131951865233436) (lf 1171595) (lf 1171595)) (node (lf 1378164161762451474) (lf 1099000913752653832) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 1549291054346977364) (lf 7674512142180183867400) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16846250171) (lf 127557308317776) (lf 16846250171) (lf 16846250171))) (node (node (lf 117108525670547) (lf 8855419032465845207080) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115557073053) (lf 1004403883113906214) (lf 106115557073053) (lf 106115557073053)) (node (lf 133056612319460) (lf 972852292477452296) (lf 133056612319460) (lf 133056612319460)) (node (lf 3285391) (lf 9002983993249698086980) (lf 3285391) (lf 3285391))) (node (node (lf 221207) (lf 1572928) (lf 221207) (lf 221207)) (node (lf 129207314800843) (lf 16376127604) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930605) (lf 15838576676) (lf 68727060930605) (lf 68727060930605)) (lf 3260747)) (node (node (lf 57727112241189) (lf 138554572243056) (lf 57727112241189) (lf 57727112241189)) (node (lf 133604958691475) (lf 1004413780866187334) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577880243) (lf 114360618450986) (lf 16577880243) (lf 16577880243)) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 94567664025616) (lf 1204359) (lf 1204359)) (node (lf 25841543503883) (lf 9298239996915272777818) (lf 25841543503883) (lf 25841543503883)) (node (lf 64327672078421) (lf 122609103241290) (lf 64327672078421) (lf 64327672078421)) (node (lf 2023667) (lf 129754318340146) (lf 2023667) (lf 2023667))) (node (node (lf 1417349) (lf 8265123215508996046876) (lf 1417349) (lf 1417349)) (node (lf 9076653869361651826838) (lf 945837291984273428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398294557) (lf 93467615510536) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345131196) (lf 846777891189915704) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5972860937) (lf 9298023798844391161900) (lf 5972860937) (lf 5972860937)) (node (lf 11806492703664705601592) (lf 860288695306485802) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274567) (lf 134150351650836) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 9002984000946279481426) (lf 3522845) (lf 3522845))) (node (node (lf 2214830097) (lf 138552693194836) (lf 2214830097) (lf 2214830097)) (node (lf 114912858300559) (lf 882806688410271800) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211023) (lf 1098986069003108388) (lf 7584211023) (lf 7584211023)) (lf 3359067))) (node (node (node (lf 1105927) (lf 138548129792016) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 1004400582565707784) (lf 1417261) (lf 1417261)) (node (lf 119311307415701) (lf 1062972121565462608) (lf 119311307415701) (lf 119311307415701)) (node (lf 17248985305) (lf 114361826410556) (lf 17248985305) (lf 17248985305))) (node (node (lf 7600842263877932630150) (lf 105564391079976) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916399648923) (lf 1826852) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827035) (lf 134149546344456) (lf 1827035) (lf 1827035)) (node (lf 2056415) (lf 1098979471933538360) (lf 2056415) (lf 2056415))) (node (node (lf 14698127515) (lf 9298167914032467279916) (lf 14698127515) (lf 14698127515)) (node (lf 1459221260487139332) (lf 12348547128) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 1621353597059760168) (lf 9002956945263654748180) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3506479)) (node (node (lf 1315106069726691365) (lf 116560715481146) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 1513262256791076880) (lf 1004413780195098684) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 13577380161132323242088) (lf 93469628776486) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3228003))) (node (node (node (lf 9740061023700435124228) (lf 8043555121041219354652) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 96218744414351) (lf 945830694914506760) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211661586583) (lf 1062968266563772504) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615731) (lf 114362497499206) (lf 8389615731) (lf 8389615731))) (node (node (lf 10403094675) (lf 119858042454056) (lf 10403094675) (lf 10403094675)) (node (lf 33539064438813) (lf 118753631862820) (lf 33539064438813) (lf 33539064438813)) (node (lf 876645) (lf 7748515291257270468616) (lf 876645) (lf 876645)) (node (lf 17249050849) (lf 972880879779774524) (lf 17249050849) (lf 17249050849))) (node (node (lf 10537361557) (lf 8265123225404600696878) (lf 10537361557) (lf 10537361557)) (node (lf 126458200121478) (lf 14497079384) (lf 126458200121478) (lf 126458200121478)) (node (lf 16846266603) (lf 1044928579017981988) (lf 16846266603) (lf 16846266603)) (lf 3227973)) (node (node (lf 127004935774343) (lf 123159530176596) (lf 127004935774343) (lf 127004935774343)) (node (lf 63227757764691) (lf 1004418178778546244) (lf 63227757764691) (lf 63227757764691)) (node (lf 8255348851) (lf 8560118003799113007142) (lf 8255348851) (lf 8255348851)) (lf 3482023))) (node (node (node (lf 11476787339) (lf 9297996768450533867548) (lf 11476787339) (lf 11476787339)) (node (lf 133603213598867) (lf 860280997248581652) (lf 133603213598867) (lf 133603213598867)) (node (lf 123159866687700) (lf 9127100424) (lf 123159866687700) (lf 123159866687700)) (node (lf 70926889558125) (lf 14093615186) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 116558702747794) (lf 100067101294636) (lf 116558702747794) (lf 116558702747794)) (node (lf 864795044787617948) (lf 1004411579695415334) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7047258181) (lf 9932406804) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 9003074065242245660740) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614215221262) (lf 131954281152576) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1712331) (lf 882810542271004722) (lf 1712331) (lf 1712331)) (node (lf 13429788191944845590572) (lf 891813885987192868) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3178833)) (node (node (lf 31338833158153) (lf 8265105228598277226574) (lf 31338833158153) (lf 31338833158153)) (node (lf 981902380739747986) (lf 1004418178912763974) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9224480056519836713138) (lf 127554758180906) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3359103)))) (node (node (node (node (lf 1409359877) (lf 1179664) (lf 1409359877) (lf 1409359877)) (node (lf 10994736881380184383498) (lf 860268901815189512) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 64327403610133) (lf 1062972121162809418) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880279) (lf 108863999754296) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154255887) (lf 9298167905236374257692) (lf 3154255887) (lf 3154255887)) (node (lf 3825655849) (lf 81370236551188) (lf 3825655849) (lf 3825655849)) (node (lf 68725987057693) (lf 8707628889501600137224) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609204256956) (lf 7748515317645549535288) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 10330573028833030750228) (lf 119858310889516) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 106115557171361) (lf 1004413778987139114) (lf 106115557171361) (lf 106115557171361)) (node (lf 16577798375) (lf 828743701471100948) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 9003074085033454960744) (lf 3178789) (lf 3178789))) (node (node (lf 532513) (lf 138553095848026) (lf 532513) (lf 532513)) (node (lf 131405532684431) (lf 909832140437930040) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194343) (lf 972891874627551268) (lf 16175194343) (lf 16175194343)) (lf 3277149))) (node (node (node (lf 9597689991) (lf 8265123208911926280208) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723173) (lf 882810539452432392) (lf 59927477723173) (lf 59927477723173)) (node (lf 972894631594852500) (lf 1004421478253002834) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16443449529) (lf 127555966140476) (lf 16443449529) (lf 16443449529))) (node (node (lf 10035389081661512728584) (lf 119858042454056) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 138001394393243) (lf 122607894986788) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555800657) (lf 6936804508817045258248) (lf 53332555800657) (lf 53332555800657)) (node (lf 2023615) (lf 8707746011679214305340) (lf 2023615) (lf 2023615))) (node (node (lf 14698111115) (lf 116559910174766) (lf 14698111115) (lf 14698111115)) (node (lf 1630279) (lf 13154902084) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 9003074038853966594068) (lf 132506789404841) (lf 132506789404841)) (lf 3391803)) (node (node (lf 1368103) (lf 117660629778496) (lf 1368103) (lf 1368103)) (node (lf 15101206735) (lf 1062952873400983612) (lf 15101206735) (lf 15101206735)) (node (lf 132507192107217) (lf 103365233573926) (lf 132507192107217) (lf 132507192107217)) (lf 3211625))) (node (node (node (lf 79174032212100) (lf 100066027552796) (lf 79174032212100) (lf 79174032212100)) (node (lf 855780147877691534) (lf 1004421473286946824) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798002144061571222) (lf 129749620613212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255135803) (lf 129755660517446) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161207443) (lf 7822347321140702724136) (lf 14161207443) (lf 14161207443)) (node (lf 68723839311917) (lf 127550328922148) (lf 68723839311917) (lf 68723839311917)) (node (lf 942187) (lf 7969930263337716285448) (lf 942187) (lf 942187)) (node (lf 2105537) (lf 8707908141265799938108) (lf 2105537) (lf 2105537))) (node (node (lf 103914654638229) (lf 116560447045686) (lf 103914654638229) (lf 103914654638229)) (node (lf 1486246157188972619) (lf 778332) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16040943787) (lf 13153894436) (lf 16040943787) (lf 16040943787)) (lf 3162439)) (node (node (lf 819750800968704134) (lf 123159664394326) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12470512451469814947858) (lf 122608700588100) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 8255332435) (lf 8560226090190170095654) (lf 8255332435) (lf 8255332435)) (lf 3195253))) (node (node (node (lf 10537279627) (lf 113260167282716) (lf 10537279627) (lf 10537279627)) (node (lf 133053390676114) (lf 860285395295158292) (lf 133053390676114) (lf 133053390676114)) (node (lf 138003407855819) (lf 882780298319003656) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366077) (lf 127557845188696) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1237015) (lf 116559775957036) (lf 1237015) (lf 1237015)) (node (lf 1135011022429847708) (lf 1004417077253636134) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7315693605) (lf 97866467393556) (lf 7315693605) (lf 7315693605)) (node (lf 3457297) (lf 7969939310119389642832) (lf 3457297) (lf 3457297))) (node (node (lf 1564833) (lf 1753174) (lf 1564833) (lf 1564833)) (node (lf 15906513093) (lf 1004411580500721714) (lf 15906513093) (lf 15906513093)) (node (lf 16980484331) (lf 1044936275599491108) (lf 16980484331) (lf 16980484331)) (lf 3293521)) (node (node (lf 101716168335497) (lf 9298167932724164952142) (lf 101716168335497) (lf 101716168335497)) (node (lf 1744981) (lf 1062958376529264710) (lf 1744981) (lf 1744981)) (node (lf 1675403390463279188) (lf 7231970447087142141994) (lf 1675403390463279188) (lf 1675403390463279188)) (lf 85771570872336))))))
set_option maxRecDepth 524288 in
private def p31514 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x142c7a4426186220982133c31104cd0ea625d83a8890b12dc24243a389760e8a1d0c4bb07410e9e25d83a685270c3c1494297861e0a5a14cc30f05310b3618682cc858f0c3416342c5861a0b12231c4b908c5118625c846088bf12e422f4291861e0a4214ac30f0529116e25c845a88bb12e422e432586160c92193c30b064d0c8e18583229e6b168479a448d896e1232244c4b70911121e25b8486891712dc24544cd896a1332265c4b50995134625a84d0a00306ac8004f7789723dda7c3c30f1f0d41ce2849060a0e3168c2e74ff7819e09bc7fb80eca0df032c02381e2a0db047c835c7a90e1f1fac387506981b603ea833c05519691c6e38d8176a0cb009c19a5063808e064a830c5a30b91417e02a8ca2a0bb17fc19a905b8eb61f9282cc1ab0651415e38487e4a0ab14ac291864a84bb1b1412e8192a0a7013c2968358a0a302c4056801a9a673f6c8214d2d895a1b442614d2b9a5a101420f841b1a5534b66998413081e34b2699cd33084e3b92827d04f05420a74463504f93520a7c466504d862202a47b5504b8252053a38bc7510e2d40ee0d3903a88f704bc32f83d508f5412633382c6898f12b42635047805e0cf2822c59f0b3a13ba821c4ad033612742614d319a623bbc2038ee8a0831aac3598694a07b17d481e503f9caa345c2088e7aa07b03941fc503b895a1b442618fc506350b2618682c8a073036c1fd5037802e017281ac04303c940ce25b84b907e940c629585270d8940be06d83f899d7199c1644ce999d233ac2038cee99d310642068ce89f731b547dc502d8f861be63d186f8a05700b40314fc98a420d523e9c52303c10c1e04f83070b321b341d98fc90b761cce3e9873284ab027c12a42cb861a0b2a814c30d0cce0b2a813c56500fa08ca132c31104c9409618581ab0645408e27b8536a043098480fc5ab0b4e13ba195c6e50655407627b8334a037340465181171c4d406635986a90ca11bce18685e70bd60b3210fc5530de6087a80bc30d0bce17ac163421f80da087a19bc4fd066d1d6e3d1875a8e131e8c38450158a061e0c3f687dd0bfd33ce3ae870b8e861c2a66ccceb19e6103c66c501389d213ac3394f378a5a3cda808c5070a463f62807c6e507961342806c6d90d35402e1d981a52013027c803c7ab0dff1f5c37f80bca00b1b940d98328a0071664184809f04a540061798fff8db20ca27fec4ad0d9a0ecc2624ffb835e0ca27fcc4fd06653e9627d80211f493d3e27d8f4e9fef1cec3824ff59fb21b4c3624ff3897612e41ac4fd583623f52269c6e509a53fc631886430d891cee3f6873a9fdf341408b8e4c89a712d40d984d29fdb3fb428184ff1ded3fb66ca84fb1b2d3fae6af81ed1b813fa607283fc9fcf1bdc3aa4fc186063f027f2c02306653f8e02480b506b13f8625c8f3d003604c40c94fdf8ff21cca7eec11719ee07b467d4fdb8f4e1c4e3f987129fb3198c33084ee9faf06bc7eac0a901953f4e6b28dc703da32b27e8c55d0b5d3f3e18586df054a0caa7e6c1ed1b493f2e185832a9f9316640e08254874b12ec05a83a49f8f12b40d38fc1098a3f163a687ad8f5e1eb27e1c1af01953f060d3831c9f7f00c47ad801a9f7b197c09782b09f770c343378fb98b3a1b12267c4b5099d3ede25b830d0ce21b127dac60d0d313ece2fa80e504f93e562708f950aed3ec621380cf01d93ebe27c81ba9f5b146c01e83469f57015c39086f78fde1bda7d4c0c700c13e9e2d185cc9f4b08fc0de4fa380623e860b180f28ca71ef429b464f8ca61aac3274f9f8daa1a527cec7cb0e453e6e33286949f3307ec0dc4f978dd21d4a7cac7c70fda1eca7c9c67d084a18027c8c09b02ae05740c94f8f808200fc0078f8b0576064a7c6c7570f971fa43e54f8b82c2031404d4f898cfe1802377c6ef0fc618027c3c627021a0a523b4c7690fda1d4a7c2c0150022017a7c1c01500223e06063805e9eff14040138427066d3df62e185bd0d893dee20980d101d93de628181bc9eef189c086845e9eeb03b439287078fa21c1a7b9c6290c6a1b127b8c3c11edf16842e64f6d82fa05ec13286bb052d3dae2d1826481fb199424440f781fa004c07b406780e6026a032c067001e01927b4c4b509a53d9e31786410d893d9629182011ec70a2c2bcc04b03c915d62bc84d70ae917467ad80f28b97172c35685d09ec3153c2bb4f5f89de16bc2f386c49ebb00147ab4f5b81ae03540c94f598e761fb43ee43a58b5a0e92131c31104c51a7e25d85ad07511a7634e86a90d3d3d2e0018f4a9eaf176c1374f5589760e923e9c7f90fa51d7e3f687688dd31ba43af4f538ebe1fb43de4d538aa2153c6a94f518ec21daa7a7c67f0aed3d3604d801901e51e2637787888f7f000428b83448ddb1bb43df47618dda1d827a5c54f06c51cb63b687e90f0d1bce1b186f30e591dc63b487ed0f8d097e188825e8de71bcc3b84f49886e0cf2395c7ed0e553d1e36486cd0ae13d1628c85369e87036c21680fa9e831eac79fc7d70dfd3cf6083810b00353cee084810500350ca618583289e73199409b84889e6f013c0f24f35896e0f041b483a486370c0c18d4f3381b209f2798c05900b6006a797c0d91e5b17ac13e4f2b884210247574f2989d609d40f34f279c8216cc71f4f25808e012c0c94f23806203ea790c23d047e353218cc1a70631) (ReplayFast.packedGroup 6 0x16b405a83a6a13b0acc8be831a8cbf0854168865f025e4274159917d8e7e1d1a8bdc0730e6145068a083328e63156c11842438b320b4410a82430e5e1cc47ef874b04a605ac851511985da44628bcc1a7213911f632f847ca2ef085416882430e5e1cc47ef874b04a61a8418d5175826a33aa8a7c65f229d448e36681a5224545ce015809aa2e30f9422f516ba2d604ec13c51618b5a45828b5cfb322d609ea8b7c563046545b632c8684a2d717cc2445169805a017a148c105052104c609880ef02ca026417c516781b209e28b2c10d08c1458e1fe844486db0db41f286b30911458605a8264a29f0854801914f05650db61f2848708be0db479e515f874a409c841515d86da04fc245515b805a017c8aac01701e51c361b4915482971c340a551598ade3f1a8abc13b0325455635486ad22a7122c8a8c1851ea91c5e38b8150a29f1cfc39a514d8062019a8a5c031013545260c2848a8f671bb43d95145839a098412f86bb2289451e0e68265228b062c14b514387ca3dda158c52d009e0d5a096c12d05611fd617287f4a10702d484151418a6e44fe3768754a27b02d41e8513b8d721a6a888c46d1a593b6e18691109d7b00b480e801a9a4f3b6c69384271d7941f683e84c2a2730614065513785ba44a289ac70f0e920c7288ac5651ea9410e0cd846d01d64454821513388760cf284ac1a7212944c606c80f8a25f338c64081ef191d0536075814ca25b1b940d984d0a257015405f51298636054438ac7150e99449e05080bca24b435c19a51238b2e44860508fc6a23f39c411f8d64a1f71b5c85b47f58fea0884194817902fa43ea0ecc1d904e6006a88ec6e31ff53f860458fe0a1ef04a487b4133826204cc00d511b8272064a87bc2db21ed3ffe0d78ffea23304d48145117826203bc0b25115a0d60492889c6ab0d661a6a888c66b0592443e2f786c4a21b166c129510b8a6e44263768720a20f1d343d684c6a20b011402f51038ac608d2880c09f0b323f1a87fc2e10d960c6a866d0fd05b6433287ec49f0d9213123fac2210d521ab416581850fe943ee3fa90f98d6a0b2a87bc65b056543d637084d0a1e7156c11750e98b4602a42e790e9019543c6288833ca1df1b8485b50ed8dc6173a875c31b0d0a1f443a350e984063daa873c21505653cd679a8369016602bc24383ed0035423684685b8a1cb131c8358122a1c706fc10550e18dae423a86fc25f04ca169c11950dd8a0a436e01490d9865e06ec86bc7290eb9435604f8215017a400c869cfdf0df943461118566a19f3cec14b408d893e023237fc671091902360cd83b31ffa426c3d581710dfd0206046808100354336094849f2197066c84c50c987664252863c6e1211d431618d90a10179430633590c0a187029c06550c1827209dc16647f58442098a38bc7170fe911f6097847ca17f010c0f150bd8b4202ac7b8837d1ea942ee11d8db6a173148c0f150b7835a134285ac137091542ce1f28484a16304ac24c865908f942be3498446a137066c84d50ad86d242ae0a08671091542a6075814ea14f1aec23050a58332428e367831aa1431c043a6509f8152098a122c31b048a1cc43a5509d8da20c6a84dcffd21333f6c0a850978152421284ac6d10636424e7e284c4a0b7416c30150918cca122a3edc74f0fb5423e0d883cb09a11c36389870ca11b421c26347118e221d32845c02b2113407403050878f5a1f62842c5a304c5420e2d68262a1030f2c7b4507f8f121d6283ec7d10f4d41ee7fe8f41017d41e60fa8d6c86570c2c195507786661d6c38c502183563f2a80ec03f0082064a006c00d0e31403e0bb87b89f8f02f42dc87038e061f6a7dcc5a1074d3ed600a805c9f63140482e4fa98b42171a7c9c0a1017d3e462c58f709f1f357c2808d709f17103c6824f798b4609823a0c7410f613db607285f504fd34c6007801701f5194e280865284bb0c4412e47fd80623e423fdc0151f1d1fe618890208fef34ac69847f389f63e4a3f8c3031f8d11ee257847a8fdf008c80e47ed8cc63ee210fc06d043d095618482548fd712d480747e98dc617323f1c17f1ed91f5e0128f788f5f00ac7c547a3804e3ec23bac02b1f511d463698fb4863b0c0c18e42538612094a262c4ad09890c661818318862f0c0c18b431586060c5223ec4af08f91d3e3a8874e8e831d443a047398ea21ce2381c7510e0505de3d781768e2b1ebc38a47438f5e1dd2380c7af0e011c463d787108e531d0c39446fb8e861bea006c7a300191e863d187a08eff1e8c3bf478b8f461e2a3eac7d70fa91cc63eb87308f1f1fac3c747d18fe61fc239fc7f30e7d1ede3fc87b68de31fe437847978ff21e5a39ec7f90e791eee3e887e28f3f1f443cf47958fa21e523cec7e90f391dee3f4877a8edb1fa43b647938fde1e4a3bcc7ef0ef11c763f6871c8dcf1fb437347838fda1e0a353c7fd0d4d1ee63fd86a68f6f1fdc35344e18f7213823dac7b709c11ece3da84e08e3b1ecc27047198f7613820bbc71d02ed1bc638c8176801b1bc400646eb8dd60032373c6e700190ac618282b085670c141594451896211421c9c4b30725130e25684c2898312b42604d2d834e34b2824c30d209103f625b80fc865706cc1954ceb861a33aa7fec1a51ff93f063688fc09fd317d47f45075835a133a7dec3051f793dae1888f6a9e93)) (q (ReplayFast.packedGroup 6 0x19f42f18c39184a1444217833c948b29541b147cf86c60dec1c083850f7e1d9c5598a1f09f22ba490e8bff17e22fac2d9854f0ae61f3c39481b903d207ec8de8a44947f287c5598ae903d207ec51f4bc38a2e299e2d985348f7f1efc1b14a5184762c4a525c057205a14d23dfc32d0f7e2aca516c5170a6d0d8e59f83630ece2acc50f84f9145a07ec8db8f4a945b0d8c3b38ab3143e13e45748a2d037207a451fd1bd146128b65598a1f09f247ba1b1c76715d22cfc1b191bd03d22acc50f84f923e10d8e3b38b3f15d208dc90c8ab3143e13e490e83330ea61d7c51f8a45145a08ec533837d0706292c528806d0aa60e241b14a3f8eba1ca43b38ab3143e07ec7d74767956600a43b38b3f156600a43dfcae9070a0dec9168a5a8ecf2acc0108029143e13e457487bf17861d9c39481b703d246f41c28a3e97872ba450f8ab3004248bc0148001243a0e145e1837d07062f248998bce8f7f2ba450f8ab3004248bc01484f90f7e46f40f481b70e421bb47a48a5a8f7f2acc0108029143e2ba490e8a3f148a299c1c0837b14a21efc525513387120d127a5cab300420cca50fca1f16c51efe1c48f4b1ea21efa7a4c4f30a6d29c628b853494db010c8b44a619ea20d8a50fcae9061e0c443e9820304023d2450f8a25157604545384a1f943e141427f8a5b967e29561c28b68943f0c3c57483110fa6080c7a48a1f03d229540dd4a1f804a489c50f4a5594aa3d24574830f0622148c0f3800f0fa6080410187270eb6298451c8a1f14da00941998a3f1506046452d4b858bd20fe2541c509086a0cf2530cae91e92492c08a8a7894ab3d241878ae906221f4c0f48a55244e06ec52a87270eb63f941878ae906221f4c1008b390e4a1eec5308a551e9204545414a6195d20c3c188852303ce003c285833d07fe17e41878ae906221f4c10086b10d7e1934285830f15d20c4429181e7002e003c1868465067a17fc2e98281170929567a48ae9061e0c4429181e7001e1f4c0f48203143e00940dd871f0e4e1c943c187090eb61eec7bf8a3f0a16495419e83ff0852295453085d901a23dec300849907c13d261878ae906221f4c0f4820322662acc2818f4924b228fc92791f2a4b32acc0108f492266140c574830f06221f4c0f481bb0e4e1d6c7f28b3ea4af19f47ce4f4995d20c3c188852303ce003c7a4913324ab2ba435886bf061e0c443e982010bf21932929c6b10d7e1932928c6831f3944ce1878ae90622148c0f3800f24a2142c8998b6ea4a32cfc5598505061e2ba418887d30406493c0f491f2a49f00a40118a24a49b008c19a8fe700ad492e18783110fa6080459c5249a3de06e2923c1fd248b1d543769022a4330c341878311045e48641165243818e45a2920c7590bb6470e3dd85fe9167470c4595239805248e40dd523f8872194291ec5e901b610cc1fc523b801e005c07c52398e4248de37691e6a46b0c341878311246709ec13c84eb17cf005c0f34b77861a0c3c5f391ff16ed48c60398234a45f487418783110a2a145c0f38043148948b635c830d0d860c3c1888237245a13a42b381e7002a08b2916c30d062208dc11d822f162548ae18683110aca01f411a4b8780423eba5c2c5db0bb22e1c2148b848f671ecc29b52298aa60d8a913c021003e29c2912c6e70e3e06ea906c4f524191d963c48764a44713e48858faea443140c0dd41778966028c0bb520d8bb6483290fc78b0e4d48761878311243714b402781e6a43313a400a81e69f3b13fc0de8f9d1ec1485e28b8340a42b114c909c04506ad4846036855306c9483e0228f80a41b107c2ff520b828a19d417e5209861a0c3c07285f50501481e01a8f48a40b173c1c185c8a4070c3418891eaa4030c3418890f2a3ff17ac13d51fd85a625b28fdc01901f147e633a8612a37f0c3418591bf01ed475e01a91d6a3ef474c0dd51f58a160cf28f9d1ef037547c67d791ef8e4e1d6c19951ed90c6218416a8870a3d701cc11651e98a2e00ec1a351e78a2e408a8f2c453205d478e2f180d307bd478601691df8866477606d80f8a3b7144421a9046a3b3257414e896ea3af144489951d5837a474e2ff91d18f761c928e7c035067947362889046a397176c2ff51c98d260be28e3c50b208d47162f49038a3870a7c14e88b6a3830c3c18582aaa37f183417d51bd861e0c4402181de9f730f1c7dc51bb92de0b544b248358d9e20ce0d190c4905b20d441689cd076220ca416c3b3075a20b241ac835139e0ebc4f551b980520cbc8dbd0d70371443e36d85490b911a162f9910e8cb7196c34251b58d5611821e7c1b1079e1b847b451b38d561aec2e451b1828219c424451af8da6183432651ad8dba19328d5c0a52353029c00d51a78dba41d28d2c6d709a14286850831ca28711c48a151a38c4a0a628d0c6dd099d0bbe1778328a24f06941d79126a33f06bc8cec2a92329466e24f81508ca71c7432948eb893e23aa8ccc1f71ad9465e2828334a32b1b7c7e551939ade07e47455191994638ac0fd8d5a9f7f01cc7df50998932125c5064935875a222242dc19b0256124c84c84c290af215c49a849310b5215e248849f10ad463e0868462a1cb0684872518d8342048a8c5c0e301be064a8c4c02f00c5461e008801500c5461618681350325460e09a82caa303126c236903aa22b08c42d29114a2ff) (ReplayFast.packedGroup 6 0x3d1c00d8073174b3e84165498b94fa2d9c5d2926d06fa0e145e68bd717be11e44c5837d179a492c27c84b909760e0c5e98389178e414c57a81ef0a6e1f1439481bb0042463c521498b896e12ec4c549fd93e2126c4fe4ba594fa49b45b386af09721af425b84bb06fa49bc0fc81ef03f62d841c1927120a649cc3288b9d174e2e845d284390712102423c89f0a4e748d451a5271a4da12d425b8b0115de2bec57f863f08f22c1425f899aa36f11e48db526f89f247ce01491f2a4db10cc62a526b80864622934c28704f5499e0148332a4cb12dc25d807506e1303625d8c4b185230345fb85b30712273a50bcc1f08f2312a450ca171141482e50c920b1401498e00c80fa942f285c2498a18a4c3161c180525f81b203ca885d10b03710d161c48344a44f489c3aa4f9989f23e6292ec55b0465496e1428af4a4b3103c3f75255834e1b4418e8fc51a5946de25b84bb0712272a574c4b9096e10a48db44db89be136c574524f89ee07ec29b524b897212ec28c851715ea414c5e35235805a07fc7a4522f897212ec58890531809319e25c84b718cd48b6287833c97b71024200912517b548ae2ad85928f9f11e43e752278dda14ca7a3c5eb143f036413f467b8bd6287a1c7c7570f961d643cf8f47094a128c0ca867b071d3d1e0d08f47071d489625a84b913be0eb44f04345807a146c1a2521d8bb2415c7bd520f88f219f44f4520b875a27ba8fcc4b709760e2423c888ca3e310b462a51ef8206068423586c920da130a8e9c769066d472623c867d141146f62a7847906bd46de1fb90330026139c19e5197885e30b28c7c4b90976303a89fc6ef0eb144ce2188c54a01f10a4823489589da0ff2227c4b5096e225450484931419113625b84bb00fa15941b843918bd609fa1c7c44f089a0e441c7900ea253005404d5125896a12e423b5121897212dc7f4510d806a10dc07c50eb8c1a03da82bd0570c01431635e864aa10f0ebc0d280a12189028e051910c9f133fa42224f4f9e9613123c9c7930ea93d2e84385ba862f1b3c18b4f498086018a633c0db07f9315625c84b7184130b62f490329843036c1fb4c1b8eaa1bb43ae86fb0ea61ba428b87bf134e00ec29a80570b2e06748904c0f808a0d4a603c6d720e9224644a849111212ffe338814105951966365865921d52fc61e490ee926b24d443f4beb885e411a5e4c6db0ca12eae89f8534973f1b748474b91855a08ca5c6c67d0bf52e2e15a828704f12cbe36d8649164b1aec2e34ae987be00241a34aa989d60792551c23109d2078a53bd1090371294651f86db0d8928fe30d8476943f0ad413f49a78a2e00ec1a247678a2e1d9a4a5c28703c92526143827c921f189c8c74219a0fe0cd20e3c029232d0036559800d167e071c59e850500520ffc8928a76838f2cfc0068ab3038e141401483ff224a14140148a3f06c5071e5598b3f001a0ffc10e8949049a243c53c84470432071c3238b8c843309344878b6f019e09341b185db043207bc3238b6292930ffc5b481c90a0a00a48928a510379243e186830b239100360068b3e8f73140c2ed81bb04de1cec38f4219804a140c10c81ba801b1ee4559821d00191bc63788744801b003453c842316b9086e0cc9128801b00340e48b1284330c3418587270e4a1c243dd80ed241618020e4c247240500360068b32838f1414014836303de4362006ca79001a071c5b7400d819e14140148363061a0c442ed91250fae06ec11b890f038607140e0894b0432086c00641c78a0a00a4186830b143e071c19a875d0e522c5c11b823b05f21a4c55141c780da0d8c1888aa915d2033c0e4890f127e141401481c1038e4892487c30d061e0c444d38949042a243a574c30d06162ba45c84a1f964a14140148b2f143e306a597c30d06162ba2592caa906fa2da20e4c505005208dc0e44a1f8476287a3e7c0d30f9d2c5e282802903792aa611d8a7e839306f40e4871e94ff14140148a1e8f9f178c1f047b98f9e2cf20bbc1770f7109ae286861283930d8c186830f0622257c4b4893f04d607223e7cab3043a1f3c59f4a77837a08dc11c92031625287e89281bc8f9f1f3c186830b12d225c416882d311fe026443447cf8f9e29fc2118b8a92b715442bb47cf86c60c34187830b17d629dc2138423083a1f3c142895912b62f24168809911ed1f3e3e7850500522aa458b823f037a1c8c3e58a1e96470b5447d47cf8f9e2c9258bcc67175618fc62a4a1f8a9e287a554cb2524563084607863f173d287e50f8b2f162e18fc5914a1f8aee19d450f84e509da184c5b74a778a0a00a453b92030f9e287c11b8aa30a9a139427681bd0e461f2c7a7857723f22aa25f5c23914f20abc18688f901d602644304bcf8056483a5e4c30d061e0c2c4ac895b05a6217a5bbc47907c12ba6349824d05f108765598269043a14142818b76843b2cfc10e8a7924122ba42138f7f0eb21eec2ff85d916a12ba65748b6e978715442b94ae9861a0c3c8ff4a558bb2104c8e94a45882617647c4421d861a0c3c8b341c98392087438e4a3f837607ac59c4a1f861a0c4491847cf861a0c442ad92308f7f145c01d853500ae0ec41a2436386c62ccc91a8ae88ecf00ec89943639566287c27c876706c61efc019838106f61f3c28b8a3f03721c7c39187210f961bb45228bc3180e30b42a78f610e3a))) (q (q (ReplayFast.packedGroup 6 0x6e60dc9197168e177c1bd86c10d5e12e425d8531070a0e042e388ef1862311460b8c610b660e2422589f891df23bc36086af0a62171c19f84b90976303422584791392489460548ef897212dc477844b13b923be36086af0a62171c25a84b7189630a42d984bf1425224e0688b76837306e43c58531168613dc4498a7d131649b44778a2b15b2316461f8b890052178c83b854d0a9e49946094a2b912629f493681b9168628ac53e4a5f8896478a515c4f7168e01ac25a84b9164248d451587c30eb6297c014833508da11a44ef4a5f94522b5420187ee9457479c9378ab69437058c0398247229523be4498a7d037201ac79782871641224e035889300862d0c6288b4709ee009c19a87550dda12e425b88ef0bd20ff4009806303d2479a4ccc04300bd23be0dc8b5b18a206e4074843f096a12e44774893968631440dc84f7004e0cd43ae8729112523be4e9846b13ad224e4498a5f176e2b62449c4b9096a224693d897e8bbf06e45ad4533804a3dd40dd44db80563e021ecd1cf14f90f5e4488892837306e45a1838f886a44920dcd0c516aa2d1c29881b907ae262c31f8ae3175a07e41c743d783722db40138b4709ee314419a87530f061d7c06883d715ba0df4565847907c2137c1af838907062b421ebc3d703f218fc59d43d7804e13dc62883350eaa1bb43c58536871f13dc298898b24722b8a0dcc63f03722cec0fc8ab6837313dc0dc838f14fa009c19a875d0e5206ec55b438f887244920dcc409037200a456e41b9881213dc3c581b9071e1c7425c84b707ae0f644cc438f8ea60cca0dcc54d0a9e499460b406b8f16063435e853109b62c140358a7d155e47c427c8b0103720e3c31f8aef052e07e47978aed0bc614cc57a9277131606ec587871f24961c72299c53100d62abc26d8b0514fa47c458081b9071e18fc57781f90d821abc25b837b07020e148ed8afb15fe171c5838b0f041a11e42d988ee871f2c442058b068373136c582853100d629f455791f1160213e43c5838f1622176429985df15ea49dc19a87530f061c74583854d249649945878afb03721f3c57645df962247c458086b70d5e12dc21b837b070a2bec5838b0f0d2a4722299cb19071f136c5828aaf09f218fc57781f9071e2bd493b90d8871f14c40358aaf09b62c1453e863f15de07e421c86c10d5e0e041c291db15fe171c587820d0b6623a2035cb0718a22d1c5ef8af524ee13dc19a87530f061d7c5158b012502286c255853315f611e41ee83e109be177c1b2835f00d60e2457f8383071e2c3a299cc5117be2bd493b84f7066a1d54376878b06ee0df457f8b0f0b6614ca5efc38114562c045838b4715fe46dc1bd8afa95cf0e2423c89ca9457314426d8b0515d22bd427b927715d22bd425c84b71fd22bb4515842b1622176c82e4a2b95d22bd461690331622174c82e44db968e136c57a8bdf15ce045c5154bdf897212ec53e913306f62c0457d844b13920e241c08afe89b72d1c232878b0d5e1af429884f724ee49f453e84db16023154219864889b7112c20183350ea61ba43c184db068e1c7401b85d90bc62c445ef8aeca4fb49f45835281897212dc06880cf16023fa4576527da4ee2d1c27b8c51066a1d4c374878b096a12e425b927d13ba277c1a38493006e00ec4418a2b012a49fe048805ea4fb12d493dc46b130549de0148aae98c7000419a4ae7968e2b9c588837b15f612e425b8511160e2fac580844b08f22772628c3ff224a0ffc93b8c2d24f6318c20f8c50a4f7109420c8c5aa4ef49dc93cc419081a30fa93bcc45080e31425a3c4b909762d1c8298aeaa4e70bb434c524b8a9a153c9328afaa45f003c19e50c5885630b27f9c16322952e4639d871d04e215345c8478b8a2e14543c54fa1882617fa5e0c1490d0248725dbc1fb03752e968e881ba95cf11945734b878c1a0c02594c02920b92c8635e85310d5e194258cc53115e31abc8624ae78bf21abc35e85310c911e2e5a384b909760d421aec1fb170d06e65b381b90a32262c28b922f09ba145455b8a7d01b200c41ae8fa109f2036435b81890596459c1438af715ce2bc47f98239008a194c0db87250f7603e41ff85fe86bb00c45b385190a2e145427c80d916322bdc7f980450ca628ac01081bb0e4e1d6c07c83ff070a1fbc92541b996ce2adc27c8a7d01b244844c586c103220d74626803106fa308c5908b1103de03cc07c816307fe318c23c81b9049609948bd41b99782448462686b703122cc41658553047209fc2e9871d0e321c7c3c581b9000a0f82590c03101b21adc0c4828716322e948b3435d94fa0364360819106ba0a1c799916709d62c8415a826303ce003c7d04b2194fa0a1c8b386b703120b2c58cc2871e6613b4125927722f5194e0f781fb14550d7655b8a7d01b20a6c939803101e602648908a7d01b22d9c27c898b22f60d7406c86b70d5e0624018837d01e6058c165869904fe174c1c28653096a12e411c8b191202241434091ee8ca713e45788bb7176607bc2a98652963308e4484435d8d6e1abc59080310bb203cc07c816307fe2ca434c8b190d020df458f84b7097618044cf898f0fba0d7438e527780e608cc15a803101b21abc0c082870652006c0e782aa9317262c55b527580e608c2939c6c103220992938c1631e4549be0fd8a3497bf00c435b818901b2) (ReplayFast.packedGroup 6 0x43f43a090f6a713005c0a15387875e26ea0e5cf6d121d00f601e81caa70b0a1c10850a9894242a29c1c17b099d4e06108828b04154dfe97e860920894df60d384c6a6f74d9400d50638d861b049ae906303cd26661088209005626629bcc2f10b2240329bbc0d920d54dd607283faa6e70bec1274c9d8a0a327296dc03d25b54dc6015805ea6df209417087fea6db06b47b4536b849e0ca4039817926bd4da606d843ca6cf3f2c0bd82968cb7127c32d53658d861b0406e92de902704f44095363852a07fc14c536181560e8a10fc2af043d4d7e35a824705924d5a9aec04b267d4d6e1f4845ea6b3261c4c1849113014d5e2af8234a6ab124c24e89d4a6a714941a8535189c64d424d5c103020226aa990c17b264121ee0ca887aa6a313942d7534f89fa3f9a9a6c6b50d7617dc1f7801aa67f1b0c35a86c10d5a4cfa9a5c07100de064a9a4c03301354d1e07082b704f14d160248354a687157c11853418916235a99fd03103cd44e60bc9138a67b10f406d80f2a6774304822533985c625e2836c46d093a41b28cdc3c922593f6e24f8fdb23354cde2af822ea66b0fac8d8533381d622f23f1c2590fc54cc612c82cca65f14742a5532d8d6a1ab42df8694a65706941d784c6a65313ac27685aea64f05ec22f5325852a0a4c08481e2a50b0b1c94282c8a64704f411853218316032a98fc3e708bd4c760bc8328a637161c34a531988e6455a304c6b50d5a182434a506b806203ca3d4c5550b25130e2af9274829f1ad43568698823f065426187a90f4e1c3c389814f023d2d562d48b54823b127407584c120d6047298bc47107ce4c5622f845b02160d52989c5f509dd4c46235891ca61f24841d68918a61b00ac031530b9e7a1182984c58526014c1e05b8192a197432c260530585da1a5a849c4612126116a981c07704614c061e685caa5ff03ac42e50bf83420404836471b8e7e1c6a83ec1bf0411196e83e865aa0df42fc83752fd8c222bba092c0eb02494bee2c292f98792172a97bc019002e02da836d06d09814bd60868298a5e74aac86f52f190de03ac4ca52ef90a203ac47f4811834206744084fdb9fb6130a976c04507454bae36686f6a5d31ab435d82a90c95439624f82e11a59424e08383fa8def040487246eb80ae1bdc37543198da2424c18c52e78d9a131a0a5c1950296047a972c5172445280e2358a02a5c700a419a4a71807640b453852e1811e3cea96fc0e103254b06055807100ea305c96083a2a5bb1a0c33f8eb6a5b7146c1a452d9828204e41fd52d78cfa249296ac10d052d4b4e01481baa57f00bc4cc52bda2ca005c02f524985da1a6a64ec02924911c5e0108029193905a607092be82ab191c95e415382561c5c8b6412582a6059c0aa4121824a05a4090414f82de053a968c42714fd4b3e1aa80b104bd26be4e1829d135d204e09c8f30901b204c40692cd875a204295ac07125694b2e7b68298a593010423152c782820b32962c04f03c54aae05692aaa55f0614957825ea587050409b82fea583013422a8356a57f0adc13f52bd8c7e144a95dc04300820a62894c00f22514ae616682f6a56f0e0406552b582b6026a950c0312541441e0d39106a56700ec92652b18dd20d1a840c1b121014abe15d807921bd4ab615d8232a55701cc12f52a9a0da131a953c16301ed34b66968fc50631441e3689107063140b68168056a54b11d41e852a3835e3f2a950c1631e994a7e00c809aa53b0244180529ba3160ff294cc1cd052d3f9e0118fe6a52f01147e452959f2e3f927f3c0571fce3f92949c6ad0d76192a948c2590b5d4a3e0d480caa51b037413e528b808a0d52138c5db019e09c25d5cbab06654a2628c8534a50f033c7ab528580f208c2941c259045d4a0635a86ad0d35450627b9140a4fb11d48d047fb848e1fea5e0c40d17812e3627d8b8ca4f713dc86d4a6789e6299a8dcc505237148e627b9238a2470ec4891519b8336466a85ec3cd217949de20d91b69f0314747c04bb783362eda933c1a5160d499601281ba91271034449506589ee419284cc49321310236171808ca1930694864524b8a0a499a912c6e31f95074e08481d29f3300847cc4beb8a222faa87fc42d23c906660cc90fea1fb066c87e47eb835e1faa18cc6d106312cc61df8b30a2f7092c8bd51c5886647127dcc475234d3ce60558fb8961712dc79c406b80d62c2a90ec2f923e30c0409a82cca39313dc7f249f9882627e28dbc5010669466686f822c81f73d6c07d5111891e44428b2c02d01f1455e313916485df147428f86c4835706ac177513780e601bc131512587ca4362418c9e510620ebc4e550d9826e1222862c1ad099941de017805ea0bb1aec35a85f7208940ce0268352a00f15741b84f818aaa141c2774f75840a019269cc52506a934d6024819283a7074c14b4c6183fa4662628c0cf0a6531161b181ed146130c6342827e982f12ec0558192981b067c08f4bdf8a5a3f625dbc49309852e263ce878696ef11b424e8d3896b70f5424b8d3496ab16942774b3186d22c8638684d102f205f42458b198d6a3d52583c09f0766401c7fe4b0583361b4489b47f18da21fc257fc1b30dca133a57dc07304652bbe35686b50d292bb6369864895bb12dc8ab4a2b8f621d3c7e049f9804a4872477cc23089a2cc22efc4b5096e2794442849f13d1)) (q (ReplayFast.packedGroup 6 0x521606d801aa90712cc25689cca9031b7485b547f8dc2132aa3ec03b068551ee25984ad249651e6a2983b6a8b312cc2569458a8ef178c13754758db20c92a39c40914fd0d962a78364a48f14649235471893e0b84864546f8d9a131218cc1a7063151b6302860b16a951ae187861d0d8951a62d19410a8cf0f1c0548f6b0a5b013c29654658a8614f42774f259e4a079aa31c055103d14b629683548c47188c230516f857a45baa2dd45b04c15186342827aa3ab140c8ea45ed8be217b4362545f8c3e1b142f884629b1f102c6c7545d884236a62078da8a8b702b41195459a496514c1da54579f9214849a2804f1ed5515629181e4a8a71dec3ab45e58bce1794362545183fe0192a27c66705990c6e0d182df0635513607780f120a1512e36d8fa6a893186430b84ee8e230a8438854478b2e0ec42dc50a1834642828c6c1a300aa428685080be8e2301548c687111f81511636f92a2a88711d457f543f8d9a50faa20c6d30d2950fe0d283b3098d50f630d8460a3eb00cc8fa543b89c6139c98a909307f6005c1aa54079d063a2420a8e54a80b5014a0381f903e63502a1cc35126a650de29486c4a86b38b433e8e2ea8670ac413285ad26a550c61df917ea85f006c828804304c950b64c2881f28570ec44bd54298346435aa13c1a3063550962f483f4a7eb392473684231a154f464b888ff05a225a29e4d3f527a24f22a11c8fd284325bc16f8986a83f13ac9a2541da7d6393c74484271a21506e2118e4aa833138c2748592a82f018401f8045074d20d61d88834a80b38aca028d5a9b1708f46c5541586ae01247aa4b2391f22c8c48452cb9c9e39dc2088d10a1470bd42c8869ca13b065c17181528e7f155c2c947358d6a1aa42e442b3821a455c7bb92c52595094e7938e3682e31ad435485cc82d7150c29e8fd882cf0b4410a86cf0b32059c129816b02e242720b3c7351fbe1cfc3a282b302ce428a29fc53f0a8a3f62a09c1b916cd50462a4940f8db6173aa06c5210a95502e2ab8ff0a813232c42482d3119927e628189f8948b13ec522465f834e197a948c55f252136c62828db0a75315a49d4531f8c3e4c7a941c55f250549de0119276a73f199485a52d58c4e4b52962c52d258945d61769174a593011496452e7a73e4b9aa03cdcd03d635b29dcc5bd277150160f78dbca807149427754018ae23e367c6832e8f9315c43bc87c8a7ff06c426853fd818e172a9fdc013002e018a9fcc1ef1b9d4fde28e850b0a9524a6496846b12514fd69e4841b083a345a9f9c0451a7134de28e85ae94171fdc695841d080634da501ca0314154fc66b48e7f03de37229f7c9b327cd47468e886028247048c3888314a7db14941ce928aa797010c9ee51f38d6a1aec231818309111e763ce8756a07f14148f94d498a02009c2138d489f174f2c7c5903ea7cf4f9c71f53eba7d6345c2108d04a7d710942118e54a7d3359473781ef1b8d4f9e6ae81ef1b7d4c3e29381e0940711b4501505ba0b64e52476c46911d94a4629392909bb34c3c4914d4b89f200ec7d54c95992a36046a58c86992b37646a581eb1929376666481ed1bb1352e0fb81f11a954f966788c9103de320a9f1d3e31d1541b60cd80eb20d94f8e65a81fb1add3f366f08fcd19c94f8646888d9075a236a9c8c8cd115248a616e8848a1af428c82dc7db272136ce036922899db10842048cec9aff10847d84d49a0b60cca6a1c5011b65331e68c8d21081e346a649c1f71915321658b90d7249531ce6a18c8d190a31cc0f98c7a991b32340fc81eb192532366468cc69a87350c0fe81f103ee35226a1cdd71a8607d46bf4dd783f607b46eb4db189fa13dc6d853df89f213fc2828ef2a7bb149c0f14c8d83de32329edc51927b307bc9114f8f9f1e140c2828e549d5f4f6421384111d5d4f6675284131d3d4f5e0f693b2a7ab176c30053d39be608ec74053d19d06109c68753c99caa393420f8d04a0f341e465993c918ed41e69e890791a814f460fd81ed1b994f3e65981f918ed4f366b092b31abd4f2e81f8413084e392a9e4c1fb03de322a9e3c7bb278b176430053c3996a31dc9e0c23b192d4efe6de8ca303da356a9deccaf1b9207b46b453bb9ce208ec6f750cb8336432a9dcc51d276f141c2a553b59bee38fc11c8d6ca25f4c8489c80cb182e4d127a7ccaf1ad207ec73f4dd58d9a3d3a647cdd5225e323c640512f83e207dc6a24dd59baa35e40f68cc29bbf377c8974c8f83d6323a6efcddf03ea07ec6a24ddf9b4607b46ef53b380723eaa9d8c25926853eae0108fab03753afe1ce8fd09c0b365470282391d7d4ebe01384271f614eb601d80391b854dd62fa9374a75700947ce53a989fa3fb264ccc99047631ea9d0cf2127414e9e6b68df704763a2a9d2cde90476357a9cdcd61047637aa4d9d39b10f2244c16b89b2a747114c23b4f219e4237e411c8d6e90f7067c43d53a19bce390411d8d5ca73f1b347a5539d9fbe028a9cdd39b05ba0b4c488539b90a60b4443a487b834221ea9ccd18b07ed4e5e35d8525262a4d4a4ddc9c11376270a9cac6cf06394e4e7268c9d1ad11ee606787b8a7231b3c2dc4f8b9f1634324ddc3ad13754236366908c96ef03ac5bb414d832a05329c7c1a70da2131c7e29178a71b1b3c2db538b86d20e8a970c08325c14c8e824932319d543de07284428e83) (q (ReplayFast.packedGroup 6 0xfc45aa90b306961e6c277836f22a542ce5aa83a1074e0dbc0c58ff98c4613ba5fac6ad0b424cbc102864c965712c425689de963326341b483ab16562632246c18303162c642464b8986d23d525b2c45d08b6062c35d83a69693133430d9326964305ec266498d8ede1f5e3be83ab29511df63eb84af095a27944c6877d07562d243eb8b6516420ffc9d14b65931a1df45afc3ab16552d261d083a30d6a4522595c485090e1ad48a8498d896612b43eb898c8dff050437f4b218fae12bc2568b21165611c45024b2b8fae2c8425984ad165611c44f94b2b87561df45908b2b1eaa0e840c28453090d2cae3be8b210d6a42cc3eb84ad13ad2c8625884ad0fae277a55ac6dd09a11f5e239945d0efa0eac590847316c91e6e334866d09dd1df625884b30efa0da44e48473096612b43be836913991e0605583a68efb51743bbc4af095a11cc4f2476f895e12b44f245b78022498a278c51f0c3e13ba1ddc5b30edd0ed627885b70fae16cc5b884b3095a0ed41dd83ff0852310ca5294a30f090eee2db83b50fae2dc427a800316bd0ed63eb85b316e213d400184b3095a0eec59583b50efa1e7c53d83ff084a0cf401a8a728777000c5b883bb07fe109482394b087772dc427a87d70b6619f4a448777096612b453d879b0ef20eec05c877b06f629323bdc02f220916de5b887d7156a2f745b887d7156a2e245ea877709e216cc25984ad0b6e0ed42758781242a1ca4520835d15811dde5b887d7156a16cc25984ad0eee1dec5e247778fae16cc5b884f5000612cc2568b49208e0ed43bb86e9242e291c5958ac4969313c43eb85b316e212cc25683ff08522fd43bb83b48ef7485c3b1877b076913c65b887d7156a16cc27a8003096612b45ac83b50efa1e5427883ff082e2d245afd04714c62cac56d4b49a96e13c2593c03508620cf255ac4f5162e1de43aa8ff88faf2dc4a558ab517c61f5c2108c5e8faf13d45f187d718ae0eac19787530dd21e0c90b94a518022d7c6244ab5a95652cc5a0837d169212cc2568b7109ea52e419787550ef20ed42d887590f3e1d4c3af8003095e0eac55a835f29421534a578593164e19d425154b989ea0eac2108427081e305454f8c43156a287490b8bfb21fe13ac2769215295e298c5938fe50ed2528250ec4b3095e2872a3dd47b17b152de20b8bdca96b00b488254b396b252ac5b884f50fae2d02a58d1cf144152be25984af15f649d485583a5139552b6019833ca9570e145b554a98dba132a5fac6e90f06485ca528bf4a94f15642774b158ef61d8a55ac4f504962ad419987530ebe528458a4ab580522ad2a51c7790769528625984af00da154c1b354978dae132aa44c54f29221dc42b85487a922522453d4b2b83f616cc25984ad076a1dfc3e1853a8edf12cc2569491076a129e3bc876a8007000c3b784a6939f1b6c3e3c61b0c911dbe285850f0f8e0eac2e585b30edd1f1e2878b6a8edf12cc25784ad139e27ac59889e689e312c4256846e894f000c2858adf0a1e31942788b71096612bc256803306f6317460c867d29221dbc3b5875f0f3e1de43e384a7076e3d840a280b9046e08ec0338b2aa6ef07e40dd400380062d0283fc16326ed16de25984ad0b662e241da8bd50eee1df4374879f242e29ec5e28425082e2a1487f8bd880072dc400185b696bf114ca2e838706d22d9258bc4b3095a521a001c4f1096612bc7fc87530eba1ba43af8729242e2d7c1ad836106be000c034806d09be2ad458b907f16892c5e11b8b16a0ff13c483f87d716a62d64272845328ba42ac1198d7f164d517625784b113b93fe6925832f08422b6a5afcb4509e21f5c5a48b591ff2525ca2e8b5f15a5525e014907f16a53fe625784b108a62d941b489dc96cb12cc25889c896bf52943c48759065d28763b186e90eda1d4c1b0800306651f5e25884ad08360cbc3c9c79308dd16de5b885b716ca141c3eb84f11fca29a451380291ff11f5e3ac879f0fae29a4531842114f51f5e3a986e909ce13c425984b1004641fc3eb841b0842109c6278c43153e43fca3e8bfa8faf1d643cf8b6b14f62d7a2dbcb710b6e13c425984b10fae00dc0228a1d065e1d4c3ac86e90f3e0d0c53d8bfa943b1f5c02280370b6e12cc2588421143a1d4c3748343292e2b1250ed24b15b51f5e50e91690fad526620d947b8842313a3ebc7d7156951e606782851ead29ee25784ad29311f5e2db94590fae15bc6a48a7a8faf492c3ae87290fae29ea2dbd47928f6516402886a502da05d435185b70fb21c0405d507f881e41faa3cd4a315bd287605c8a1d006e011425984b1095a51ec1db87770dd20d0c5624a1d8172139c25984b1095a528420d8427081e2874a3d83b70eee1de437487551ff200041a18ac514e62b4c87f8ad6943b02e427884b3095a2874a3c8332a94302e427894a0a0ff0cd483f94a5895e12c42ec83da943b00a450e94a38a0e2b82a50c4b3095a0edca29832e943b009c00e84ab143a2a8406280c11eb6527e041801aa93b031460b4b89895e12c42ec840b293a2e241ed549d895e12b433e840b0945526e03a801aa92f00a425784ad292e0cdc3ac879f17f6526633e84a2a92f10845fd549580de524e03a8f54a92312cc257854f06bd485e25984b1242d523e0fc9264a91b41fca45c4af096203441ee54898ebe1e62a43c5b30769) (ReplayFast.packedGroup 6 0x1ff2aa3c9ed2a8b221c24c89e49e3f168c78f55438a3213e40f78536aa83141427b8d6caa7f264c1d988209a7b343ca518d109a571aec35686489417186429747f79a561fdc5058d3c843f08e410f553d8cd619bca324ee7883610147734ee9882e10542008ee8aa77125c250849d142954e62d0940eaa6f1b6c2e45535932e0b844345533822a046465755318dba4ffa880c1a507664402954c6cd255154be36d906094571b44515552d848e45baa95c5490421326664c8cc8aa53080c2a5552787520f42a2cc6db0a92192a91ccd6524723922649d45919250c2630e829682ef0c240bb537d8d661a622dcc3b30b7128ae515937ca553068495455258db24a8aa5ccde51ab608ec7164eaf834a3aba606c10318194cae05494b89f8b1b2418d8fc52655166e16d904a82ef166c0bb54af8b2e52baa91cd5b193a3872a90c6df20b1434e02a90d2aa3f1874326551d83da3282a8dc1f721b94f4e9e98d68a78f062436242198052141410c87cea5a7141496942938c3a0a4a3e6d3c70f99546609a82c487c712c425783e2a3fb1b7c7fd51eda3da47f2a8bc75b24953f6e3648fdaaa2b1b7c192551389fa3f92a88cf970669543e35986a90c9900f628d803c9a7b34f42088f1694171194505550d8706032a0d5c6df035544ae0ce912aaa170a340f255098c1a1a72a83c2a928f54c7635483289e3705f48424f158db20ba498e8cea9dd73c54775840f1e3554162d083a08d3f02d434f517da2fa3ef207ec3911eda038407e5503854a0c92a80c2a50c3a0a540bd8fcea65b172c99685c8a9ff138c275853d22e153f62f883f4a9f73cdc8b051ed85c247b28fed1fd23d911fe362847f29f317b41fd42bfa5860afc80954f7875a2342a7ac6d30c9619443068476a9e714a430d9212a9e301148c454ef8b424fcaa76c5550aae1b12983d34b260d5366a6c8328a9d714342f48612a9d3163c2c084eea237095c88d925ca9cf407c277855b04c5539630e91aea87f1b4c3284d2d892634b29efd16f06421b12478c8e3075e23c29adc0e51eed283e2368a0e9e3b107486e4ec1820e537a6d8c61b26b5365635d86ad0ca134fe9ef8db11b2a13cc6c94d298c0a182c2774d278dbe50fa691cd271a7e348c20d8d289a7f107420f8ec09a773c7469d841b1a7d3c7620e84271e39538e118822d0ac60b22a70c5290c360d62a6fc61b08bd537636d877ca9a3156ca6854db84921cc2a62c4ed298953660be8264a9af009c19954d589ee14645d54085810a16daa69c6ab0d76173aa68d25d045e01dc13254cf9f663842a66c0a904c90f1e05585a1078e3d52262c19b09261312a65c55b04962beaa64c6d520c1531e4548055102d4bd631392f4a48b49148e454c584461fe2a61c6d7099d4c9e9939052a9830e5429654bf8a865122a5ec1e50fa6011c13154bb8086080c03154b9839a0992852c2d32149054609482db02a1054e24c81528397072c7c354b789ca13b430954b38e0202f2140c685050152c61ff80f7283952be1d890d687db04ec1f68486a9573d6c07c54a7a2ea0b243358612a90b00b4a4254a38832105c68b421b8d9604ac24c821a906b028441a549b8cce1b5c87d82ed07061a6aa44c6e30649520e333900ca8f70bc4a3a54778dc64a8aa2ec4e309d6184a869c1c1013e166412a90d3017d51660f581ed1945324e6498dbca87f0a94804c61d0ca13d2e2cc86cd287e0ecc7a54eafa87e0ecc8044cc79d5e331a9e5c4e909da09fc9925135a6ea243a090c121033e44d29d1c0d328ed06de27c81b69e3f1aec9e582969d5715042a384ee9d4313f427b85011e3d350e27b8d429a3b3a8475584111a394c9e7bb8f36a5bf455c96292d4a4d70c3c08292df24c7187414a5171a08a17228a9c6db0b99454622284769f5b112c7d64bc3897212ec3b747578eae1f2c5e151498712112c4e45109840649aa5d2c503174a4f12859c6c10d5e17241bf85ce971318345764b6581a2104c5afc5d907c12cae27c81fb1f3244245164b21a87e3f149ca4b1988ea133a58bc61b08b52636307860709dd1f5e18885ab0d891df682285ce80071f5c001476f8a420d4209fc13f21651c36015949a8007520c3b7800307561c32191c1af06451dbe8a8876e8ef306c4266477787ca275a246c5e70bd243621b7c1410ce20b22001c00316562cc41b7439d8a42484a1b7d45d00070eac1b7817d00061dbc2398f6880070e741d5836907420d2c1b7818f0956000c2f2861b0d8a19b43bb83870a1a13ba1cec36f031612b435d839f08c211cc4c1436f891a0eac5c4848d06de1de4229839d16bd1de61d5938a8eef1444277448d8eee0dba1ddc5a906960e9a1b7c36f0756132c3b743b58a1a529a1b7c3ab17120dbc1b483b486df000c1d5836f0bd22d521dac0030a2214241da848d17960eec5f0448d891a524460c8ac90b665162246c75f0ea61dac3bc8b1724962b7a1dac0030a1a2daa1b7c6bb16ca117c1ce848c80070eac3be836f0996000c1d5877d131a0dbc93186ab1642454c5b884b31632271a001c3ab0efa26341b792630d562c848a983b500062dc4259833d001e00d4266817b08c23f248a489c696432c848b85263896612c44e4915386de4546598898ca293314c20f8aa0a16704ec00d4b19a8f6106ca5b436f896612b44e6898d0efa000c1d58b191656))))) (q (q (q (ReplayFast.packedGroup 6 0x2aac62d91330ca631342258807900e12444ef4807897212dc4ee4805896e19f43298a9d226627a41bd8c128ca712d425c865307aa2842329c4b508d627b2034c069155e2b943298ae3100e2012329c5d90bb6194c56a4807897212ec28a851b06a22b1a402c80515ca13ec38e87dd0fe520162a7855115961134558406980d213fc2818c6880d32dcc074806b030201a41e98647088101a60348aea8387191c223406980d606041ff880516da19f430180e9030201a4323844122422cd2034c0250fce1ca40de823b046e1f7439d80cf0bb64a1c0e281c30dce01a425b84bb0e3a2e442a6854f06e22c7a402c181004a0ffc0dd87250f76201c33e91cb1009201e0c083ff0c05201625c84b717263fa46254653a2422ae2035c06b16e6194c5b3958103020ffc55b8b4303de436a401c72925a5194e5b386b70d5e42cc1c083850d2a12d425d8b4f16da16cc33e920a892f201c401849110090f664168b4e87ab11ac4f1438f83de2ada0c0c18107a906260df865303ea28a20c0c189071e14440c0840d07b10e3e5ed8181831230b40c0838f17ae108c07b8a98889f491c8e4438f831230b4288838f239e2a621c7c189185a0e3c93c41898d5e1adc22781890d29113e0c0849713fa113a24bc4b5096e54ec24b848f092a227a24bc4b7096a54ec44d849b112d06260c084b5096e0f540c48497104654ec24e85871425208e25b8884892f123c24a8497113e161c44e418987aa12d425b8189092e12744f2418987aa06240c084b510460eb44434823896a12dc25d888f091e22320c4c973104631544348425031121a65558c3b084621a24b9c40b081230ec434c37f17d1208e6268c2908420dfc5eb43d5830212d425b89931322124c4344181896a12dc4c48181093612544cd418183020f5218ad17d06290f5625a89828303262404884b7091e208c24784b70976272c0c082cf01420ebc1ea848f030212dc4cf82f312e526264fe8091030212d425d8993131225c4179899693130b3c3688989210e20824fec4b5132612dc4fac491132127c6050859722b120ce2a483d087ab1b44419418987aa062241ec02527b120ee2808b2887ab2aac205842115322ba45434189882e2a720c0c9f10302062424d848f096e267a0c4c9f1030206242488996831312dc4c8418193e206041ea84b513ea12544c94181907627c40c0818902ca315404c84b5177230a44fa83770706285c3418937047e2b5241dc9f1012212d441d89f5107a264a4fac4b5096e266a41ec4b5092a27b21eac4b5097212dc5088a1507aa283241dc4bb1076123c24889f5075e20f241dc4b7097620ec1d789fc907720ec24d884093e306040c4816518aa024435b86af096a12ec34d856907060df42c3838521ce20b425b84bb18162f4c6148479081227c450391231075439e0c481810d6e1abc34d838506fa0e0c0b28c55096a12dc8738c0b17a630a423c84091409439e04886b70d5e1a6c2c384b5097620b261fcacb08f22b5238dc71b21cd304e6098479187d435e0d390d698cf111c633843cab0313d427c8ae4aaff1834820557d8afa1614277557b8afe1634a24522f8a3a142c9a98355263e48ba5ffc501084219f489f83368c3f187c083845c8dff05043388bff059201f47d986feaaf3186c32640bd834a02f2abbc6cd0b751dc64ad87712421499e24f9266aaeb15241055573a95e184aab8c4752adf1b841e484caaadb1424309446792fe260c233897caad7141c2c94929925211b423489309a6b013469a509d8932427203ec07d0aca08c2ab4c0b30035559e96283a50a5941ee1d981a520f54b361d892cc8c3f116c8ab861f04f90f8606883e0aacb4a4c2e455638a9254e2ab0c03501b610c407c555f8a46142431a8f730bca54a62b184ee8a77148ca9445398a76135429c54378a4a50da79ac137012a3cd2aaecf730ac626322bac67d0ae954b601291d58bb64752091c19f0245540e35a85cea78f061c9e34195833606527edc19b1fb50476236811c9dcf105c7734219881208629bbc31323d9086e170821aa17b1b8c85e4b21834e2c826ebc4f926ed32366eb8c8ca62f01cc98b47fb8c2e1feaa57c6dd295d36c62388db0a91f1b7ca814c45988a2aca6a1c5051a853e9e3718fa6a71b13e4a474b198dae2c629afc1a327292d262398b48986b01cca964a9380062a4a5a6c00316992f460018bd094a7000c5294c33800630ca617c003185d2bf60018afc9707000c5c14ba380062e8a567c003159d30ae0018c349813000c6044c278006309a5f9c00317e5196e0018c2a832b1b2432d411d832a0472854c19521514c5e9af84c28ff713ac98b41c983921fea6ebc1f71bad352e0fd8d4aa0c7149c8314c93992635046ad81f118ed453e9dd8d64a20304bc8a746fd81563d52350c1a30dfa3cfc7ef874b04aa1a8418e50038d9a4402399c5990d9a400c39985b8a1370aa4a8a412985b6127c094909aa14308f411f8d548d97513c17b431b8d960c6a3edc0a121410c5e9c687db062d556e34d809105ed52be23a84caa63b068ca57518d85424632162c2c502f24c74163555988ea1102aabc2a900c9555628293d6a06b148c1019034aaa7114c158555185920b14aa7c56324e955360fa81fb1a8d552e238943c981b11ac60646378c5618dc3625549a486031c7c18041007e) (ReplayFast.packedGroup 6 0x6044478111067652ec2148437086a2f0c03483ff03222e746028a8b17ee2bdc012811303d62e920c8c18102220ceca5d826f032212dc08984b5031912de0128069111e06040888429086a0ffc5d38c4d1602312c28181eb0cfa47440dd426f8302223c0888429086e10d454c826f0ca512d6255888f0302044421a86af0d6e15a434a84b506f6308a25ac9f9028a177a255c88f0302044421a86af0d6e15a434a84b7095311e44f4444d82220dec565418d83220632137c11106fe0de44478181086e2f0c25b84bb15162a545738a8e83230e14088418d8226223c0c08111086e10d41ff8c69154e17645718503278a1f743c1837b1126307a089c111031a044c33e838515c506364478181022210dc1ff838506f6044c2ec867d154e307c80a8892822704441bd8381111e060421a8bc3096a12dc25d8c051876308c23c8389106227ec048849f23f10446447806903020ffc0888439085a044c5eb8be90bb206440168ac30a0617fc3ee873b031a497c137868102c62eca137c111111e06440168069022606042168bd708722fa456185d907fe140c2ff87dd0e76063492f81450fc21f2c3f287a1095211e45e6844d1636256c1be8be4831b2e640c686bd052a2dec81a925b274506e601081f7174906460898a43111e0604088843917d210b45eb85d900d22e641ff8ac302ef008428181f723ed054eaa28147893e12444364113956e06041ff850521b6044c0f481f7146a223c0c08111087200b47a48868822701a459d4111913a01a40c08973088a44845a18989133606e44cd8027031a01a435e9121052a40d40c083ff02222e54588828502260cd42828ae48227033c25c84b70ea61cac39d803d04de07a42e993fb07f904460c680690d7a448414a9035111e06041ff84b9096e14047bf87590f76044406683fd0ba617fa088c18107fe3dfc3ac87bb0eba1c2c280802708ca1b040c884b5095612dc25d80ed0222044c0a381490bfe180c13285d70baa19e433e8fdb02a6255c0bb89fa933744840c083ff15562a04280924125c629d24c4cb43030225cc22291211312266c5558a810bb635fa4cdd12100d2266c0dccbaf16ea14040dc499ba242266c08a8a36933706041ff899b1317176c4c5499b822a29ba4c5c5011efe470c3ac49899312009c0118a2293132a1c00f8a4292b708ec4ad49738c76223a44ecbc3113a2b1a477c09300c922765e18bc703020ffc28290db00d2223c5e18b9d0302063425c86bd096e07a40f581f715ee292431d903500860a548158f8890d32adc57581eb10d1225629083588ecb112c7d6876523c5223e03481810d7a46bc447438f805a03ca035c99f092621c2034c06b00d21abc35e838f0c9201a41c7806b096a12dc1008523113a152c44a9358913b0604273850b18cd225635b86af2635223631e84468c0329bc33e8a6a8bf7148c2a5438f837e18f4a0941c3912a0dc2035c06900d606260ff8043261901ae034864700d6060436086b70d5e12d425b84bb031210a41bd8381070a171c34a85df012220b461d8c291816483c61b418980d2191c5b381bf168e06240e1818107fe13dc19787550dda28a493791e6838706041ff864716ce13dc19787550dda1e2c9278ab6837306041ff832f0eb21eec3ae870b0bb61e8c30081450cea177a0c4c64714862b0c5b381fb00421e2c911406b837e18eca09406980d218fc0358aaf0312463c563851b00d206041ff8ad903862b0c0dc8b6709ee0cbc3a986e91f5a2b549368a75004e0e3c8a041c380d606248c78ac700d2465c56a844b096a12e425b89dd13be30fc25f837315a106260358069030228a42fd8ad903122b0c21d811714e906260358a29155e01a40e1878b031249120e1c63d16cd01ae0358b67037318f4034406b80d601a40e181b88bf718fc034406b80d206042988a7d087606e403581630c1a177a0e1c78b107901ae5b3878b09f2550c3e187c10eb61f2c9258bb300d62f9441e898a80d708fc3418f6112b62232034c06b0bf6070c03481810c8e10f406d8031012203ca2efc4b5096e551c2ef84930922222a1ecc50321b501a603484b509760f441ec406980d2161c447c4b5096e4d620e1c5fb00d6070c0c0486983020ffc7c78ab721b62d0a402c44b13bd17ee1c2806980d612e425d880500d21dbc6024069900a2adc034806b03020ffc2818869111e2f0c5458c03226619f45fb85d90bf61f743af878306f62fbc23c836586ca002c5af488f897212ec3b78bc690d3201403584b9097621a433e876f180521a655b850303020ffc97187590f760cb4402806b100e21a4323843c90d312e425d91210ede2dfa403c50327a9201655b806900d6194c40288070c8e060463385d310d2146c5878af500522ffa434c50303020ffc43492e317ca18043ee871d0a9e1544446cbcd089a2c6a434c503227d201e0358069156e194c0c083ff162231a45f4851b27524b8c3a9864718ce174c403480580d6191c0348ab70ca606041ff8c670ba620149d4867d16222fa428d92e30ea6201e38e854f0aa223ba402c069156e194c0c08c670ba60ffc634883b17c9194e35786b70d2a060425a84b9100a2a9c89984371896316422588070ca520160c086af0d6e1a5425b8805086e10a4555867d13d22a6423c882386f62a3a402c6af0d6e1a5425a84b9100a)) (q (ReplayFast.packedGroup 6 0xf7c07491c70a160dec062864707d6152c9fb863d0c62190c275844109060ff444786b909150fae8e384cd040a0e048c48647161e0e14048850b221200fc58d80150e620f7c07486db0c7a1734220904515de0fac57b88fd27a62b8c4774b4fa736397a477cd6b1bea08ec74344cda212471c1ff9297070a0dec266843508520d92266c4cd03d20e048c48b4f09d22c3c1c29109007e2c6c71188ef24ea14f4a5c8dd8969f471c285854b0db606445a14a83875e2482266c37b1506133488483df252e387c7108dbd169e1c7c6ad8b5f8a0649925a7c6e9068913361bd84cd15070e0471144cda52e471c0178e1f1c5e38847148a83085e389c2668e24968f020c79844cd87120eac8a484bf099a2732419d4af10590dce06280830182024c02c8203238e142c01792031e620dcc8cc8813032603744198927a99a4d3480f4833a40649d426185630e150f7e4939297238e20cc1c081e907be2e7c2a48abe9677186c98a4833968e471c94b892703d22cec41983df87fe359472b8d0b086e10ec2188e6b1ce639a4281844b0bb217fc3ee87e70f061ca41ef800503752d1e59d8b47240e0e046854b478dba0e0426543659c3e36f4716851b06c92d0e4c6867886cb38bc1b28e2896770eac49391c7165352bc2a4882c924f01948c4809102220e0459d877906f60e140498b29231200fc0218b1b002a4a5c28587311a1e341c67b8cfd1a22345468484bf04760e244934b3ba312010402192070c82191c9518b3a832316740c847318e6208c49a184e922a6152a59dc309209e340259ad54b238d2ca61c080651a1646240488110963f41742e64b1b9ed64fdc1324b1191aa11ac46c4b0f8ef20192580c5db1f292bde94b9189008250f41c08e6b07024a5c4bf846b13da395c2258e6917d639cc736867d070a39c257ac23721be08b41c2914e959b1a1413e4a9198722e04566952d15212bc62b083708907061c8c48041007e4a5c8e3943d08821adc24193c695d737846ed86831bb92ba66d28da10d063612573c80b075e2342414d38710512b9641b89d1075e27b23b8c4fb0cfa1dc23e6c79b091515d627d867d0f9a15d23dac66502851386186953d0d810d967108e2509f6153c23c85d90f6a13843b6878906c92b8e25f9546957f26144bd83ad13050dce041844111c2006a030c50b15b200bc55f837307860ea4059806095b3168499744cd899a132c0bd91b495ab0df41e34ad185a24e3a565c6db158f152483042c7a3e20b1a561c1a911d92afe3c094169573236c40588d90f0253da55bc2a90a92516497486190c2e55f48874ab182de0472113c227027a43e41314aaf8a0e5032555d05104cd2a9e02580470325252607285f512912a760fd90dc953313d47a24a95a34604141fe4a8f884e43723d1c4270f4633cc8db4a8b81f62a1e0ab8192950300b42e844ab86220c3c255836294fb199c174869894eb4b1490d82a71f0d29be03c819294d735c474681fb196d296606280c10ca6064a39fc50720221cfa528c30b2a02255c3429528949f1aec29486fd06a92926524811b022e33e2524cc7b023231aa034c0691a69290e034908a947b01a4aaf4a3780d250da51ac0692a9128a6034955c8c6f01a431b4a2380d2518250bc069223528560349306942701a4a76447f80d211fa508c06929f1283603493de940f01a4a55428180d20a023ebc0690fad27f6034926a93f701a49cc49e980d2517a4f1c06918612776034934a8bdb01a42f645e580d217924dfc0692871266e0348f24931301a4844497380d2502a4abc06928d503ee03480fa85df01a4177495180d22942342c0690d0923b6034918491cb01a47df48e180d2462a44ec0691d79224e0348eda911f01a480e425d80d209723fec0690ff91fb603487ec90d301a4818482380d23fc23f0c0691fe91f1e0348f728f4301a47be41c980d207223c5c0691f751c2e0348f668dcf01a47af45d180d21742362c0691eb51b0603486c4832701a40c946bd98c24f3a35bc0690bda4a6a357c6af11ce11ac47246af88da23b233cd4490c99194e03481570ba118061d291148bbf01a469a83548baf01a42af955c8bab01a4343868d0afe40c427744bb8dba11cc3e3406980d22d8225cc043040642e225bc3b311c112d627584e70a9512ae4d681c112a1113628d871c842f008491141f388d626fa0c8c57d0b99063610b86e68303100c8dc4113803208ca088c00f22a901a60c68113022229f4034811516ce1e2c0c0941303e6223c21a8191231e11345618025244511360888b6703020ffc27b906521b61d5491b8ac6832304445b3818107fe290c93d8a2880d306041ff811114fa2d9c034844d173241943aa86ed022201a435786bd0c96504c55f8069089a2e640888b670f16493c0f78a3d23ce0642226c11100d2060435786bd111e10d4325426fa3b619420c8d18f17390636088806903021abc35e923f0c95044e088806915e1044608883850226223c0c08111086e01a40c6819114d506360c6888f0302044421b826f095612d42268822896b0444089837b149d1136034811506f62e82137c113111e06040888437086a01a430081910cfa2ebc08a8aaa83232a9c08a8bac831b223c0c08111086e01a4089842915322e9c08a8a588227223c0c081110852064456a819102260634255844c8323) (q (ReplayFast.packedGroup 6 0x1e2c6184d998d6636625bbc8d910922ddc4694de1a89219226eec6db0b9e5374361807f1fc24dec9a684769b4f1a4c2868da59426164a6ced0550c9618740f34d9b80fe3f8269ac5631a6936662b38c0a9ae719c49634d558daa1722521c02b256a290a62dcc5b12ad354e2c6857f1815351609c819301ba0b32087c015021d34d615e822e9a3f0bfc0d783cd2612020c04790ed01964cec8d44d078db655925e0c3cd0b962f0489c85871a120c04683820b0dc606bc6794d098d52540a683c2a3042133f655381de99f31acc15c829899e721a44cd4be797ce09f2633d21902fa319a634c0c90186064a633d30309d2266a630c57b0daa160c3458c0b0d81316e35982b90529316617c8275058d3156188826104c6011c61b4c4d808e07925c4d57f17111f8e36f8fcf054a1f8c4ab4c4b8da6255a61fc5a306221b6c61dd4490d8130de43481e495071414541461f9f66187a2abc557186319ac2774c2d8bda1112614cd292525308e3698f9a87f323841fc4c1f983e108c2128ea4983f3a8c2138eb69827108468f4a37946e0d52605c6250c4213ba602c13f091516ae2d585a7131a34aa601c6d30c5a1f5c69445618ac21b025fbcd3b1dd92fbe31686390d812fa636e908097cb0ad42fb4bdb8b1a2f325ebd4d104c12f4e2ad84ee821f00640874bcd8622156c12c8b2883e707cc4e04bc78d161a443604bc38c6619143604bc182fe063c0654bb98196063c89740eda0ae03b25d9c81305952ebe01184f714e12eb604888ec975751243254ba78a5e3f625d0c07329c52e76295950a973306fc1b181931e76266a5cac6d30d2d04ce0f281331e76064a5c9c47105612cd60c2817d02c923b6476933910f123b616f82dd1115224e05494e70b46425c89c8893299507660548311011604d48ba88ed03b22a9c79e8b3496f701cc5bd914a972354fc4ca4a178b4644dc015942f0622532c50b81391e76037481a82c90d52173a1b8c0730aca409c8d8837097031ad431d8698962b2c541dc4b738a0e156c5b943b7897e10541db945306612dfe35a802b018a0164409937b05912dee03987fd02ba012c4724b75a97e1e825b9cb670b252db635986a90c952d9e18882590a462c6a594c593163751243f0445588aa0d4a580c4f717552b5627c8ad50a692bd6a0c81e704152b56a8b87c295230a1c90d4a4b807214645254a838846436a382c02b008649d403984e90e0a08b2522cad50a59256e7c2917292632b5494b477190d2079a3abc04526e11c1e5e4864f0a1a5122382c01b03ce04e413995508283036400d413b879a16142be946529b901c61e680710b4244e42e580d1070e401c94b848123e6050409d90c70b4612e426180910b62060c38287570e0e18ec2a18647061209e482e46838cfa1a0c72147578eae37bc6fa8df10ee237aa3abc7571c9e3a1c73b84030ae51d5e3ab84150ae639c472f8e790ee312fc22589308ae715442b947579c92391425f89310896392a2b9c4fd1f1a15ca383ce751be635a473e8e811c9a1024282875725c51c160a093a1079a172c17f86b50d5a1a54aad863d28890fae01f92ec87bf208407587fe86e7024c0488b86839315044c6830d102619bc2eb82ca82933f6434a40d1829223f41ef80e907d603445cf8549070a2afc1c08541238e2d2c8a783730bae2632068c3eb070a07a40a4910907be471c0178f8500be00fc28d838106f6026c0a28e711aca034411f93bb15ea072471b40d187fe39c46b28e6d1cc213fc0128f9d0a6619f406845778f362bc228dc3ab165108ae139822b0035120e241881681a339cc068842f1cd112a679e8462890b04fc24443eb87d60a6c0329445231244240208309209d05268e381490756024c5948064837b1e6c2424149870a08dc1f5829b22120f7c8e383ff252e00bc1c0837b0132024c2548b0f0a3610bc2bb8771048e06f40128da11a8a36146b98149050a217a0dec95b148a1c1438387830e4a06f46d08d730f9e366a522c0d1023203b478381491d99256e7808f031b3a3bec9288eca8ee31dc40de871f0f062c6c7368e690f9e38420dec025037a13fc73847719b4236646cd8d9d1aaa367c6b9847914be1cb49084577a38e0e041bd8099005e0a6c0498b0f0a3617ac0498b6104f9146e07484411cda08dc2bb82471ce23ecc28d47238d561aec2e6451b92b635146cc8da71aa635cc28d84fb0cfa2c022bbc69d1ce215dc6c28ec915063b522bbc1490d0621c2254c37b07020e1411b83df238e10d42148771048e2a4434e90ab095200942bb8f131e063c3c7698503178112a65748da11b3612a46ce4577804a13fc0de87250e461eec3e58e730aee3c045228ece8aef19f43f984df0aed1dc6738877112b739cc01284ff037a1c8c3e5895b1c12495c703495b89fe256c33e8e6c8ee336846cd8d9d1aaa369c23c877095230fac8e384350852024c044829b2212142c0178a9116ce1aec35a90cf26e2407c2fb801704f12d9e132803f26e12a468848089238e0f7c074843507d60a6c1c08093005e08d49ab84ed0ac62a44587827a952308dc1ff8a910e152d8600b9370966b03740874b1b82323bf2587c3090082017a266c5eb1d550fae1f580931eea133257bc6830d023c4a541c67d27550fae266820507d60192241ca8312310fae266820523124a5c0208b35002e) (ReplayFast.packedGroup 6 0x51c03548eb91ba236424f8848827f04fc243484b91d6212a1e7c8dd05be23321e6c30f1e76006c0c980e1053104ee03885870db635d40d78a4b00e208dc1e6857d20e204ec065930319a504ee6ba8071027613ac85e81d90122461c945838500e2292c36d83cd20e2536c6ba823705fe07642758a6121da42f41e7908f266a401c9ac8d8c879f08dc6ba90bd14960f3487680710db641c4a6d92a305fe07642758a611b8618fc2f583cf1ae622e480393e927e22b8c6c64dc394960f3403886db20e2536c1be90c7296236344ed89d71b67127c4404d8d9b9639b46fa8e650aa6396a6c5c6db29a619426bac0710b0e08dc94e4d578db6534ca6e850d0c95213e24e849b109d347e35e919099a7024468f49e993d23fe264fc4f7244e0cba4e7c9cf0206235264dce1d1c4238a47058e250432356a525c0710b7a170c2838237149602442be82ff190f51242704c7d9aca371c0f58e2298eb37146e183b91b6d2c9672c8e6b1b9237cc2a98e62962b0c340c94b019fd6329a525c58700e30f3403885ca894f129c11f84a704763802398c731190d03ee01880fa9137123c44d47318e62327a3fdcdfb1aea08ec74d47c98d562c92379d0bb1a8115de01485190aed09be137864a8aef07bc580417189f205c22a7c54f18ea08f463e454f847608fc64d44a79b16355a0b8c02102e10f1e0fa8a4a82e307ec5384071879a08dc29e8543289605c403885770d8616742d084c31a724d4c9f98d6f2742003c00b912f2272500c0d781a90ba61fec17b833d1e461bcc9d28cf7275e35c2038c1711ade3ce40b883cd2896150c29e82370b620f1c03a837b00fa15dc35a859d200e35349d093a5012201c447785510912380c9898d711ae618f4a3b82f6878f05c41e6944b046e16c405c8577098635846b18d4d0772453a0b8c3cd2896076405c854f02e24b141e3837b0aee4fb425347318472334a1e3c171079a150c29e86db078e3f241a8800f0e620cf43fd819128c91cc60b883c7252e0f34a2581d9258a153c05c84a68aef0f348a941718a9e15dc39887c91e720f34a2585430a7a1b6c11b81d90b6202e40b88e5f1e4237e42e68e412272167404880830772399c1bd9007094e12245308db28f931b6c11b81d9079a03145b48ee30b991cc61e6944b0a8608dc0ec80730e6115de2a783cd1ce1153e1e6944b03b202e42a786db1ede3f2400a8037001e14f41a89297258a08ec2a186db046e17347878c970b3a500c6db87fb03da0cf49a78de88a9f0f34a2585430a7a1b6c11b81d91e723c4c2a787c900ea01f453087d30aee255c803904522724e840488f7309111f2605c82371e26153c1bd904d00fa363411b904d00fa4f022a7c23b09fe14f436d823703b20f342d880b90b9a512c2618b4f229e4e846f6854f0712024458a87c91b6e19d453083009e271b6c11b81d9079a03142e686c31dc701c47894db3a62635cc17b44a79ca632d4aaa8dce87730e241dc84a71b652c561a28389162929860d7906e8aa7154c53047c98f920ee2701c4fd084219f4a004a6180da0e2453083449bfb37f411c8e9a9b1b08ec6db8a1710fb00e40f6934e90e7380c6c6823b1dc516fe2b1822e86ab0d542df887305b221f27dfc30f09de302c34293249bd7158c3604ddd919a4e3c46c4bc1919a28ac46c49cf824623324dfce1b1ab608fc71642bb8db6192435f82ba88ab01a422a819285771b6c32489cf137d018e0319187111e0aec11649bf8d6626fa5d7cdad03fa320a50bd3a51ca526d66ae8e3f194a07ec6ee48779aba38fc0fd8ca48b7f0b4416f887686ab0b7417182d7136907665e0911d017216c40f4823706aa1524108820b26020a9c6f58ddd03b244e4a0894691a12130c83182cb035226ca0ecc5b1017237740df83630db644742df80c9070a2ebca10855b299645ec03981d9142d37ae90d946728d12ebe9da8baf04724ed438b8deb192e13e45384baf98ee35845d78d5e9bbb357471f8ca51c6613e40108a7097673a0411f8d68942f08dc4d994210cce160c4348b1a86ab2f0488e85b103d208dc02c805b0a921b6c06280c701824ff48749563282234241c2917b0d76167c2aa93b517663efc0ff8355142e26cca108d290b062bb48638ddc9f7f152406394110d86342436d80c521d2030402c82090ee227f45a34ad59aba36fc71f8d03107b146441e4a179aba2b547184705942e1c127ddcd5d207e38c27dacb1304722aca7d6cd5b0472379276dcd65047237ba5e0c2371782467c76d4bc18db615249fe906101222f027cecd69207e39327cacd5b207e387228ac4f709e6394a1aac5150a32145c1aa8dc29f1b009c67b4f898a0614ca781c0c51e053df695283d108e627ea7bac5b71fe53dce2fa92b893f70dd4264909113f53d9e34294649ec3302c14a47af80563ed43d74a4380f24ab23d7c7af14853d7e15a827b09da2bea114c229056a302c14c4c2d8bca30b27adc56709dd3d167768206941b0c2c0398a0c9e4b141c6d24a0d89862832789c88f26193c3e93a84e50e613c0e06086c51e613bf697f893e9b6b140428293a91b693beea9282fe9ddb148c4cd4edb81224982769c311210616b461a870a9143096410348999142127c24888989d931aec356864c9d7b521400688e09c134d6c7c34e0795de1f82311c5210c4537c618686c11863)))) (q (q (ReplayFast.packedGroup 6 0xade091802b00ca3d2406380c1261a01140388091071a11dc31f844507fe4fa415b90151bb24e2c7f442b780563d2403280c701824c34022812301220e3423b8633056e2b549f788ed0cce1d4215bd30d00ca031444782ab05ee0adc95d438d8c7e0a6c232807108e250744eb89bd13b222045159255075a4d549c589c6824701940638071261a2d34062888f024e010402280b900563d24a1e81230612413c70e8b371c3e34047118e27004e02440f9887b1c5212fc1db89eb071a4e544d586f082474c340228041287a01940288f9d053618f49e48091111a275c4de891b13a62204235810305ba048a7cec02b1e92429c9f88f9ca14f4c340228041287a22427cad4051f29405680a90a714fe3e32594ca131b4a053c59446f38de6373a859d0b3274d0f3630e83cca3e316cc7434d998b66345250cc16102b6064a459c8b31f29280635d8d98908b211450c83af1401479e8dc8d0491d7087406ec0dd11d51e8e6818e311c861e8c70650098dba40228e8c2ab0dba187432451c38d7e1ac432551b592ba4bac4c251a9930e25943a08864941f143450986870b25280e5078a02a21713e48855199930628ac4b74d0d9a0a1024686519791f60a844515191a88a44ba58ac0e101ba2c5413d446991fe11a44804a5f9ac2359c52f8d58a31f35748dc8e30a3171b4c32551898d2651d24b8c971054222f28c2c507277250343c0517da65217922b0c55d0ac1456640488c3076623028aac5eb04d54526578900712ad45065aa8780a27f01943239444a26f26349494a77aa8613e453b5133a9e20182897c8b9054225ba12ec7d71ec609727a9c6892175398e4ab8c369cb339ac7318dc91cfe35a472c83451ea6550a891c0db071d43de06c90f6a2431b7c30e9034a23b158c2af8beea18f0c3c30e8a12a09b18e482650a79f1e431a4f4d0a713d1446e3698baaa21350f45124abb9576244a883c6d30d3143e6a7d917ea04f109c4c5490da106409c34f48a5921a2292874c4e909ca152a873ce2d1c4616cc715490d85420a7c4864a0f88d2283a86dc49d0936222a55cc3ab1571431e80a8a7f066a35c49208d58a18742ac17e50bd9a16109473950bb8d661aa432450b38b664fe46b750978d76423e35a85f716a93c5e2048f16926b24d4443508ba80e422c72684211cf9378e3698de2a117106c20b8e4ea0e3528c69e841f1d1123c62738592901b41c472844b7901a23c440692cd096d42265aa83a6a10f407c1324e479aba32147184dc1a0261c122a9d01d190a39147238dc11c92154c6f450719b8207bc6af50578f46356282ac3c30df940de0099036a09b18b4509898c993f145c64f5035854a4d9a44cc4bd113128361238a0c96f748645bd44e18db613822eac58d0ba9085e0fd82169ebf091c7af4c6784ae319a3d1c0270f4540c627294c49e733ce459c42b98be60ae2030c06101a1089e056822694fb1b6453e4db1820e36c2382c1bf0e092fd609a94a68c4f1aec5fa45b98d9a16e2159c627056525ce2aa8972a057340470e8d5b25a238ba5d9cbb31c75346e05b8192880f346c68c84071d3d40766b08d631a8235942a98d4c9a37100c20e8d1aa02b39547078d5f2a5a34127fcd30d27f6050c4474ff1a6ee3fc27facf3b052935ce6b982fa9fe346ec4e24feb8ea60cd27b3c6db0b7a3d9a7f0d04512ad3dce2f6845e935b26b414e89c09eb734a432648eb81c2064a18cc8eb11b20c644664f3986c607ac5594ed99092237417088cc9d8b1b6c3254d8785520bea667ced91b0e333c6a58ec480f3204c03c44ab89562362790d21b04153c4e79e845e935341147ad494d919a25340e089a8846b1b54a7f85c90b3a34a4695407980f208d2787ccb11b9607b46b54ee390ca25bc170898680e3024c0384e658c3650fa71ac53f0d8138867e492972185382e0b588229c071b6ca7f419585b60652700d36504f137ee36a869a9beb376c6c281ed199937ce4908a2b1225379e2d1930e9bc751246f086870d810ae615c827a9b8b2a9c0f14dc380fe022c00d4d9b9c9a29fc6b44ac386022b0c17c4d8d9b7a191c6e4407180e223f26bac1c111ed32460858d9a975b246c236892095c74f94aa68de303da36b255dc92505c2214a512d31112411b2e365830092630d8c49881f103d62892530c5eb208928e6970829692630d8c51c81ed15752296453829d1149243e0fb81eb1921224e8d8903d1ae521a60df81e10e0b0d8c43443559226441c49041d9a5ea4b1448741479ae64cec1fb413b8d521ad42e3407180e2161c09d911d00e2051c1aa870522f650840ec47058b86141c2e2904d0a46224a0ecc13b06aa01c41c28e31028e171471b8d5d03b216c405c90971bce2b8c65280b9258a55546df44b983da36fa1aac071028e16f42e185070276447425c857d0122321c1aa44b98e0a425c25c80710b8a04ec4988a4586fa26d2498c93100e126d66f38e371b7e38cc2a98e34828f01c40a38bad22f62984826813b00e216c405c8a4513692eb60a3813b03b216c405c9097276a29846ae8ca5136a13e401092c5078e36fa0a3c13b223a2eb40388705070a04ec01581d90b6238c47a4814699a701ac71e41479aba051c9da4705818e031409d8071046e45ec382904c95c70df471983b91c69298609d911d2841292e13a82aa828f15dc6df406baa8e) (ReplayFast.packedGroup 6 0x1cc265fccbf061e0a4c30e8309020a33c42e085bd0db640d42a4912f19dd33c636d84e113c5048e1858122997f152414f8549197d33be0388f6f1c464efc5734ccb937e531a664ce431c8219f471e46f19c361bc46c64c2d88e230b48b1498b9a1638444c58e72998b32b46b28e6f153a392240ed36f1039307e7718e1a9827307c68c8c131a41330e9018deb15f532fe9df88b8905320a44e04a618cce0bda498c0ef02ae01a400d48f19d3232fc7488dd3004653523fdc8f112621fea098c13123662f22311c293209d0cf6ab8833c8ae7235c42488cd04362372278c62309de13c47b943f58bda0fd21c8ce2d1c3a15cc6f241319c0607c46628a610b8204c41c84a618a86380c36d944b0e4617343e9932514c219321c8c6db2a1e19344ab94bf19860782098c5c1037e0d8c2a18e030db618a451e85e50a3e13843f08a4928ca1e84842817d03164894931839102624dca662cc931171330e1118a488af3455c2bc4c95905e275c1d789c698eb142c8e74b37a82a1dba2bac40b0ae9050e00b814283e307c41958c7507962cdca63919719452cde59b8baf03e131d6a5481f0975f0e0ca544b37966e07c463a950f175e0cac36e91a70d2a0c0263acbaf18ea07c419591a707962e1c7ba89aa975f07c419589bf175e46b430e904e975f3254284854b0a4632548748baf03e21b749d080730462099464cc17d099d325663a83c903e131d60f8832b218a44bc63a89be966f347c45c49aba03626ac59b4c83a18a0c0263ad497060119ce2b1867288b31c146e243f988b20fe214bc52d052d2b9e57388d897834e446ee49a987a2453a30bc6b30c2e26a25d7cec90a124cba514ca290a3d2e9e36082ef0b5d2cde71395331a1d2b561d380b321712ad66b28cad03ee388a294c08f293d0a5e96a8351206614a414b42678b5a099a41fce27175e07e441f4267816a099a52cd0dd18ed292629194bc93ff01d457849e19ad607dc65849cf91b211b44694143802a050c55349ab82360464636494d8a1617ea49ad3250fa524c611e823f1a9d243e2af85630f8d23c66fe8d808af315e42304603996a07dc6b745fd8c0613642fe48b38ade1b1c84e489b86f60e82446cea9198607ec6bc483f83ee33c241cc5192489201655390b88f4342e400b93ca8a3f18d431487e10bca55b223fc499107d116e038881e87ab3ddc79b845b08ba14ac2bc41f191fa22e468f81f10a3e0f5445c807120be207a1eace270c6a142499784b50a96148c45c893110720bbc3d085211aee292423f923d07aa20146bd447f8a4218a431a85090c462c5c0838433238a184c23f939f01ed0f56236846b13c2274c2b7860d07a91e863d0823b047e07b46dc8c351ba51e862b4888d186a32620f8c8b91a3e147c45c889b225e07c48c889310a1214f440f829f00aa1e84677879b02d64d6244dc89b225e349c14f489b8a3e1424314829f1122260c2368e09021a3e1c96f897d263e188c1c8901f09c2152a0f8c1f1121e07dc0fc889b19e107c664181fd03e236b46a3889b8a1217ea41cc9310a1218d4314932f0a961b042918a0f19291e8628487c714c254022c9c5992119147e2c98e270c9e494c764950f1072147c2c9950f288222cc47887a1103e261c02a889a91e3531c6658cc525ae33223d0d50f28822c4446e861b0c9a1b6c3d088da9167543ca208593107201c447e88911306261c4c2861b08da15bc326897d1d6a1b7c9ac91250601226e6658cc50cfa332243dc50b28191e862b78e2c8a3f147c29e87a10c2e55f22c9cec92a1e44bc36f8957053d147e87485070b26152c28f8bc6908b02a49814839aa1e193c883887b11fa211432786db0a7a193430b861b2afa224441c488d98f632fc11f8cc8908b43a442240e181c20b2a43dd515225d0a7e4ae829f11712116ab589be907335f474a823f1d6120365aa83a08de347b44a643b7aa76126c44d42b789da23c20f9d1bb130d052ea9a89bc824f21140938843076227fa093c3ad076620e2031caef174d0186030830f0616018c091d04f1671018e8e08061a61a0104032802b14b201940638123261a01140308385008201c40158f4900c651141849405209e439c46d406380ca031c0628123156a018c0158f4922420a6c1bd806501824c3402280c70746031455a8061008201c40158f4900a2049c2328983157e46d2093d43d11223962031c29b00c6048c232930d008a018403280c1018e01c40158f4906f60e8c09388d911b623441d68bc0824f2afc9f4406380ca024c9868045008250f40918061070a0194062888f0182031c03880b900563d24048837b074639645128b1103e64fa449a82dd27ce4abc03190b3274e40740f78c74824701940628123018e2ad2091c06501260194062930d111e00ac7a481230dbe0ca495780c1008228641679121288a0a6c09382b708ca44fc31f895d10ca260c45c893d02023f6c40681c1029635246e842b780ca048ca2282b70c7a22341c6d3c912f90ade0158f49214e343c6e48d69107a39fa091c065018a4c3402080450182031c038802b1e924fec8c38123056e12d4323863b061209f404888b318fa2afc8c2917f222a1e049c586b515de0b1c7fc42b7a61a00ac7a48041056e0c248278f94856f4c3403280c70182011409184650122014414d838d056e22a44669229139d)) (q (ReplayFast.packedGroup 6 0x96e12d93028c4313ac31093249277251449d897712e933662ab82ca93eb27d466c4eb981ba09e23b8c771041534966928ecd022e3332758c18f0d863d52754cf55074616a41ab4cdd99ba26124fcc9f91cd13a0e443846b110534f68388d3d1d06109473e4c399e6e1a7c61c4e99a17a39b274ac2b9268e33ca6c8c3a5258a364272cce730d0239b23dcc01f0f71346e72c8e849843308409b8d1a9d23430417d4e5b870a052a72cccb11ad62cac72d438999520e246554d979ce639b42058e689b273c1c785840b1dfd361e10280608297052c03082a901320e0c0a581ff1b0e1644771824b049a29126a1c15f02b2223a65fccbf1a86365c27a8d929cab02bc1d34e099c9246e46b24daf861a09e26c3c0931b0d16de2db90691e2536ae00d80af2925361e3ab814a99f314949094a0b94161f8264cc0af0e1a0e8a3fcc6d727fd154e12f921a897308042fd4461887a25741fe425fa106097a058d433016202d41a942c5858a0b2c335827c84bf1fe429684e3259d052e23086470aa6469c2c8855308c2141c0a582490dba160457f825f277217ec17d82ab12ae4e0c67c425f8a0e08042a08d87061a155c411825f0b5e0efca54425f8dba326412f414b8b22154c2308507046e18f46d585fb200a12e476c93bd160236bc20d814b1bd70e0ca574dab8aa611842c8863d200a08dc0f48e0893633fbc653499b9ae237440f68cb68aa7024c23085910aa6141c1c1837d05522abc25a85fb101a20b47e988b88aa7093412582370132141c1c1837d13362abc2fd8552933707a431e8e089263057449844b99aba329425c8dea92bb4da42234891967e46e455944619b561184126900488c3093423045ab9336082a230cdab23fa16042c785911b560a6ca4786df05520ca40bd817d1306118440f83b3130911864c1895d08da1194676889112fa16ac230826492bb22e44c1881f00aa26c436486f712b926c64f792eb1361213e427884a9c97414412f4e2b85463c826fec4751bf9387e04c8ee29c133b8c6ae8e311c86463c96883ff01ee340a6fec6dd1bc137ae7188e43231e106c71d4de59a4625f26eece4b1caa102c7274dd3a5961034a0d4a9589d63fa454a4dc988ce38ea6e0c1d104b22c6a4bbc59312ed36f610582a7243536e66af8e5103f6329a6d7cd71190a39526d5c0991b5536b614392329b57164412682371dc636aa169c96512de0b4c4324dab9aba38fc6528e3103f632726d4c98712de260c87288649b230e8c1d080b327b9346e8178c2109d61f32145caa70516346a3fcd0830a5a1fe4a0f825e907339247378cad1072371a6c7ce3f194a38c441c8dbe9b1b207c4c2896f1642260a6c0c1e7054e078a6bec1bf06c535ee10582a7133535e62008e4a9aef20b46a7cd651cde07ec6564d499ad63a140fd8cb09a8f335c07c8f3b01b20a62690c30b061a3fc261cd2c503be4c3c02383a886970d2c8ab4c1f98721b02057c0af2ad1251651589a1183e2512678c6ab26f933b649e8985103e257445c819d21a5337640f83b31305335e00891fa98731c142d74c25967e30e42078c248be7459c79985f32305332e79d8298998f1994a7e4cbf9a86140c27c8ef4990f37040f14ad1990e2b4465f4c2988e60d4a473c8e7185132fe6c78d96904f01544134c879b5e36a46c849f599da335c2058cdc937327d44cb48e79dd2239c21089b891cf3ba478b8eee9097212c47349e991a601544174461837e3cdc1b184610d5627a2614ceeb1dce3bc42018f18983f166482d489f826e121a44bc89f092a225a5d5c3752a4d2c563338a2295a310842048daa9577251c41289a513460c1c4b04a6f962a09f251bd17f1e6e099a4dcc40b1dc91ed60f087050cce06fc1b181e103be33f43828015002e1ed216bc2d705c626e2160cc292a6d0a0645b8ad11181044e2b182c102260a024f1c01524b921fe44383af10fd2136250884c86333b6418c48f1919a237446c880b11523f1446845df8732177a476cfd90d2d115603481930bbe02bc00d439180ee29ba149c013253d083e4ee914a828f03644f14131828e161409884550dc215f45d583c9295e161c10791550525083e22a813106560e44107904e8723051c2c58455079204c410783908de323b455d439188aa051c896837d0b0e2fc40988c730b62233476c884911ba086c47890c311ad0bf69a985c8828f04c497c84548263081c22a813105fa0cac2de857d297e051a17ec455026214f419585070b7a1b845f885870b1615f40f88c8708ca2f5c17e8fbf0de104c62a48131146e44ba0a3c549209e0c3c1498309020a33c2098c4550792115451b8549026218ec65f86e10b9a2bbc5f8823708e6150c23a80f7183e091c1c88cc7207a051c17d43918b620e4260fc4550dc217342a481310c762bbc5f88a37183d32fe37085cd00e2328c5f88aef0602332a29fc53f1f3d28de19584548aef11dc51b846288ab32fc2bb82930db6187432585eb0612062c328817b03064b541878d21218e14346ab904509de282c1e084549a431b6c30e864b0bd619448b8860f08ed15de65f820f053e16c47158e1d1b7a15dc6ad4d198d1218da614c59d0b3e30a21e7c3cf114533be16f9180922f245c515893692234b7475c86811d6919ce16086728c2f186430b48a7915628ac453473190a60b6c488454f8a9e) (q (ReplayFast.packedGroup 6 0x44492f80d71f8a1a74378887d0402151c4938ba111334e8447e487d80e2094c4c247b9806202443dc48598de225144d94851870644e40499551070a02441698fba8f73030c06485d08dff158c11840e181c2080437f919f0a82151c32386310c862fa403880931652024404980b911da1bc442891390f721bc41bd87cd26b238f2428c0b9070238c46df8ca52aaa35723dcce411c6236fc652887d1ab91bfe8cf809301c2191c94e88591a7a0e14354c44712f90f160d880ab078a032a335caed217655ec5ca46018da6053c58a91068917260c432896f1a5a2602151ceb914de04d433589150595038604880e1054e0a8c0498d4b00e2082c0a790e1090e122c90d8781157e2142245c6d300e2074484f8bdb15a1121e1c2869c85470a9c1518f5f041625240708093233e0bdc33386d303d202e41908cbf1f16154c52c4321870a1a52151cd4b01c2024c8cf82f70cce1b4c1059139289e01cc9d886c12af61a52089c073222903866a5848b0642024c07081af05460ca47eb8fc3041644e4354923314a20b2a070c0930642122c6a580e10de202e410593211292537c3bc8d2b0226110c1588467199d044e03880b9070a0dec12986fd0882414c5018cce81c318cc32282a701261bc4190848b1a9601c405c820b2272180424380e124662a4437f85ab199a279c793888881c332fc1058fb303d201c405c811304b216b435a80e11c6e32947c5852d1bb20adc5824487a2723ecc23286f1070a0dec12984870f722a4403880b91342226466847b98152044c12c8ebe8c03352ca9845ab89c6139c5f343218916352c049830104160a1c0d78fd70641122e8cf80931c8a16ac6a586f103d21de485d8fbb22720dec2458cd28b57352c03886010b56024ca0c8d4b13de0a8c3dc49ef88ca0a6c4f7919f1b5116ae038824d060250640d782a31fae16aa300ce450c020a8c04987b98de20a0c0f48e0d194a340c72187b91ab9180672280930c0207a48cf86f11f7518060498e4508ca352c1bd808300e2082c8cf8b9f0de203c49d08e3714a2180455f4ebf81964e840d880f09d2b024c1804e45812633668cf83009383270416e888693df06c47ea85aa93cf50649158cd88227044c84f49c3a15614962928ebe9113270c44489e7043627ba6a5c3831a950c861908e949a97467c76e4a599e4229649e690dd1a963912582cb05142d3b761e58edc9d23091c7484edd9dba024c7a290bb172a02441c086f1088e37927a2c46507560a6c8cc4f05a176510276ec0931db93bd635a8c35213d3b7694e885981222162341c6810d063a3a342ce870cfe3a22339c6850ce61b02375c03b0dd5018e34a904100c53b4681685368b5744e42d546978d5a1ad434b4d1d8802105c7824407880e3472763cee319d60b4a761c9bd0fe2275a568c51311d927d64fa81f715a1164e0d385929d7744d47c34bc19e8a0842497d3e1178124aeab583012741245693a8ba109da29ba161d3c70586330a42ac92f122a24ac10d88549b6b36d47f64ddb86fa053c7aa4d89809e006a668cec71dba33446c44ccd9b0a3b446668d4b1d85113e75d8ed1199a376c2278e929de74d449974a618d2a298434e4ea19fb2441a078c6f1120a03c481d88fa89f73a847ed8ef509f63bca7edc4f309ea3bda7e6c6b122753bee97991ea960b4acc5a74875930625bc4c088fd10ca1cc62498b0485af1cc416b888b05b221d2398c7311249283e8c98e2c8c7355fc8d744818c7218b46d2407b81c601ea0e1c6b30d52283a03dc07b0902070a415c82b11b13b7e77d82f6894f129c76f4fc58602216617b86672881215e42b88589057235c2498848833b067c0ce882a9f3b394c7cad0dd1add039e0c580e7015d3d26112824e9beb3d246fa4f738d6e4bdc1fe4f49a1423f32263c6c9098d37fe11d8dfe9ca355046af84f91ca10fa600c83e91e253c866b690dd1ca1187e8ab861e9e3339bc91c8e569e2f021c0774e0f9f6a2cf2641d49709a6320a6d7c1cd22c12b366d78acc98a33c5c7274a5994b2329a4fbc9f71abe34146288e0e93ef43744fb8d709e2f43746b54e7b8842102473d4f0b82b203ca783d085189a0982428cd65195a39bc0fd8eda832b24244828851032a23e23ebc06f016d189631287d693ef437482b8cf691e712b425884b313ed213e7378d6503f2388a426c84f109a23ca77fd159271d3bc6303877c9ddf0dfc762c58b029538ce69494490fad368e01880f89aaf1c140f347659b7e1d947194ce38d8214bc3cd446381f247742314c819cee103c7444c678b16396a388c1030e212e06a248ec496ff1ad4245488d911a2dfc67181f919012dfe0fe81f71b450b5645a88c505aa22da545c4f90a65194e0c386528baf13a42eb43d78d8e0f5a528c18518cd096e2af825a93e31b7c52849b99aae172a4c9c6ad170120ce1d58832926f03045bf489780622a2a329c1790ca50f5e1d889f0876f0f5c1db8896926726e44c94859926e24cc24c885894fb43cc53e922a9dd742ac332915d24b9308661084e7205d155e2ab91829dd3053c3d44cd19a963342772c26517ae06146754edb9aca40fc72440f19212214424f890481df03c4077801a9db30a4c8354ea58ab255aa070c27d01c209ea4c5c98b1c91118e06a846292ef3cac752411382261b024bacedb1c6d2516824855b2645) (ReplayFast.packedGroup 6 0x17163068440821f043c1c8428d8d661aac382828c8b871aac1448acc89571b7c152951e860b17647d0412fa032365473140ff8a9201c403280ff0afa519207fc12f0afa2dd433485bd0b8617942f683850b8a03fc2c3807129520df4a8288e7087a32544ed89d713aa1244736422fa8aa278c524412f8b8a15245a585c302fe3da45ab84ab097e2d7207fc12f070a03fa097c5212af903fe29085bd0b1607c431884e10b8613b44c5822f199a03fc62288a9119622bc10a8b1281ff13b42de80710c62138431e85c50b86141c4118e0b0bda13c432a879b169203fc473843d13ae276c4db894f105e246c4ea84ad034a0b640978304999b16f429085c506fa2cda4c5c311131602c42f683d4997f2b442918c92997b144421a94ac990308044a64c25806a10dc8984c138a0600840fb81ba89031434240462781a2189c882802d16c23952603cdb11b552f9e0168f4297b7080c0304bbb8c3a462a5cec07900c9194e088803f001e194c0ae888e8bbf05842ef8a1896f72a9ca2a4b4788724592594c66321a12c16568952293ef407c9ab49958daa171a491c6051d5524660328130922718148b842f382d61cd2045cbf101150b0e33392488117265487d838101150596a0e89f681172ca448c90fb180e132436b808b02ca444c940809905862262045d0fb168e022c17982cf1652246436b8c07173a0ddc9cf847508e618fc57783f51f160bd641789bd138e20d44ec408b85e643ec60384c902b62e7417a808b012a021c89791d91e762dea045cc69011601fc79d91d885eb43ec1e58923180e2ca417a82ed05e60b3c48980870c56182c58294b89247301c48c8b2905ea0bb45ce8bbb0dae248a5ddcbbb21d218ec23a8afb182652e448d4bbb8c76151c2a0862f1c0d262601580c713112e9e34a89230cc619847554b9d923200325bdc30f0c3a4a640e98a14968f0f2c87d4b29870643ea4cac3bf21f525a64ca910112d11e763ce8334964b377473d8c809637058c34e4b158412018248cc09912312c16119822d09d2157c18887e092472db434a4919a1f6526c36b8c0702c60e0c8899281198611cc9d086d702c643ec1c1869b0cc6301c34e84391f9a4a04889815707960efc2648d290c7618fc6d1923b01aa28541a9852f03a22b4445449139232244c40b883512452bd68b7825b0d812b7623a89bd105e50a44ec4ad183d2018468f4a6f997632e433f8cbc87f30fe40c9493392663b0a399c2150e65296601692bc944708440f84a039f6646c48b549ef8d3a45bca20498ba2c2515a4b9cd592a3a36ea49bc0871e7503b62ed80cf01d90c76150831c925701840f848eb81ee343a3f5c05900c112f60b191fc820347f43f584bd006203a40d7830b0536058c7d180f70ba202ac6d882a5162204023f5c7eb11b1231e03080ca90ab10b48ee410180e2236c46388d111b204041d692a88cdf1bfc36045d791ea35d4451436b8ac22e9a124c9732ad501e6030805b00b201e406891c7078602ac1bd80831d5236c400d41c9849248aa040c6d32af615fc7ad4079818e01841018b9f012223ac314836b001a18d431d8079252e151c8cf85410102147c0e486051a523e042b0890f10aa093c9d08bad1649072600680c100c2016402d80710c2645f4955801b039224dc04990de83933a44180408180c22e7c04888eb0c520dac0068635018a03048cf854100b2263430685d7142607245c382fb010219bc6a241c980c223ac30683ff233e07a40e4824f27422c8c8c7436b818a0304030805900b603dc54091230c1a1ae41b58d21090a01ac5dd48eb80f22e7c04180c50182018402c81e900e23cc475e8abf11d61b1406e8f8b131512a630d84a891d72cfc5598c2521b901e60308547233e080c02c805b22c202ac06280790c7618a447580191d7a3c4c1ce80910156422430284ed003201c404991150de224ac1808e4691d72d1c030485580e2024c6d3838686d700340b191be80f3018402c807906d61c34758436b80c208142a0807900b60164062801b292a4b047644079818a02ac47580610156016406280191d7a016c2a389ef0f020e747608f3d1b6253cc37e80910c82018402d80590a8e02ac06280191d7a27bc10191610a8201e435c85f706d501e60308059018a006475e919f03263c0c3f08add0ac2204c03c82fb06fa024c7c593a110a927be35d937b211d0dae1b58eaa93cf38746ad8e291c5e10848dc484da12242ac17f484b909a212a38dc5c10f8d0c16182809f0e35268603281f092ff01c440549498a0e2c6a4a2c949128a48d49f89392929318f47268d69211629fa4a2cf4f2725249e20481c692431b041448a22922b095c5bd48519246205c1d989208ee316240a540b7807e02da300ce15194207ec6ac40e7830a039a146c28d03c1122e4ec89bd138e4c7441743ed954e2e72070c0e110fa0fb43238091070a41ac4ae80f687db024414d80e1054e21f448a877107da467c245860103d22142245c093022201c457a43eda33e3f54048913901ee00c41be838520d6497c1f6895d08ca3b1c24547718122038448a887d233e0a9c493857f0b1a2514348868b02221dc24a2c093233e024489c820b05ee41fc6e0944e924f024c94e49158f720382231c46308ed23b64c1898726b247bc4bf487da33e03840188093010602443dc80f301ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42243338bd70451092e9008baf077e191c04581070ab6092c35d86b50c76096c4c98f810656290c17b8f7d17c9092e90086d7077e08a45b9855b12920bbc3338bd681030bbc0404229a402156c8798d370cce0bbc4a441078452041c5f4422984960c44915822900f2041c3a8866b00f2156c3488de0862308a4125858d062201840488cd88623092c08384e7045201e43a8831100c207fc2ad82a71a5642eca6694d10ff64a12114d17b0e06156c1258845118e54340bd8ac30b1a06a417b889110e609641144891820e092c2ad8845118e1d44900890b03e2092c381855b108a231ca86817b11222b0a463c1af2a191c0e3818fff0e0623b42ad824b108a231c90081070ea2242c44881f09217038415548ed849643cc3a8889d0e05231e381858d04961d44774887321e62276333910690e709940ed8bcc8e07092c1c1809122f6532c1be8fd721561bc4669431180f2193a083cb9f070621cc2c6917b10e61d442c88091062202a4a658073070a041c4488fd708ca0df41d2889d0e0612d483c892e913b156ca2494cb0cce45ec188875104b22f1c883489186221d442ad80e10422081c2838b66820f018406288131e623c0c0c9810711c24542439c24b22f6156cab5922b0a1e21cc1c18e6d1d0a393c6b5924b00521d743948dd71c5222441ae8cb091231a0c0c4916090e7532c048806b06fa42aa41ccd65104b437472447fd930640ec4b741d59e5213bc0ea827c8ff708c400c827c8ea3143412586c324551c0e05490868d871434369855b0d0e38cc8bd46b98a9243b222fc5550b5d117622f94e108b91a0e0388abe817f02fc3819576869f16a41d0834f0dfa4dc2320d079041622a22b3d0191b2a159a244c64701fd11fe2218466889f1c2c41181f0889307a4030442d88e650f21b8cb6104150d9622491e286170bdc17f830b178d0a560c5829518990abe0188f4d06ca10e4091803102ae058c0ae9117010e227449880ef154e3ee4157869d029e33c42bf85870b1a39544168751141619843238eab191e22e2157c12302ba055c04380ef154e058c88b889d06ca10dc21682af0262113c1c386db0c8e3ea41b885c6889f0abc091815d02ae021c0778aa702c6445c44e8fb9085a0df444f843702620a6c074847111d90abe7dc812302ba055c04380311262058c88b889d06ca10dc21683ff055e0df444f8ccd089e02cc1d1444f905a4d645a443718d6a436480342af86ca10dc1c38fb9024605740ab808701de2a9c018893102c6445c44e8439085a1194157917f1caa02cc03e86b50ffa460c0848e01212e05542898547204a413c66e847e855f0ffc2328371105a113c24486b5155623f415788731bea4374574444fa00e2bc43858bc3204a508c227451b80621ae223fc9110ff6245a1b2c377024628d421c8437085a0ffc018851b0c8e190431783830d064a94059847f002a44a47f989310ffa055c0ae90250d3e042402582a31782188c1b2447f80621b0c06a847f00351b0e09180310ffa1ae600c847f810e03ca107c49f08fd02ce091817d031601bc059820e8d07048c1c185490a7a17042a181311be205240de8cc30d0605f40c5806f008e083e077820e8d07048c1318c87002a012c3fe451b87064a8476c815d222e055c0918a35087210dc01885130d3a1ae4361929316da409441286830ace02bc28d482580e6006c5538c73041a0f3c6c746c3887210b476c889f254211c423a80e905361a7447646b99db21a160918031010e24c2341d29316da0ea42b3851b97024a921ecccc90d061a12196c6db1b390c86091808711390c3618689771d6d0c361868ead081e3a8a186cf2b08163a7a157c9a3128e209475789a4843b08746bc8e4c843b102420a8e74840b169c59441879bbe20e20bfd11325021f82093c0311e85048e0938b3f024605fc5598b6f16ba10841ec417f83d201846224127840a049c0c7817f0702231a093c21d030e048c1bd8b6f065a1ae4361818f0d620c841c08a5b16963d545ae867d024d081615781230d86063c358817f0d7e0c343248381040a0dec95b8c751eaa146c5a5430d8062481c21b80f7247649fc8718362855f048c929920723850876358817f070213420c3c6c30d6248142a4821d01fe061a10ec363037e2e7490386470261061e0918b6f15661b0c35885cd16d20e0459f821d00522ccc2ed8bff16b9048e0c391c1061e048a0c3c8911a5a480c1878f2f06c60c340c38b3916262ccc59e82af050a3ed448548918c7a0d8c0df889116ae2c8e31f82089123475c59f81e9164634444484b239a5a480c1878f2f1c1e061e90181870616058c3654891912210542018c4081eb00c407a8b6100f22c8a696d1d7167e07a411b8c9d1565310601891dd188134461ff843b112124464888e9d1d2e19f474d4b23818a030407d8d7d1629197621b80f684db02445b0910c825b1974136812c92f34dc40218b1492c71b0c35686bb0b7a3c9230fc61f20790b7e05488c685b30b64211841d1cf90b6668784151a210b4616c897912120b444b642d98cea2c8c16c82df12c5348603b8af499a301dc12d86ff1045333e1d0825b07453336320862f1e49035e06b8f0a864f1b641934b499e1a33846d08a9d1dc1257e99e8446864f06bc19341c1927e07044af498b9b2a378a355d333108d0eb62cb83ad21ad) (ReplayFast.packedGroup 6 0x3a2a01cc00d046e01b442284e9018202a4061817d030a00ec1398057007205c46e74057818601b401d82731ce2008405280a90182029c11b818d0172015c08086f484e708dc06080c3017209cc11d93d71b8d09ce2d980a50152029c11b818d00e208ec10588da8477003442284e9015205f40c281718fc60b7a01dc0a501520304053823700da063442284e9045a02ac745823f1c7e0ad40b8803b007239746e68a7506b106360f48aa320f105c605c8faa82031ba4010823700da211427480a900fa02ac05c81fb00ae1bec3e281011cce1d9c9a28e5e820307ec2d9853880db030405480c30172453c9e1806d02024e9c11d92c5169e00ec0c6802103f613e40b880570b6a16cc37a8c1b0dd21d9c733924b06f6285a0c6c0c1278601b4054823b258a2d3c01d80c3229e04049d38071017235bc6a685b309e60ee46b1837b011e285c8d580231fca254c066818d0ea508ee06093c30186453c08093a7274202e483c86f30a3200e411d8d6f1a9a4d3c2d984f314ce154450b83c70f7a00cc38e91ab003e33dc83f80db1ab2178c6b3423b8072146405c802109f23b42080c00d00da03049e180c3229e02ac054817d030a02e440286f3007204047108b4f06f6407401081ed00ae1bd437483451bda08ec7334101801a03049e1806d015205f40c288050de64e8405380ab0172285c047809104e6040432393d28203003401180a902fa06144028237014e02ac05c811707c203dc83f80f301b60ffc365833102021d4c3c181ed1ab2297c6b3836511290f8667b955519f509ce6498fc9275a0f82036c1e901824f0c061914f274208dc05481850172023c0488273274e46ac0668413169e00ec1f08a1706f617fc01084f90dd629c42d98df900da399a209c21109ce082a139c00d0122023c06093c3274208dc05380ab0172104c50b837b0a1609cc103863d01c117fe8a793a1046e02ac054817d030a35bc6a68d630bfe142c1398e21203909ce00680a9014a05f40c282011dda46ac5008ff504e63b7a2ffd3a1046e02e49d3820b042216cc1dc8b4f09cf1d4454886ca882707a41f0803b1f922d3a1f0d34f1fce14146b7425b801a096c3374363813e02f2137d38d0e4a1eec212867d0bf907be8e784e721fd048e2188c74801b09bc59c800d16de18f40918a79156600941b193db16c50036559812314f200941b18503001a2d8c0f78faf0e4a1eec1f08b5124122ccc2ed85ff084a2d721f0c363156600345b181ef024629e40128faf0e4e1c2438f87830bb2104c5d283e11ef612645ae400d801a2d5c137864716710036559812314f2140c20f86b116c600345af872514aa1eec5a8920923962cca006c00d03d244cc62246b19566048c53c8503004a0d8c0f78faf0e4a29543dd8b51241a4824599465d84da1972137c26f16c628c45b7800d05361afc358864d240e29e41b18ab31e72140c5af871f0e4a1cec3dd830516a24824a3c8b32946309bc5b1863b16ae00348eb811914f109be006826f23ae14c414d91c284df14c414d800d0d621afc1378a79022a28c2006c12300192466038891894b717a487f49358a4624d251fd0450b4618846f34a3585de1942383c50d0e0e411431b4a2988a62e12505c07900bd08f611e8e0493f702bc1d149a38bd62fd23ffc84700aa1ffa0fac1f51531264e0fa94d492ef176c7fb493190ca03ac4be423d847a08fc6ff423d9aa208f46c1416f82de1e9c389814c925f186c51249179b2220b2488c517145a442c3de8001256123b680784e3242923967608f7704f9231e0918f028e0f03fc38348978246225a16fc2df20dd063e0c78d20816702ac05947b982461ee2329c1230ca50c760cf831c87db1afc1f643e980260fa2448c12311c921ce36b8f9a8b871aec2e141a185d2520a0cec1a10339041e0388106813700c404d87fb82ba048c5434577947e15da3f1cd7b04210c3e616844685170c3c145451f8a12147a3d0c7a10fa51f4603c8b0e8ea338ac108474780563262381c03112611b1e6de82108d73148459b466b8a1228a22fbc095015d116e1b4905487ef0a9ca7243d79a5251021d7c60d28810c4631f8be88453092c36d8f71062201c440f824b0b42260c1d585870d72261c03288b900aa32c424d822886230c4447e8071103e260c125896f0da20ebc2b48587130e508c18d8cef0e8e25f43e88f3513024d648b643af8db63dc412543118db63e44125c98312f62afc1d7845a845325f479a9358811b22a40cb83d70d8e22a4468808d213a236459888d6821f043c2398bae821f1b5c2c6855b021e1ad48bd8e33021e1ad4114410f8dae1634900855b021e43cc3338c3a821f16345d792010622092c26483f70452199c7ec925d03b6043a1fbc31129a2199c11443118dae16342ad86871c6508a65d7824b0992480436b855b0d32290c167837f075608a42c6808b020e15a488d944916322f0c07b8d2113f63e2c18882e914fa1f8c087925c8623165456e424b84521b5c2c6808b175e4804083855b0ad244b41258699059e446ca24847509762f0ca65917b056a407c2d685f706220de4a58848a8497199ca654229975e11cc12586d70b1a022c5d79201020e08a4349868b05de18bc23a8bd329960ad42fb837d06233bac14983f6845346940be86d70b1a48042ad8993129213ac290852305de)) (q (ReplayFast.packedGroup 6 0x304251ecb71096212b43c99276946b268c518cf971efd28be5b88501066a1d643cf8b4d142a29ec6218c1517f601ec6274a1f86ee29323cec79d14f5286601180271441285e4d68b7118ae2a6c6088027084e28568e9949091e712cc25688f307ca27ca509c4b309624b6a508c58900bd28264d68b6a80f7114c1ca835311e601ec2648068940f12cc258876b0ebe1d843a98c63068528168db89f19f2e485a4eec9dd144e07f456f49dd83f207dc53249af8842109c54f49ad87062d324d1c4b3096251f23b4c7692921262e15089c49313330464e8c7a92d326bc97389ac92a701a41a94951877e42da4a4ceab203124fe4348140924301a47e4491d8a620502487c4672779121601c80ca87e7006c1f9848492170734478c2a7040d23a635b86c8906b00c42f6433b86761b5c1c08cbd09950cee19d83ff106a52b2471c20b0ef6018a1fbd2bf04110cee19d837f295e25f219dc6d70d2a0cec1de88350292198c82083f7055615046fe897c87ef46b419ec47512f90cee4be833b106a1b5c19e94af08ea2c641bf8b8907ee05ec7cd86950292148c29084b52a96199c8d18a1f152a556218ac9bd13aa0c544db4391872245ba470c08b01ed233e14382b8906b0ef42c685110d3a1b5c045850b25f60b3c577833921c20e041bd84d102fa3d5407b851105ea50b474c480f91be23a44678835101d085e6b28e6f195a015e02b8216801b003448548b1801a28d2040c00d01011c1e0068706914300346684895801a262a447c00d199905fe006817e90fb00346a145df801a177a1fcc00d07f10e460068390908b00344c44481801a1202124c00d049120be0068b74825f003409747af801a1eba411c00d16f50dae006836a9043003464840e1801a0382402c00d10f91fb600689488fc7003449042a3801a0a8a38dc00d0e3503ee00680fa8ce7003433947e1801a381a3e5c00d17811f1e0068dc48f8b00347b947c3801a31823e0c00d19c51c0e00687028f47003460f477f801a1f8a0a3c00d028d13c600684f08ea3003468c43f5801a0fd2187c00d061d15de006857688ab003422a4459801a116228fc00d0a3d050e00681428cd7003433540dd801a037239cc00d1b49070e00681c28e63003488e472f801a28622b0c00d0ac11c760068da68e2300347b3470b801a382a37dc00d178d1bd6006904c8dd700346f146e7801a31a2365c00d19e51b260068c368d8b00345f746c1801a2f0a35fc00d19f91ade0068aa68267003409946b1801a2a02353c00d0d6d01a600680688c6f003431b466f801a2852310c00d142517fe0068a108bdb003450345e5801a52722f0c00d13b9177600685ec8bab00342f245d1801a305a177c00d05dd16d600689508b5f00344704589801a223a2b8c00d0fd9153600688228a8b00343f04519801a1f1a27fc00d0e1513ce00686e689cf00342e8448f801a1b1222fc00d0d81064e0068192889f20bc4eb89bd13a6119c38888d2880f04ac39843a580c2324a09acad101220e0c1be8135160a386c7118fad22f60e941e7808b096d04d60f884650b0e04c45f88d9111e1029e108800d014e18ec48786350a923aac2f285e90bd6228493a92311a6e4c5c123836f02f2060c09a919d29be113c1df8406889f3da4203cee3076e119c76b40a7814e18ec0f840a78a1252b41239515014e18ec31a844f01ee55b42f385e90bd61884434904f1926101c45e444f801a142412380a7121e48c44d1956c84b3003412c8a3c814f0034284945d014e147a21acd031c7a38c45418d5c876f0edc84c953b1412127c5024413886a43c21f0c93f12d220821e3c91b123a2d6c48f43bd865606cc8d294c307060ee631f81b324fa022c2399441198e03dc4be83811f150e2ea2d908686cb00342ea40f1a74203c21aac3690d3d0d160f987a28663003422742dd8d6630c2139c8c700c109065128354844b088412741cf839a40c42d18225039e1514605423b801a1b8c2d18f6b29b202b457a422d88e23aea115c5a31f9e27c478d416b801a168c0b58e0b0e1651ec4d042258b1246cc0e7c00d0b121b5471a85c8831b23fc482849d091e214c585890282e30da41d4414183d2018483c413d801a141c31a86290a82284c6948da480fb45fc03e8cce827316848bf8ad482030ac46d88d88814f168c2a540a591fa25bc16e8864814700d492f406d8a3a3fc437882cf00da4edc052406d812e1ad405182cb027a04e428e801b014e117c03640a7839e392a052cff1059e01b437840a38442089469b406d8a3a093c7a482210b5d015e73785171cad00e60068071007208dc03688450152030487480a300e208dc0368845007243a40c58a510402498c054823700da21140528a51045a029c02b40a399a2081a02bc08f045500e611b806d108a13a405480c1018602940be8185007235946b78d6d0b6613cc02b94e301460b7c9c28a508147030463b8d6d014e029405c8d41078e023c00f814119ed015e05280a9014e08dc0c68213015601c4167823b0482082c39788b1273a238a01cc03b014a02a406080a7046e01b40c688450a9a01f4116821301862d340558071017200e45178cb5196632b4655823f0b66329415a823b1942082c64588b111c6146494480a307161ef43e187c10e721c743bf87cb0bc217741de85710d921a9a01dc4ff09f2) (ReplayFast.packedGroup 6 0x43ab8a88800b00040028a8900121d5c0028a97080612c425680068013001454b8403152612c425680c7000f28640044005896212b400380050f26071a005c031002e03cc02680170062055c0ae8454800f2b3c25884ad15a6100c0038a270046002623784af09621e443ca87830eb213641ed40078002031ca5a8ac4800713dc01183350eaa1bb43ac879f0eba1ca43a9878300061a94257816d02ea1a8c25884ad03f63e645a983dd07b6002406684dd249a3e8c8358535028a3f1c252823f17790016201834880030004002840d09461ba43a9800b000e196c6198a530fde105461740078002001400384a2800b000400284b3096200ac02e835f188e30cc55080db06c20d0c01b8f8300350d86000835f000e30ca1afc05d000a01ec1af8c2723c22a4a1afc007242d0d2620a8c42800f002c206850106ee001a02ec00b0002103402e8c5308160d062118c4e865f0e0c62b405d8016000420e840b15be002c20e840b0002071c3a981190dd22ea450981891611002e000800b17a22f8426d92168003002c02e8001085e1dac3b08348800301741bb8501081a0004003c6e90ea60cbc0038c10865f1d8c3b684b3095e287426b835e800f307460a84fd082a0cba000c05d06ee12cc25784b11346284c1a18341000e000426a83330ea61d7c1b08a4d17b62be202ec501081a002c25984b117a2196c61584fd09be00ac03c8c2f082a0cbc3a986e914260d0c57e803704060172280c40d001612cc25784b107060df45e8865b185e302420a850109ae13541af8f510681140625984af096228745038343000e0d8226fc00b17a2294c27e92951345136e3b1876d085f0e0c1bb850117c51036217840d001601ec1c1837717c62f2ca48876b0ec2485c26f442f881a136c27b842f242d136e26d86e90ea6492c4f88ade89b7103425984af0962268c1a18341000e000401b84d506661d4c3af836109b6287c206442f8dd228743a9924b06ee2b22206c42f0dd21d4c206442f80f6485c340440d80162f449258ace8017001403d8511295a0e042178c26800b002c002840d0702196a206c00506cf00cc209807a800b002c002807b17b21034542843906cd1036206800b000a2f645e884b329161e143b089f10ca62f8406389a71481194e4f88a1315e612cc5f089a7148251444bc440d800a0ffc1b383e3081a2f721b3c00b000a2f645e8836701a61e143b08a1315e6194c5188a408ca701ec25891e909bf18ec5f0436781d22de406c8504801700140058401185e0e045ee400b80161e1c3b687850ec200142598349070a0e046158c2f06f646f46044349a42e194c5f0400b800a01ec25984af0962522c1ee83db0016002426f84dd06921d8c3b6836707c6475c3fd8bd08a0b368c1f1ca8507022a4a002c4b3095e12c41f184030a0a0f741ed8005142d141625984b10f0a1e243b0875906820d0c26a8c6287c70f8c2048c4f07c6102420883ff0a0a034c3c287610f19141628289a30dd21d4c8e48a148a0b298c54f802b0a0a44c45c14505818e2d8451a43e387c61d4c37487831346284c90b948b145d0f8e25784b10a0a0f8a26cc4d9066928d65a3807a8a0b1e143b089a31426141490b8a2f945e1e3690b8a1300f61e3431d8aa118662c24518c0c714d91e364f884a28a0b1e143b08a13134601ec2058a2f0a0a18ec5324505881601ec340802708161e143b0878d0e5228c456f80610a0a07a49324a3194262f6c1c18337161928be52e8b0317b6314a50bc00909b254441a14a1593e23172504c63f00f5281620e8415153d27c631d807a935f1044a45472d8e5a034a4d6c6dd185241d407b479d93be0efc4e446818c7630ca329ca1313462bcc5ed8a408bc7475c03d44a3a42e268c53243e387b60f7426c80050669034e2f180d307c5102e4f8906480f701ec1c08b4c80f72d344d68b710816128c1ff807b17c62f742128a851582194c38f8fa5254e2ec2329c75f06ee1406a488bca80f7128c1ff840b169a26b45b88421081e26bca4c8c5f18862b6c280871f0dd21d7c4d1949117f601ec60a45019f4a4a9c5de44a38ca6102c0118a09140a2d344d683770946317c50a8c1489472dc428083350eb21e7c3a9875f135a12bc256879d0946307434094a1177e286c5964a058ca6102c0118b4d135a2dc45028a3d022e28d43c18a31294a0ddc5178f7f142e31243ae95530e522c3457081ed16bd28f6329840b00462dc42808fea946326b45b88bfb0f3a3002502c9ad16e22a7c3ce8aa48ca72d344d68b7117c628145ee440b969a26b45b8865317c62f742058a05a90e1fee1bb8bca8817194c5208bdd14122dc420b842508162f6454287fb17a9194e5048b710ca6108420789af2932298c62187fba2d22f9c3ccc041007e1fea329cb4d135a194c62f8adb005228545284653935a2dc432980270f3a29a44d68b71004e1e74504879918ca2f6c586802b140a30045188a12940b2824882479980562dc4013879d135a28148828c008ca7282432989ad16e22b845398a2714f645a45368799008a2ab43748a131589194e5a689ad16e200a43ce8aa514d2194c9214a0994122d340638a3294132d045b88a09147a297c210840f135e310c533c03110a9297e0118b4d16e228543ce8a5186ee30523cec5010f3928f60118b4d16e2526450a8a3d06ee))) (q (q (ReplayFast.packedGroup 6 0x25f2085cdd31a1a4b2a07ac4652211038e7538eb50b663aca069c3990325033606689ed110e12844eb40cda1b636cc4ed40b780e20e04a1183010a920a4c7918d03000e2b2c0f485b125de02dc26180730dfe08c42da94b71bc902de69f823d29ae1d543768539094d021600386db0c16244a003c007010a033405b86050af61a1c38340cd8c7603fa05bc0850706362c04283831372162c003850d0db618ac3108385010a179c2ea85eb187e130c05b8a3f123102de36d85d50bd6179c0f482110412010c99f950118b20b1c1688fba810b001c05b858b010902de36d862d0c4218f431f850d0c0a41143754085800e1b6c316863d0c7e0e0c28684cb016e0334a3482a922f6184ca2e94eb0bce17aca9c921d010a4c546e440cd816e1b6c003863f0c5a1884286863d019a349c30985e7117230fc49f40cd816e0e0c36d80070c7e18b4310850d09960df403883850c7a0a6c684940f0efa54e461f859f0bd217aca1184c3037a48747188e3b00f6100c71c40b78db6001c286863d07063bc2042c1f32a323b8a003c383070a001a03dcc95126501261259198806f253c4db891b22ee26f2003c0070b161b6c0388d09281e54e494985a31ca200dc0f482a7009201ec10594ef26e244a487782291e3101ee6ab935d002a011c894809b00bb05140b24049854e01c42d184c30b3e1b6c02e820b1aae16ac6d6935d008e0124894405d80e24dc47c28b61016e010489482790b0a01263978556806f001c36d858b281e168c26180712526167c684953900ca00dc024828710d101260a08641009222bc10a88cb028201c40c3957d15ce44b4525403780e2001ca0780650b16168c2618d092a7200dc0a08641115e012410a88cb059a05e487a8ae7030d01262d88df71bd236dc64b8d4d0e2e264a01bc0070db6162ca0785a3098601c4949859f1a123d8c43493dd2a02005402391290136161c2c281450e5e155c1a240078db6152429e80ff0b7a0e14323862f09c21884a65871112320a541318934800b14242ea84ee8007056c2ef4001800a2d644f8800100062fcc00383811789001e000800317fa017456281fb207d000e02e8005010a001c32d8acf18662e8c1b38bd1006e01ec61380490812000c549407b800a196c03d8a5b022a2a4a01bcc2f000f0174002800701a600dc62980cd15ad00de0698007010a0174028807b0966038c01b8c5d1752311c4ee811508122a8421c80f518320e54a60820d11bd03d602e8ba9022a2a84018821922622e3a01bc0e301a6001c042805d00a212cc0fd80f50216305401b838318bd042e0fd84af09622d4c20487ef0ea61d543c186ed07b6137481140f5872a530410688d081c7034c003805d00f612cc25784b115be2b4c56d8049081229cc0188439138e274c4ea834d072a04fa069c08500ba014400284b101a62b5c56f8abd08a6554c0fe80e281a7001402e8051010a034c41f95531919038e10688d481bf10ac51440d3a07e001e042805d00a201ec258800706ce2f845608b9703f6034c5ea842b08a628a4aa9903d041a2bcc1488b79050a2322069c00706ce2f8402e8ac1010a2e5c08a8a8501be03645bc80d3243e0d7206fc07b000e0d9c54284390a09021603d80850c7e001a042c05d000a28246298ad7010a033661e80cd0812313a066c005187a01240018a9a810b001403d8085153600c48ef4085800a0d0454e405d800a01ec02e80850c7e2972042c005000201ec042863f17f10216002807b179e18fc32d405d8002017451d8ba3179e2e6a02ec05d000a000403d808514ba291c51389dd14c64b4c393875b038e249c1ff842314ae28842f491e4810b01740428005019a2b5c0fc80df10061dca06fc0050cb60ddc6089491065d0336015808500ba000403d80cd17e62b3c02280f515264e3438f8783135e309c21584531452303c06f80e30bca017a07ac06100f610e48b480f500fe231a066c00100f62f3c0668a890872490c3cc8d30819b0214000805d179e2b149c687270eb603342118bfa819b0174832808580022ff46198bcf14c90176000807b000e01748ed8bd1179e2f1202ec00700f632f45204049882252343f74007800a196c1c08bd8800b001c00281171465001e5a68bcf00022d12002c00507c60014003815d009201ea003c0050a3601ec0038049a3ae2f44018807b23be497c5ea8b790e5a10ba003c007006201ec25984ad02ae01a438191df0bda178c5ea8bd117ba0e6420089ad13e5001e0008bc507022fca002c00100f600142f48007006210cc817804900ba03342f0808508ae2ed40b19068819b00c403d843301b648ec00d408580f610cc2f4902f00620004259807500e644c42f08457158a2df458e821f17d901760d69068809301ec21980db009201740ae8f22809301ec06d91c50062000403780af003623cc024841517f5017603d843300ba060c44b405d80f610cc2f4902f0062119400084ad03260fe408584571e7a16dc4488ac517f602140b18b1d082a2ed411c892c8013036c018906902ae05746e191ab0216064a003c0051526001c0048a05095e12c425689df0eee2792004c0c7096612bc25883c5019a2722003c0071442002400284b3095e0174066c9cb07ca28144e3405d80022a245498395151a0e0c55280378ed2544a004ca93096612c4256879c800f) (ReplayFast.packedGroup 6 0xe1c2b09007091a13ba076c509295901be38d83d08097012c02ed46d0021012e04889990d6a004402585a71805012e940816102b6024402e820b0096418a02ed28102c202440ad804f8b124dc2025c20b270217841454037806e3e346af4037805200946824011a14600dc2c38037070a012c0488011200200dc076941d009e3db4585844511fe26449e883e0809f012c7c7805d00dd00de01b812d00dd012e0378037025a013c0b2804b002200dc0378091011605540af81590d763b24043810901de45a423b87cb021a072c1cf81928213057c0ac887d03a61f2a027c14f009600dc03780910706059c084804f02cf0df41d0404f84120844027916882cb0044076404b8022012c076d17b2231012e0b2801121e60244800804b006e01bc0f4808b02ea03b40b38a59040d03b62b4882d01da39cc7368975082e241c47a89050b2623ea0bac0910096022c1e841678afe1a440ac815f0d161e8c6a986ca82cb0244025806f03d2022c1ff816507a203b20b2c091011620b2076c3851071004601b806f013203b43568aef02ce05948a281cd24ba004410487d1040d059607680370b5a168c0489001011616540ce92931d9214c423283d1105a25a471140ed8132059407641678cce49ca0b2c03700de451c0e6904119e20bb45eb40ed81da00dc037812d02ab55ec37d412d8da62e9a076c09900de1a7407684eb03a23b941328f33166903b6678803700de3a842a3918a819f43746b2404b8b0e01bc29f86d5265900de01b804b0b0e069a01bc04b019e01bc15380370cea05141c18e9902ea39bc7398d651a163ecc27a802501da3842067c06f00960244800808b033a0a9c01b829b03d205142a385410c8e18c42a2814f05da0e141678d3d215e3e3c0b2826914060c52025c06f019e01bc0488f050c660554025812d0da60864471412d8da6059c34e82cf09ca012ca648155013200dc048900101162bec841812d06720bd2025c15500de0a9c0488aef038e138c34e804b041641dc020803f0e5d012e0f3804b008e1cba0e3c09102aa01bc7828037011619d40a2910f038e10a466e838102e9071ea568155a1463c140aa863300de08040e3821983a21f82100c6d302ce01bc1538091040209e46d68370840313ec037803700bb07a402e41c795de098413280ad13dd059e3339304828f1adc1054037806e2c6a067c5470a8218c43f0409d808245a201bc38501221dc4037857f0b1a00dc04e82010da60abc6f0409d82c61634048806f19e2053c7508541041652d42974037806e00c40ae85ec806f0e142c380910ee202742b490010116033c0188163028e0e0ca658975105a02cc05a80af01b606745928036819f1dc42c3806f03d20244045838310a2033a084c57f0a421fb2067ce491ce639b42108e0880df026447e80cf02c6059c04c80cf0122022c084806f0b0e0e0c0a3925d035b33744ba4147806245d488c80d920a245ea084c109019e0264048806103e200c40ae82af0bd904260678163029e059c00380cf02ba059c2c690010da6033c1558c4b0cce051c0b3861d0132024404581ad0532062c0848031010e0f320d6c61d0e7e2f7c57682af0062118a0b3cb1b019f1b4c04c81ad038e059c06786950cc60bb48008afb225e52e2067c0cf035a1a4434582ef276e033c0d6868b0af620ba0b3c0cf035a059c06782190c8e1b4c34a82f3043f253422381f28433033c8008647055606b4176863104320a647b68f770b8a02440458d3d089d086606781ad02ce026406781c720020aac086818b02f6191c36981ad05da087c0c58218843f3e6c2208aef0d4d08660458efb08ce4f4a0f9d41d12f9059e34593b90a99033e36980ce8267095c09940cf83e6071c0d682ed01320244800808b02c2056c0b380cf04321adc35d86b527ba09745684219835a07cc10c8d530df508660458091035a026480080cf0b92069c820864908ca1ebc35e9198834f02440458cdc825b50741c2838115de172466e8e98819f071c0f9808b200202440d682ed05060b3c33a8145116e230445a81a70da245e43a2873d043204b4067941d1a7a0e142328aef0b923bfa067c229019e087c6b58f891d1108a668b8cf71a26201c3ee87e70e761ca47ae8fae843f033c10f8e8d151635c210fc0cf0bb63d5c4bb873b004a1f743f98244825b386467f8d591c26140c2128b5f0a661c9409686ee84330bb445a82cf04d23db47de8b0b117d059e0a0821915de1a542e48655186a098445b88b51186059c456421982820b3c2b488b71182202445a821f034e2f5c3e188ad22b2435446141f3835a0b3c0489001011607cc35a82190ad205840ad88e90282087e2ca88b7118220248bc874d0e961c043ea91270b7222ec2d088c284332bbc0f9c1c7035a0bb404c80912002022c0f98219043e19943318229028208e413088b7118222d445f865f115908e63598d35031e0992114c099035a0bb40e38091011605840ad8afb0d7e420c41689a8843f022c0488099035a0bb40e381f30d2a08662b4868b0df608540a08bd71182202446188b50e6622b210ac8690a5607944f18c5483e7172437d857b0b0651220d6c1ad038f026447e41ad835a400489741ad8d3a024404580610b0e0e141c18b351bb6053ca0e882d12ea331471194cb0cce15320bacd651a1627e4739416d964a)) (q (ReplayFast.packedGroup 6 0x71c04281cf0c5a1b6c04e837703a6013400a800703aa52dca2e861306a250ec85581cd0132000c1198898839b0e041e083c9039a075429681c7010a01c43ab8ae30416212c73e41d587020f0429681c70db60274003860f22e1074e00386db1a723f242e441cf878214b41c080710eae04c20e6c3c10a5a0e0423281cf02624a5c0e641cf80e21d5c23283c10a5a0e0400581c70416073a005c3c107021b6c00541cf88ca0f0429683c90702001c36d809d038e1b6c8b890790c1e273a0e6cbc929e604c20e3c63d252e04c2005c2bb0a7a150c2e08fc90ede153431893150f36005c2ff800b061d02762ea85e90b424e5a04dd0450b423f24026922e807f3e1404e9169007e026a0dacfb3088106b603885dd09de1e6c2b18f790f89069e7678ed51d9605d46c2419d85f20b7490e4175804a05d20c6cce70cfa33920c3c497041e2104249884282eb2d7c39387090e3e1e0c5d28b6509323dea0b4ce711aca08dc11f92a11c6d055615782931e4503b611b80ed229a4f4a082d2c926e10396039917280331a2434983af02ea1a3c4ab81550bd6182c822901f003203947b6861f13860fea00cc6890d260ebc0ba80190d1e05547bb816900b9006634486930d1e05541d7860b02ea255c00c810527a600440498186803317ac15a867b003227da0c3d2ef11d505d600886890d260ebc0aa85eb1e5e4a348ff8fb31406537c17582b502ea4f4c42992ef078d05d63448693075e17ac34781551f664a34a6f810502d342042334165875e11da0aac10502aa17ac0b4816525c21b9a0b2c6890d1e05544ab868f020a4ffc03881550d261a242f5860b16aa407c1d7863f08ee0a5c0e592d5045a1c147e890aa82b313240da41558d260174347815527fe17ac13e80171f664a343498689075e182c31b8b550aed055630685eb04fa005c7d9928d0d1e1a2408283cb078615da082c69300b903f643f880080bb17ac008805d05d60a4c13e868f0d1203f43058fe081fb182c07e860d0bd6004402e82eb052609f489482e9056a05a43478689059e18744ab946d203e041403a83770e1a45242b0852506d6224c3d18187263220b2082c5eb04fa255c80f8f2321560e1c9ba810b020a0a1c0af828f03aa0f4433781550992159a082d37111e2203c83c863d192503f6306815880bb17ac3478689059e00447a3827f05260bc402e838101fa04141e483bf02ce18340b241678a120bbc2a5416584fe40dc7b681651a3e49a483c41658216203a082c0fd002217ac13f805d06ee0e0414982470bd609fc00b827b1eda3d1c347868902ca057c08282890fc6059c1e8863d16aa042c0a0861111a5059e2b8859f1a51059634786890bd6097c10286250d3e13bc83983d0820b17ac13f827b020a005c184815f8e0a078a07ec0110bd609fc02e829305e209ec082801702d21a3c0af83c91ee2073c07e415f8bd609fc13d815f06e20a1c5b0821082bf00442f5827f00ba0ddc149824704f6041400b801900263d1c0b4868f0d1214241778a0109de013c1028b550cde055431e90ce82ab0a1c10183d1099226aa02ec0110bd609fc14982f1048e09ec082801702d20174288837b067628040278b55203e03f60da866e80bb17ac13f801901fa09ec02e8386821332746b7405d8d1e1a244ab946d2291012e03494e08023022c80080110132012c02e806102be07c4155862d0c7a1b4c306860b0c0a059408483ab02aa059c22f85450cc606340ba82b303b60e2a0c6c1f105363d3c5d988a682eb1abc49481412742076c8f5415580ba0552084c04b013201840af81f10022042433381670d8904260b2804b20020264030815f03e2004431e805d0c1a022c0848e6b1c6e39bc6568d65223e4f440fd846d11550426800804b013201840af81f10da601740b280910022182c306862d0556022c0b3845f0a8a05d48af834b0b7e331c9d0810882eb07c431e82351059059e0b2805d25010596025809120020264030815f03e2004431e805d046a1814305860d0c5a0aac04582ed009e51b480f933705660f444168e6b229e24a20b0c1f105363d3c9e988a682bf017436982c30096018480080110c7e18ec68f860500ba1b4c048860b22e2119404c808b114622d48ac828082b31444a564135a74223fa02ec04b0132018402e81f100221a4c800863b070a44bc09a405d8096018400886930d0e1a3404c80912002022c1558c4b218e18140038c030c7a0d94a36838322f6050432084b712e9012e008804b013201743028007027a0d94104405d82b20174008804b01320244800808b0b0e183414d819d0ad221445d6893a82b7082410880431aad0426494810880bb056c008804b0d260174048808b070606b20adc5870095056602580110a1a1a1c346857f1c65017600886c300970044306804a800300043db404f8d1e1a2422f404b8096443c027809900220244800808b00ba056414d88ff102a23ec482890708da2c820acc6631246182c7ec82090422075c9b8405d8022012c04886c50a322662027c0870096004404881592742056c0b086890a32013c02e415982aa012c04c8011012208cc27487310a3e26620aac6d3058504360b193a08213063473e40ed82c62eca037cd1508463a1a02ec6c50421012e008860d00ba012c28e80110a121ad435686bb0122022c043806f01da) (q (ReplayFast.packedGroup 6 0x1b7c19481af200a018430c85270e0a3edc33381c70397503c6bb41c78dbe0ca40d79059200a07a403081879a9207a40308857030e01546528c77047e0e0c65a41bd83d2050461c837721f1067661c82e9033a420c0d6c1e10d7e0afc434419d8aca290c15e88e882e3148417781712025059e11d8f7882c31b7c0b083d1063e49f20b0d005065206bc1e84159a5460cac1e841499c7238343b28e3a826b000c2e540f18352445c6e140cd80aa1bda046c8db11ba202c04688488193041c84f40bd81b22e2a05bc0eb10c9029e0308cb281131684125407b930221d4095886480db32d40f68d6e809b01b4026838100f20f0c1c180910106024c3dc94b100f62014103407b818603241bb804d070201c425a8ef321be25f48558447088a11c42d783fc80db01341c08071070601b41e180910f724a44a58897d088e191ca5c902a80db0f2c02686bb0d5a0a6c32683c308ca1ab414d92a300e24a44048809315de0c04078404d812201c431e86bb0c7601e428e83810d6a1ab40b3804d00f646bc2d2855f0aaa07a4951806d07fe0dcc9d0918e80f7169c2aa855d09da1ab495186b50d7652dc048869b0192023c0418093040e0bdc00c8ff523b2030c5cc92d91935013635685090a3a1aec4c6807b009a03dc0d4883480f701c405580a909e50136048851d00f201c435a86ad02ce142427785e9079618f431d8377037a34a44c680a725460edc02690171fe2340c76b81191d2d0136356851d1a5218f49518e94809323f44c3856f1309001658b85e92125000e0018049000a01ec0268089010a1b6c00383c9075607c423290611a3e02f2001c049000a01ec0268089010a0f2400180070db60eac316863f1c0641842e4859d0986263405b81410c82236446e88d3093623ba05bc6db0b92380c6f38579054a119c0b0407b800e2b2c02680890092021436d800507920ddc1e08381000601c470191b30b921cd4a95859d053618fc154898d016e082c04a8087216a3604985942500f648ec085404d80920224002838100e201944bc955700e2001c36d9061010a07a44bc82a716c200fc796804c8093022400283c907820e0400183ab0db6001c0388e03236641842e48d070c921674577804903d22adc15380cd041600ac7c2803f0a26074c989804c819b119414d84c3039a079c9ae91290e5e4e846f940498db6001c8d9864908ca341c14d90610b9201c403280bd20f2379c1528048817b25fc45788d911ba027c0d280bd1e82131a044c00507920e0400186db075601c42a485c10112033409a8f791ed606140be884502620cc4318953d198504d600386db00e2150c29e81490a92018419886b32a7a1e6c0e38cc302fa011c6268fcf026a07c414a822d1fd211dc1578444826b150c29e85490db60a6c323894b0af2067416893a10481033600386db00e2150c29e83c1000a15242e0808907920e0400180cd0c8e1534318954f2a7a1e6c0ac8095010e4c2c0e583f511ce01840d68f63039a1cbc09a41cb887a177423041ad8a920fd4473890f11a505662a6879b2a9e0524894877503c60bfc9d088571e1e228a066c0050b820e042a485430a7a1b6c06684ff0c5e54f40e78918819b01c44d040898c7618f44d040058702001c36d8099012e022470180cd0a92150c2e081590c7a001433586290a3219b40d686db0f1615243d08918835b1b6c3c585711c060754783415982b203342e085490112025c04c837707820e040018b9d0a92001c0e581ad0c3a18c43e98130835b1b6c2a18e030292152422f84e10c9a4c2c881824f05f612ac18f87d3035a076a0e5c549000e1b6c2a18e030292072c270864d0402093c78382a505f5080636d845f044651942f881db887a075e473897c8397150ca5f82230c2d056600386db00e203342a18e03029217042a48089012e02641c0864709fe18bca9e879b039604c40e781d503ca29240a182472a2a05620eace030db63cec931822b0ce64dca0e7c1e10f423efa0e5c54917390336044809701320f241c08003075603340e580070db6172428990451a56073c11b81d30bea07541ff901483ab001c36d85c900e2144c8228d2b039e074c0328e030e6a16741eb847707e20edc68d41d3895245420e7cf430a26497c82e41cb800e341c14d86db0b9234ac23281cf233103360038e030e6a1b6c2e4859d07ae46cc044809701320f24001898d039618fc98580cd08ce39f20e5c1cb00e226620e7c071055226620e5c0071c061b6c2e4859d131a54bc1e48003039e074c1528d27291e11dc17281ca83a74c3c0a088b8839f001c70186db0b92167439a83d72a5e02641e483810756073c987814112320a6c18c41cf800e380c36d85c90b3a263439a83d72366022404b809907920ddc79d81d324c6433c78f85eb039e005c68f827f215615ca0e9c63f00c203dc5bb80cd1a91073e003952f039e380c6c041cf812e001ca9783c906ee000c36d832d1c0646cc2e4873503ce2f242ce8c05131a08b423b41cd808e1f5a0e3c6db0b46418413184e11985027616c8d0508323932026c7350b92130c163921d05a210d2005cccb0555000e1e081d3002e00540018da30e060442001c1cf000618fc3238381078201c43ab852d0016114c2388f8b20f2082c45e400b839e000c32383c1000e1b6c17e4003839e002c1c083c10a5a) (ReplayFast.packedGroup 6 0x802016c02d040601e41028e730cba3924107840f10aa39a2107cd6500c2197472481e921b9081631f841303c5080e016805f24760ffc21b8e4900c207a40674201909e40fc6b241e3909e3b6a0eecfaf03b71c943dd91cb060a533c73441d5822a388a0e9c63b089235947248a8f1ce5073e737875b1c92472465641cb87fe507481c8b24838f2eac1d340378d0e00da0e2c5b31f3907060a089171a9d06f607b89311a0106be97780f71a01037679880c101b904be36e812e835b045c4c4419d8bd20ff4277855d0f9906561aa83d0831f356c7138e1d030238920c3c50904b2181c80f8262830b045c656418391ea241440a8f4b120d05d690d82590aa505ae44491f11d09059e7348e731aca05d468541618a0e08420accd1d1e0210147884143a3ea0dec01983810a162b6406b8f550d7236c405740f58562081a06bcad907410336019838101a20fac50540cb84da03da061c647014f029c07f8003289502fea638ca4814f1b6c00390608073069405f40378d1a117a00ec01d006e029c18f81e900c241e432386df099e07a400e8061006e41e40538631019a02b425a86df0196063c0c58647277a18f44cd831f02b20cc413082b912e6030c7e981431602035c20d8521204e059c07a8cf700724a820a1c4b521d2062c285887b09e203d4233837b0072203441940c38186050a0acc1e900c241e425a851d27ee035c1cd804d07a1035e0f4806120f2191c9de863d13362c0420d8f8f01ae25cc2ed816718ee35046a68d6f24ee15443a9875b0e3211340e28d611772209a06bcfb31e66239423f40cb8196033601b81e900c241e4053864701ae170426980cc81af07a40309079014e191c07f86df00061732066d0790b8202247e940cb806e07a40309079014e191c9de863d1336032c06b8b0108360564066816082cf176c41d4161875601341e8916119d903361e5897d02c245840664159806e07a40309079003a029c3238631063e1b7c0b384cf02b1059e37d824882b3007401b826503d2018483c83311a6a029c323863d01ae032c0f48061277a266c580841b02861ee447e86f3088e07020a1c1e900c241e49de853102ce4f0c9508fdc81af0e0406540cd877e3bca065c03703d2018483c801d014e191c0f480611fa6134c18f80cb19b902b61248507265e1bea053c1e9074900de056803703d21b7c00e8159063e060c79b8061019a16c403885a301ae3d3c2e7906106fe207c4c18db900aa11b46548c9f014d035e411816b0a99033605681e9003a056418f803700c203340a1800f0d6e035c96181850c7a087a0c2d3591a91050e0f486df003a056418f81830d92079477a819c819b1b7c18f8183030e3c5406681430d9251547a94143802207740a18f9b276e06f2056c0370dbe00740ac831f099d00de0f486df003a056418f8183015a05ac38286c9001e00dc95a83cb05bd00de056801d03d21b7c0ac831f030605ac364800f01ae1b042d68de7030e018432386010c7e29ac2ed8abf1a9e0e046dc80371afe35220c1c1ad00221ed20b5c18503061ad41c88262815b07a436f801d02b20c7c3238f3711d21afc77a80ad121a06540f4806102d506560f4801d02b20c7c35f80ad0d6e079436f88e91dea466c0ca8011033b50640f48061103e012483341958d6a18cc18f86df05fe0c2c1dc84d0815b07a400e8159063e1adc0f280610d7e1b7c4748ef50d6a18fc17382e9057a19c413180ad032a466c2398475283223f407b94fd27864d247c589e8832b00740ac831f03d21b7c474819d00c21afc77a864702d7092c6a7800307a105660f48f37003a018436f8fcb1a3e07c40bc817d28aa1f4c00b8159032a0ad413e9085096905660f480611a3e0cac36f902125460bfc486816b105a056455a41958fa6065435a82bd1491065699884fe830f0ae49a388e8819b18b402786050c16407a00ed51503d2061c0a08f370dbe0ca40d7817d200a0184066862d003a18840e5850d0d6a379c9878c030f51007636f832902f607a40c381411e6e5454066863f287a01847a7801d032a4a0c293930f0b4e4e844c68468832b1b7c19481e9030e050479b8061035e05f48028194819b54540f4818702823cdc00e829b0dbe0ca40d7817d20b240140308a6b039e03340cac5c9038e0f440f48377187103360f481411e6e4a0c6f38d2b261e1a5c9d08465121a242440a88f7120a065441686770199073e0f4818702821b7c19481af20b2073c35a91290d91073e36f81e9030e050479b8329035e05f4802806103970e0c0e3c3a7039506f63248d2b217608520c3c01d2a2a1b7c19481af02fa416480281e90c8e061c07f93b9045e2f5c66e8cec830f07a40de88fd1df64e820b3c81511ee241447a8307120d007636f8329035e05e482c801d05260b1200ec1e900c2061c0e386df003a0cc4a6c954e803b073c2619515030e191c36f832902f605e435a82c91f66537c0f481c70c7a18c48028167044e4fdc7d981e900c24ef44cd8b011dce007413e90f708cd00762e98277003600747d841cf8dbe0ca40d790592251071e36f8329035e41640ded12928a9061e36f832902f207a40a0818703c2077c2748015002e08c4162418783d2050436f8329035e05e482c900500c2089c0de81c703ca005c16293b1159a0dbc67581870395071e0de81e90282))))) (q (q (q (ReplayFast.packedGroup 6 0x3e2c222897c83eb0da46c841efa772223c31786fa83c730e48b0416f893a41b40b784c083bb0efc01641dba8c622e20eac19905c21c5485441d380ae4a8a0e7d37f132907266c88140837701cc9a441b9843a39dc73e84031c9d06dea5780f6834f0f440c4c82d005906162af85630a9905a68ac802c82cf2fdc69d8d2f083e3bda0a4c6d32af6117a09fcd2b0b4a16a44c641238a82147a017c6f1060200ba08cd2f1016e0f7c97789d5110222cc4ed40f18c3a433a073c5a30b424bda06fc057288903464098f3d032502f6356936a80af024c02b919f054a00744544057855208dc152801d117100fe37e8682806b4b1498783a6805f00bc8ed80d0805f00d406f802f0132456a01ac0df007e00be01a80df086210dc02b802f00c2016407880bd08ba05ec0c584e6817b02f406f923500ae0184607803500b203c421b843107fe00bc92f814881bf037c068c0d101ce031c01640e780ae2fa434140d1806a0e04a57805701a20e1407383810059039e1d585cb1059037e02b80d1070a00d422480df0852340c1ff80e70702069a073c3ab0b9620ca06fc03508ea00d402b84490852340c1ff8683018e069a05ec05701a202f41fb8064817b0e1401a80bd23b61a74214805701a200bc03887eb018e0dec048813f0646094c44440bd8702015c0688385295202f4341882d0f922f2205ec03500ae0344327843b1a063b3408c8e9280af0e0401a80df00ae039c19c802f06f62d541f580bd08820fbc1f380af1d5102f61bd83eb0d7600bc2189097017a036467c874681cf015c06f8035005e10a419c837b212e0fac030805f01bb031404180dc80af00bc1bd83eb00ad037e01a802f23b6475c5f5851106f60fac01e834f242602f435d8c06817b3c4c041810480af415402f403d901a0e8c2f485eb01cd00d601a8d03005e48b48e68e41090e390c71e867d084a265a01ac0f7012200bc95e402d805a018401e402d806a342c0168e6b030a359401680351a1639ac08c8e2303fe371c02b8e6f006a20f46854057806a342c0168e6b00ae02f431e8e72819f112486e40bd807a02f403080351a163594281802d1cd6107c0f482a703b62d7a05ec0351a1600b473580578232388a01ec0351a1600b40c28e6a806b037c1c2803d019e015c6b28e6f09f2048c73980351c22472c3f3872906ba06dc656911f229e018471b8073118e286a01ac03d1cde048c7398e7101be033c02b8d6509f200d42188e691cda17645c687df0dda28b472b80bd195a0114051907f01e21dea05ec03d1cde048c73980571ce2037c01a8e6d086239a42ec8b8d0fbe1bb43f387291aca059c7d28f9903ea38dc8a780bd1b8d00d606f80352261059e016864e8247475c06fc03d019e015c41c40cf83d201846a74057805a39ac02b8e49082a39b202bc02d1cd6475c73984171cd900f60168e6b019e39a402b83ff080600f202bce6d024618f46b280df1c92388c02b951b1959015e03c80df1c92033c7348d6528e605a401680ff0246142406f80571c91048e01680cf01be10f44be40df819e39a46b2802d0a16048c07f91d71ce6037c2ec8cad004205dc7118c811fa639cc2818ba5037619d472c871f06f238dc3af8e61039211e49088dee8247048c8eb8e728247033c7348e710cfa048c2d8807102d215d2091c0cf1cd2359401685f901be32b40dc8e23004232047e98ba481bf142c01a80790c4d033e6b2802d1cd639b40678e7101be39cc20b867d0bfa1f943ad8167024639220b3c029066d037e736802d1cd610cc28480df082a059a06fc5090866359406780df1c6e447c53f8167a39e392206fc43301b649c2067ce6d1aca00b4735850701fe033c31e8e73082e361c59384b91c923f4c86e40cf8246033a02bcd6500ae4372067c507005a03fc02b8e6b1cda392420a80ce80af07a42fd8c7c807b31d4724402d807a00b431d8057240e3a6202bc03d005a18ec0e98e72805b00f40c480571d3200b46568e6f1aca059c1ae872701be004c20981ce831339bc01e83ff02ce00b46568d651a9e00840c482011c9207bc9728e56831300f431f8e73031200d40e9ce49084239b202bc02d042d00f601e80571a15062642a816680af299c0b3403d805a32b408a8e230c8e00b46568e6f1aca015c0c48e111cde00b465681151c46359401e84f90f7618fc8e58e728313059c229802d207a10a4662403d8e4a00b46568d65031239cc1ae803c8313359439281d282cf39a40b38e731aca140c0c48d0b14aa06246858d6502ce39cc0e9c02d195a304c5af8e230c8e353a0c4c02d195a359401081671ce606246a79221031239bc0b38e731cd200b4656871f0e4e1d6c0e992591c91074e3c18e6902ce06240168d4f195a35940108e73184a38447368d970f9e2e94730867d06f239c20c4c1671cd239cc903802d0c8e39242078d65156a43720b3c1671a16475c31f863b03c5059e0168cad0c7e075201ec63b1cdd00b62248d65007a209401693f5007b00b48ed8e9903a611240168d0b1aca476c7398b5f0e3e1cac6c38e6f09f200940c48dc702ce23b472b803d050607720b3c449005a476c0b341d3805a074c8ed82032266471c0f483ff0852059e0b38e6c8407074c8ed8e731aca140c0168d0b1c4639bc9c687250f760c14734900f0a1e39c41378e6c83a700b46858e4903a6) (ReplayFast.packedGroup 6 0x52a201ac1df008e00d2014c56915fe00a402b82a9054a01a406a8ec5003a034c0d388db06ea30e48b088af1016400c46c40d580d200a4154806100ae2bfc1bc837f0a1e03540e081a701af2abc06b40d580520aa445c40d3803a05a2034c029054a162c00e82a90b62034c2c380d4805300a48c494750db21a2c040864e805303e427184e909d603b40348b551256545436f919500520b940be817080d32bfc495858b125601a40d340f981da24ac076858b0b02163c9db802881df0df482a40ed81da14342a3864e81db46740be94450dbe03bc57f80ed0ab215542be862129e60ea40d340f582c63dd2077c6df1f9605f4951816115fe03b407785550afa156c8638bab0aa6081a077cfcb02fa4a8c0b08aff01da15642aa857d1eaa069a076c029007a03b2014c6df005103b636f8678813b0b6404e8e4e81cf3374016403d8a92142407386290c6a1ce412685490a12039c31486350e72024c01e4097a3b2386a01ec0ed0a92069c31e854901ce18d431486210a121ce426680ef01ea150431d8b43070602641be809701ee00f207ac39d01e903be75585e90a8218ec58b8b3b1f0e0d340ba9371040d03b607386350c76426c8d380ed06fe132a076c1e91dc63eea073c5490b2204f206dc3a706ee0ea206ac6df0ad2001c0e9808c81a7236c00380d311b61b6c0388003005a3dbc57340d397e2236a066c12b03a902fe2a492c5027102f605e87e8816701c432380ff0166034c05f86d51ee2120c01685c10e1502fe06980cd0c8e03fc059854900e2035403080be81ab0b5c07f80d50b8218c427040d580e200b42418f6f0dc61bc2069c64701fe02cc066854900e240141e48061292e531c3788ca4819b191c008854900e203fc0598d870c7a531c65a8ca5196e19fc49240b3a74208dc05980c324e902ce0c293a0815f2bec9d040a98cd219b44a4408786f6033203fc1f9004229da03bcc6b084e322203ac88d0bf6323a034c24d0645012e7278d6b196255546e54029a8921942006c3b3023a05cc83d400b8012469c025802902ba055c35b8091001600c414d808701de17b48ee8069001a44f400883ab039a079c1cb84e309d6517444f94ad039624ca006c2a7001901a6001800a80970aa40064029813202440ab815d00622844025800d2aea082c005838301220034004816302ae01d415386310c86021c1e8802922c204340348ba080eb00248d3406982c6057406c85c30be601dc151404b801602440048383070203b44a2400d81220024005815d001a469c001804b07a200c404c8377070201a405780b301b606e44be4069875204fc2f6404b810e002c004815702ba00c438180692262368c2f691dd01aa0e647608359264e012c8d182ab0dbe1924008945c801b021c005800902ae05740188631001a4c2c79e80d31241003603a800d0016021c004807f0e06000c8d3853107a202641bb869f030501fe03a863d0016000c004800d070212d481788e71b3501d63188009234e00340438029806202645d68a250e064c2a006c00b0006002c11b838302c64e8400580870012469c0c28231122a00a2005c0910012002c03a800d015201fc155816302ba445c86281570062089c49b81928153058c0ae800b222e055c190815d02ae002c03a81471e2d01fe36d8007165e171c303860f208901d6048807500221524016803102c605740059117001243140438703105a395404c854900fa258c9d0885080eb002c0488685006205740ab81630016445c00682ab00ea00b400490c500fe20b203ac9fb015e01d479d819280ff021c006800900161224018815d02ae058c8629117005a0aac04c8f3b032617dca2688a1021a120a005c00b001b058ca90400b82ba00c40ac807f0c6200c40ae80a9001a002486285e1001648ec1558d471b0204cc84182df034d002e31891310a46002a03fc0e7001201fc07c84eb205e138ca5681d682b3062c2f640f9806208ac8ee94de80ff02440ae81570152003400490c500fe1f1c0a0816880ff00240738d2b02ba055c054800d0062431407c80b5105a01fa07cc1931ec6099203fd05101b601fc4be40e782ba02a40068009218a00c4008945d0c5a17b491d82ab1a8e0b7c6c080b5034d02a60ae80310bda335c07c80e70022517431e80a916c2057401885ed19ae058c073801128ba18f4054800923ba03e4760800d218a056405a8fe3105a119c77c8d9f1d9a337c7849421165505660ae80e70022517431e81570efd02a60ab815d04e602a43bf40e799ae039c13980e081cf002400690c5005a2e440168009006247740ae85ed2476003486288e726e231d441680b50d8e34ac44d407f82b2364a006c15d006217b407c80e7000e454a004c0090c7e1914006815d08ee13441c08377184205b2006c09101320aba004c0990012024415740098c7e055c0ae8031226208b4100800900fe09cc0c980e1015212f40ec800c845b11cc0b184650536191432390591b1a04d600381348457021c79e4229aa5607c2113c0af034d088e1de8a6080530f448b092748047008c0148c76840b0fb410241b7a90206da10fc3b306c501de03b825a8273152409c421d8c3222c2100c17b0401037606e80608433183461142178d9e0c72073c07101cd08561678858841f2e1c7e2420584ba1162101c29b0c4508060c5882083ff)) (q (ReplayFast.packedGroup 6 0x7a402b942301220c0421a4073805e0c44058403f809200b401f90e10d0500fe055803f00220314358403f8162004401780570c5a18340528931009e340a017c049016200b4025807306f600bc8708aef007d00be05880730122015c017407381820314030805b0122139c03980490162012c1c380c1018a018402c84450b5e1c32039c049016203040488073018a012c016806103d201e403880fb283a276448d81c5274d01ce06080c500c2016444880731e6216bc0ff40b180c2016c5cf8079009203140608083005a3cc434189fd01a202c490d8b1481a32e7c024802d0d0601e403080910182467c03880db26c24e2c949946d06fa01ac0b540b1815601248af80d1016105262a481348267001c5638132826f001c2e64095826e02541b64147a2c2069a0a1c6870d1a0bbc6944141832e068c43c413f802e36c41ab413d859e0c8a09cc08304e504ce2a4873502b5048e024802c823b413c35d93250a4e080a024c093009101362d6932a80930124008811d07560384026829b1456119402480df0706048c8208aed0c862982091c3ab01c20474026829b1456012430680f707021194063c09d12f9013606380df225e0124008811d01c2037c1d5804d08ca048a026c0490022047407080df07560134091c0a5271d01360248383079618e40268466818f047407080c7075628ac65181170f723402026c6d31cca55e40268122823b0f2c4c140e181be25ba024c071009223f406f83cb00e20f0ca10898312de26141d6897a800b186c00240dd93ea0c3206ad1d70c9d034e1d9802c813f027c83d40b78da602da03bd5150096034c06a813d1b6a015c6c382a50552191c08e81db00ee04fc2218fb301ba153c0c28afb055a04e40a0814302660384681414399aa08fc644414198f208fc65c413998e233d465d813384e23d6409940dd854a191c08e80d501a604fc2218fb3027101de0b38d2311fa08fc03b80dc827f191c08e80d501a60e3209ec2a50c8e047406a80d3027a3ecc3fb844312f904f611b813980ae361c1548647023a035406981db071a0ffc6368cb7194254b463b4133a39629bc2fe411d8dbe047482c80f6823b035406995150c8e257408cc00b20d5035631e951481a70e04a8a80d50166545402b864715fe0a9415480d301ab046406a9489009618f432382a5014e0e048fa81b50179035606a804b2a2903561c0912d213621ec36f8ffb01aa45fc0c440d5a136545415287d30c7a1a743238381225a046489986df1ff614c408e81331576035457481ed15d504ce46d88ad1182231440885991baa2bdc692411d870244b436f8ffb19b9046690386df1ff6426c2858aff2a2a012c31e95610702002c0518143163e069a087c863053a217a086d46d0a8900e62cc809f076600e2077d1e719ed038611f8c6a81bb31fc11f8cda81af444c2b840c983ee40fa027d46d009d02de764864d2a1e0524820408d811a236a056c1d122c1012e003804a80f742ac85a82f680970e0c016804b015a3372025c383009601ec07083851cb6015c08381e9012244e42408693205226cc7dd407b815a012c02c80c106fa00b434186fd1d52396c02b80ad0096020c04886b500b601641f9807a815b2e7c05680c9070602dc056863f292d02de24080ad870a012c1548deb01ba1b740a58deb015a2cc41df8951036e0c0437881191a0502b60a580b7015a0c0205bc14b1bd615a405686f101ee340c05b848a815b0e0ca40404b81ae164402580d70dae02b431f8383099502b602580d70afe1634003810f067602b46fe80dd811603dc0f940d7800e319c2408c67000e0924a0c80dd056e012c36e84bb01ae18cc39c850f02da40bc0f940d781ae012a06ec04b08ea1bd406bcaff23a1032631f8eef2951023600e82aa8097012c03ec3830059012e003807d0756012c416915906fa072203ec3ab0096141c244882d0c8e035c1bc807c809701c472d804b00ae018408380710ad20e0c89c802d070a0244056808d0d6a0b2c4d9887711b6233445488cb048622bc7ea908327c1023602b8061070a041c0568e510122012c05c808d20f24e446528d5d276636fa046c0c900ae01841c18071070a041c0568091005a44e402592c50f020234a0c902921c226cc43b93e0811b01c41c1805700c20e1408380ad012200b402582df03c206c414393e1042a21da025c3830122015c1808385009601843fc86910d161bec046913900c2041c0388205015a4c8401690790ba24f82046c38500c2041c038817d015a098c016828d20f203bc9f0404b812201841c191390d5a01c41c1805705ee1aec38e86b5020e012c166407d9d8a01f4046810d01ba4562086c02907560244030837d01ba44e445488cd10924f8446c86fd080e1ad49a0408d87561de476283ab292e431403e8569011a01848628ec50052525c3788c8310ed0376014829b0ad20df40308f4f1a9212fc5d783ab02823644ab381c11bb226ec4f589cd01221b3c2cb819f1382091418b81fb071101f676283ab049202b45579497020e01f441640ad8a0e4ee42448aaf21d212e4323814b2ad600a41c1854d00221a2c33389b31489012e1c2837d049a02e406e805701c2024489c82ab06022134144828721c2012c0568141105503fe33186611d562db207cc3b11f2503b60df891c81ab0634670406988e6) (q (ReplayFast.packedGroup 6 0x41c71381ad1a01041e106829e820b012c19540e580e6012c804804b0a0e187436e91ad0c4217ac0a183832ae500d601a8266816b0eac51b8abe806b3cdc01a4073800e0e0c0724035806a16b405a807281fb03f4689410384f209ec00b8aa88203237402a804481fb366401640a585a60292058c1091ca5006e00d80b080e7006c03940fb803603f207ac01b285903ce00d8ae481e3006c0a340ef8036076a074c01b01e9039e00d895a81cb006c07340e380360552070c01b034d037e00d81ba81bb006c0ca40db8036039206bc01b020902e600d87d6815f006c4f440ab803620a2054c01b0ffd024e00d8cdc8123006c5b0408f80360a4a041c01b192901ee00d8ae680f3006c40e4071803644a2035c01b07bd019e00d92a480cb006c950405f803620c202dc01b00cd015e00d83d0809b006c40d40498036207a022c01b106d00ce00d880a805f006c40b40239032006e0388985173e016c055802f00924a3c07080230536260c7e0874d0f5a1b3402b804b0126006c4298033176e439448f892506d2116c332807b250100ce041808f012611945128bad125e00ca00dc0930036116c2d2802300ae012c85682f7015d006e011829b13063f043a687ad00960124026888522222204022925500d6006c3c092fd0c122d5200dc983008a020c0478093003611c401180570096059433382f72a11006e19f802305363f043a4878f0e1e006c4418103181a114407483d30b89006e055804907760d3409f801a808b020c0478465008a3a0a026c4071301011630d803387d24c2c1a68528804700cc011919f23b2017c01192e1233e0114049809124c6187418082f70da6013c13a8c5b177616947554045812201340228b9f0092016c055861d0da6019432594f50c160eec08640658046151c2a08545021a053a026c03306464762022c3230066476402f8045012601c40269419056e4b84184807900ca029203cc04900e23a944b186fc80cb012406b87810dfa2e4c1da864e809b017c011804d0156024c02488fd02264e8202fcb9f00b71a0c091404586460112019c05b004600bc1088207070a017c4df803301262e7c091804900e20dec8fa8dd9010604049b0405f80b600bc1c280230422511404991f50122083a02dce1d004607a481f8d5a804700bc02d8071173e048c05c80230a1621ec9fb854b197e2ae2011c06500e22e7c091802300be0a84a2289ba804701e40328023005e278203cc04900f2016c03884b50046024c01781f10c7607d40e58c5080f30194049802f03e2016c3178a3901be413a032c0231c51011604986f08047008c1678093005e07c402d863b00e202440228065113a223a032c09100460b3c191809300b600bc0f8863b0d3a1bc2022c2cf0646024c4d9402380460194049802f03e2016c31d8b9f024601240388dd901560114947850b070e0da442b869d15de1e04038809302462e7c02d802f03e23764022850b0c5e18ec06f8ed3258a324c51c88a513cd019602d8093173e048c0388507008a3762011c093005e07c402d863b009201c4011810706fa07bc4478aaf136a40448834023805e2e7c0248023227212140d4806500f220aa032cb9f00bf048c03893e08047016c0388093005e07c431d8049090a324c0d4894d1b6a036c0328023066a1d643dd80a900be38ba054c0a90bf901960328e1c81b7024c02d802f03e218ec9f5812701b902a6a1a867d0c0501966af81f7194d017e6b881f7196d016e5cf8ad111b22b4403888db01222124049802f03e2119402f806500b611c4469406595a2024c454809110920b3c1719391064e237202fcad1024601c446d8b9f27c21b3404888490106023c049802f03e2119402480b908ee035c55c86fd08b60ac41be88d7105603c4071885b027a413a02dc6cd093a34cc092404580e212d4a06805a808744bc0de4041891e0462015c02b005e019402f804301b60e040208045085a1b740f48b611f0a133c83a817901e618f42a085470c5202a48b98237071e03ba054c5e907fa0674054845e81e71b74017806500be010c06d84cf02f241d41c08041008a10b45b082090c5a03cc4ad837701f617a45c283fd0c1e2dfc3e040fb846e00bc02f804300ca036c0f480ef887e24c404e80ee81b718ec59140d78b4a16a489b4085805e1dea02ec0d7010a017436a8007064a3f2c00c817b01b624ac31d82c081b7001c2a48211026646cc9b140d7a8f60216042805d800e0172068c007001e01761798f9e801f05240388065010a0344003800f250237ec06b866724623554003863b049e08a2007c6d50d12003c38d82ef032234a2007c689000e01c402e808501a2052436a80db0262057c434800f002a46cc7fa40db800e00cc1c081cf21e1021631e808481a31b5400390610c76029a042c0070006021409d9440816302c441b40c593fe0e1a060c0071edd02c6058802d0db6001c03880c11ee22b92060c313029223744c5805501622fc4ab8888b13b603ac0908465295102c61d5814911ba0f044e880a12319029607b89311a05023615282a9011901e61b48b7f08b500d661c8375006901ce0039431038d016e024914080b3373c6e8867d1b9500feab08e78805f024c024802d00e61a0c055802f00c2016402d803f08262fac1bd808307463aa45278f12807f04e401f80b100c2) (ReplayFast.packedGroup 6 0xc0108e2d003e3a3c6b7800b196a00c42848f9503d614ec6e74031804235bc7458a0f24f5008600f8e8f1ade002c65a801500c247840f48e79004a060200fc41b1ade002c0678cb48017007c02893e3002a002c010843701b2007c02893e300420dec7338381005a35bc7458e2d042200c411b8f9900fe1c7c6e786e91b221d9c2968e5e8063014400f821127c6002c0108015086e038c0748011204a0f3c7204021803635ba005c01f00a24f8c00a800b016208dc0128a2280173a0400a801f01aa00547438d6f0042002c01280271d1e105c8ea80a31c2d009e8eb8014803f009c716801f1ca603246b74027802a009400f8e53190a35ba012c00b006208dc032805b2741007e001801523ae3a3c2858b271cf217647438c7507fe0dec6b78e67004205dc716800b0972373c0f680a31c2e488490f87ce802b005465a8d15022e009400f80271d15007e00a853127c635bc0208515002a394c68a94d70eba1ca465a801f1f5d010600a8d6f00824f8c01d8e8b004a345465a801f022e3a047d783810e3e1c9c3928721005a1ba437c87bb0dda1efc72f863f1d1e010401d8e8b1a2a005465a801f060a39e4aa993db1b9d01060128d15002a32d408b80278c8e3a02012ce2d1a2a005408a8cb4802b34546b7802500c2005474080271d1601040428e5f03d24b92020c06103d20102013c1e9010e35bc78e8e52802b00540438026802b01840f48d151d1635bc01280150eba1ca47d740159a2a35bc0128e8b00c207a400a808525ca397a020cf9d00de394a013c0611ade07a400dd03f1ca500567298d15004e3dfc747863b1d1614541994007802a4e22001c14900c2000c02181350c8e029c021801b026a05243e9956f054a001c00d8149026a42e40218f65008e1cbc03882470fa60a1c05f802d01a203cc05580fb043635cc02f4007800e010c0618134800f006c0218149026a1f4c14380bf037e00b431e829b01a2001c05980bd07b203cc4e88045138a2554370936d0142050435081010175006e09a801b00ee052400d809709a6010c371802d026a18f40688007063e02d409b80c1141a01ec079899b00820dec04d8f0f00b2407433e81ed196901060a4807b008604d431e899b277a2c0420d804f0106111c08880b90081006ea3f8043005a04d40a4801b00f6190c060401b81a2006c02181350c7a001c4cd8f0f00b219f4036404f808604d431e800b0d51006e4e289ed0da2006a021c0030db604dc0218003011200b2021c00328fe11d41958bf10292010a025c061196100de0028a6080570014008895f0062111a00cc4650056119402e8093001e004403982cf000a1b4c432898300ea0062015c01100e6003c16780050da61ff443289830926006634a86651301005e07080f11e6e2432009c0eb2095003e0078013000a012c0088b950cce0aa4a8480a48027003c00286d301fe1a62007c0130676003c009900508ea001403080110d3a52c40258971015e328a009c00500e61a72007c00500521a72002c6d30c1a182c08180130c76005c007869b02fe19942908005198e47d40dc400f8026003c314804f01c2004c31d80568027006401b8aff002e003c0098665201a024400c802b006e004c332809c8027006401b802b0026406404ed3791445004e3068605013a43c400983fb003200dc082802b02060aa40778ce918d902760838037803200dc3a8863f2a2900de007860b0c0a2d5400c863f0656038200cc09d0c56006401e946d006d0066015809d0c7e084468f81050c0a182c30680110da602b434d86370032407c355811d1a0102b6015809d0c7e084468f81050c1a0044344866728121aac681409d8c161834a568106812318b40724057820a040c19d809c805700ac08480570c6e1994315803723b60314084801100ae18dc33186670c1618ac2a28751006e02b4073402b80560242056c24f00c202b491840918212015c31b86650c5618fc31d86050c1a0244a7a83fb01ad015e302860b16aa411402b80110c1a03dc305860516aa00f482281090c76261449880fc80af00ac02b41098c16183482381078022183407b809d0205041600890ea820718344be40e5809e0382040c46d01010256238809481b3002c07b409b8a16026a05ac0070e45025e0038fa68103066c0b740758256124c8654035807a00d41df8072806b00b40258035005201d419e8007012501f61d5948080eb00f400385690092261c049896f03462cc44c084950cb2387ca11403d80fa001c07a4035865601ca014cbaf00e5005e00b810500e5005e00b86870d1a1434025857f0102012c44a4017800e005c01e8073276e0e0ca57945c802f005c02590191b2a01cc36e91a7043a175413594e9170e1bc404b4017802e012c28680290b023d840bd91a100e500a628680070096070c3d48519201201ca00bc0e5002e09f42f78f2d009646b4039401781ca3ecc025801301b2005c0488073042200f4aac922d020d005e014801701ca0794271945503be3ecc1ea8103000e012c04881f10fea08848278e27021200d405a8b1100ae01d2084c04b025d041e3fb897c80530e1408382370051041e048804b021207c2014c09101ca041c014804b040d041e06c804b012203947d98007020e081c9db8cbf031d041e0258106805300a4827410980960244103410798e6)))) (q (q (ReplayFast.packedGroup 6 0x6ac4c180470d9a006c00985990e6e1f6412a804f0b75004e023801b13061eb487e88648017001402389831d5e2172002c02b000a002c0d580131306127c43240138016004c01582f1130d004e039802b0016093c10981ab0fea260c023801b002e46a2008d471130d002e023896f000a260c0398003001651c42498987001b08644c0400b801600aa002c0730056260c023800512de43241678ffd0f621d3c0068011044a25bc023821705a900160088005008e006c00186df0c3a54047e782a5224200b40be805d1726009c02d80310b5a19ca001c00312f900460158017008e260c4b7801d2191003602b8005805600140068961002e00144c180471ffa1ec43a7800d12c2004442f802b00e625bc86490a5059e08944ac400d800a003442f800f813200aa006c983008e0014015947112de1fd40948958800b260c023801b000a25bc14e87f0800b00ac002800d002e260c0238ffd0f563cfc0d2800f131e040407c400f808e00ac3fa896d13063ff43d2879703c60d6c23e8369133d0036015800503561fd44c180471ffa1e943cb87ab034a0034430800f10ce078c1ad836908fa21b2007cf3f015203e2006c00500561fd44c180471ffa1eac79f87a50f2e006c00688b5001e259c050912a801f078c1ad8369216225aa006cffd0f4e1c4c0d28150800b00ac3fa95070356261c4328983008e04a44b24003800623f4002800b81322192002c0470036000c4c1819b093a51bc3d28fdf001609442cc800d001e00640028017095600bc12a85d7055200a2007c00b13061274023800f0026260c24e819b008e006ca3787a70e2605141ff80390089004e4c1849d0016003402385990336006ca3787ab0faa1e9c3898003002600bc172909b006655dc040814d03fa2ac2009c983093a002c023800f83362c1a006c9830336011c00d946f028a25bc84a82cf001e402c03c400b9306066c023801b093a51bc3d8874f001a002c7e0896e801700340058003005e05141ff8983008e1b340d782a920860154451400b802a00344c180470036127436680170fea002c15282a908da03ac82190bf023e040416d8958801705141ff801501ee1fd400b800d1306066c023801b093a51bc3d387132a2a3404167800b219a004a00ac9830336011c00d849d28de1e9c38983ff000623d40118017006a251a006c29b006e00a400a896f1306066c023801b093a51bc3d8874f00760664006829d00a204044858960807725bc0cc8044802b0a6c01489830336011c00d849d28de1e9c389802b0fea54541678015002500e6026806b0b35004e009896c802b005401587f51306011c00d908304261d044b240299306066c023801b093a51bc3d28797000601cc00786d30032001401495790072005c1748903120211ec47c4039801e0b3c4c1819b008e006c24e946f0f621d3c8bc896e806f260c0cd804700361274a3787b10e9e000c47a8037002e003c4b782cf22f100de011800311ea260c0cd804700361274a3787a70e260ffc4a3947112de00d601a88ad00aa011c4c1849d001a008a01ac14521360b9477e859b127100ae00188fc805300147cd401d859e003a00dc049005650ac1d58b311302006c896896e8037001c4c3807d0436219200bc2f1001d002e0758860801306cc3728fcb288625f48968aff0c7e00241c0941c8013002407b4007801e001c2c88003000e005c005837f0d26022ca5840178036246a003c08b0036001c07b833b018d001e045801d003603dc00386470dae0014a2084bb119e0cec00b80032029001e00d88e1000a001c19d838c800f001436b808b003a21cca20866700161324239864706760efc0148353000e254a014c51300c5007600d808b01ee007419d801b0dae001405b8473002d00761de801d003600140968970803b006c04581bc8017525c23a8069011603dc19d800b0dae25f400280178d2a331c7c5400ba92e0cec045803d0b222cc400580f708e6000c00b88fe801711d4a4b40038016000c01a400b8016000c4c3856f008d000e0148011046e00ec232803700be00a40018667075d000e0018011046e0bdc00740038052068401d8465046e003c00294412a1e3d4c02182a50552007429880ef0066000c46080391159017e01d8465002203dc0028d3d12f900de36b8aff006d00ee014803b002208dc002805e8077004403280f70032343c01d80c680cb00641ff8029002208dc047906b00ca111c06f93d280cb08dc9e98d6901b6037c65789ab13622a7431e8e7e80bf1b5c1114029800a01cc008838529620cf4014403b802200ec035833b0702034c4c1405d8c9a1944303860f030e421a02dd083002901661d986cd2016131202bcdaf0029013e298907c802f042ca12941c8007000c00b404780062612021c0030119010600180f4807f000c4ec403b80064bc2018c00301b900ae0018092804f000c0334025800621ba010c0031349007e001899c803711d419d802a802b000c070400b802a002c65a8d6f003e01840f4801b07fe10dc86e8e52803735bc0058cb5002a007c03081e90196006a00fc00b196a3a0400f8e530042021472f40219d02007c7298015007e3a04225800b196a007c72980871d1600846b7803b002a112448880250c9d0086740801f004e394a00fc00b196a005400f8e8f0042100c8f08e788043) (ReplayFast.packedGroup 3 0xe0248003001600140158047130601cc04c800d10ca016449e400b808e260c009896f002200140058015001e217200ac047002625bc9af874d0e02087c4c1400f800a004c4b780470036260c3f88a2b002a000a005c003000a004c4c18047001e2174438810f0016046c235809f10d6450c0a94015928e12442358943012a2502009c0150026261a00ac0170055004e4c180470032007493380470032166400a89830d9a006c42380130e6e1f6412a80ed0b7500760d5802a8033001401580190132217200cc0151306127c00288ad00aa012a00ac0050056260c02381ab21360b9400a885d025224e200ac2a90056)) (q (ReplayFast.packedGroup 2 0x165c36781a306061d343a2874b0e021d0c3ea80f90726511c02985170ada15ac3d985370cae1ef400086e90c2a0d1a005c047003607740014005854200140238041009207a4367897b01de1f6a002c0030dba07a459883bf12a203bc03094af036e001400d893118dd001600180070042009400f80cd007d) (q (ReplayFast.packedGroup 1 0x4005897a8003011c36780490036068c2cb80a1000216eca5987d8800300140018007130e011c367804900360c4c000831b284e387c47e40018142) (ReplayFast.packedGroup 0 0x60004004896e8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31514 : (runProg 6 (evenMask 217) (s31514,get4 s31514 0) p31514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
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
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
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
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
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
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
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
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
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
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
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
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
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
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h70 h76 h82 h88 h90 h100 h102 h110 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4381 u26 26) u36 36) u90 90) u100 100)
  have u81 := (R (R (R (R Z4382 u26 26) u36 36) u90 90) u100 100)
  have u33 := (R (R (R (R Z4383 u26 26) u36 36) u90 90) u100 100)
  have u97 := (R (R (R (R Z4384 u26 26) u36 36) u90 90) u100 100)
  have u12 := (R (R (R (R (R Z4969 u26 26) u36 36) u76 76) u90 90) u100 100)
  have good : Claims4 f s31514 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4758 u36 36) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1005,Z5836,Z1005,Z1005⟩,⟨Z2137,Z6595,Z2137,Z2137⟩,⟨(R Z2990 u26 26),Z7441,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u70 Z276 70),(R (R Z5150 u36 36) u100 100),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1287 u81 81),Z6120,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2339,(R Z6757 u82 82),Z2339,Z2339⟩,⟨Z3196,(R (R Z7559 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5334 u26 26) u90 90),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R Z1552 u90 90),Z6272,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2549 49),(R (R Z7083 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3397,(R Z7819 u110 110),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R (R Z5546 u26 26) u36 36) u90 90) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 (R u70 Z1963 70) 102),Z6422,(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,⟨(R u102 Z2789 102),(R Z7236 u82 82),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4819 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1051,Z5959,Z1051,Z1051⟩,⟨Z2153,Z6626,Z2153,Z2153⟩,⟨(R u127 Z3057 127),(R (R Z7504 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z309 15),Z5191,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u12 Z1411 12),Z6159,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2367,(R (R Z6793 u24 24) u88 88),Z2367,Z2367⟩,⟨(R u63 Z3234 63),Z7647,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u12 Z589 12),(R (R Z5378 u36 36) u100 100),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1645,Z6328,Z1645,Z1645⟩,⟨(R u113 Z2623 113),Z7117,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3489⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R Z5581 u26 26) u90 90),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z2024,Z6464,Z2024,Z2024⟩,⟨(R u127 Z2840 127),(R (R Z7274 u82 82) u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4897,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1097 u6 6) u24 24),Z5991,(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨(R Z2185 u110 110),(R Z6658 u110 110),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u124 Z3114 124),(R (R Z7520 u24 24) u88 88),(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨(R u70 Z380 70),(R (R Z5231 u26 26) u90 90),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1491,(R Z6195 u82 82),Z1491,Z1491⟩,⟨Z2476,Z6819,Z2476,Z2476⟩,⟨(R u127 Z3260 127),Z7696,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5425 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R Z6363 u24 24) u88 88),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u124 Z2682 124),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u124 Z2682 124),(R u124 Z2682 124)⟩,Z3596⟩,⟨⟨Z922,(R (R Z5713 u36 36) u100 100),Z922,Z922⟩,⟨(R u102 Z2059 102),Z6532,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2891,(R (R Z7310 u24 24) u88 88),Z2891,Z2891⟩,Z3795⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5103 u26 26) u90 90),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1177 u88 88),(R Z6014 u110 110),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2240,(R Z6696 u110 110),Z2240,Z2240⟩,⟨(R u127 Z3151 127),(R (R Z7539 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z449 65),Z5288,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1516,(R Z6227 u82 82),Z1516,Z1516⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z6865 u110 110),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u127 Z3298 127),(R Z7750 u110 110),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u70 Z711 70),(R (R Z5520 u26 26) u90 90),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R (R Z1893 u33 33) u38 38),(R (R (R Z6388 u24 24) u88 88) u110 110),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u113 Z2743 113),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3644⟩,⟨⟨(R Z965 u81 81),(R (R Z5776 u36 36) u100 100),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z2108 u33 33),Z6559,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u49 Z2930 49),Z7381,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4770 u26 26) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5846,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2141,Z6603,Z2141,Z2141⟩,⟨Z2997,(R Z7470 u110 110),Z2997,Z2997⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),(R (R Z5154 u36 36) u100 100),(R u102 (R u70 Z283 70) 102),(R u102 (R u70 Z283 70) 102)⟩,⟨Z1371,Z6135,Z1371,Z1371⟩,⟨(R Z2344 u110 110),(R Z6763 u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3210,(R (R (R Z7563 u24 24) u88 88) u110 110),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5339 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6283,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2569 113),(R (R Z7087 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3418,Z7824,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5559 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1978,Z6432,Z1978,Z1978⟩,⟨Z2794,(R (R Z7244 u82 82) u110 110),Z2794,Z2794⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4849 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1064,(R Z5964 u82 82),Z1064,Z1064⟩,⟨Z2164,Z6632,Z2164,Z2164⟩,⟨(R u124 Z3099 124),(R (R (R Z7508 u24 24) u88 88) u110 110),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5198 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u124 Z1438 124),Z6166,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R Z2373 u38 38),(R (R Z6797 u24 24) u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3248 127),Z7670,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z621 15),Z5397,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1656 u88 88),(R Z6336 u110 110),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2634 113),Z7127,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3496⟩,⟨⟨(R u79 Z786 79),(R (R Z5598 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2029,Z6483,Z2029,Z2029⟩,⟨(R u127 Z2849 127),(R (R Z7279 u82 82) u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5063 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1111,Z5996,Z1111,Z1111⟩,⟨Z2189,Z6667,Z2189,Z2189⟩,⟨(R u124 Z3118 124),(R (R Z7524 u24 24) u88 88),(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩,⟨⟨(R u70 Z394 70),Z5241,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1496,(R Z6203 u82 82),Z1496,Z1496⟩,⟨Z2498,Z6827,Z2498,Z2498⟩,⟨(R u63 Z3267 63),Z7705,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z690,Z5436,Z690,Z690⟩,⟨(R Z1791 u33 33),(R (R Z6371 u24 24) u88 88),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u124 Z2691 124),(R Z7185 u82 82),(R u124 Z2691 124),(R u124 Z2691 124)⟩,Z3616⟩,⟨⟨Z935,(R (R Z5762 u36 36) u100 100),Z935,Z935⟩,⟨(R u102 Z2070 102),Z6538,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z2907 u88 88),(R (R Z7315 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3811⟩⟩,⟨⟨⟨Z194,(R (R Z5108 u26 26) u90 90),Z194,Z194⟩,⟨Z1235,Z6023,Z1235,Z1235⟩,⟨(R u12 Z2246 12),Z6712,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u127 Z3162 127),(R (R Z7546 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z459,Z5295,Z459,Z459⟩,⟨Z1530,(R (R Z6238 u24 24) u88 88),Z1530,Z1530⟩,⟨(R u113 Z2530 113),Z6869,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,Z7758,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5525 u26 26) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1899 102),(R (R Z6394 u24 24) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2753,(R (R (R Z7210 u24 24) u82 82) u88 88),Z2753,Z2753⟩,Z3661⟩,⟨⟨Z970,(R (R Z5782 u36 36) u100 100),Z970,Z970⟩,⟨Z2113,Z6568,Z2113,Z2113⟩,⟨(R u113 Z2946 113),(R (R Z7401 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4780,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5859,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2145,Z6611,Z2145,Z2145⟩,⟨Z3008,(R (R Z7494 u24 24) u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z5173,(R u102 (R u70 Z288 70) 102),(R u102 (R u70 Z288 70) 102)⟩,⟨Z1388,Z6142,Z1388,Z1388⟩,⟨Z2351,Z6774,Z2351,Z2351⟩,⟨Z3218,Z7633,Z3218,Z3218⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z5353 u36 36) u100 100),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6292,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2575 113),(R (R (R Z7091 u24 24) u88 88) u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3437,(R Z7829 u110 110),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5567 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1990,Z6442,Z1990,Z1990⟩,⟨(R u102 Z2799 102),(R (R Z7253 u82 82) u110 110),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3725⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z4863 u36 36) u100 100),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1072 u81 81),(R (R Z5974 u24 24) u88 88),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2171,(R Z6640 u110 110),Z2171,Z2171⟩,⟨(R u124 Z3106 124),(R (R Z7512 u24 24) u88 88),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u79 Z343 79),Z5219,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1470,(R Z6176 u82 82),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),Z7680,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z645 79),Z5404,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z6348,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨Z2647,Z7136,Z2647,Z2647⟩,Z3531⟩,⟨⟨(R u79 Z793 79),(R (R Z5616 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2040,Z6495,Z2040,Z2040⟩,⟨Z2859,(R Z7290 u82 82),Z2859,Z2859⟩,Z3764⟩⟩,⟨⟨⟨Z141,(R (R Z5074 u26 26) u90 90),Z141,Z141⟩,⟨Z1129,Z6002,Z1129,Z1129⟩,⟨Z2211,(R Z6676 u110 110),Z2211,Z2211⟩,⟨(R u124 Z3122 124),(R (R Z7528 u24 24) u88 88),(R u124 Z3122 124),(R u124 Z3122 124)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5269 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1502,(R Z6208 u82 82),Z1502,Z1502⟩,⟨(R Z2504 u110 110),(R Z6835 u110 110),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u63 Z3274 63),Z7715,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z695 u6 6),(R (R Z5469 u36 36) u100 100),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R (R Z1812 u97 97) u100 100),(R (R Z6378 u24 24) u88 88),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u49 Z2707 49),(R Z7192 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3620⟩,⟨⟨Z950,(R (R Z5767 u36 36) u100 100),Z950,Z950⟩,⟨(R Z2081 u100 100),Z6543,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2911 u88 88),(R (R Z7319 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3823⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z5114 u26 26) u90 90),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z6102 u82 82),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u124 Z2271 124),Z6746,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u127 Z3166 127),(R (R Z7550 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z503,Z5307,Z503,Z503⟩,⟨Z1541,Z6252,Z1541,Z1541⟩,⟨Z2541,Z6875,Z2541,Z2541⟩,⟨Z3325,(R Z7765 u110 110),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5535 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1923 u97 97),(R (R Z6399 u24 24) u88 88),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2774 u38 38),(R (R (R Z7214 u24 24) u82 82) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3668⟩,⟨⟨Z978,Z5818,Z978,Z978⟩,⟨Z2121,Z6574,Z2121,Z2121⟩,⟨(R u113 Z2955 113),(R (R Z7405 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4803 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1031,Z5870,Z1031,Z1031⟩,⟨Z2149,Z6619,Z2149,Z2149⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z7500 u24 24) u88 88),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z5184,(R u102 (R u70 Z293 70) 102),(R u102 (R u70 Z293 70) 102)⟩,⟨Z1393,Z6148,Z1393,Z1393⟩,⟨Z2358,Z6781,Z2358,Z2358⟩,⟨(R Z3226 u110 110),Z7640,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z5374 u36 36) u100 100),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1629,Z6308,Z1629,Z1629⟩,⟨(R u49 Z2598 49),Z7108,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,(R Z7839 u110 110),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5572 u26 26) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2010,Z6456,Z2010,Z2010⟩,⟨(R u63 Z2815 63),(R Z7258 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4882,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1081,Z5982,Z1081,Z1081⟩,⟨Z2178,Z6650,Z2178,Z2178⟩,⟨(R u124 Z3110 124),(R (R Z7516 u24 24) u88 88),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨Z353,(R (R (R (R Z5225 u26 26) u36 36) u90 90) u100 100),Z353,Z353⟩,⟨Z1480,(R Z6184 u82 82),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6807,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),Z7687,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5419 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1755 102),(R (R Z6354 u24 24) u88 88),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R Z2672 u36 36) u60 60),(R Z7163 u110 110),(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,Z3543⟩,⟨⟨(R Z887 u17 17),(R (R Z5671 u36 36) u100 100),(R Z887 u17 17),(R Z887 u17 17)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6512,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z2883 u24 24),Z7295,(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3771⟩⟩,⟨⟨⟨Z173,Z5084,Z173,Z173⟩,⟨Z1168,Z6008,Z1168,Z1168⟩,⟨Z2231,Z6684,Z2231,Z2231⟩,⟨(R u63 Z3127 63),(R (R Z7534 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5273 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1509,(R Z6216 u82 82),Z1509,Z1509⟩,⟨(R u49 Z2511 49),(R Z6844 u110 110),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3294 127),Z7724,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z703,(R (R Z5509 u26 26) u90 90),Z703,Z703⟩,⟨(R Z1817 u97 97),(R (R Z6383 u24 24) u88 88),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2732 113),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3637⟩,⟨⟨Z960,(R (R Z5771 u36 36) u100 100),Z960,Z960⟩,⟨Z2089,Z6551,Z2089,Z2089⟩,⟨(R u49 Z2920 49),Z7341,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5138 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z6114 u24 24) u88 88),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2300,(R Z6751 u82 82),Z2300,Z2300⟩,⟨Z3189,(R (R Z7555 u24 24) u88 88),Z3189,Z3189⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5328 u26 26) u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1548 u90 90),Z6263,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2545 49),(R Z7041 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3357,Z7777,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5541 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1956 102),Z6411,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2779 u38 38),(R Z7231 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3690⟩,⟨⟨Z985,Z5825,Z985,Z985⟩,⟨(R Z2133 u97 97),Z6583,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2965,(R (R Z7409 u24 24) u88 88),Z2965,Z2965⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4763,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1006,Z5840,Z1006,Z1006⟩,⟨Z2138,Z6596,Z2138,Z2138⟩,⟨(R (R Z2991 u26 26) u60 60),Z7446,(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),(R (R Z5151 u36 36) u100 100),(R u102 (R u70 Z277 70) 102),(R u102 (R u70 Z277 70) 102)⟩,⟨Z1341,Z6130,Z1341,Z1341⟩,⟨Z2340,(R Z6759 u82 82),Z2340,Z2340⟩,⟨Z3197,(R (R Z7560 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5335 u26 26) u90 90),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6275,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2550 49),(R (R Z7084 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3399,Z7821,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R (R Z5547 u26 26) u36 36) u90 90) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 (R u70 Z1966 70) 102),Z6423,(R u102 (R u70 Z1966 70) 102),(R u102 (R u70 Z1966 70) 102)⟩,⟨Z2790,(R Z7238 u82 82),Z2790,Z2790⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4821 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1053,Z5960,Z1053,Z1053⟩,⟨Z2154,Z6628,Z2154,Z2154⟩,⟨(R u127 Z3061 127),(R (R Z7505 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5194 u26 26) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1425,Z6162,Z1425,Z1425⟩,⟨(R Z2369 u38 38),(R (R Z6794 u24 24) u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3235 63),(R Z7648 u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u12 Z590 12),(R (R Z5379 u36 36) u100 100),(R u12 Z590 12),(R u12 Z590 12)⟩,⟨(R Z1653 u88 88),Z6330,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2624 113),Z7118,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3491⟩,⟨⟨(R u15 Z766 15),(R (R Z5583 u26 26) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2025,Z6467,Z2025,Z2025⟩,⟨(R u127 Z2841 127),(R Z7275 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4900,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1100 u6 6) u24 24),Z5992,(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨Z2186,(R Z6659 u110 110),Z2186,Z2186⟩,⟨(R u124 Z3115 124),(R (R Z7521 u24 24) u88 88),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u70 Z383 70),(R (R Z5232 u26 26) u90 90),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1493,(R Z6196 u82 82),Z1493,Z1493⟩,⟨Z2477,Z6822,Z2477,Z2477⟩,⟨(R u127 Z3261 127),Z7698,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z669,(R (R Z5426 u26 26) u90 90),Z669,Z669⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z6364 u24 24) u88 88),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u124 Z2684 124),(R Z7176 u82 82),(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3613⟩,⟨⟨Z925,(R (R Z5714 u36 36) u100 100),Z925,Z925⟩,⟨(R u102 Z2060 102),Z6534,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2896,(R (R Z7311 u24 24) u88 88),Z2896,Z2896⟩,Z3799⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z5104 u26 26) u90 90),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1179 u88 88),(R Z6015 u110 110),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2241,(R Z6700 u110 110),Z2241,Z2241⟩,⟨(R u127 Z3152 127),(R (R Z7541 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z450 65),Z5289,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1520,(R Z6228 u82 82),Z1520,Z1520⟩,⟨(R u113 Z2525 113),Z6866,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3299 127),Z7752,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u70 Z714 70),(R (R Z5521 u26 26) u90 90),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R (R Z1894 u33 33) u38 38),(R (R Z6390 u24 24) u88 88),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u113 Z2744 113),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3645⟩,⟨⟨(R Z966 u81 81),(R (R Z5778 u36 36) u100 100),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z2109 u33 33),Z6563,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u49 Z2932 49),Z7389,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4774 u36 36) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5847,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2142,Z6604,Z2142,Z2142⟩,⟨(R u124 Z3002 124),(R (R Z7489 u24 24) u88 88),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u70 Z284 70),(R (R Z5156 u36 36) u100 100),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1375,Z6136,Z1375,Z1375⟩,⟨(R Z2345 u110 110),(R (R Z6765 u24 24) u88 88),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3212,(R (R Z7564 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z556 79),Z5340,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6284,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2570 113),(R (R Z7088 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3420,Z7826,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5561 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1980,(R Z6434 u110 110),Z1980,Z1980⟩,⟨(R u102 Z2795 102),(R Z7245 u82 82),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3704⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4855,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1069,Z5968,Z1069,Z1069⟩,⟨Z2165,Z6635,Z2165,Z2165⟩,⟨(R u124 Z3100 124),(R (R Z7509 u24 24) u88 88),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u79 Z335 79),Z5204,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6168,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2401,(R (R Z6798 u24 24) u88 88),Z2401,Z2401⟩,⟨(R u127 Z3249 127),Z7673,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z622 15),Z5398,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1657 u88 88),Z6339,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2635 113),Z7131,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3498⟩,⟨⟨(R u79 Z787 79),(R (R Z5611 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2030,Z6486,Z2030,Z2030⟩,⟨(R u127 Z2850 127),(R Z7282 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5066,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u70 Z1112 70),Z5998,(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z2191,Z6668,Z2191,Z2191⟩,⟨(R u124 Z3119 124),(R (R Z7525 u24 24) u88 88),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z5248 u36 36) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1497,(R Z6204 u82 82),Z1497,Z1497⟩,⟨(R Z2501 u110 110),Z6828,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨(R u63 Z3268 63),Z7712,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z692 u6 6),Z5447,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1808,(R (R Z6374 u24 24) u88 88),Z1808,Z1808⟩,⟨(R Z2696 u100 100),(R Z7186 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3617⟩,⟨⟨(R Z941 u17 17),(R (R Z5763 u36 36) u100 100),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u102 Z2071 102),Z6539,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z2908 u88 88),(R (R (R Z7316 u24 24) u88 88) u110 110),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z5109 u26 26) u90 90),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1248,Z6024,Z1248,Z1248⟩,⟨(R u12 Z2249 12),(R Z6731 u82 82),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u127 Z3163 127),(R (R Z7547 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u12 Z472 12),Z5297,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1535,(R (R Z6240 u24 24) u88 88),Z1535,Z1535⟩,⟨(R u113 Z2531 113),(R Z6870 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3319,(R Z7759 u110 110),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5527 u26 26) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1900 102),(R (R Z6395 u24 24) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2755,(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),Z2755,Z2755⟩,Z3663⟩,⟨⟨Z972,(R (R Z5783 u36 36) u100 100),Z972,Z972⟩,⟨Z2115,Z6570,Z2115,Z2115⟩,⟨(R u113 Z2947 113),(R (R Z7402 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4781,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,Z5863,Z1023,Z1023⟩,⟨Z2146,Z6612,Z2146,Z2146⟩,⟨(R Z3016 u90 90),(R (R (R Z7497 u24 24) u88 88) u110 110),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z5174,(R u102 (R u70 Z289 70) 102),(R u102 (R u70 Z289 70) 102)⟩,⟨Z1389,Z6143,Z1389,Z1389⟩,⟨Z2352,Z6776,Z2352,Z2352⟩,⟨Z3221,Z7636,Z3221,Z3221⟩⟩,⟨⟨(R u12 Z577 12),(R (R Z5363 u36 36) u100 100),(R u12 Z577 12),(R u12 Z577 12)⟩,⟨Z1606,(R (R Z6294 u24 24) u88 88),Z1606,Z1606⟩,⟨(R Z2593 u82 82),(R (R Z7092 u24 24) u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3452,Z7832,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5568 u26 26) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2002,Z6444,Z2002,Z2002⟩,⟨Z2801,(R Z7254 u82 82),Z2801,Z2801⟩,Z3726⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4864 u36 36) u100 100),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1074 u81 81),(R (R Z5975 u24 24) u88 88),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2172,Z6643,Z2172,Z2172⟩,⟨(R u124 Z3107 124),(R (R Z7513 u24 24) u88 88),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5222 u26 26) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1471,(R (R (R Z6178 u24 24) u82 82) u88 88),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6803 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7682 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z646 79),Z5408,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R Z6350 u24 24) u88 88),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R (R Z2668 u36 36) u60 60),Z7158,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,Z3536⟩,⟨⟨(R u79 Z794 79),(R (R Z5653 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2050,Z6496,Z2050,Z2050⟩,⟨Z2871,(R Z7291 u82 82),Z2871,Z2871⟩,Z3765⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z5078 u36 36) u100 100),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R Z1153 u24 24),Z6003,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2217,Z6679,Z2217,Z2217⟩,⟨(R u124 Z3123 124),(R (R Z7529 u24 24) u88 88),(R u124 Z3123 124),(R u124 Z3123 124)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5270 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1503,(R Z6211 u82 82),Z1503,Z1503⟩,⟨Z2505,Z6837,Z2505,Z2505⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7716,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R Z696 u6 6),(R (R Z5470 u36 36) u100 100),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R Z6379 u24 24) u88 88),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u49 Z2719 49),(R Z7194 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3632⟩,⟨⟨Z951,(R (R Z5768 u36 36) u100 100),Z951,Z951⟩,⟨Z2083,Z6544,Z2083,Z2083⟩,⟨Z2912,Z7332,Z2912,Z2912⟩,Z3826⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z5127,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1273,(R Z6103 u82 82),Z1273,Z1273⟩,⟨(R u124 Z2274 124),(R Z6748 u82 82),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3175,(R (R Z7551 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5309,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1542,Z6255,Z1542,Z1542⟩,⟨(R u49 Z2542 49),(R Z6880 u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3326,Z7766,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5537 u26 26) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1951 102),(R (R Z6400 u24 24) u88 88),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2776 u38 38),(R Z7220 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3670⟩,⟨⟨Z979,Z5819,Z979,Z979⟩,⟨Z2122,Z6575,Z2122,Z2122⟩,⟨(R u113 Z2956 113),(R (R Z7406 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4814 u26 26) u90 90),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1032,Z5890,Z1032,Z1032⟩,⟨Z2150,Z6622,Z2150,Z2150⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z7501 u24 24) u88 88),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u70 Z294 70),Z5186,(R u70 Z294 70),(R u70 Z294 70)⟩,⟨Z1394,Z6151,Z1394,Z1394⟩,⟨Z2360,Z6782,Z2360,Z2360⟩,⟨(R Z3227 u110 110),Z7641,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z5375 u36 36) u100 100),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R Z1630 u24 24),Z6312,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2610 49),Z7112,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3462,(R Z7845 u110 110),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5577 u26 26) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2013,Z6459,Z2013,Z2013⟩,⟨(R u63 Z2826 63),(R Z7265 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3743⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4884,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1083,Z5983,Z1083,Z1083⟩,⟨Z2182,Z6652,Z2182,Z2182⟩,⟨(R u124 Z3111 124),(R (R Z7517 u24 24) u88 88),(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R (R Z5227 u26 26) u90 90),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1481,(R Z6186 u82 82),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6816,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),Z7690,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5420 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1756 102),(R (R Z6356 u24 24) u88 88),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R Z2673 u36 36) u60 60),Z7165,(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,Z3553⟩,⟨⟨(R (R Z888 u17 17) u26 26),(R (R Z5709 u36 36) u100 100),(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨(R Z2054 u38 38),(R Z6518 u110 110),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R Z2884 u24 24),(R (R Z7307 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3773⟩⟩,⟨⟨⟨Z179,Z5087,Z179,Z179⟩,⟨Z1171,Z6010,Z1171,Z1171⟩,⟨Z2236,Z6688,Z2236,Z2236⟩,⟨(R u63 Z3128 63),(R (R (R Z7535 u24 24) u88 88) u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5274 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1510,(R (R Z6219 u82 82) u110 110),Z1510,Z1510⟩,⟨(R u49 Z2514 49),Z6846,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7726,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u70 Z705 70),(R (R Z5510 u26 26) u90 90),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1871,(R (R Z6384 u24 24) u88 88),Z1871,Z1871⟩,⟨(R u113 Z2733 113),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3639⟩,⟨⟨Z961,(R (R Z5773 u36 36) u100 100),Z961,Z961⟩,⟨(R Z2104 u33 33),Z6552,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u49 Z2921 49),Z7346,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5144,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z6115 u24 24) u88 88),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2318,(R Z6752 u82 82),Z2318,Z2318⟩,⟨Z3191,(R (R Z7556 u24 24) u88 88),Z3191,Z3191⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z5329 u26 26) u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1549 u90 90),Z6264,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2546 49),(R (R Z7054 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3359,Z7797,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R (R Z5543 u26 26) u36 36) u90 90) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 (R u70 Z1957 70) 102),Z6412,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨Z2781,(R Z7232 u82 82),Z2781,Z2781⟩,Z3691⟩,⟨⟨Z986,Z5828,Z986,Z986⟩,⟨(R Z2134 u97 97),(R Z6587 u110 110),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z2986 u60 60),Z7423,(R Z2986 u60 60),(R Z2986 u60 60)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4764,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1016,Z5843,Z1016,Z1016⟩,⟨Z2139,Z6600,Z2139,Z2139⟩,⟨(R u124 Z2992 124),Z7451,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u70 Z281 70),(R (R Z5152 u36 36) u100 100),(R u70 Z281 70),(R u70 Z281 70)⟩,⟨Z1343,Z6131,Z1343,Z1343⟩,⟨(R Z2342 u110 110),(R Z6761 u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3201,(R (R (R Z7561 u24 24) u88 88) u110 110),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5336 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6276,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2551 49),(R (R Z7085 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3412,Z7822,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R (R Z5548 u26 26) u36 36) u90 90) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 (R u70 Z1969 70) 102),Z6426,(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨(R u102 Z2791 102),(R Z7241 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4825 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1058,(R Z5962 u82 82),Z1058,Z1058⟩,⟨Z2155,Z6630,Z2155,Z2155⟩,⟨(R u127 Z3062 127),(R (R Z7506 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z328 79),Z5195,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u124 Z1427 124),Z6163,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R Z2370 u38 38),(R (R Z6795 u24 24) u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3244 63),Z7651,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u12 Z591 12),(R (R Z5381 u36 36) u100 100),(R u12 Z591 12),(R u12 Z591 12)⟩,⟨(R Z1654 u88 88),(R Z6334 u110 110),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2632 113),Z7121,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3493⟩,⟨⟨(R u15 Z767 15),(R (R Z5585 u26 26) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2027,Z6468,Z2027,Z2027⟩,⟨(R u127 Z2846 127),(R Z7276 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4902,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1102 u6 6) u24 24),Z5994,(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨(R Z2187 u110 110),(R Z6660 u110 110),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u124 Z3116 124),(R (R Z7522 u24 24) u88 88),(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R u70 Z390 70),(R (R Z5234 u26 26) u90 90),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1494,(R Z6199 u82 82),Z1494,Z1494⟩,⟨Z2478,(R Z6825 u110 110),Z2478,Z2478⟩,⟨(R u127 Z3263 127),Z7700,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z671,(R (R Z5427 u26 26) u90 90),Z671,Z671⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z6367 u24 24) u88 88),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2686,(R Z7181 u82 82),Z2686,Z2686⟩,Z3614⟩,⟨⟨Z926,(R (R Z5716 u36 36) u100 100),Z926,Z926⟩,⟨Z2065,Z6535,Z2065,Z2065⟩,⟨Z2897,(R (R Z7312 u24 24) u88 88),Z2897,Z2897⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R (R (R Z5105 u26 26) u36 36) u90 90) u100 100),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1180 u88 88),Z6019,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2242,Z6703,Z2242,Z2242⟩,⟨(R u127 Z3153 127),(R (R (R Z7542 u24 24) u88 88) u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z452 65),Z5292,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1528,(R Z6232 u82 82),Z1528,Z1528⟩,⟨(R u113 Z2526 113),Z6867,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3300 127),Z7754,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z720 u110 110),(R (R (R (R Z5522 u26 26) u36 36) u90 90) u100 100),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R (R Z1896 u33 33) u38 38),(R (R Z6391 u24 24) u88 88),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u113 Z2745 113),(R (R (R Z7208 u24 24) u82 82) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3647⟩,⟨⟨(R Z967 u81 81),(R (R Z5779 u36 36) u100 100),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2110,Z6564,Z2110,Z2110⟩,⟨(R u113 Z2940 113),(R (R Z7399 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4776,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z1020 u82 82),Z5849,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2143,Z6608,Z2143,Z2143⟩,⟨(R u124 Z3003 124),(R (R Z7490 u24 24) u88 88),(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨(R u70 Z285 70),Z5167,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1376,Z6139,Z1376,Z1376⟩,⟨Z2347,Z6767,Z2347,Z2347⟩,⟨Z3214,(R (R Z7565 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z557 79),Z5341,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6287,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2572 113),(R (R Z7089 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3433,(R Z7827 u110 110),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5562 u26 26) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1984,Z6438,Z1984,Z1984⟩,⟨(R u102 Z2796 102),(R Z7250 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4860 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1070 u81 81),Z5970,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2166,(R Z6638 u110 110),Z2166,Z2166⟩,⟨(R u124 Z3101 124),(R (R Z7510 u24 24) u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5208 u26 26) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1447,(R Z6171 u82 82),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6799 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3250 127),(R Z7674 u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z630 15),Z5399,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1712,Z6343,Z1712,Z1712⟩,⟨(R u113 Z2636 113),Z7132,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3524⟩,⟨⟨(R u79 Z788 79),(R (R Z5613 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2038,Z6488,Z2038,Z2038⟩,⟨(R u127 Z2852 127),(R Z7284 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5069,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u70 Z1122 70),Z5999,(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨Z2203,Z6672,Z2203,Z2203⟩,⟨(R u124 Z3120 124),(R (R Z7526 u24 24) u88 88),(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨Z406,(R (R Z5258 u36 36) u100 100),Z406,Z406⟩,⟨Z1499,(R Z6206 u82 82),Z1499,Z1499⟩,⟨(R Z2502 u110 110),Z6832,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨(R u63 Z3272 63),Z7713,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z693 u6 6),(R (R Z5454 u36 36) u100 100),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1809,(R (R Z6375 u24 24) u88 88),Z1809,Z1809⟩,⟨Z2700,(R (R (R Z7188 u24 24) u82 82) u88 88),Z2700,Z2700⟩,Z3618⟩,⟨⟨Z948,(R (R Z5764 u36 36) u100 100),Z948,Z948⟩,⟨(R u102 Z2072 102),Z6540,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2909 u88 88),(R (R Z7317 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5110 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1254,Z6026,Z1254,Z1254⟩,⟨(R u12 Z2255 12),(R (R Z6734 u24 24) u88 88),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u127 Z3164 127),(R (R (R Z7548 u24 24) u88 88) u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z484 u26 26),Z5299,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1536,Z6244,Z1536,Z1536⟩,⟨(R u113 Z2534 113),Z6873,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,Z7761,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5531 u26 26) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1906 102),(R (R Z6396 u24 24) u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2764,(R (R (R Z7212 u24 24) u82 82) u88 88),Z2764,Z2764⟩,Z3665⟩,⟨⟨Z973,(R (R Z5785 u36 36) u100 100),Z973,Z973⟩,⟨Z2116,Z6571,Z2116,Z2116⟩,⟨(R u113 Z2952 113),(R (R Z7403 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4785 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1025,Z5865,Z1025,Z1025⟩,⟨Z2147,(R Z6615 u110 110),Z2147,Z2147⟩,⟨(R u63 Z3030 63),(R (R Z7498 u24 24) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z5177,(R u102 (R u70 Z291 70) 102),(R u102 (R u70 Z291 70) 102)⟩,⟨Z1390,Z6144,Z1390,Z1390⟩,⟨Z2354,Z6777,Z2354,Z2354⟩,⟨(R Z3224 u110 110),Z7638,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u12 Z579 12),Z5366,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R Z1627 u24 24),(R (R Z6295 u24 24) u88 88),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2594,(R (R Z7093 u24 24) u88 88),Z2594,Z2594⟩,⟨Z3456,(R Z7833 u110 110),Z3456,Z3456⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R Z5569 u26 26) u90 90),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z2004,Z6448,Z2004,Z2004⟩,⟨Z2806,(R Z7255 u82 82),Z2806,Z2806⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4865 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1075 u81 81),(R (R Z5976 u24 24) u88 88),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2176,Z6647,Z2176,Z2176⟩,⟨(R u124 Z3108 124),(R (R Z7514 u24 24) u88 88),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5223 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1478,(R (R (R Z6179 u24 24) u82 82) u88 88),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6804 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7683 u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z647 79),Z5411,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1736 u33 33) u36 36),(R (R Z6352 u24 24) u88 88),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R Z2670 u36 36),(R Z7159 u110 110),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3538⟩,⟨⟨(R Z810 u76 76),Z5662,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6499,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2876,(R Z7292 u82 82),Z2876,Z2876⟩,Z3767⟩⟩,⟨⟨⟨(R u12 Z158 12),Z5081,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1154 u24 24),Z6006,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2224,Z6682,Z2224,Z2224⟩,⟨Z3124,(R (R Z7530 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5271 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1504,(R Z6212 u82 82),Z1504,Z1504⟩,⟨(R u49 Z2509 49),Z6838,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3292 127),Z7717,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z5472 u36 36) u100 100),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R (R Z1814 u97 97) u100 100),(R (R Z6380 u24 24) u88 88),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u113 Z2727 113),(R Z7195 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3633⟩,⟨⟨Z952,(R (R Z5769 u36 36) u100 100),Z952,Z952⟩,⟨Z2084,Z6547,Z2084,Z2084⟩,⟨(R u49 Z2914 49),Z7336,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z5128 u36 36) u100 100),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1274,(R Z6104 u82 82),Z1274,Z1274⟩,⟨(R u124 Z2280 124),(R Z6749 u82 82),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3177,(R (R Z7552 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z5313 u26 26) u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1546,Z6256,Z1546,Z1546⟩,⟨(R u49 Z2543 49),Z6883,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3351,Z7767,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5538 u26 26) u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u102 Z1953 102),Z6404,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R Z2777 u38 38),(R Z7227 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3686⟩,⟨⟨Z980,Z5822,Z980,Z980⟩,⟨(R Z2130 u97 97),Z6579,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 Z2958 113),(R (R (R Z7407 u24 24) u88 88) u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4815 u26 26) u90 90),Z35,Z35⟩,⟨Z1038,Z5943,Z1038,Z1038⟩,⟨Z2151,Z6623,Z2151,Z2151⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z7502 u24 24) u88 88),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z300,Z5187,Z300,Z300⟩,⟨(R u12 Z1400 12),Z6152,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2361,Z6783,Z2361,Z2361⟩,⟨(R Z3228 u110 110),Z7642,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u12 Z587 12),(R (R Z5376 u36 36) u100 100),(R u12 Z587 12),(R u12 Z587 12)⟩,⟨(R Z1631 u24 24),Z6315,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2621 113),Z7113,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3465,Z7848,Z3465,Z3465⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R Z5578 u26 26) u90 90),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z2015,Z6460,Z2015,Z2015⟩,⟨(R u127 Z2834 127),(R Z7272 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4888,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1085,Z5984,Z1085,Z1085⟩,⟨(R Z2183 u110 110),Z6655,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u124 Z3112 124),(R (R (R Z7518 u24 24) u88 88) u110 110),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),(R (R Z5228 u26 26) u90 90),(R (R Z377 u6 6) u24 24),(R (R Z377 u6 6) u24 24)⟩,⟨Z1482,(R Z6187 u82 82),Z1482,Z1482⟩,⟨Z2454,Z6817,Z2454,Z2454⟩,⟨(R u127 Z3258 127),Z7692,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R (R Z5421 u26 26) u36 36) u90 90) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1762 u97 97) u100 100),(R (R Z6358 u24 24) u88 88),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u124 Z2678 124),Z7166,(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3589⟩,⟨⟨(R (R Z889 u17 17) u26 26),(R (R Z5710 u36 36) u100 100),(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6519 u110 110),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2886,(R (R Z7308 u24 24) u88 88),Z2886,Z2886⟩,Z3793⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5088 u26 26) u90 90),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1174,Z6011,Z1174,Z1174⟩,⟨Z2237,(R Z6691 u110 110),Z2237,Z2237⟩,⟨(R u63 Z3137 63),(R (R Z7536 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5276 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1514,(R (R Z6220 u82 82) u110 110),Z1514,Z1514⟩,⟨(R u49 Z2515 49),Z6847,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7727 u110 110),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u70 Z708 70),(R (R (R (R Z5511 u26 26) u36 36) u90 90) u100 100),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1885,(R (R (R Z6386 u24 24) u88 88) u110 110),Z1885,Z1885⟩,⟨(R u113 Z2738 113),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3641⟩,⟨⟨Z962,(R (R Z5774 u36 36) u100 100),Z962,Z962⟩,⟨(R Z2105 u33 33),(R Z6555 u110 110),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u49 Z2927 49),(R Z7379 u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5147,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z6116 u24 24) u88 88),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2319,(R Z6753 u82 82),Z2319,Z2319⟩,⟨Z3194,(R (R (R Z7557 u24 24) u88 88) u110 110),Z3194,Z3194⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R (R Z5330 u26 26) u36 36) u90 90) u100 100),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1550,Z6267,Z1550,Z1550⟩,⟨(R u49 Z2547 49),(R (R Z7068 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3392,Z7798,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R (R Z5544 u26 26) u36 36) u90 90) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 (R u70 Z1960 70) 102),Z6415,(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R u102 Z2782 102),(R Z7233 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3692⟩,⟨⟨Z990,Z5831,Z990,Z990⟩,⟨(R Z2135 u97 97),Z6591,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R (R Z2988 u26 26) u60 60),Z7432,(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4767,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5844,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2140,Z6602,Z2140,Z2140⟩,⟨(R u124 Z2994 124),Z7461,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),(R (R Z5153 u36 36) u100 100),(R u102 (R u70 Z282 70) 102),(R u102 (R u70 Z282 70) 102)⟩,⟨Z1369,Z6132,Z1369,Z1369⟩,⟨(R Z2343 u110 110),(R Z6762 u82 82),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3208,(R (R (R Z7562 u24 24) u88 88) u110 110),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5337 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6280 u110 110),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2568 113),(R (R Z7086 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3417,(R Z7823 u110 110),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R (R Z5550 u26 26) u36 36) u90 90) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6430,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u102 Z2793 102),(R Z7243 u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4828 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1063,(R Z5963 u82 82),Z1063,Z1063⟩,⟨Z2156,Z6631,Z2156,Z2156⟩,⟨(R u127 Z3063 127),(R (R Z7507 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z331 79),Z5197,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u124 Z1429 124),Z6164,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2372 u38 38),(R (R Z6796 u24 24) u88 88),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3247 63),(R Z7669 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z618,Z5393,Z618,Z618⟩,⟨Z1655,(R Z6335 u110 110),Z1655,Z1655⟩,⟨(R u113 Z2633 113),Z7123,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3495⟩,⟨⟨(R u15 Z768 15),Z5591,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2028,Z6472,Z2028,Z2028⟩,⟨(R u127 Z2847 127),(R Z7277 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5059 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u70 Z1110 70),Z5995,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R Z2188 u110 110),Z6663,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u124 Z3117 124),(R (R Z7523 u24 24) u88 88),(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩,⟨⟨(R u70 Z392 70),(R (R Z5237 u36 36) u100 100),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1495,(R Z6200 u82 82),Z1495,Z1495⟩,⟨Z2479,Z6826,Z2479,Z2479⟩,⟨(R u63 Z3266 63),(R Z7701 u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z678,(R (R Z5430 u26 26) u90 90),Z678,Z678⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z6368 u24 24) u88 88),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u124 Z2688 124),(R Z7183 u82 82),(R u124 Z2688 124),(R u124 Z2688 124)⟩,Z3615⟩,⟨⟨Z934,(R (R Z5761 u36 36) u100 100),Z934,Z934⟩,⟨Z2066,Z6536,Z2066,Z2066⟩,⟨Z2906,(R (R Z7313 u24 24) u88 88),Z2906,Z2906⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z5107 u26 26) u90 90),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1181,Z6022,Z1181,Z1181⟩,⟨Z2243,Z6710,Z2243,Z2243⟩,⟨(R u127 Z3154 127),(R (R Z7544 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z455,Z5294,Z455,Z455⟩,⟨Z1529,Z6236,Z1529,Z1529⟩,⟨(R u113 Z2527 113),Z6868,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,(R Z7755 u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5524 u26 26) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1897 u33 33),(R (R Z6392 u24 24) u88 88),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2750,(R (R (R Z7209 u24 24) u82 82) u88 88),Z2750,Z2750⟩,Z3651⟩,⟨⟨(R Z969 u81 81),(R (R Z5780 u36 36) u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2112,Z6566,Z2112,Z2112⟩,⟨(R u113 Z2943 113),(R (R Z7400 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4777,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1021 u88 88),Z5857,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2144,Z6610,Z2144,Z2144⟩,⟨(R u124 Z3005 124),(R (R Z7491 u24 24) u88 88),(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z5168,(R u102 (R u70 Z286 70) 102),(R u102 (R u70 Z286 70) 102)⟩,⟨Z1381,Z6140,Z1381,Z1381⟩,⟨Z2349,Z6772,Z2349,Z2349⟩,⟨Z3216,(R (R Z7566 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R Z562 u76 76),Z5345,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6288,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2573 113),(R (R Z7090 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3434,(R Z7828 u110 110),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5565 u26 26) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1989,Z6439,Z1989,Z1989⟩,⟨(R u102 Z2798 102),(R Z7251 u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4861 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1071 u81 81),(R (R Z5973 u24 24) u88 88),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2170,(R Z6639 u110 110),Z2170,Z2170⟩,⟨(R u124 Z3105 124),(R (R Z7511 u24 24) u88 88),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5212 u36 36) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1452,(R Z6172 u82 82),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6801 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),Z7677,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z634 15),Z5402,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z6346,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨Z2645,Z7135,Z2645,Z2645⟩,Z3527⟩,⟨⟨(R u79 Z792 79),(R (R Z5614 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2039,Z6492,Z2039,Z2039⟩,⟨Z2855,(R (R Z7289 u82 82) u110 110),Z2855,Z2855⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5072,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1124 u82 82) u88 88),Z6000,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2204,(R Z6675 u110 110),Z2204,Z2204⟩,⟨(R u124 Z3121 124),(R (R (R Z7527 u24 24) u88 88) u110 110),(R u124 Z3121 124),(R u124 Z3121 124)⟩⟩,⟨⟨(R u1 Z414 1),Z5261,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1500,(R Z6207 u82 82),Z1500,Z1500⟩,⟨(R Z2503 u110 110),Z6834,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u63 Z3273 63),(R Z7714 u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z694,(R (R Z5466 u36 36) u100 100),Z694,Z694⟩,⟨Z1810,(R (R Z6376 u24 24) u88 88),Z1810,Z1810⟩,⟨(R u49 Z2706 49),(R Z7190 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3619⟩,⟨⟨Z949,(R (R Z5765 u36 36) u100 100),Z949,Z949⟩,⟨Z2076,Z6542,Z2076,Z2076⟩,⟨(R Z2910 u88 88),(R (R Z7318 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3817⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z5112 u26 26) u90 90),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R (R Z1259 u17 17) u26 26),Z6028,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R (R Z2263 u36 36) u60 60),Z6741,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u127 Z3165 127),(R (R Z7549 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z492,Z5304,Z492,Z492⟩,⟨Z1540,Z6248,Z1540,Z1540⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z6874 u110 110),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨Z3324,Z7762,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R (R Z5532 u26 26) u36 36) u90 90) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1911,(R (R Z6398 u24 24) u88 88),Z1911,Z1911⟩,⟨Z2768,(R (R (R Z7213 u24 24) u82 82) u88 88),Z2768,Z2768⟩,Z3666⟩,⟨⟨Z974,(R (R Z5787 u36 36) u100 100),Z974,Z974⟩,⟨Z2119,Z6572,Z2119,Z2119⟩,⟨(R u113 Z2953 113),(R (R Z7404 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4789 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1026,Z5867,Z1026,Z1026⟩,⟨Z2148,(R Z6616 u110 110),Z2148,Z2148⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z7499 u24 24) u88 88),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z5183,(R u102 (R u70 Z292 70) 102),(R u102 (R u70 Z292 70) 102)⟩,⟨Z1392,Z6147,Z1392,Z1392⟩,⟨Z2355,(R (R Z6779 u24 24) u88 88),Z2355,Z2355⟩,⟨Z3225,(R Z7639 u110 110),Z3225,Z3225⟩⟩,⟨⟨(R u12 Z580 12),Z5372,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R Z1628 u24 24),Z6302,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2597 49),(R (R Z7094 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,Z7836,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5571 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2007,Z6455,Z2007,Z2007⟩,⟨(R u63 Z2814 63),(R Z7256 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3733⟩⟩,⟨⟨⟨Z88,(R (R Z4867 u36 36) u100 100),Z88,Z88⟩,⟨Z1076,Z5980,Z1076,Z1076⟩,⟨Z2177,Z6648,Z2177,Z2177⟩,⟨(R u124 Z3109 124),(R (R Z7515 u24 24) u88 88),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨Z349,(R (R Z5224 u26 26) u90 90),Z349,Z349⟩,⟨Z1479,(R (R (R Z6180 u24 24) u82 82) u88 88),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6805 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3255 127),(R Z7684 u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z648 79),Z5414,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1737 u33 33) u38 38),(R (R Z6353 u24 24) u88 88),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R (R Z2671 u36 36) u60 60),Z7162,(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,Z3542⟩,⟨⟨(R (R Z886 u17 17) u26 26),(R (R Z5665 u36 36) u100 100),(R (R Z886 u17 17) u26 26),(R (R Z886 u17 17) u26 26)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6504,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z2881 u24 24),(R (R Z7293 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3769⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5083,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1167,Z6007,Z1167,Z1167⟩,⟨Z2230,Z6683,Z2230,Z2230⟩,⟨(R u63 Z3125 63),(R (R Z7532 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5272 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1508,(R Z6215 u82 82),Z1508,Z1508⟩,⟨(R u49 Z2510 49),Z6842,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3293 127),(R Z7723 u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u70 Z702 70),Z5499,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R Z6382 u24 24) u88 88),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u113 Z2731 113),(R Z7199 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3635⟩,⟨⟨Z953,(R (R Z5770 u36 36) u100 100),Z953,Z953⟩,⟨Z2086,Z6548,Z2086,Z2086⟩,⟨(R u49 Z2917 49),Z7340,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5137,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1280,Z6110,Z1280,Z1280⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R (R Z6750 u24 24) u82 82) u88 88),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3188,(R (R (R Z7553 u24 24) u88 88) u110 110),Z3188,Z3188⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5327 u26 26) u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1547 u90 90),Z6260,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2544 49),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3352,Z7768,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5539 u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 (R u70 Z1954 70) 102),Z6410,(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,⟨(R Z2778 u38 38),(R Z7229 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3689⟩,⟨⟨Z984,Z5824,Z984,Z984⟩,⟨(R Z2131 u97 97),Z6580,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2961,(R (R Z7408 u24 24) u88 88),Z2961,Z2961⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z4816 u26 26) u36 36) u90 90) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1048 u17 17),Z5958,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2152,Z6624,Z2152,Z2152⟩,⟨(R u127 Z3056 127),(R (R Z7503 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z308 15),Z5189,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u12 Z1402 12),(R Z6155 u110 110),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2364,Z6791,Z2364,Z2364⟩,⟨(R Z3229 u110 110),Z7646,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u12 Z588 12),(R (R Z5377 u36 36) u100 100),(R u12 Z588 12),(R u12 Z588 12)⟩,⟨Z1644,Z6320,Z1644,Z1644⟩,⟨(R u113 Z2622 113),(R Z7114 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3488,Z7852,Z3488,Z3488⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R Z5580 u26 26) u90 90),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z2022,Z6462,Z2022,Z2022⟩,⟨(R u127 Z2837 127),(R Z7273 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4894,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1094,Z5990,Z1094,Z1094⟩,⟨(R Z2184 u110 110),Z6656,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u124 Z3113 124),(R (R Z7519 u24 24) u88 88),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z5230 u26 26) u90 90),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1483,(R Z6188 u82 82),Z1483,Z1483⟩,⟨Z2465,Z6818,Z2465,Z2465⟩,⟨(R u127 Z3259 127),Z7695,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5424 u26 26) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1765,(R (R Z6362 u24 24) u88 88),Z1765,Z1765⟩,⟨Z2680,Z7172,Z2680,Z2680⟩,Z3591⟩,⟨⟨Z917,(R (R Z5711 u36 36) u100 100),Z917,Z917⟩,⟨(R u102 Z2058 102),Z6527,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2888,(R (R Z7309 u24 24) u88 88),Z2888,Z2888⟩,Z3794⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5102 u26 26) u90 90),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1176 u88 88),Z6012,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2238,(R Z6695 u110 110),Z2238,Z2238⟩,⟨(R u63 Z3140 63),(R (R Z7537 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z447 65),Z5285,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1515,(R Z6223 u82 82),Z1515,Z1515⟩,⟨(R u49 Z2518 49),Z6864,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7730,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨Z709,(R (R Z5514 u26 26) u90 90),Z709,Z709⟩,⟨(R (R Z1892 u33 33) u38 38),(R (R (R Z6387 u24 24) u88 88) u110 110),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u113 Z2739 113),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3642⟩,⟨⟨(R Z964 u81 81),(R (R Z5775 u36 36) u100 100),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z2107 u33 33),(R Z6556 u110 110),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u49 Z2929 49),Z7380,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3843⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z5149 u36 36) u100 100),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6118,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2338,(R Z6754 u82 82),Z2338,Z2338⟩,⟨Z3195,(R (R Z7558 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z512,(R (R Z5333 u26 26) u90 90),Z512,Z512⟩,⟨(R Z1551 u90 90),Z6268,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2548 49),(R (R Z7082 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3395,Z7818,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R (R Z5545 u26 26) u36 36) u90 90) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1962 102),Z6416,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u102 Z2787 102),(R Z7235 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3694⟩,⟨⟨Z1004,Z5834,Z1004,Z1004⟩,⟨Z2136,Z6594,Z2136,Z2136⟩,⟨(R (R Z2989 u26 26) u60 60),Z7434,(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩,(R (R Z4754 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31514 ok31514)
